/*******************************************************************\

Module: pyebmc Engine Binding

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// pybind11 binding layer of pyebmc. This file is a prototype of the
/// design in doc/pyebmc-design.md. It exposes the module
/// `pyebmc._engine`, which the Python package wraps.

#include <util/cmdline.h>
#include <util/config.h>
#include <util/format.h>
#include <util/format_expr.h>
#include <util/format_type.h>
#include <util/message.h>
#include <util/namespace.h>
#include <util/std_expr.h>
#include <util/ui_message.h>

#include <aiger/aiger_language.h>
#include <btor/btor_language.h>
#include <ebmc/build_transition_system.h>
#include <ebmc/ebmc_error.h>
#include <ebmc/ebmc_parse_options.h>
#include <ebmc/ebmc_properties.h>
#include <ebmc/ebmc_solver_factory.h>
#include <ebmc/format_hooks.h>
#include <ebmc/instrument_buechi.h>
#include <ebmc/property_checker.h>
#include <ebmc/random_traces.h>
#include <ebmc/transition_system.h>
#include <langapi/language.h>
#include <langapi/language_util.h>
#include <langapi/mode.h>
#include <pybind11/pybind11.h>
#include <pybind11/stl.h>
#include <smvlang/smv_language.h>
#include <temporal-logic/normalize_property.h>
#include <trans-netlist/trans_trace.h>
#include <verilog/sva_expr.h>
#include <verilog/verilog_ebmc_language.h>
#include <verilog/verilog_language.h>
#include <vhdl/vhdl_language.h>

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <mutex>
#include <random>
#include <sstream>
#include <unistd.h>

namespace py = pybind11;

// ---------------------------------------------------------------------
// Errors
// ---------------------------------------------------------------------

/// An error that is turned into a Python exception of the class `kind`
/// in `pyebmc.exceptions` (or a builtin exception) when it leaves the
/// binding.
class engine_errort : public std::runtime_error
{
public:
  engine_errort(
    std::string _kind,
    const std::string &message,
    std::optional<std::string> _file = {},
    std::optional<long> _line = {})
    : std::runtime_error(message),
      kind(std::move(_kind)),
      file(std::move(_file)),
      line(_line)
  {
  }

  std::string kind;
  std::optional<std::string> file;
  std::optional<long> line;
};

static void translate_engine_error(const engine_errort &e)
{
  py::object cls;
  auto exceptions = py::module_::import("pyebmc.exceptions");

  try
  {
    cls = exceptions.attr(e.kind.c_str());
  }
  catch(const py::error_already_set &)
  {
    cls = py::module_::import("builtins").attr(e.kind.c_str());
  }

  py::object instance;

  if(
    PyObject_IsSubclass(cls.ptr(), exceptions.attr("EbmcSourceError").ptr()) ==
    1)
    instance = cls(e.what(), e.file, e.line);
  else
    instance = cls(e.what());

  PyErr_SetObject(cls.ptr(), instance.ptr());
}

// ---------------------------------------------------------------------
// The process-wide engine lock. CBMC and the EBMC front ends keep
// process-wide state (the irep_idt string table, the parser objects)
// without locking.
// ---------------------------------------------------------------------

static std::mutex &engine_mutex()
{
  static std::mutex mutex;
  return mutex;
}

// ---------------------------------------------------------------------
// Messages. These go to a Python callable while the engine runs, and
// error messages are recorded to build exceptions.
// ---------------------------------------------------------------------

class py_message_handlert : public message_handlert
{
public:
  explicit py_message_handlert(py::object _callback)
    : callback(std::move(_callback))
  {
  }

  struct errort
  {
    std::string text;
    std::optional<std::string> file;
    std::optional<long> line;
  };

  std::vector<errort> errors;

  /// maps the names of temporary files to the names the user gave
  std::map<std::string, std::string> display_names;

  void print(unsigned level, const std::string &message) override
  {
    forward(level, message, {}, {});
  }

  void print(
    unsigned level,
    const std::string &message,
    const source_locationt &location) override
  {
    std::optional<std::string> file;
    std::optional<long> line;

    if(location.is_not_nil() && !location.get_file().empty())
    {
      file = display_name(id2string(location.get_file()));

      if(!location.get_line().empty())
        line = std::strtol(id2string(location.get_line()).c_str(), nullptr, 10);
    }

    forward(level, message, file, line);
  }

  void print(unsigned level, const xmlt &) override
  {
  }

  void print(unsigned level, const jsont &) override
  {
  }

  void flush(unsigned) override
  {
  }

protected:
  py::object callback;

  std::string display_name(const std::string &file) const
  {
    auto it = display_names.find(file);
    return it == display_names.end() ? file : it->second;
  }

  void forward(
    unsigned level,
    std::string message,
    std::optional<std::string> file,
    std::optional<long> line)
  {
    while(!message.empty() && message.back() == '\n')
      message.pop_back();

    if(level <= 1)
      errors.push_back({message, file, line});

    if(callback.is_none())
      return;

    // the engine runs without the GIL
    py::gil_scoped_acquire acquire;

    try
    {
      callback(level, message, file, line);
    }
    catch(const py::error_already_set &)
    {
      // a failing logging callback must not abort the engine
    }
  }
};

/// A ui_message_handlert on top of py_message_handlert, as the engines
/// of EBMC expect it.
class py_ui_message_handlert : public ui_message_handlert
{
public:
  explicit py_ui_message_handlert(py_message_handlert &_inner)
    : ui_message_handlert(_inner), inner(_inner)
  {
  }

  py_message_handlert &inner;

protected:
  // Keep the location of a message apart from its text.
  void print(
    unsigned level,
    const std::string &message,
    const source_locationt &location) override
  {
    // the front ends test the number of messages of each level
    message_handlert::print(level, message);

    if(verbosity >= level)
      inner.print(level, message, location);
  }

  using ui_message_handlert::print;
};

// ---------------------------------------------------------------------
// Data handed to Python
// ---------------------------------------------------------------------

struct trace_datat
{
  std::size_t steps = 0;
  std::vector<std::string> signals;
  std::map<std::string, std::vector<std::string>> values;
  std::string vcd;
};

struct property_datat
{
  std::string name, identifier;
  std::string role; // "assert", "assume", "cover"
  exprt expr;       // original expression
  std::string expression;
  std::string status; // see PropertyStatus in the design document
  std::optional<std::size_t> bound;
  std::optional<std::string> failure_reason, proof_method;
  bool has_trace = false;
};

struct module_datat
{
  std::string name, identifier, mode;
  std::optional<std::string> file;
  std::optional<long> line;
};

static std::string role_of(const ebmc_propertiest::propertyt &p)
{
  if(p.is_assumption())
    return "assume";
  else if(p.original_expr.id() == ID_sva_cover)
    return "cover";
  else
    return "assert";
}

static std::string status_of(const ebmc_propertiest::propertyt &p)
{
  using statust = ebmc_propertiest::propertyt::statust;

  switch(p.status)
  {
  case statust::UNKNOWN:
    return "unknown";
  case statust::DISABLED:
    return "disabled";
  case statust::ASSUMED:
    return "assumed";
  case statust::UNSUPPORTED:
    return "unsupported";
  case statust::PROVED:
    return "proved";
  case statust::PROVED_WITH_BOUND:
    return "proved_up_to_bound";
  case statust::REFUTED:
    return "refuted";
  case statust::REFUTED_WITH_BOUND:
    return "refuted_up_to_bound";
  case statust::DROPPED:
    return "dropped";
  case statust::FAILURE:
    return "failure";
  case statust::INCONCLUSIVE:
    return "inconclusive";
  }

  UNREACHABLE;
}

// ---------------------------------------------------------------------
// The session
// ---------------------------------------------------------------------

class sessiont
{
public:
  sessiont(
    unsigned verbosity,
    std::string _solver,
    std::map<std::string, std::string> _defines,
    std::vector<std::string> _include_dirs,
    py::object log_callback)
    : message_handler(std::move(log_callback)),
      ui_message_handler(message_handler),
      solver(std::move(_solver)),
      defines(std::move(_defines)),
      include_dirs(std::move(_include_dirs))
  {
    message_handler.set_verbosity(verbosity);
    ui_message_handler.set_verbosity(verbosity);
    register_languages_once();
  }

  ~sessiont()
  {
    release();
  }

  void close()
  {
    // wait for a running engine call
    py::gil_scoped_release release_gil;
    std::lock_guard<std::mutex> lock(engine_mutex());
    release();
    closed = true;
  }

  // reading
  void read_verilog(
    const std::string &path,
    bool systemverilog,
    const std::map<std::string, std::string> &file_defines,
    const std::vector<std::string> &file_include_dirs)
  {
    check_open();
    check_not_elaborated();
    add_verilog_options(systemverilog, file_defines, file_include_dirs);
    files.push_back(path);
    parse_check(path);
  }

  void read_verilog_string(
    const std::string &source,
    bool systemverilog,
    const std::string &filename,
    const std::map<std::string, std::string> &file_defines)
  {
    check_open();
    check_not_elaborated();
    add_verilog_options(systemverilog, file_defines, {});
    auto path = write_temporary(source, systemverilog ? ".sv" : ".v", filename);
    files.push_back(path);
    parse_check(path);
  }

  void read_smv(const std::string &path)
  {
    check_open();
    check_not_elaborated();
    files.push_back(path);
  }

  void read_smv_string(const std::string &source, const std::string &filename)
  {
    check_open();
    check_not_elaborated();
    files.push_back(write_temporary(source, ".smv", filename));
  }

  // elaboration
  void set_top(const std::string &name)
  {
    check_open();
    check_not_elaborated();
    top = name;
  }

  void set_reset(const std::string &signal, bool active_high)
  {
    check_open();
    check_not_elaborated();
    reset = active_high ? signal : "!(" + signal + ")";
  }

  void elaborate()
  {
    check_open();
    check_not_elaborated();

    run(
      "ElaborationError",
      [this]()
      {
        auto options = make_options({});
        ebmc_languagest language{options->cmdline, ui_message_handler};
        auto transition_system_opt = language.transition_system();

        if(!transition_system_opt.has_value())
          throw ebmc_errort() << "no transition system was produced";

        transition_system = std::move(transition_system_opt);
        properties = ebmc_propertiest::from_transition_system(
          *transition_system, ui_message_handler);
      });

    top_module = find_top_module();
  }

  // checking
  std::vector<property_datat> check_property(
    std::size_t bound,
    const std::optional<std::string> &property,
    const std::string &engine,
    const std::optional<std::string> &solver_override,
    bool buechi)
  {
    check_open();
    check_elaborated();

    if(engine == "k-induction-step")
      throw engine_errort(
        "NotImplementedError",
        "the engine K_INDUCTION_STEP is not available: EBMC has no "
        "option for the step case alone");

    std::optional<std::size_t> selected;

    if(property.has_value())
      selected = find_property_index(*property);

    std::vector<std::string> engine_args;

    if(engine == "bmc")
    {
      engine_args = {"--bound", std::to_string(bound)};
    }
    else if(engine == "k-induction")
    {
      engine_args = {"--k-induction", "--bound", std::to_string(bound)};
    }
    else if(engine == "ic3")
    {
      engine_args = {"--ic3"};
    }
    else if(engine == "bdd")
    {
      engine_args = {"--bdd"};
    }
    else
      throw engine_errort("ValueError", "unknown engine " + engine);

    const auto &solver_name = solver_override.value_or(solver);
    engine_args.push_back("--" + solver_name);

    // Work on copies: the engines instrument the transition system
    // and the properties.
    std::list<ebmc_propertiest::propertyt> checked;
    std::vector<std::string> checked_ids;

    ebmc_propertiest work_properties;
    std::size_t index = 0;
    for(auto &p : properties.properties)
    {
      work_properties.properties.push_back(p);
      auto &w = work_properties.properties.back();

      if(w.is_assumption() && !w.is_disabled())
      {
        // forget the verdicts of earlier checks, e.g. unsupported
        w.assumed();
      }
      else if(!w.is_assumption() && !w.is_disabled())
      {
        if(selected.has_value() && *selected != index)
          w.disable();
        else
        {
          w.unknown();
          w.witness_trace = {};
          checked_ids.push_back(id2string(w.identifier));
        }
      }

      index++;
    }

    property_checker_resultt result{property_checker_resultt::statust::ERROR};

    try
    {
      run(
        "EbmcError",
        [&]()
        {
          auto transition_system_copy =
            copy_transition_system(*transition_system);
          auto options = make_options(engine_args);

          if(buechi)
          {
            instrument_buechi(
              transition_system_copy, work_properties, ui_message_handler);
          }

          result = property_checker(
            options->cmdline,
            transition_system_copy,
            work_properties,
            ui_message_handler);
        });
    }
    catch(const engine_errort &e)
    {
      std::string text = e.what();

      if(
        text.find("olver") != std::string::npos ||
        text.find("Cadical") != std::string::npos)
        throw engine_errort("SolverError", text);

      throw;
    }

    if(result.status == property_checker_resultt::statust::ERROR)
    {
      std::string message = "the property check failed";
      std::string kind = "EbmcError";

      if(!message_handler.errors.empty())
      {
        message = message_handler.errors.back().text;

        if(
          message.find("decision procedure") != std::string::npos ||
          message.find("olver") != std::string::npos)
          kind = "SolverError";
      }

      throw engine_errort(kind, message);
    }

    if(result.status != property_checker_resultt::statust::VERIFICATION_RESULT)
      throw engine_errort("EbmcError", "the engine returned no result");

    // copy the results back into the session
    std::vector<property_datat> checked_results;

    for(auto &r : result.properties)
    {
      auto it = std::find_if(
        properties.properties.begin(),
        properties.properties.end(),
        [&r](const ebmc_propertiest::propertyt &p)
        { return p.identifier == r.identifier; });

      if(it == properties.properties.end())
        continue; // added by an instrumentation

      if(it->is_disabled())
        continue;

      // the properties that were checked, and the assumptions, which the
      // engines may find unsupported
      if(
        !it->is_assumption() &&
        std::find(
          checked_ids.begin(), checked_ids.end(), id2string(r.identifier)) ==
          checked_ids.end())
        continue;

      it->copy_results_from(r);
    }

    for(auto &p : properties.properties)
    {
      if(p.is_disabled())
        continue;

      if(
        std::find(
          checked_ids.begin(), checked_ids.end(), id2string(p.identifier)) !=
          checked_ids.end() ||
        p.is_assumption())
        checked_results.push_back(snapshot(p));
    }

    return checked_results;
  }

  // properties
  std::vector<property_datat> get_properties() const
  {
    check_open();
    check_elaborated();

    std::vector<property_datat> result;
    for(auto &p : properties.properties)
      result.push_back(snapshot(p));
    return result;
  }

  property_datat get_property(const std::string &name) const
  {
    check_open();
    check_elaborated();
    return snapshot(
      *std::next(properties.properties.begin(), find_property_index(name)));
  }

  void add_property(const std::string &name, const std::string &expression)
  {
    check_open();
    check_elaborated();

    auto expr = parse_expression(expression);

    // as for the option -p, we give it an implicit always
    if(expr.id() != ID_sva_always)
      expr = sva_always_exprt(expr);

    append_property(name, std::move(expr), "assert");
  }

  void
  add_constraint(const std::string &expression, const std::optional<long> &step)
  {
    check_open();
    check_elaborated();

    if(step.has_value())
      throw engine_errort(
        "NotImplementedError",
        "constraints for a single time frame are not available: EBMC "
        "has no representation for them");

    auto expr = parse_expression(expression);

    if(expr.id() != ID_sva_always)
      expr = sva_always_exprt(expr);

    append_property(
      "constraint" + std::to_string(++constraint_counter),
      sva_assume_exprt{std::move(expr)},
      "assume");
  }

  void set_property_enabled(const std::string &name, bool enabled)
  {
    check_open();
    check_elaborated();
    auto &p = property_ref(name);

    if(enabled)
    {
      if(p.is_disabled())
      {
        if(p.is_assumption())
          p.assumed();
        else
          p.unknown();
      }
    }
    else
      p.disable();
  }

  void set_property_role(const std::string &name, const std::string &role)
  {
    check_open();
    check_elaborated();
    auto &p = property_ref(name);
    auto current = role_of(p);

    if(current == "cover" || role == "cover")
      throw engine_errort(
        "ValueError",
        "conversion from or to a cover property is not supported");

    if(current == role)
      return;

    namespacet ns{transition_system->symbol_table};

    if(role == "assume")
    {
      p.original_expr = sva_assume_exprt{p.original_expr};
      p.normalized_expr = normalize_property(p.original_expr.operands()[0]);
    }
    else
    {
      p.original_expr = to_sva_assume_expr(p.original_expr).op();
      p.normalized_expr = normalize_property(p.original_expr);
    }

    // a role change invalidates all results
    for(auto &q : properties.properties)
    {
      if(q.is_disabled())
        continue;

      if(&q == &p)
      {
        if(role == "assume")
          q.assumed();
        else
          q.unknown();
      }
      else if(!q.is_assumption())
        q.unknown();

      q.witness_trace = {};
    }
  }

  std::optional<trace_datat> get_trace(const std::string &name)
  {
    check_open();
    check_elaborated();
    auto &p =
      *std::next(properties.properties.begin(), find_property_index(name));

    if(!p.has_witness_trace())
      return {};

    return make_trace(*p.witness_trace);
  }

  std::vector<trace_datat> random_traces(
    std::size_t count,
    std::size_t steps,
    std::optional<std::size_t> seed)
  {
    check_open();
    check_elaborated();

    // without a seed, we use a different one in each call
    const std::size_t random_seed =
      seed.has_value() ? *seed : std::random_device{}();

    std::vector<trace_datat> result;

    run(
      "EbmcError",
      [&]()
      {
        auto options = make_options({});
        auto solver_factory = ebmc_solver_factory(options->cmdline);

        auto consumer = [&](trans_tracet trace)
        { result.push_back(make_trace(trace)); };

        ::random_traces(
          *transition_system,
          consumer,
          count,
          steps,
          solver_factory,
          ui_message_handler,
          random_seed);
      });

    return result;
  }

  // introspection
  std::vector<module_datat> modules() const
  {
    check_open();
    check_elaborated();

    std::vector<module_datat> result;

    for(const auto &s : transition_system->symbol_table.symbols)
    {
      const symbolt &symbol = s.second;

      if(symbol.type.id() != ID_module)
        continue;

      module_datat m;
      m.name = id2string(symbol.display_name());
      m.identifier = id2string(symbol.name);
      m.mode = id2string(symbol.mode);

      if(symbol.location.is_not_nil() && !symbol.location.get_file().empty())
      {
        m.file =
          message_handler_display_name(id2string(symbol.location.get_file()));

        if(!symbol.location.get_line().empty())
          m.line = std::strtol(
            id2string(symbol.location.get_line()).c_str(), nullptr, 10);
      }

      result.push_back(std::move(m));
    }

    std::sort(
      result.begin(),
      result.end(),
      [](const module_datat &a, const module_datat &b)
      { return a.identifier < b.identifier; });

    return result;
  }

  std::vector<std::string> state_variables() const
  {
    check_open();
    check_elaborated();

    namespacet ns{transition_system->symbol_table};
    std::vector<std::string> result;
    for(auto &s : transition_system->state_variables())
      result.push_back(id2string(ns.lookup(s).display_name()));
    return result;
  }

  std::vector<std::string> inputs() const
  {
    check_open();
    check_elaborated();

    namespacet ns{transition_system->symbol_table};
    std::vector<std::string> result;
    for(auto &s : transition_system->inputs())
      result.push_back(id2string(ns.lookup(s).display_name()));
    return result;
  }

protected:
  py_message_handlert message_handler;
  py_ui_message_handlert ui_message_handler;
  std::string solver;
  std::map<std::string, std::string> defines;
  std::vector<std::string> include_dirs;
  bool systemverilog = false;
  bool closed = false;
  std::vector<std::string> files;
  std::optional<std::string> top, reset;
  std::string top_module;
  std::optional<transition_systemt> transition_system;
  ebmc_propertiest properties;
  std::string temporary_directory;
  std::size_t temporary_counter = 0;
  std::size_t constraint_counter = 0;

  static void register_languages_once()
  {
    static std::once_flag once;
    std::call_once(
      once,
      []()
      {
        register_language(new_smv_language);
        register_language(new_verilog_language);
        register_language(new_vhdl_language);
        register_language(new_aiger_language);
        register_language(new_btor_language);
        format_hooks();
      });
  }

  void release()
  {
    transition_system.reset();
    properties = ebmc_propertiest{};

    if(!temporary_directory.empty())
    {
      std::error_code ec;
      std::filesystem::remove_all(temporary_directory, ec);
      temporary_directory.clear();
    }
  }

  void check_open() const
  {
    if(closed)
      throw engine_errort("EbmcError", "the design is closed");
  }

  void check_elaborated() const
  {
    if(!transition_system.has_value())
      throw engine_errort("EbmcError", "the design is not elaborated yet");
  }

  void check_not_elaborated() const
  {
    if(transition_system.has_value())
      throw engine_errort("EbmcError", "the design is elaborated already");
  }

  std::string message_handler_display_name(const std::string &file) const
  {
    auto it = message_handler.display_names.find(file);
    return it == message_handler.display_names.end() ? file : it->second;
  }

  void add_verilog_options(
    bool _systemverilog,
    const std::map<std::string, std::string> &file_defines,
    const std::vector<std::string> &file_include_dirs)
  {
    // The Verilog standard is a property of the whole command line in
    // EBMC, hence the prototype applies these options to all files.
    systemverilog = systemverilog || _systemverilog;

    for(auto &d : file_defines)
      defines[d.first] = d.second;

    include_dirs.insert(
      include_dirs.begin(), file_include_dirs.begin(), file_include_dirs.end());
  }

  std::string write_temporary(
    const std::string &source,
    const std::string &extension,
    const std::string &display_name)
  {
    if(temporary_directory.empty())
    {
      char pattern[] = "/tmp/pyebmcXXXXXX";
      if(mkdtemp(pattern) == nullptr)
        throw engine_errort("EbmcError", "cannot create a temporary directory");
      temporary_directory = pattern;
    }

    auto path = temporary_directory + "/source" +
                std::to_string(temporary_counter++) + extension;

    std::ofstream out{path};
    out << source;
    out.close();

    if(!out)
      throw engine_errort("EbmcError", "cannot write " + path);

    message_handler.display_names[path] = display_name;
    return path;
  }

  /// the EBMC command line for the current state of the session
  std::unique_ptr<ebmc_parse_optionst>
  make_options(const std::vector<std::string> &extra)
  {
    std::vector<std::string> args{"ebmc"};

    if(top.has_value())
    {
      args.push_back("--top");
      args.push_back(*top);
    }

    if(systemverilog)
      args.push_back("--systemverilog");

    for(auto &d : defines)
    {
      args.push_back("-D");
      args.push_back(d.second.empty() ? d.first : d.first + "=" + d.second);
    }

    for(auto &i : include_dirs)
    {
      args.push_back("-I");
      args.push_back(i);
    }

    if(reset.has_value())
    {
      args.push_back("--reset");
      args.push_back(*reset);
    }

    if(!solver.empty())
      args.push_back("--" + solver);

    args.insert(args.end(), extra.begin(), extra.end());
    args.insert(args.end(), files.begin(), files.end());

    // the argument vector needs to live as long as the options
    argument_storage = args;
    argument_pointers.clear();
    for(auto &a : argument_storage)
      argument_pointers.push_back(a.c_str());
    argument_pointers.push_back(nullptr);

    auto options = std::make_unique<ebmc_parse_optionst>(
      static_cast<int>(argument_storage.size()), argument_pointers.data());

    if(config.set(options->cmdline))
      throw engine_errort("EbmcError", "invalid configuration");

    return options;
  }

  std::vector<std::string> argument_storage;
  std::vector<const char *> argument_pointers;

  /// Parses `path` alone, to report syntax errors at the read call.
  void parse_check(const std::string &path)
  {
    run(
      "ParseError",
      [&]()
      {
        std::vector<std::string> args{"ebmc"};

        if(systemverilog)
          args.push_back("--systemverilog");

        for(auto &d : defines)
        {
          args.push_back("-D");
          args.push_back(d.second.empty() ? d.first : d.first + "=" + d.second);
        }

        for(auto &i : include_dirs)
        {
          args.push_back("-I");
          args.push_back(i);
        }

        args.push_back(path);

        std::vector<const char *> pointers;
        for(auto &a : args)
          pointers.push_back(a.c_str());
        pointers.push_back(nullptr);

        ebmc_parse_optionst options{
          static_cast<int>(args.size()), pointers.data()};
        verilog_ebmc_languaget{options.cmdline, ui_message_handler}.parse();
      });
  }

  static transition_systemt
  copy_transition_system(const transition_systemt &src)
  {
    transition_systemt dst;
    dst.symbol_table = src.symbol_table;
    dst.trans_expr = src.trans_expr;
    dst.main_symbol = &dst.symbol_table.lookup_ref(src.main_symbol->name);
    return dst;
  }

  /// the most useful of the error messages printed by the engine:
  /// the first one with a source location, or else the first one
  const py_message_handlert::errort *best_error() const
  {
    const auto &errors = message_handler.errors;

    for(auto &e : errors)
      if(e.file.has_value())
        return &e;

    return errors.empty() ? nullptr : &errors.front();
  }

  /// Runs `f` with the GIL released and the engine lock held,
  /// and turns the errors of the engine into engine_errort.
  template <typename F>
  void run(const std::string &error_kind, F f)
  {
    message_handler.errors.clear();

    std::optional<engine_errort> error;

    {
      py::gil_scoped_release release_gil;
      std::lock_guard<std::mutex> lock(engine_mutex());

      try
      {
        f();
      }
      catch(const ebmc_errort &e)
      {
        auto text = e.what();
        std::optional<std::string> file;
        std::optional<long> line;

        // errors that the front end has printed carry the location
        if(text.empty() && best_error() != nullptr)
        {
          text = best_error()->text;
          file = best_error()->file;
          line = best_error()->line;
        }
        else if(e.location().is_not_nil() && !e.location().get_file().empty())
        {
          file =
            message_handler_display_name(id2string(e.location().get_file()));
          line = std::strtol(
            id2string(e.location().get_line()).c_str(), nullptr, 10);
        }

        if(text.empty())
          text = "failed";

        error = engine_errort(error_kind, text, file, line);
      }
      catch(const char *e)
      {
        error = engine_errort(error_kind, e);
      }
      catch(const std::string &e)
      {
        error = engine_errort(error_kind, e);
      }
      catch(int)
      {
        // front ends throw a number to abort
        std::string text = "failed";
        std::optional<std::string> file;
        std::optional<long> line;

        if(best_error() != nullptr)
        {
          text = best_error()->text;
          file = best_error()->file;
          line = best_error()->line;
        }

        error = engine_errort(error_kind, text, file, line);
      }
      catch(const std::exception &e)
      {
        error = engine_errort("EbmcError", e.what());
      }
    }

    if(error.has_value())
      throw *error;
  }

  exprt parse_expression(const std::string &expression)
  {
    exprt expr;

    try
    {
      run(
        "TypecheckError",
        [&]()
        {
          namespacet ns{transition_system->symbol_table};
          auto language =
            get_language_from_mode(transition_system->main_symbol->mode);

          if(language->to_expr(
               expression,
               id2string(transition_system->main_symbol->module),
               expr,
               ns,
               ui_message_handler))
          {
            throw ebmc_errort{};
          }

          expr = typecast_exprt::conditional_cast(expr, bool_typet{});
        });
    }
    catch(const engine_errort &e)
    {
      // distinguish syntax errors from type errors by the message
      std::string text = e.what();
      if(
        text.find("yntax error") != std::string::npos ||
        text.find("parse") != std::string::npos)
        throw engine_errort("ParseError", text, e.file, e.line);
      throw;
    }

    return expr;
  }

  void
  append_property(const std::string &name, exprt expr, const std::string &role)
  {
    namespacet ns{transition_system->symbol_table};
    auto language =
      get_language_from_mode(transition_system->main_symbol->mode);

    std::string expr_as_string;
    language->from_expr(expr, expr_as_string, ns);

    properties.properties.push_back({});
    auto &p = properties.properties.back();
    p.number = properties.properties.size() - 1;
    p.identifier = id2string(transition_system->main_symbol->name) + "." +
                   top_module + "." + name;
    p.name = top_module + "." + name;
    p.original_expr = expr;
    p.mode = transition_system->main_symbol->mode;
    p.location.make_nil();
    p.description = expr_as_string;

    if(role == "assume")
    {
      p.assumed();
      p.normalized_expr = normalize_property(to_sva_assume_expr(expr).op());
    }
    else
      p.normalized_expr = normalize_property(expr);
  }

  /// The name of the top-level module as it appears in the names of
  /// the signals and properties, e.g. "counter" for "counter.cnt".
  std::string find_top_module() const
  {
    namespacet ns{transition_system->symbol_table};
    const auto &symbol_module_map =
      transition_system->symbol_table.symbol_module_map;
    const auto &main_name = transition_system->main_symbol->name;

    for(auto it = symbol_module_map.lower_bound(main_name);
        it != symbol_module_map.upper_bound(main_name);
        it++)
    {
      auto display_name = id2string(ns.lookup(it->second).display_name());
      auto dot = display_name.find('.');

      if(dot != std::string::npos)
        return display_name.substr(0, dot);
    }

    return id2string(transition_system->main_symbol->display_name());
  }

  std::size_t find_property_index(const std::string &name) const
  {
    std::size_t index = 0;

    for(auto &p : properties.properties)
    {
      if(id2string(p.name) == name)
        return index;
      index++;
    }

    index = 0;

    for(auto &p : properties.properties)
    {
      if(id2string(p.identifier) == name)
        return index;
      index++;
    }

    throw engine_errort("PropertyNotFoundError", name);
  }

  ebmc_propertiest::propertyt &property_ref(const std::string &name)
  {
    return *std::next(properties.properties.begin(), find_property_index(name));
  }

  property_datat snapshot(const ebmc_propertiest::propertyt &p) const
  {
    namespacet ns{transition_system->symbol_table};

    property_datat result;
    result.name = id2string(p.name);
    result.identifier = id2string(p.identifier);
    result.role = role_of(p);
    result.expr = p.original_expr;
    get_language_from_mode(p.mode)->from_expr(
      p.original_expr, result.expression, ns);
    result.status = status_of(p);
    result.failure_reason = p.failure_reason;
    result.proof_method = p.proof_via;
    result.has_trace = p.has_witness_trace();

    if(p.is_proved_with_bound() || p.is_refuted_with_bound())
      result.bound = p.bound;

    return result;
  }

  trace_datat make_trace(const trans_tracet &trace)
  {
    namespacet ns{transition_system->symbol_table};
    trace_datat result;

    if(trace.states.empty())
      return result;

    // as in show_trans_trace, we stop at the failing time frame
    auto last =
      trace.get_min_failing_timeframe().value_or(trace.states.size() - 1);
    result.steps = last + 1;

    for(std::size_t t = 0; t <= last; t++)
    {
      for(auto &a : trace.states[t].assignments)
      {
        const symbolt &symbol = ns.lookup(to_symbol_expr(a.lhs));

        if(symbol.is_auxiliary)
          continue;

        auto name = id2string(symbol.display_name());
        auto it = result.values.find(name);

        if(it == result.values.end())
        {
          result.signals.push_back(name);
          it = result.values.emplace(name, std::vector<std::string>{}).first;
        }

        it->second.resize(t, "?");
        it->second.push_back(
          a.rhs.is_nil() ? "?" : from_expr(ns, symbol.name, a.rhs));
      }
    }

    for(auto &v : result.values)
      v.second.resize(result.steps, "?");

    std::ostringstream vcd;
    messaget message{ui_message_handler};
    show_trans_trace_vcd(trace, message, ns, vcd);
    result.vcd = vcd.str();

    return result;
  }
};

// ---------------------------------------------------------------------
// CBMC IR types
// ---------------------------------------------------------------------

static py::object source_location_dict(const irept &location)
{
  if(location.is_nil())
    return py::none();

  const auto &l = static_cast<const source_locationt &>(location);
  py::dict result;

  auto field = [&](const char *key, const irep_idt &value)
  {
    if(value.empty())
      result[key] = py::none();
    else
      result[key] = id2string(value);
  };

  auto number = [&](const char *key, const irep_idt &value)
  {
    if(value.empty())
      result[key] = py::none();
    else
      result[key] = std::strtol(id2string(value).c_str(), nullptr, 10);
  };

  field("file", l.get_file());
  number("line", l.get_line());
  number("column", l.get_column());
  field("function", l.get_function());
  return std::move(result);
}

static void bind_cprover(py::module_ &m)
{
  py::class_<typet>(m, "Type")
    .def_property_readonly(
      "id", [](const typet &t) { return id2string(t.id()); })
    .def_property_readonly(
      "subtypes",
      [](const typet &t)
      {
        std::vector<typet> result;
        for(auto &s : t.get_sub())
          result.push_back(static_cast<const typet &>(s));
        return result;
      })
    .def(
      "get",
      [](const typet &t, const std::string &key) -> py::object
      {
        const irept &sub = t.find(irep_idt{key});
        if(sub.is_nil())
          return py::none();
        return py::str(id2string(sub.id()));
      })
    .def(
      "get_type",
      [](const typet &t, const std::string &key) -> py::object
      {
        const irept &sub = t.find(irep_idt{key});
        if(sub.is_nil())
          return py::none();
        return py::cast(static_cast<const typet &>(sub));
      })
    .def(
      "get_expr",
      [](const typet &t, const std::string &key) -> py::object
      {
        const irept &sub = t.find(irep_idt{key});
        if(sub.is_nil())
          return py::none();
        return py::cast(static_cast<const exprt &>(sub));
      })
    .def("__str__", [](const typet &t) { return format_to_string(t); })
    .def(
      "__eq__",
      [](const typet &a, const typet &b) { return a == b; },
      py::is_operator())
    .def("__hash__", [](const typet &t) { return t.hash(); });

  py::class_<exprt>(m, "Expr")
    .def_property_readonly(
      "id", [](const exprt &e) { return id2string(e.id()); })
    .def_property_readonly("type", [](const exprt &e) { return e.type(); })
    .def_property_readonly(
      "operands", [](const exprt &e) { return e.operands(); })
    .def(
      "get",
      [](const exprt &e, const std::string &key) -> py::object
      {
        const irept &sub = e.find(irep_idt{key});
        if(sub.is_nil())
          return py::none();
        return py::str(id2string(sub.id()));
      })
    .def(
      "has",
      [](const exprt &e, const std::string &key)
      { return !e.find(irep_idt{key}).is_nil(); })
    .def(
      "source_location",
      [](const exprt &e)
      { return source_location_dict(e.find(ID_C_source_location)); })
    .def("__str__", [](const exprt &e) { return format_to_string(e); })
    .def(
      "__eq__",
      [](const exprt &a, const exprt &b) { return a == b; },
      py::is_operator())
    .def("__hash__", [](const exprt &e) { return e.hash(); });
}

// ---------------------------------------------------------------------
// The module
// ---------------------------------------------------------------------

PYBIND11_MODULE(_engine, m)
{
  m.doc() = "pyebmc engine binding (prototype)";

  py::register_exception_translator(
    [](std::exception_ptr p)
    {
      try
      {
        if(p)
          std::rethrow_exception(p);
      }
      catch(const engine_errort &e)
      {
        translate_engine_error(e);
      }
    });

  auto cprover = m.def_submodule("cprover", "CBMC IR types");
  bind_cprover(cprover);

  py::class_<trace_datat>(m, "TraceData")
    .def_readonly("steps", &trace_datat::steps)
    .def_readonly("signals", &trace_datat::signals)
    .def_readonly("values", &trace_datat::values)
    .def_readonly("vcd", &trace_datat::vcd);

  py::class_<property_datat>(m, "PropertyData")
    .def_readonly("name", &property_datat::name)
    .def_readonly("identifier", &property_datat::identifier)
    .def_readonly("role", &property_datat::role)
    .def_readonly("expr", &property_datat::expr)
    .def_readonly("expression", &property_datat::expression)
    .def_readonly("status", &property_datat::status)
    .def_readonly("bound", &property_datat::bound)
    .def_readonly("failure_reason", &property_datat::failure_reason)
    .def_readonly("proof_method", &property_datat::proof_method)
    .def_readonly("has_trace", &property_datat::has_trace);

  py::class_<module_datat>(m, "ModuleData")
    .def_readonly("name", &module_datat::name)
    .def_readonly("identifier", &module_datat::identifier)
    .def_readonly("mode", &module_datat::mode)
    .def_readonly("file", &module_datat::file)
    .def_readonly("line", &module_datat::line);

  py::class_<sessiont>(m, "Session")
    .def(
      py::init<
        unsigned,
        std::string,
        std::map<std::string, std::string>,
        std::vector<std::string>,
        py::object>(),
      py::arg("verbosity"),
      py::arg("solver"),
      py::arg("defines"),
      py::arg("include_dirs"),
      py::arg("log"))
    .def("close", &sessiont::close)
    .def("read_verilog", &sessiont::read_verilog)
    .def("read_verilog_string", &sessiont::read_verilog_string)
    .def("read_smv", &sessiont::read_smv)
    .def("read_smv_string", &sessiont::read_smv_string)
    .def("set_top", &sessiont::set_top)
    .def("set_reset", &sessiont::set_reset)
    .def("elaborate", &sessiont::elaborate)
    .def("check_property", &sessiont::check_property)
    .def("get_properties", &sessiont::get_properties)
    .def("get_property", &sessiont::get_property)
    .def("add_property", &sessiont::add_property)
    .def("add_constraint", &sessiont::add_constraint)
    .def("set_property_enabled", &sessiont::set_property_enabled)
    .def("set_property_role", &sessiont::set_property_role)
    .def("get_trace", &sessiont::get_trace)
    .def("random_traces", &sessiont::random_traces)
    .def("modules", &sessiont::modules)
    .def("state_variables", &sessiont::state_variables)
    .def("inputs", &sessiont::inputs);
}
