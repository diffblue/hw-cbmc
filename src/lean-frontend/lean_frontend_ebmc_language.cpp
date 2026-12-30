/*******************************************************************\

Module: The SystemVerilog Front End Written in Lean

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// The SystemVerilog front end written in Lean (lean/systemverilog),
/// selected with --lean-frontend

#include "lean_frontend_ebmc_language.h"

#include <util/cmdline.h>
#include <util/json.h>
#include <util/message.h>
#include <util/namespace.h>
#include <util/std_expr.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/transition_system.h>
#include <json/json_parser.h>
#include <langapi/language.h>
#include <langapi/mode.h>
#include <trans-word-level/next_symbol.h>
#include <verilog/verilog_lowering.h>
#include <verilog/verilog_parameter_options.h>
#include <verilog/verilog_standard.h>

#include "lean_bridge.h"
#include "lean_netlist.h"

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <sstream>

bool lean_frontend_ebmc_languaget::available()
{
  return ebmc_lean_available() != 0;
}

std::vector<std::string> lean_frontend_ebmc_languaget::arguments() const
{
  // options of the Verilog front end that the Lean front end does not have
  for(const char *option :
      {"preprocess",
       "show-parse",
       "show-modules",
       "show-module-hierarchy",
       "modules-xml",
       "json-modules",
       "libfile",
       "libdir",
       "libext",
       "vl2smv-extensions"})
  {
    if(cmdline.isset(option))
    {
      throw ebmc_errort{}.with_exit_code(1)
        << "--" << option << " is not supported with --lean-frontend";
    }
  }

  for(char option : {'E', 'l', 'y'})
  {
    if(cmdline.isset(option))
    {
      throw ebmc_errort{}.with_exit_code(1)
        << "-" << option << " is not supported with --lean-frontend";
    }
  }

  // the options of svsynth (lean/systemverilog/README.md)
  std::vector<std::string> args;

  for(const char *option : {"I", "incdir"})
    for(auto &dir : cmdline.get_values(option))
    {
      args.push_back("-I");
      args.push_back(dir);
    }

  for(const char *option : {"D", "define"})
    for(auto &define : cmdline.get_values(option))
    {
      args.push_back("-D");
      args.push_back(define);
    }

  // the standards have the same names
  for(auto &option : cmdline.option_names())
    if(verilog_standard_from_string(option).has_value())
      args.push_back("--" + option);

  if(cmdline.isset("systemverilog"))
    args.push_back("--systemverilog");

  if(cmdline.isset("top"))
  {
    args.push_back("--top");
    args.push_back(cmdline.get_value("top"));
  }
  else if(cmdline.isset("module"))
  {
    args.push_back("--top");
    args.push_back(cmdline.get_value("module"));
  }

  if(cmdline.isset("initial-zero"))
    args.push_back("--initial-zero");

  for(auto &[name, value] : parameter_options(cmdline))
  {
    args.push_back("--parameter");
    args.push_back(name + '=' + value);
  }

  for(auto &file : cmdline.args)
    args.push_back(file);

  return args;
}

/// prints the diagnostics of the result object of the Lean front end,
/// in the format of the Verilog front end: the position is given as
/// "file ... line ...", and the context of an error on a line of its own
static void show_diagnostics(const jsont &diagnostics, messaget &message)
{
  if(!diagnostics.is_array())
    return;

  for(auto &diagnostic : to_json_array(diagnostics))
  {
    const bool error = diagnostic["severity"].value == "error";
    auto &stream = error ? message.error() : message.warning();

    if(diagnostic["file"].is_string())
    {
      source_locationt location;
      location.set_file(diagnostic["file"].value);
      location.set_line(diagnostic["line"].value);
      stream.source_location = location;
    }

    const auto &context = diagnostic["context"].value;

    if(!error)
    {
      stream << "synthesis warning: ";
      if(!context.empty())
        stream << context << ": ";
    }

    stream << diagnostic["message"].value;

    if(error && !context.empty())
      stream << "\nin " << context;

    stream << messaget::eom;
  }
}

/// replaces the symbols by their next-state values
static void make_next_state(exprt &expr)
{
  for(auto &op : expr.operands())
    make_next_state(op);

  if(expr.id() == ID_symbol)
    expr = next_symbol_exprt{to_symbol_expr(expr)};
}

/// --reset, as for the Verilog front end: the given expression holds in
/// the initial state, and not afterwards
static void create_reset_logic(
  const std::string &reset_constraint_string,
  transition_systemt &transition_system,
  message_handlert &message_handler)
{
  auto language = get_language_from_mode(transition_system.main_symbol->mode);
  exprt reset_constraint;
  const namespacet ns{transition_system.symbol_table};

  if(language->to_expr(
       reset_constraint_string,
       id2string(transition_system.main_symbol->module),
       reset_constraint,
       ns,
       message_handler))
  {
    throw ebmc_errort{} << "failed to parse reset constraint";
  }

  auto reset_constraint_lowered = verilog_lowering(
    typecast_exprt::conditional_cast(reset_constraint, bool_typet{}));

  transt new_trans_expr = transition_system.trans_expr;
  new_trans_expr.init() =
    and_exprt(new_trans_expr.init(), reset_constraint_lowered);

  exprt reset_next_state = reset_constraint_lowered;
  make_next_state(reset_next_state);

  new_trans_expr.trans() =
    and_exprt(new_trans_expr.trans(), not_exprt(reset_next_state));
  transition_system.trans_expr = new_trans_expr;
}

std::optional<transition_systemt>
lean_frontend_ebmc_languaget::transition_system()
{
  messaget message(message_handler);

  if(!available())
  {
    throw ebmc_errort{}.with_exit_code(1)
      << "this ebmc is built without the Lean front end; "
         "build it with LEAN_FRONTEND=1 (see COMPILING.md)";
  }

  if(cmdline.args.empty())
    throw ebmc_errort{}.with_exit_code(1) << "no input file given";

  const auto args = arguments();
  std::vector<const char *> argv;
  for(auto &arg : args)
    argv.push_back(arg.c_str());

  message.status() << "Synthesizing with the Lean front end" << messaget::eom;

  std::unique_ptr<char, decltype(&std::free)> output{
    ebmc_lean_run(argv.size(), argv.data()), &std::free};

  if(output == nullptr)
    throw ebmc_errort{} << "the Lean front end failed";

  jsont json;
  {
    std::istringstream in{output.get()};
    if(parse_json(in, "<Lean front end>", message_handler, json))
      throw ebmc_errort{} << "failed to parse the output of the Lean front end";
  }

  show_diagnostics(json["diagnostics"], message);

  // svsynth: 0 complete, 1 error in the input, 2 usage, 3 internal error,
  // 4 partial (constructs that are not synthesized, combinational loops)
  const auto &status = json["status"].value;
  if(status == "1")
  {
    // syntax errors have exit code 1, as with the Verilog front end
    const auto &diagnostics = json["diagnostics"];
    const bool syntax_error =
      diagnostics.is_array() && std::any_of(
                                  to_json_array(diagnostics).begin(),
                                  to_json_array(diagnostics).end(),
                                  [](const jsont &diagnostic) {
                                    return diagnostic["kind"].value == "syntax";
                                  });

    throw ebmc_errort{}.with_exit_code(syntax_error ? 1 : 2)
      << "the Lean front end rejected the input";
  }
  else if(status == "2")
  {
    throw ebmc_errort{}.with_exit_code(1)
      << "the Lean front end rejected the options";
  }
  else if(status == "4")
  {
    throw ebmc_errort{}.with_exit_code(2)
      << "the Lean front end did not synthesize the design completely";
  }
  else if(status != "0")
  {
    throw ebmc_errort{}.with_exit_code(2)
      << "internal error in the Lean front end (status " << status << ")";
  }

  const auto &netlist_json = json["netlist"];

  if(cmdline.isset("show-rtl"))
  {
    std::cout << netlist_json << '\n';
    return {};
  }

  auto netlist = lean_netlistt::from_json(netlist_json);
  netlist.read_properties(json);

  message.statistics() << "Lean netlist: " << netlist.signals.size()
                       << " signals, " << netlist.nodes.size() << " nodes, "
                       << netlist.drivers.size() << " drivers" << messaget::eom;

  lean_netlist_optionst options;
  options.ignore_initial = cmdline.isset("ignore-initial");
  options.initial_zero = cmdline.isset("initial-zero");

  auto result =
    lean_netlist_to_transition_system(netlist, options, message_handler);

  if(cmdline.isset("show-symbol-table"))
  {
    std::cout << result.symbol_table;
    return {};
  }

  if(cmdline.isset("reset"))
    create_reset_logic(cmdline.get_value("reset"), result, message_handler);

  return result;
}
