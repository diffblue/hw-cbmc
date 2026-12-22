/*******************************************************************\

Module: TLA+ Scopes

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ Scopes

#include "tla_scope.h"

#include <util/invariant.h>

#include <ebmc/ebmc_error.h>

#include <algorithm>
#include <map>
#include <set>
#include <string>

namespace
{
using kindt = tla_nodet::kindt;
using namest = std::set<std::string>;

/// the operators that the standard modules export, with the module
const std::map<std::string, namest> &standard_modules()
{
  static const namest naturals = {
    "Nat", "+", "-", "*", "^", "<", ">", "<=", ">=", "%", "\\div", ".."};
  static const std::map<std::string, namest> modules = [&]()
  {
    std::map<std::string, namest> m;
    m["Naturals"] = naturals;
    m["Integers"] = naturals;
    m["Integers"].insert({"Int", "-."});
    // these instantiate Naturals etc. LOCALly, so they do not export them
    m["FiniteSets"] = {"IsFiniteSet", "Cardinality"};
    m["Sequences"] = {
      "Seq", "Len", "\\circ", "Append", "Head", "Tail", "SubSeq", "SelectSeq"};
    m["TLC"] = {
      "Print",
      "PrintT",
      "Assert",
      "JavaTime",
      "TLCGet",
      "TLCSet",
      ":>",
      "@@",
      "Permutations",
      "SortSeq",
      "RandomElement",
      "Any",
      "ToString",
      "TLCEval"};
    // only used in proofs, which are not supported
    m["TLAPS"] = {};
    return m;
  }();
  return modules;
}

/// the number of arguments of a standard operator
std::size_t standard_arity(const std::string &name)
{
  static const namest nullary = {"Nat", "Int", "JavaTime", "Any"};
  static const namest unary = {
    "-.",
    "IsFiniteSet",
    "Cardinality",
    "Seq",
    "Len",
    "Head",
    "Tail",
    "PrintT",
    "TLCGet",
    "Permutations",
    "RandomElement",
    "ToString",
    "TLCEval"};
  if(nullary.count(name))
    return 0;
  if(unary.count(name))
    return 1;
  if(name == "SubSeq")
    return 3;
  return 2;
}

/// the modules that define a standard operator, for messages
std::string defining_module(const std::string &name)
{
  for(const auto &[module, names] : standard_modules())
    if(names.count(name) && module != "Integers")
      return module;
  for(const auto &[module, names] : standard_modules())
    if(names.count(name))
      return module;
  return {};
}

bool is_core_name(const std::string &name)
{
  return name == "TRUE" || name == "FALSE" || name == "BOOLEAN" ||
         name == "STRING";
}

bool is_core_infix(const std::string &op)
{
  static const namest core = {
    "/\\",
    "\\/",
    "=>",
    "<=>",
    "=",
    "#",
    "\\in",
    "\\notin",
    "\\subseteq",
    "\\cup",
    "\\cap",
    "\\",
    "\\X",
    "~>",
    "-+->",
    "\\cdot"};
  return core.count(op) != 0;
}

bool is_core_prefix(const std::string &op)
{
  static const namest core = {
    "~", "SUBSET", "UNION", "DOMAIN", "ENABLED", "UNCHANGED", "[]", "<>"};
  return core.count(op) != 0;
}

/// what a module-level name stands for
enum class sym_kindt
{
  CONSTANT,
  VARIABLE,
  DEFINITION,
  INSTANCE,
  ASSUMPTION
};

/// a module-level symbol: a declaration or a definition, where it comes
/// from, and how many arguments it takes
struct symt
{
  sym_kindt kind;
  std::size_t arity;
  bool is_standard;
  std::string origin; // the module that declares or defines it
  unsigned line;      // in that module; 0 for a standard operator

  bool operator==(const symt &o) const
  {
    return kind == o.kind && arity == o.arity && is_standard == o.is_standard &&
           origin == o.origin && line == o.line;
  }
};

bool is_declaration(sym_kindt kind)
{
  return kind == sym_kindt::CONSTANT || kind == sym_kindt::VARIABLE;
}

/// declarations, definitions and theorems are different "classes" of
/// symbols for EXTENDS (SANY's Context.mergeExtendContext)
int sym_class(sym_kindt kind)
{
  switch(kind)
  {
  case sym_kindt::CONSTANT:
  case sym_kindt::VARIABLE:
    return 0;
  case sym_kindt::DEFINITION:
  case sym_kindt::INSTANCE:
    return 1;
  case sym_kindt::ASSUMPTION:
    return 2;
  }
  UNREACHABLE;
}

/// whether a new module-level item of the given kind conflicts with a
/// visible symbol: a definition conflicts with every symbol; a
/// declaration or a named assumption conflicts with every symbol of
/// another kind (SANY only warns about duplicate declarations)
bool clashes(sym_kindt kind, const symt &visible)
{
  switch(kind)
  {
  case sym_kindt::DEFINITION:
  case sym_kindt::INSTANCE:
    return true;
  case sym_kindt::CONSTANT:
  case sym_kindt::VARIABLE:
  case sym_kindt::ASSUMPTION:
    return visible.kind != kind;
  }
  UNREACHABLE;
}

using entriest = std::vector<std::pair<std::string, symt>>;

/// the module-level names in the order in which they became visible;
/// a name may occur more than once
class visiblet
{
public:
  void clear()
  {
    entries.clear();
    index.clear();
  }

  void add(const std::string &name, const symt &sym)
  {
    index[name].push_back(entries.size());
    entries.emplace_back(name, sym);
  }

  bool contains(const std::string &name) const
  {
    return index.count(name) != 0;
  }

  /// the first symbol called `name` that satisfies `pred`, or nullptr
  template <typename predt>
  const symt *find(const std::string &name, predt pred) const
  {
    auto it = index.find(name);
    if(it == index.end())
      return nullptr;
    for(auto i : it->second)
      if(pred(entries[i].second))
        return &entries[i].second;
    return nullptr;
  }

  const symt *find(const std::string &name) const
  {
    return find(name, [](const symt &) { return true; });
  }

protected:
  entriest entries;
  std::map<std::string, std::vector<std::size_t>> index;
};

std::string bound_in(unsigned line)
{
  return "bound in line " + std::to_string(line);
}

std::string defined_in(unsigned line)
{
  return "defined in line " + std::to_string(line);
}

class scope_checkert
{
public:
  explicit scope_checkert(const std::vector<tla_modulet> &modules)
  {
    for(const auto &m : modules)
      by_name[m.name] = &m;
  }

  void check(const tla_modulet &module)
  {
    if(!imports_known(module))
      return;
    module_file = module.file;
    module_name = module.name;
    visible.clear();
    bound.clear();
    self_name = nullptr;

    // EXTENDS: a name may come from several modules, but not as a
    // declaration from one and as a definition from another
    for(const auto &e : module.extends)
    {
      const auto &ex = exports(e);
      for(const auto &[n, s] : ex)
      {
        auto other = visible.find(
          n,
          [&s = s](const symt &v)
          { return sym_class(v.kind) != sym_class(s.kind); });
        if(other)
          error(
            module.line,
            1,
            "multiple definitions of " + n + " by EXTENDS " + e + " (" +
              describe(*other) + ")");
      }
      for(const auto &[n, s] : ex)
        visible.add(n, s);
    }

    // the items of the module in the order in which they appear
    struct itemt
    {
      unsigned line, column;
      int kind;
      std::size_t index;
    };
    std::vector<itemt> items;
    for(std::size_t i = 0; i < module.constants.size(); i++)
      items.push_back(
        {module.constants[i].line, module.constants[i].column, 0, i});
    for(std::size_t i = 0; i < module.variables.size(); i++)
      items.push_back(
        {module.variables[i].line, module.variables[i].column, 1, i});
    for(std::size_t i = 0; i < module.definitions.size(); i++)
      items.push_back(
        {module.definitions[i].line, module.definitions[i].column, 2, i});
    for(std::size_t i = 0; i < module.assumptions.size(); i++)
      items.push_back(
        {module.assumptions[i].line, module.assumptions[i].column, 3, i});
    for(std::size_t i = 0; i < module.instances.size(); i++)
      items.push_back(
        {module.instances[i].line, module.instances[i].column, 4, i});
    for(std::size_t i = 0; i < module.named_instances.size(); i++)
      items.push_back(
        {module.named_instances[i].line,
         module.named_instances[i].column,
         5,
         i});
    std::stable_sort(
      items.begin(),
      items.end(),
      [](const itemt &a, const itemt &b)
      { return a.line < b.line || (a.line == b.line && a.column < b.column); });

    // the names that are defined later, for messages
    later.clear();
    for(const auto &d : module.definitions)
      later[d.name] = d.line;
    for(const auto &d : module.named_instances)
      later[d.name] = d.line;
    for(const auto &a : module.assumptions)
      if(!a.name.empty())
        later[a.name] = a.line;
    for(const auto &c : module.constants)
      later[c.name] = c.line;
    for(const auto &v : module.variables)
      later[v.name] = v.line;

    for(const auto &item : items)
    {
      switch(item.kind)
      {
      case 0:
      {
        const auto &c = module.constants[item.index];
        declare(c.name, sym_kindt::CONSTANT, 0, c.line, item);
        break;
      }
      case 1:
      {
        const auto &v = module.variables[item.index];
        declare(v.name, sym_kindt::VARIABLE, 0, v.line, item);
        break;
      }
      case 2:
      {
        const auto &d = module.definitions[item.index];
        if(d.kind == tla_definitiont::kindt::INSTANCE)
          break;
        if(d.kind == tla_definitiont::kindt::OPERATOR)
          self_name = &d.name;
        check_definition(d);
        self_name = nullptr;
        declare(
          d.name, sym_kindt::DEFINITION, d.parameters.size(), d.line, item);
        break;
      }
      case 3:
      {
        const auto &a = module.assumptions[item.index];
        check_expr(a.expr.front());
        if(!a.name.empty())
          declare(a.name, sym_kindt::ASSUMPTION, 0, a.line, item);
        break;
      }
      case 4:
      {
        const auto &inst = module.instances[item.index];
        for(const auto &s : inst.substitutions)
          check_expr(s.second);
        check_instance(inst.module, inst.substitutions, item);
        // the definitions of the module become visible
        const auto &ex = exports(inst.module);
        for(const auto &[n, s] : ex)
        {
          if(is_declaration(s.kind))
            continue;
          auto other = visible.find(
            n,
            [&s = s](const symt &v)
            { return v.kind != s.kind || v.arity != s.arity; });
          if(other)
            error(
              item.line,
              item.column,
              "multiple definitions of " + n + " by INSTANCE " + inst.module +
                " (" + describe(*other) + ")");
        }
        for(const auto &[n, s] : ex)
          if(!is_declaration(s.kind))
            visible.add(n, s);
        break;
      }
      case 5:
      {
        const auto &inst = module.named_instances[item.index];
        for(const auto &s : inst.instance_substitutions)
          check_expr(s.second);
        check_instance(inst.instance_module, inst.instance_substitutions, item);
        declare(inst.name, sym_kindt::INSTANCE, 0, inst.line, item);
        break;
      }
      }
    }
  }

protected:
  std::map<std::string, const tla_modulet *> by_name;
  std::map<std::string, entriest> export_cache;
  std::string module_file, module_name;
  visiblet visible;
  /// the bound identifiers, parameters and LET definitions of the
  /// enclosing binders, outermost first, with a description
  std::vector<std::pair<std::string, std::string>> bound;
  std::map<std::string, unsigned> later;
  /// the module-level definition that is being checked
  const std::string *self_name = nullptr;

  [[noreturn]] void error(unsigned line, unsigned column, const std::string &m)
  {
    throw ebmc_errort{}
        .with_location(tla_location(module_file, line, column))
        .with_exit_code(2)
      << m;
  }

  /// where a visible symbol comes from, for messages
  std::string describe(const symt &s) const
  {
    if(s.is_standard)
      return "defined by the module " + s.origin;
    std::string what = is_declaration(s.kind) ? "declared" : "defined";
    if(s.origin == module_name)
      return what + " in line " + std::to_string(s.line);
    return what + " by the module " + s.origin;
  }

  /// false if the module uses a library module that is not implemented,
  /// or is on a cycle of imports (which tla_load_modules rejects)
  bool imports_known(const tla_modulet &module) const
  {
    std::vector<std::string> on_path;
    return imports_known(module, on_path);
  }

  bool imports_known(
    const tla_modulet &module,
    std::vector<std::string> &on_path) const
  {
    if(std::find(on_path.begin(), on_path.end(), module.name) != on_path.end())
    {
      return false;
    }
    on_path.push_back(module.name);
    bool known = imports_known_below(module, on_path);
    on_path.pop_back();
    return known;
  }

  bool imports_known_below(
    const tla_modulet &module,
    std::vector<std::string> &on_path) const
  {
    std::vector<std::string> imports = module.extends;
    for(const auto &i : module.instances)
      imports.push_back(i.module);
    for(const auto &i : module.named_instances)
      imports.push_back(i.instance_module);
    for(const auto &i : imports)
    {
      if(standard_modules().count(i))
        continue;
      auto it = by_name.find(i);
      if(it == by_name.end() || !imports_known(*it->second, on_path))
        return false;
    }
    return true;
  }

  /// the symbols that EXTENDS of the module makes visible: those of the
  /// modules it extends, the definitions of its non-LOCAL unnamed
  /// instances, and its own declarations, non-LOCAL definitions and
  /// named assumptions, without repetitions; INSTANCE makes the
  /// definitions among them visible
  const entriest &exports(const std::string &name)
  {
    auto cached = export_cache.find(name);
    if(cached != export_cache.end())
      return cached->second;

    entriest all;
    auto s = standard_modules().find(name);
    if(s != standard_modules().end())
    {
      for(const auto &n : s->second)
        all.emplace_back(
          n,
          symt{
            sym_kindt::DEFINITION,
            standard_arity(n),
            true,
            defining_module(n),
            0});
    }
    else
    {
      auto it = by_name.find(name);
      if(it != by_name.end())
      {
        const auto &m = *it->second;
        for(const auto &e : m.extends)
        {
          const auto &ex = exports(e);
          all.insert(all.end(), ex.begin(), ex.end());
        }
        for(const auto &i : m.instances)
          if(!i.is_local)
            for(const auto &p : exports(i.module))
              if(!is_declaration(p.second.kind))
                all.push_back(p);
        for(const auto &c : m.constants)
          all.emplace_back(
            c.name, symt{sym_kindt::CONSTANT, 0, false, m.name, c.line});
        for(const auto &v : m.variables)
          all.emplace_back(
            v.name, symt{sym_kindt::VARIABLE, 0, false, m.name, v.line});
        for(const auto &d : m.definitions)
          if(!d.is_local)
            all.emplace_back(
              d.name,
              symt{
                sym_kindt::DEFINITION,
                d.parameters.size(),
                false,
                m.name,
                d.line});
        for(const auto &d : m.named_instances)
          if(!d.is_local)
            all.emplace_back(
              d.name, symt{sym_kindt::INSTANCE, 0, false, m.name, d.line});
        for(const auto &a : m.assumptions)
          if(!a.name.empty())
            all.emplace_back(
              a.name, symt{sym_kindt::ASSUMPTION, 0, false, m.name, a.line});
      }
    }

    // the first occurrence of each entry
    entriest result;
    for(const auto &p : all)
    {
      bool seen = false;
      for(const auto &q : result)
        if(q.first == p.first && q.second == p.second)
          seen = true;
      if(!seen)
        result.push_back(p);
    }
    return export_cache[name] = std::move(result);
  }

  /// a module-level item that declares or defines `name`
  template <typename itemt>
  void declare(
    const std::string &name,
    sym_kindt kind,
    std::size_t arity,
    unsigned line,
    const itemt &item)
  {
    if(is_core_name(name))
      error(
        item.line,
        item.column,
        "multiple definitions of " + name + " (a built-in operator)");
    auto other =
      visible.find(name, [kind](const symt &v) { return clashes(kind, v); });
    if(other)
      error(
        item.line,
        item.column,
        "multiple definitions of " + name + " (" + describe(*other) + ")");
    visible.add(name, symt{kind, arity, false, module_name, line});
  }

  /// the WITH substitutions of an INSTANCE of `module`: each must be for
  /// a CONSTANT or VARIABLE of the module, at most once, and those that
  /// are not substituted are substituted by the visible symbol of the
  /// same name, which must exist
  template <typename itemt>
  void check_instance(
    const std::string &module,
    const std::vector<std::pair<std::string, tla_nodet>> &substitutions,
    const itemt &item)
  {
    const auto &ex = exports(module);
    auto is_target = [&ex](const std::string &n)
    {
      for(const auto &[x, s] : ex)
        if(x == n && is_declaration(s.kind))
          return true;
      return false;
    };
    std::vector<std::string> targets;
    for(const auto &s : substitutions)
    {
      if(!is_target(s.first))
        error(
          item.line,
          item.column,
          "INSTANCE substitution for " + s.first +
            ", which is not a CONSTANT or VARIABLE of the module " + module);
      if(std::find(targets.begin(), targets.end(), s.first) != targets.end())
        error(
          item.line,
          item.column,
          "multiple INSTANCE substitutions for " + s.first);
      targets.push_back(s.first);
    }
    for(const auto &[n, s] : ex)
    {
      if(
        is_declaration(s.kind) &&
        std::find(targets.begin(), targets.end(), n) == targets.end() &&
        !is_core_name(n) && !visible.contains(n))
      {
        error(
          item.line,
          item.column,
          "missing INSTANCE substitution for " + n +
            " (declared by the module " + s.origin + ")");
      }
    }
  }

  bool is_visible(const std::string &name) const
  {
    if(is_core_name(name) || visible.contains(name))
      return true;
    for(const auto &b : bound)
      if(b.first == name)
        return true;
    return false;
  }

  void unknown(
    unsigned line,
    unsigned column,
    const std::string &name,
    bool is_operator = false)
  {
    std::string m = is_operator
                      ? "unknown operator " + (name == "-." ? "-" : name)
                      : "unknown identifier " + name;
    auto std_module = defining_module(name);
    auto l = later.find(name);
    if(self_name != nullptr && *self_name == name)
      m += " (a definition that is not RECURSIVE cannot refer to itself)";
    else if(l != later.end())
      m += " (defined or declared later, in line " + std::to_string(l->second) +
           ")";
    else if(!std_module.empty())
      m += " (defined by the module " + std_module + ", which is not extended)";
    error(line, column, m);
  }

  void check_operator(const tla_nodet &node)
  {
    if(!is_visible(node.text))
      unknown(node.line, node.column, node.text, true);
  }

  /// a bound identifier, parameter or LET definition must not have the
  /// name of a symbol that is visible
  void check_site(
    const std::string &name,
    unsigned line,
    unsigned column,
    const std::string &description)
  {
    std::string other;
    if(is_core_name(name))
      other = "a built-in operator";
    else if(auto s = visible.find(name))
      other = describe(*s);
    else
    {
      for(const auto &b : bound)
        if(b.first == name)
        {
          other = b.second;
          break;
        }
      if(other.empty())
      {
        bound.emplace_back(name, description);
        return;
      }
    }
    error(line, column, "multiple definitions of " + name + " (" + other + ")");
  }

  /// the bounding set of a bound; the identifiers of the earlier bounds
  /// of the binder are not visible there
  void check_bound_set(const tla_nodet &b)
  {
    PRECONDITION(b.kind == kindt::BOUND);
    if(b.operands.size() >= 2)
      check_expr(b.operands[1]);
  }

  /// binds the identifiers of the pattern of a bound
  void bind_pattern(const tla_nodet &b)
  {
    if(b.operands.empty())
      return;
    const auto &pattern = b.operands[0];
    if(pattern.kind == kindt::IDENT)
      check_site(
        pattern.text, pattern.line, pattern.column, bound_in(pattern.line));
    else
      for(const auto &x : pattern.operands)
        check_site(x.text, x.line, x.column, bound_in(x.line));
  }

  void check_definition(const tla_definitiont &d)
  {
    if(d.kind == tla_definitiont::kindt::INSTANCE)
      return;
    const auto base = bound.size();
    if(d.kind == tla_definitiont::kindt::FUNCTION)
      for(const auto &b : d.bounds)
        check_bound_set(b);
    // the parameters must differ from the name
    bound.emplace_back(d.name, defined_in(d.line));
    for(const auto &p : d.parameters)
      check_site(p, d.line, d.column, bound_in(d.line));
    if(d.kind == tla_definitiont::kindt::FUNCTION)
      for(const auto &b : d.bounds)
        bind_pattern(b);
    // a recursive function may refer to itself, an operator may not
    // (RECURSIVE operators are rejected by the parser)
    if(d.kind != tla_definitiont::kindt::FUNCTION)
      bound.erase(bound.begin() + base);
    for(const auto &b : d.body)
      check_expr(b);
    bound.resize(base);
  }

  void check_expr(const tla_nodet &node)
  {
    switch(node.kind)
    {
    case kindt::IDENT:
    {
      auto bang = node.text.find('!');
      if(bang != std::string::npos)
      {
        auto prefix = node.text.substr(0, bang);
        if(!is_visible(prefix))
          unknown(node.line, node.column, prefix);
      }
      else if(!is_visible(node.text))
        unknown(node.line, node.column, node.text);
      break;
    }

    case kindt::INFIX:
      if(!is_core_infix(node.text))
        check_operator(node);
      break;

    case kindt::PREFIX:
      if(!is_core_prefix(node.text))
        check_operator(node);
      break;

    case kindt::POSTFIX:
      if(node.text != "'")
        check_operator(node);
      break;

    case kindt::SET_FILTER:
    case kindt::CHOOSE:
    {
      // bound, body
      if(node.operands.empty())
        return;
      const auto base = bound.size();
      check_bound_set(node.operands[0]);
      bind_pattern(node.operands[0]);
      for(std::size_t i = 1; i < node.operands.size(); i++)
        check_expr(node.operands[i]);
      bound.resize(base);
      return;
    }

    case kindt::SET_MAP:
    case kindt::FUN_CONSTR:
    {
      // e, bounds...
      if(node.operands.empty())
        return;
      const auto base = bound.size();
      for(std::size_t i = 1; i < node.operands.size(); i++)
        check_bound_set(node.operands[i]);
      for(std::size_t i = 1; i < node.operands.size(); i++)
        bind_pattern(node.operands[i]);
      check_expr(node.operands[0]);
      bound.resize(base);
      return;
    }

    case kindt::QUANT:
    {
      // bounds..., body
      if(node.operands.empty())
        return;
      const auto base = bound.size();
      for(std::size_t i = 0; i + 1 < node.operands.size(); i++)
        check_bound_set(node.operands[i]);
      for(std::size_t i = 0; i + 1 < node.operands.size(); i++)
        bind_pattern(node.operands[i]);
      check_expr(node.operands.back());
      bound.resize(base);
      return;
    }

    case kindt::LET:
    {
      const auto base = bound.size();
      for(const auto &d : node.definitions)
      {
        check_definition(d);
        check_site(d.name, d.line, d.column, defined_in(d.line));
      }
      for(const auto &op : node.operands)
        check_expr(op);
      bound.resize(base);
      return;
    }

    case kindt::BOUND:
      // only below binders
      UNREACHABLE;

    case kindt::NUMBER:
    case kindt::STRING:
    case kindt::AT:
    case kindt::BULLETS:
    case kindt::SET_ENUM:
    case kindt::FUN_SET:
    case kindt::RECORD:
    case kindt::RECORD_SET:
    case kindt::FIELD:
    case kindt::EXCEPT:
    case kindt::EXCEPT_UPDATE:
    case kindt::EXCEPT_INDEX:
    case kindt::EXCEPT_FIELD:
    case kindt::ACTION_BOX:
    case kindt::ACTION_ANGLE:
    case kindt::TUPLE:
    case kindt::IF:
    case kindt::CASE:
    case kindt::CASE_ARM:
    case kindt::CASE_OTHER:
    case kindt::FUN_APPLY:
    case kindt::FIELD_ACCESS:
    case kindt::FAIRNESS:
    case kindt::INSTANCE_REF:
    case kindt::LAMBDA:
      break;
    }

    for(const auto &op : node.operands)
      check_expr(op);
  }
};
} // namespace

void tla_check_scopes(const std::vector<tla_modulet> &modules)
{
  scope_checkert checker{modules};
  for(const auto &m : modules)
    checker.check(m);
}
