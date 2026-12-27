/*******************************************************************\

Module: TLA+ INSTANCE

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ INSTANCE

#include "tla_instance.h"

#include <map>

namespace
{
using kindt = tla_nodet::kindt;
using substt = std::map<std::string, tla_nodet>;
using errort = std::function<
  void(const tla_nodet &, const std::string &, const std::string &)>;

bool is_standard_module(const std::string &name)
{
  static const std::set<std::string> standard = {
    "Naturals", "Integers", "FiniteSets", "TLC", "TLAPS", "Sequences"};
  return standard.count(name) != 0;
}

/// the variables introduced by the pattern of a BOUND node
void pattern_names(const tla_nodet &pattern, std::set<std::string> &out);

/// the identifiers of an expression that are not bound in it
void collect_identifiers(
  const tla_nodet &node,
  std::set<std::string> bound,
  std::set<std::string> &out)
{
  if(node.kind == kindt::IDENT && bound.count(node.text) == 0)
    out.insert(node.text);

  if(node.kind == kindt::LET)
    for(const auto &d : node.definitions)
      bound.insert(d.name);

  const bool binder = node.kind == kindt::QUANT || node.kind == kindt::CHOOSE ||
                      node.kind == kindt::SET_FILTER ||
                      node.kind == kindt::SET_MAP ||
                      node.kind == kindt::FUN_CONSTR;
  const bool body_first =
    node.kind == kindt::SET_MAP || node.kind == kindt::FUN_CONSTR;

  if(binder && !node.operands.empty())
  {
    // the variables of all bounds scope over the body; for the sets of
    // the bounds, this over-approximates only toward fewer free names
    // when a set mentions a variable of an earlier bound
    auto inner = bound;
    const std::size_t first = body_first ? 1 : 0;
    const std::size_t end =
      body_first ? node.operands.size() : node.operands.size() - 1;
    for(std::size_t i = first; i < end; i++)
    {
      const auto &b = node.operands[i];
      if(b.kind != kindt::BOUND)
      {
        collect_identifiers(b, inner, out);
        continue;
      }
      for(std::size_t j = 1; j < b.operands.size(); j++)
        collect_identifiers(b.operands[j], inner, out);
      pattern_names(b.operands.front(), inner);
    }
    collect_identifiers(
      body_first ? node.operands.front() : node.operands.back(), inner, out);
  }
  else
    for(const auto &op : node.operands)
      collect_identifiers(op, bound, out);

  for(const auto &d : node.definitions)
  {
    auto inner = bound;
    for(const auto &p : d.parameters)
      inner.insert(p);
    for(const auto &b : d.bounds)
    {
      for(std::size_t j = 1; j < b.operands.size(); j++)
        collect_identifiers(b.operands[j], inner, out);
      pattern_names(b.operands.front(), inner);
    }
    for(const auto &b : d.body)
      collect_identifiers(b, inner, out);
  }
}

void pattern_names(const tla_nodet &pattern, std::set<std::string> &out)
{
  if(pattern.kind == kindt::IDENT)
    out.insert(pattern.text);
  else
    for(const auto &op : pattern.operands)
      pattern_names(op, out);
}

class instantiatort
{
public:
  instantiatort(
    const std::vector<tla_modulet> &_modules,
    const errort &_error,
    std::list<tla_instance_definitiont> &_result)
    : modules(_modules), error(_error), result(_result)
  {
  }

  /// instantiates `module` for the substitutions `subst`, which are
  /// expressions in the scope of the instantiating module
  /// \param in_enabled: the copies are for inside ENABLED of an
  ///   enclosing instance
  void instantiate(
    const tla_nodet &where,
    const std::string &where_file,
    const std::string &module_name,
    const std::string &prefix,
    const substt &subst,
    unsigned depth,
    bool in_enabled);

protected:
  const std::vector<tla_modulet> &modules;
  const errort &error;
  std::list<tla_instance_definitiont> &result;

  const tla_modulet *find_module(const std::string &name) const
  {
    for(const auto &m : modules)
      if(m.name == name)
        return &m;
    return nullptr;
  }

  /// the module, and the modules it extends and instantiates without WITH
  void closure(
    const tla_modulet &module,
    std::vector<const tla_modulet *> &out,
    std::set<std::string> &visited) const
  {
    if(!visited.insert(module.name).second)
      return;
    out.push_back(&module);
    for(const auto &e : module.extends)
      if(auto m = find_module(e))
        closure(*m, out, visited);
    for(const auto &i : module.instances)
      if(i.substitutions.empty())
        if(auto m = find_module(i.module))
          closure(*m, out, visited);
  }

  struct scopet
  {
    std::string prefix;
    const substt *subst;
    /// The scope for inside ENABLED of this instance: the variables of the
    /// instantiated module are bound by ENABLED when primed, and the
    /// definitions refer to the copies for this scope.  Null in that
    /// scope itself.
    scopet *enabled = nullptr;
    std::set<std::string> defs;
    std::set<std::string> named;
    std::map<std::string, std::set<std::string>> free_identifiers;
    const std::string *file;
  };

  tla_nodet rewrite(
    const tla_nodet &,
    const std::set<std::string> &bound,
    scopet &) const;
  /// an argument of an operator, with its version for inside ENABLED
  tla_nodet rewrite_argument(
    const tla_nodet &,
    const std::set<std::string> &bound,
    scopet &) const;
  tla_definitiont rewrite(
    const tla_definitiont &,
    const std::set<std::string> &bound,
    scopet &) const;
  void rewrite_binders(
    tla_nodet &,
    const tla_nodet &,
    std::set<std::string> bound,
    scopet &) const;

  /// a CONSTANT or VARIABLE of a nested instance that WITH does not
  /// substitute is substituted by the symbol of the same name in the
  /// instantiated module, which may itself be substituted or be one of
  /// its definitions
  void add_implicit_substitutions(
    const tla_modulet &target,
    scopet &scope,
    substt &nested) const
  {
    std::vector<const tla_modulet *> tm;
    std::set<std::string> tv;
    closure(target, tm, tv);
    for(const auto x : tm)
    {
      std::vector<const tla_modulet::declarationt *> decls;
      for(const auto &c : x->constants)
        decls.push_back(&c);
      for(const auto &v : x->variables)
        decls.push_back(&v);
      for(const auto d : decls)
      {
        if(nested.count(d->name))
          continue;
        tla_nodet id{kindt::IDENT, d->name, d->line, d->column};
        auto r = rewrite(id, {}, scope);
        if(r.kind != kindt::IDENT || r.text != d->name)
          nested.emplace(d->name, std::move(r));
      }
    }
  }
};

tla_nodet instantiatort::rewrite(
  const tla_nodet &node,
  const std::set<std::string> &bound,
  scopet &scope) const
{
  // Instantiation does not distribute over ENABLED: inside ENABLED, the
  // primed variables of the instantiated module are bound, and are
  // renamed before the substitution (Specifying Systems, section 17.8).
  // The argument of ENABLED is therefore copied in the scope for inside
  // ENABLED.  WF and SF are defined with ENABLED: their copy has the
  // subscript and the action twice, for the steps and for ENABLED.
  if(
    (node.kind == kindt::PREFIX && node.text == "ENABLED") ||
    node.kind == kindt::FAIRNESS)
  {
    tla_nodet r = node;
    if(scope.enabled == nullptr)
    {
      for(auto &op : r.operands)
        op = rewrite(op, bound, scope);
      r.unsupported =
        (node.kind == kindt::FAIRNESS ? node.text : std::string("ENABLED")) +
        " inside ENABLED of an instantiated module";
      return r;
    }
    r.enabled_instance = scope.prefix;
    if(node.kind == kindt::PREFIX)
      r.operands[0] = rewrite(node.operands[0], bound, *scope.enabled);
    else
    {
      for(auto &op : r.operands)
        op = rewrite(op, bound, scope);
      for(const auto &op : node.operands)
        r.operands.push_back(rewrite(op, bound, *scope.enabled));
    }
    return r;
  }

  if(node.kind == kindt::IDENT)
  {
    if(bound.count(node.text) == 0)
    {
      auto s = scope.subst->find(node.text);
      if(s != scope.subst->end())
      {
        if(!node.operands.empty())
          error(node, *scope.file, "INSTANCE substitution of an operator");
        auto &free = scope.free_identifiers[node.text];
        if(free.empty())
          collect_identifiers(s->second, {}, free);
        for(const auto &b : bound)
          if(free.count(b) != 0)
            error(
              node,
              *scope.file,
              "INSTANCE substitution for " + node.text +
                " captured by the bound variable " + b);
        tla_nodet r = s->second;
        r.parenthesized = true;
        return r;
      }
    }

    tla_nodet r = node;
    if(bound.count(node.text) == 0)
    {
      if(scope.defs.count(node.text) != 0)
        r.text = scope.prefix + node.text;
      else
      {
        auto bang = node.text.find('!');
        if(
          bang != std::string::npos &&
          scope.named.count(node.text.substr(0, bang)) != 0)
          r.text = scope.prefix + node.text;
      }
    }
    for(std::size_t i = 0; i < node.operands.size(); i++)
      r.operands[i] = rewrite_argument(node.operands[i], bound, scope);
    return r;
  }

  if(node.kind == kindt::INFIX)
  {
    tla_nodet r = node;
    if(scope.defs.count(node.text) != 0)
    {
      // a user-defined operator
      r.text = scope.prefix + node.text;
      for(std::size_t i = 0; i < node.operands.size(); i++)
        r.operands[i] = rewrite_argument(node.operands[i], bound, scope);
    }
    else
    {
      for(auto &op : r.operands)
        op = rewrite(op, bound, scope);
    }
    return r;
  }

  if(node.kind == kindt::LET)
  {
    tla_nodet r = node;
    auto inner = bound;
    for(const auto &d : node.definitions)
      inner.insert(d.name);
    r.definitions.clear();
    for(const auto &d : node.definitions)
    {
      r.definitions.push_back(rewrite(d, inner, scope));
      if(scope.enabled != nullptr && d.body.size() == 1)
      {
        // the body, for when the definition is used inside ENABLED
        auto in_body = inner;
        for(const auto &p : d.parameters)
          in_body.insert(p);
        for(const auto &b : d.bounds)
          pattern_names(b.operands.front(), in_body);
        auto twin = rewrite(d.body.front(), in_body, *scope.enabled);
        twin.enabled_instance = scope.prefix;
        r.definitions.back().body.front().enabled_twin =
          std::make_shared<const tla_nodet>(std::move(twin));
      }
    }
    for(auto &op : r.operands)
      op = rewrite(op, inner, scope);
    return r;
  }

  if(
    node.kind == kindt::QUANT || node.kind == kindt::CHOOSE ||
    node.kind == kindt::SET_FILTER || node.kind == kindt::SET_MAP ||
    node.kind == kindt::FUN_CONSTR)
  {
    tla_nodet r = node;
    rewrite_binders(r, node, bound, scope);
    return r;
  }

  tla_nodet r = node;
  for(auto &op : r.operands)
    op = rewrite(op, bound, scope);
  return r;
}

tla_nodet instantiatort::rewrite_argument(
  const tla_nodet &node,
  const std::set<std::string> &bound,
  scopet &scope) const
{
  auto r = rewrite(node, bound, scope);
  if(scope.enabled != nullptr)
  {
    // An argument is evaluated where the operator uses it, which may be
    // inside ENABLED of this instance.
    auto twin = rewrite(node, bound, *scope.enabled);
    twin.enabled_instance = scope.prefix;
    r.enabled_twin = std::make_shared<const tla_nodet>(std::move(twin));
  }
  return r;
}

/// QUANT, CHOOSE, SET_FILTER: bounds first, the body last;
/// SET_MAP, FUN_CONSTR: the body first, the bounds after it.
void instantiatort::rewrite_binders(
  tla_nodet &r,
  const tla_nodet &node,
  std::set<std::string> bound,
  scopet &scope) const
{
  const bool body_first =
    node.kind == kindt::SET_MAP || node.kind == kindt::FUN_CONSTR;
  const std::size_t first = body_first ? 1 : 0;
  const std::size_t end =
    body_first ? node.operands.size() : node.operands.size() - 1;

  // the sets of the bounds see the variables of the earlier bounds
  for(std::size_t i = first; i < end; i++)
  {
    const auto &b = node.operands[i];
    auto &rb = r.operands[i];
    if(b.kind != kindt::BOUND)
    {
      rb = rewrite(b, bound, scope);
      continue;
    }
    for(std::size_t j = 1; j < b.operands.size(); j++)
      rb.operands[j] = rewrite(b.operands[j], bound, scope);
    pattern_names(b.operands.front(), bound);
  }

  if(body_first)
    r.operands[0] = rewrite(node.operands[0], bound, scope);
  else
    r.operands.back() = rewrite(node.operands.back(), bound, scope);
}

tla_definitiont instantiatort::rewrite(
  const tla_definitiont &def,
  const std::set<std::string> &bound,
  scopet &scope) const
{
  tla_definitiont r = def;
  auto inner = bound;
  for(const auto &p : def.parameters)
    inner.insert(p);
  for(std::size_t i = 0; i < def.bounds.size(); i++)
  {
    const auto &b = def.bounds[i];
    for(std::size_t j = 1; j < b.operands.size(); j++)
      r.bounds[i].operands[j] = rewrite(b.operands[j], inner, scope);
    pattern_names(b.operands.front(), inner);
  }
  for(std::size_t i = 0; i < def.body.size(); i++)
    r.body[i] = rewrite(def.body[i], inner, scope);
  return r;
}

void instantiatort::instantiate(
  const tla_nodet &where,
  const std::string &where_file,
  const std::string &module_name,
  const std::string &prefix,
  const substt &subst,
  unsigned depth,
  bool in_enabled)
{
  if(depth > 16)
    error(where, where_file, "INSTANCE nesting is too deep");

  if(is_standard_module(module_name))
    error(where, where_file, "INSTANCE of the standard module " + module_name);

  auto module = find_module(module_name);
  if(module == nullptr)
    error(where, where_file, "INSTANCE of the module " + module_name);

  std::vector<const tla_modulet *> mods;
  std::set<std::string> visited;
  closure(*module, mods, visited);

  scopet scope;
  scope.prefix = prefix;
  scope.subst = &subst;

  // names of definitions; nested instances with WITH are included
  // because they are given the same prefix
  std::vector<std::pair<const tla_modulet *, const tla_modulet::instancet *>>
    nested_unnamed;
  for(const auto m : mods)
  {
    for(const auto &d : m->definitions)
      scope.defs.insert(d.name);
    for(const auto &a : m->assumptions)
      if(!a.name.empty())
        scope.defs.insert(a.name);
    for(const auto &n : m->named_instances)
      scope.named.insert(n.name);
    for(const auto &i : m->instances)
      if(!i.substitutions.empty())
      {
        nested_unnamed.emplace_back(m, &i);
        if(auto t = find_module(i.module))
        {
          std::vector<const tla_modulet *> tm;
          std::set<std::string> tv;
          closure(*t, tm, tv);
          for(const auto x : tm)
            for(const auto &d : x->definitions)
              scope.defs.insert(d.name);
        }
      }
  }

  // The copies for inside ENABLED of this instance: a variable is its
  // substitution when unprimed, and a variable that ENABLED binds when
  // primed.  The names of these variables and copies contain '$', which
  // TLA+ identifiers cannot contain.
  const std::string enabled_prefix = prefix + "$" + std::to_string(depth) + "!";
  substt enabled_subst;
  scopet enabled_scope;
  if(!in_enabled)
  {
    enabled_subst = subst;
    for(const auto m : mods)
      for(const auto &v : m->variables)
      {
        auto s = subst.find(v.name);
        tla_nodet image = s == subst.end()
                            ? tla_nodet{kindt::IDENT, v.name, v.line, v.column}
                            : s->second;
        image.bound_by_enabled = enabled_prefix + v.name;
        enabled_subst.insert_or_assign(v.name, std::move(image));
      }
    enabled_scope = scope;
    enabled_scope.prefix = enabled_prefix;
    enabled_scope.subst = &enabled_subst;
    scope.enabled = &enabled_scope;
  }

  for(const auto m : mods)
  {
    scope.file = &m->file;
    enabled_scope.file = &m->file;

    for(const auto &d : m->definitions)
    {
      auto copy = rewrite(d, {}, scope);
      copy.name = prefix + d.name;
      copy.is_local = false;
      result.emplace_back(std::move(copy), m->file);
    }

    // the substitution for the symbols of the nested module, in the
    // scope of the instantiating module
    auto nested_substitutions =
      [&](const tla_definitiont &, const tla_modulet &target, auto &&explicit_)
    {
      substt nested;
      for(const auto &s : explicit_)
        nested.emplace(s.first, rewrite(s.second, {}, scope));
      add_implicit_substitutions(target, scope, nested);
      return nested;
    };

    for(const auto &n : m->named_instances)
    {
      auto target = find_module(n.instance_module);
      tla_nodet w{kindt::IDENT, n.name, n.line, n.column};
      if(target == nullptr || is_standard_module(n.instance_module))
        error(w, m->file, "INSTANCE of the module " + n.instance_module);
      auto nested = nested_substitutions(n, *target, n.instance_substitutions);
      instantiate(
        w,
        m->file,
        n.instance_module,
        prefix + n.name + "!",
        nested,
        depth + 1,
        in_enabled);
    }
  }

  for(const auto &u : nested_unnamed)
  {
    scope.file = &u.first->file;
    auto target = find_module(u.second->module);
    tla_nodet w{
      kindt::IDENT, u.second->module, u.second->line, u.second->column};
    if(target == nullptr)
      error(w, u.first->file, "INSTANCE of the module " + u.second->module);
    substt nested;
    for(const auto &s : u.second->substitutions)
      nested.emplace(s.first, rewrite(s.second, {}, scope));
    add_implicit_substitutions(*target, scope, nested);
    instantiate(
      w,
      u.first->file,
      u.second->module,
      prefix,
      nested,
      depth + 1,
      in_enabled);
  }

  if(!in_enabled)
  {
    instantiate(
      where,
      where_file,
      module_name,
      enabled_prefix,
      enabled_subst,
      depth,
      true);
  }
}

} // namespace

std::set<std::string>
tla_merged_modules(const std::vector<tla_modulet> &modules)
{
  std::set<std::string> merged;
  if(modules.empty())
    return merged;

  std::map<std::string, const tla_modulet *> by_name;
  for(const auto &m : modules)
    by_name[m.name] = &m;

  std::vector<const tla_modulet *> todo{&modules.front()};
  while(!todo.empty())
  {
    auto m = todo.back();
    todo.pop_back();
    if(!merged.insert(m->name).second)
      continue;
    for(const auto &e : m->extends)
      if(by_name.count(e))
        todo.push_back(by_name[e]);
    for(const auto &i : m->instances)
      if(i.substitutions.empty() && by_name.count(i.module))
        todo.push_back(by_name[i.module]);
  }

  return merged;
}

std::list<tla_instance_definitiont> tla_instantiate(
  const std::vector<tla_modulet> &modules,
  const std::set<std::string> &merged,
  const errort &unsupported)
{
  std::list<tla_instance_definitiont> result;
  instantiatort instantiator{modules, unsupported, result};

  for(const auto &m : modules)
  {
    if(merged.count(m.name) == 0)
      continue;

    for(const auto &n : m.named_instances)
    {
      substt subst;
      for(const auto &s : n.instance_substitutions)
        subst.emplace(s.first, s.second);
      tla_nodet w{kindt::IDENT, n.name, n.line, n.column};
      instantiator.instantiate(
        w, m.file, n.instance_module, n.name + "!", subst, 0, false);
    }

    for(const auto &i : m.instances)
    {
      if(i.substitutions.empty())
        continue;
      substt subst;
      for(const auto &s : i.substitutions)
        subst.emplace(s.first, s.second);
      tla_nodet w{kindt::IDENT, i.module, i.line, i.column};
      instantiator.instantiate(w, m.file, i.module, "", subst, 0, false);
    }
  }

  return result;
}
