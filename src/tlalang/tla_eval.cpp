/*******************************************************************\

Module: TLA+ Expression Evaluation

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Symbolic evaluation of TLA+ expressions and actions

#include "tla_lowering_class.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>

#include <ebmc/ebmc_error.h>
#include <trans-word-level/next_symbol.h>

#include <algorithm>
#include <cctype>

using kindt = tla_nodet::kindt;

namespace
{
struct file_scopet
{
  file_scopet(std::vector<std::string> &_stack, const std::string &file)
    : stack(_stack)
  {
    stack.push_back(file);
  }
  ~file_scopet()
  {
    stack.pop_back();
  }
  std::vector<std::string> &stack;
};

struct path_scopet
{
  path_scopet(std::vector<exprt> &_path, exprt condition) : path(_path)
  {
    path.push_back(std::move(condition));
  }
  ~path_scopet()
  {
    path.pop_back();
  }
  std::vector<exprt> &path;
};
} // namespace

// ---------------------------------------------------------------------
// atoms

std::size_t tla_loweringt::atom_number(const std::string &name) const
{
  auto it = atom_numbers.find(name);
  INVARIANT(it != atom_numbers.end(), "atom must be collected");
  return it->second;
}

std::string tla_loweringt::atom_text(std::size_t n) const
{
  return atom_names[n];
}

void tla_loweringt::collect_atoms(const tla_nodet &node)
{
  auto add = [this](const std::string &name)
  {
    if(atom_numbers.find(name) == atom_numbers.end())
    {
      atom_numbers[name] = atom_names.size();
      atom_names.push_back(name);
    }
  };

  if(
    node.kind == kindt::STRING || node.kind == kindt::FIELD ||
    node.kind == kindt::FIELD_ACCESS || node.kind == kindt::EXCEPT_FIELD)
  {
    add('"' + node.text + '"');
  }

  if(node.kind == kindt::NUMBER && options.int_atoms)
    add(integer2string(string2integer(node.text)));

  for(const auto &op : node.operands)
    collect_atoms(op);
  for(const auto &d : node.definitions)
    collect_atoms(d);
}

std::optional<mp_integer> tla_loweringt::int_atom_value(std::size_t n) const
{
  const auto &name = atom_names[n];
  if(name.empty() || !(isdigit(name[0]) || name[0] == '-'))
    return {};
  return string2integer(name);
}

exprt tla_loweringt::int_to_atom(const tla_valuet &v, const tla_nodet &node)
{
  INVARIANT(v.kind == tla_valuet::kindt::INT, "integer expected");

  auto number = [&](const mp_integer &i) -> exprt
  {
    auto it = atom_numbers.find(integer2string(i));
    if(it == atom_numbers.end())
      unsupported(
        node,
        "integer " + integer2string(i) +
          " that is mixed with a string or model value, and does not appear "
          "in the specification");
    return from_integer(it->second, atom_type());
  };

  if(auto c = int_constant(v))
    return number(*c);

  if(v.hi - v.lo > 1024)
    unsupported(
      node, "integer in a large range that is mixed with a model value");

  exprt result = number(v.hi);
  for(mp_integer i = v.hi - 1; i >= v.lo; --i)
    result = if_exprt{
      equal_exprt{v.expr, from_integer(i, v.expr.type())},
      number(i),
      std::move(result)};
  return result;
}

std::vector<std::size_t>
tla_loweringt::int_atoms(const tla_valuet &v, const tla_nodet &node)
{
  // int_to_atom reports integers that are not atoms
  int_to_atom(v, node);
  std::vector<std::size_t> result;
  if(auto c = int_constant(v))
    result.push_back(atom_number(integer2string(*c)));
  else
    for(mp_integer i = v.lo; i <= v.hi; ++i)
      result.push_back(atom_number(integer2string(i)));
  return result;
}

tla_value_ptrt
tla_loweringt::atom_to_int(const tla_value_ptrt &v, const tla_nodet &node)
{
  if(auto c = atom_constant(*v))
  {
    if(auto i = int_atom_value(*c))
      return make_int(*i, node);
    return v;
  }

  std::vector<std::pair<std::size_t, mp_integer>> ints;
  for(std::size_t n = 0; n < atom_names.size(); n++)
    if(auto i = int_atom_value(n))
      ints.emplace_back(n, *i);
  if(ints.empty())
    return v;

  mp_integer lo = ints.front().second, hi = lo;
  std::vector<exprt> is_int;
  exprt result = from_integer(ints.back().second, int_type());
  for(const auto &i : ints)
  {
    lo = std::min(lo, i.second);
    hi = std::max(hi, i.second);
    is_int.push_back(mk_equal(v->expr, from_integer(i.first, atom_type())));
  }
  for(std::size_t k = ints.size() - 1; k-- > 0;)
    result = if_exprt{
      mk_equal(v->expr, from_integer(ints[k].first, atom_type())),
      from_integer(ints[k].second, int_type()),
      std::move(result)};
  add_error(
    mk_not(mk_disjunction(is_int)),
    node,
    "expected an integer, but got a model value");
  return make_int(std::move(result), lo, hi);
}

void tla_loweringt::collect_atoms(const tla_definitiont &def)
{
  for(const auto &b : def.bounds)
    collect_atoms(b);
  collect_atoms(def.body_expr());
}

// ---------------------------------------------------------------------
// definitions

bool tla_loweringt::is_constant_level(
  const tla_definitiont &def,
  unsigned depth)
{
  auto it = constant_level_cache.find(&def);
  if(it != constant_level_cache.end())
    return it->second;
  // assume non-constant while in progress, which breaks cycles
  constant_level_cache[&def] = false;
  bool result = is_constant_level(def.body_expr(), nullptr, depth + 1);
  for(const auto &b : def.bounds)
    result = result && is_constant_level(b, nullptr, depth + 1);
  constant_level_cache[&def] = result;
  return result;
}

bool tla_loweringt::is_constant_level(
  const tla_nodet &node,
  const env_ptrt &env,
  unsigned depth)
{
  if(depth > 200)
    return false;

  if(!node.bound_by_enabled.empty())
    return false;

  if(node.kind == kindt::IDENT)
  {
    if(lookup(env, node.text) == nullptr)
    {
      if(variable_set.count(node.text))
        return false;
      if(substitutions.count(node.text))
      {
        auto d = definitions.find(substitutions[node.text]);
        if(d != definitions.end() && !is_constant_level(*d->second.def, depth))
          return false;
      }
      auto d = definitions.find(node.text);
      if(d != definitions.end() && !is_constant_level(*d->second.def, depth))
        return false;
    }
  }
  else if(
    node.kind == kindt::POSTFIX || node.kind == kindt::ACTION_BOX ||
    node.kind == kindt::ACTION_ANGLE || node.kind == kindt::FAIRNESS)
  {
    return false;
  }
  else if(node.kind == kindt::PREFIX)
  {
    if(
      node.text == "ENABLED" || node.text == "UNCHANGED" || node.text == "[]" ||
      node.text == "<>")
      return false;
  }
  else if(node.kind == kindt::LET)
  {
    for(const auto &d : node.definitions)
      if(!is_constant_level(d.body_expr(), env, depth + 1))
        return false;
  }
  else if(node.kind == kindt::INFIX)
  {
    auto d = definitions.find(node.text);
    if(d != definitions.end() && !is_constant_level(*d->second.def, depth))
      return false;
  }

  // bound variables and parameters shadow; being conservative here
  // only costs caching
  for(const auto &op : node.operands)
    if(!is_constant_level(op, env, depth + 1))
      return false;

  return true;
}

tla_value_ptrt tla_loweringt::apply_definition(
  const tla_definitiont &def,
  const std::string &file,
  const env_ptrt &closure,
  const tla_nodet &call,
  const std::vector<tla_nodet> &args,
  const env_ptrt &caller)
{
  if(def.kind == tla_definitiont::kindt::FUNCTION)
  {
    if(!args.empty())
      error(call, def.name + " is a function; use " + def.name + "[...]");
    if(definitions_in_progress.count(def.name))
      unsupported(call, "recursive function definition " + def.name);
    struct in_progresst
    {
      std::set<std::string> &set;
      const std::string &name;
      ~in_progresst()
      {
        set.erase(name);
      }
    } in_progress{definitions_in_progress, def.name};
    definitions_in_progress.insert(def.name);
    file_scopet fs(file_stack, file);
    // [x \in S |-> body]
    tla_nodet f{kindt::FUN_CONSTR, "", def.line, def.column};
    f.operands.push_back(for_context(def.body_expr()));
    for(const auto &b : def.bounds)
      f.operands.push_back(b);
    return eval(f, closure);
  }

  if(args.size() != def.parameters.size())
  {
    error(
      call,
      "operator " + def.name + " expects " +
        std::to_string(def.parameters.size()) + " argument(s), but got " +
        std::to_string(args.size()));
  }

  env_ptrt env = closure;
  for(std::size_t i = 0; i < args.size(); i++)
  {
    bindingt b;
    b.kind = bindingt::kindt::THUNK;
    b.node = &args[i];
    b.env = caller;
    b.file = current_file();
    env = bind(env, def.parameters[i], std::move(b));
  }

  file_scopet fs(file_stack, file);
  return eval(for_context(def.body_expr()), env);
}

const tla_nodet &tla_loweringt::for_context(const tla_nodet &node) const
{
  if(node.enabled_twin == nullptr)
    return node;
  // inside ENABLED of this instance, or of an instance nested in it
  const auto &prefix = node.enabled_twin->enabled_instance;
  for(const auto &e : enabled_instances)
    if(e.compare(0, prefix.size(), prefix) == 0)
      return *node.enabled_twin;
  return node;
}

tla_value_ptrt tla_loweringt::enabled_variable_value(const tla_nodet &node)
{
  const auto &name = node.bound_by_enabled;
  const auto base = name.substr(name.rfind('!') + 1);
  if(prime_depth > 1)
    unsupported(node, "double priming");
  if(mode != modet::ACTION || current_branch == nullptr)
  {
    unsupported(
      node,
      "primed variable " + base +
        " of an instantiated module outside of its ENABLED");
  }
  enabled_variables[name] = &node;
  auto it = current_branch->bindings.find(name);
  if(it == current_branch->bindings.end())
    unsupported(
      node, base + "' is used before it is assigned (TLC requires this)");
  return it->second;
}

tla_value_ptrt tla_loweringt::current_value(const std::string &name)
{
  if(!is_enabled_variable(name))
    return state_values.at(name);
  // the substitution, in the current state
  struct prime_depth_guardt
  {
    unsigned &d;
    unsigned saved;
    ~prime_depth_guardt()
    {
      d = saved;
    }
  } guard{prime_depth, prime_depth};
  prime_depth = 0;
  return eval(*enabled_variables.at(name), nullptr);
}

tla_value_ptrt
tla_loweringt::variable_value(const std::string &name, const tla_nodet &node)
{
  if(prime_depth > 1)
    unsupported(node, "double priming");

  if(is_enabled_variable(name))
  {
    // UNCHANGED of a variable that ENABLED binds
    if(prime_depth == 0)
      return current_value(name);
    PRECONDITION(current_branch != nullptr);
    auto it = current_branch->bindings.find(name);
    if(it == current_branch->bindings.end())
      unsupported(node, name + "' is used before it is assigned");
    return it->second;
  }

  bool primed = prime_depth == 1;

  // the representation of the variables is known once Init has been
  // analysed; before that, only Init's own bindings are available
  if(
    (mode == modet::STATE || mode == modet::ACTION ||
     mode == modet::RELATIONAL) &&
    state_values.find(name) == state_values.end())
  {
    unsupported(
      node,
      "use of " + name +
        " outside of Init's assignments while analysing Init (e.g., "
        "ENABLED in Init)");
  }

  switch(mode)
  {
  case modet::CONSTANT:
    throw not_constantt{};

  case modet::STATE:
    if(primed)
      unsupported(node, "primed variable " + name + " in a state predicate");
    return state_values.at(name);

  case modet::RELATIONAL:
    return primed ? next_values.at(name) : state_values.at(name);

  case modet::ACTION:
  {
    if(!primed)
      return state_values.at(name);
    PRECONDITION(current_branch != nullptr);
    auto it = current_branch->bindings.find(name);
    if(it == current_branch->bindings.end())
      unsupported(
        node, name + "' is used before it is assigned (TLC requires this)");
    return it->second;
  }

  case modet::INIT:
  case modet::SHAPE:
  {
    if(primed)
      unsupported(node, "primed variable " + name + " in Init");
    PRECONDITION(current_branch != nullptr);
    auto it = current_branch->bindings.find(name);
    if(it == current_branch->bindings.end())
      unsupported(
        node,
        name + " is used in Init before it is assigned (TLC requires this)");
    return it->second;
  }
  }

  UNREACHABLE;
}

tla_loweringt::env_ptrt
tla_loweringt::let_env(const tla_nodet &node, const env_ptrt &env)
{
  env_ptrt result = env;
  for(const auto &d : node.definitions)
  {
    bindingt b;
    b.kind = bindingt::kindt::DEF;
    b.def = &d;
    b.env = result; // earlier definitions are visible
    b.file = current_file();
    result = bind(result, d.name, std::move(b));
  }
  return result;
}

tla_value_ptrt
tla_loweringt::eval_ident(const tla_nodet &node, const env_ptrt &env)
{
  const std::string &name = node.text;

  // bound variables, parameters, LET definitions
  if(auto b = lookup(env, name))
  {
    switch(b->kind)
    {
    case bindingt::kindt::VALUE:
      if(!node.operands.empty())
        error(node, name + " does not take arguments");
      return b->value;
    case bindingt::kindt::THUNK:
    {
      if(!node.operands.empty())
        error(node, name + " does not take arguments");
      file_scopet fs(file_stack, b->file);
      return eval(for_context(*b->node), b->env);
    }
    case bindingt::kindt::DEF:
      if(b->def->kind == tla_definitiont::kindt::FUNCTION)
      {
        // a recursive reference is detected by apply_definition
        return apply_definition(
          *b->def, b->file, bind(b->env, name, *b), node, node.operands, env);
      }
      return apply_definition(
        *b->def, b->file, b->env, node, node.operands, env);
    }
  }

  // configuration: C <- Def
  auto s_it = substitutions.find(name);
  if(s_it != substitutions.end())
  {
    auto d = definitions.find(s_it->second);
    if(d == definitions.end())
      config_error(
        "substitution " + name + " <- " + s_it->second +
        ": no such definition");
    if(!node.operands.empty() && d->second.def->parameters.empty())
      error(node, name + " does not take arguments");
    return apply_definition(
      *d->second.def, d->second.file, nullptr, node, node.operands, env);
  }

  auto c_it = constants.find(name);
  if(c_it != constants.end())
  {
    if(!node.operands.empty())
      error(node, name + " does not take arguments");
    return c_it->second;
  }

  if(variable_set.count(name))
  {
    if(!node.operands.empty())
      error(node, name + " does not take arguments");
    return variable_value(name, node);
  }

  auto d_it = definitions.find(name);
  if(d_it != definitions.end())
  {
    const auto &def = *d_it->second.def;
    bool cacheable = node.operands.empty() && def.parameters.empty() &&
                     def.kind == tla_definitiont::kindt::OPERATOR &&
                     is_constant_level(def, 0);
    if(cacheable)
    {
      auto cache_it = constant_cache.find(name);
      if(cache_it != constant_cache.end())
        return cache_it->second;
    }
    auto errors_before = wd_errors.size() + init_errors.size();
    auto result = apply_definition(
      def, d_it->second.file, nullptr, node, node.operands, env);
    if(
      cacheable && cache_enabled && mode != modet::SHAPE &&
      is_constant(*result) &&
      errors_before == wd_errors.size() + init_errors.size())
    {
      constant_cache[name] = result;
    }
    return result;
  }

  bool found = false;
  auto result = eval_builtin(name, node, env, found);
  if(found)
    return result;

  // declared, but no value in the configuration
  for(const auto &m : modules)
    for(const auto &c : m.constants)
      if(c.name == name)
        config_error("constant " + name + " has no value in the configuration");

  error(node, "unknown identifier " + name);
}

tla_value_ptrt tla_loweringt::eval_builtin(
  const std::string &name,
  const tla_nodet &node,
  const env_ptrt &env,
  bool &found)
{
  found = true;
  const auto &args = node.operands;

  auto arity = [&](std::size_t n)
  {
    if(args.size() != n)
      error(
        node,
        name + " expects " + std::to_string(n) + " argument(s), but got " +
          std::to_string(args.size()));
  };

  if(name == "TRUE" || name == "FALSE")
  {
    arity(0);
    return make_bool(name == "TRUE");
  }
  if(name == "BOOLEAN")
  {
    arity(0);
    return make_set(
      {{true_exprt{}, make_bool(false)}, {true_exprt{}, make_bool(true)}});
  }
  if(name == "STRING")
  {
    arity(0);
    return make_lazy(tla_valuet::lazyt::STRING, {});
  }
  if(name == "Nat")
  {
    arity(0);
    return make_lazy(tla_valuet::lazyt::NAT, {});
  }
  if(name == "Int")
  {
    arity(0);
    return make_lazy(tla_valuet::lazyt::INT, {});
  }
  if(name == "Cardinality")
  {
    arity(1);
    auto s = eval(args[0], env);
    expect_set(s, node, "Cardinality");
    return cardinality(s, node);
  }
  if(name == "IsFiniteSet")
  {
    arity(1);
    auto s = eval(args[0], env);
    expect_set(s, node, "IsFiniteSet");
    if(s->kind == tla_valuet::kindt::LAZY_SET)
    {
      using lazyt = tla_valuet::lazyt;
      if(
        s->lazy == lazyt::NAT || s->lazy == lazyt::INT ||
        s->lazy == lazyt::STRING)
        return make_bool(false);
      if(s->lazy != lazyt::RANGE)
        unsupported(node, "IsFiniteSet of this set");
    }
    return make_bool(true);
  }
  if(name == "Print")
  {
    arity(2);
    eval(args[0], env);
    return eval(args[1], env);
  }
  if(name == "PrintT")
  {
    arity(1);
    eval(args[0], env);
    return make_bool(true);
  }
  if(name == "Assert")
  {
    arity(2);
    auto c = eval_bool(args[0], env);
    add_error(mk_not(c), node, "Assert failed");
    return make_bool(true);
  }

  static const std::set<std::string> sequences = {
    "Seq", "Len", "Append", "Head", "Tail", "SubSeq", "SelectSeq"};
  if(sequences.count(name))
    unsupported(node, "the Sequences module (" + name + ")");

  static const std::set<std::string> tlc = {
    "ToString",
    "TLCGet",
    "TLCSet",
    "RandomElement",
    "Any",
    "JavaTime",
    "TLCEval",
    "Permutations",
    "SortSeq",
    "TLCFP"};
  if(tlc.count(name))
    unsupported(node, "TLC operator " + name);

  if(name == "Real" || name == "Infinity")
    unsupported(node, "the Reals module");

  found = false;
  return nullptr;
}

// ---------------------------------------------------------------------
// expressions

exprt tla_loweringt::eval_bool(const tla_nodet &node, const env_ptrt &env)
{
  return expect_bool(eval(node, env), node)->expr;
}

tla_value_ptrt tla_loweringt::eval_junction(
  bool is_and,
  const std::vector<tla_nodet> &operands,
  const env_ptrt &env)
{
  // short-circuit evaluation, as in TLC: later operands are only
  // evaluated when the earlier ones do not decide the result
  std::vector<exprt> results;
  std::size_t pushed = 0;
  for(const auto &op : operands)
  {
    auto v = eval_bool(op, env);
    results.push_back(v);
    if(is_and ? is_false(v) : is_true(v))
      break;
    path.push_back(is_and ? v : mk_not(v));
    pushed++;
  }
  for(std::size_t i = 0; i < pushed; i++)
    path.pop_back();
  return make_bool(is_and ? mk_conjunction(results) : mk_disjunction(results));
}

tla_loweringt::env_ptrt tla_loweringt::bind_pattern(
  const tla_nodet &pattern,
  const tla_value_ptrt &value,
  const env_ptrt &env,
  const tla_nodet &where)
{
  if(pattern.kind == kindt::IDENT)
    return bind_value(env, pattern.text, value);

  // <<x, y>>
  PRECONDITION(pattern.kind == kindt::TUPLE);
  env_ptrt result = env;
  for(std::size_t i = 0; i < pattern.operands.size(); i++)
  {
    auto key = make_int(from_integer(i + 1, int_type()), i + 1, i + 1);
    result =
      bind_value(result, pattern.operands[i].text, apply(value, key, where));
  }
  return result;
}

std::vector<std::pair<exprt, tla_loweringt::env_ptrt>>
tla_loweringt::expand_bounds(
  const std::vector<const tla_nodet *> &bounds,
  const env_ptrt &env)
{
  std::vector<std::pair<exprt, env_ptrt>> result{{true_exprt{}, env}};

  for(const auto *b : bounds)
  {
    if(b->operands.size() < 2)
      unsupported(*b, "unbounded quantifier");
    std::vector<std::pair<exprt, env_ptrt>> next;
    for(auto &r : result)
    {
      // the set may depend on earlier bound variables
      path_scopet ps(path, r.first);
      auto set = eval(b->operands[1], r.second);
      expect_set(set, *b, "\\in");
      auto elements = enumerate(set, *b);
      for(const auto &e : elements->elements)
      {
        auto guard = mk_and(r.first, e.first);
        if(is_false(guard))
          continue;
        next.emplace_back(
          guard, bind_pattern(b->operands[0], e.second, r.second, *b));
      }
      if(next.size() > options.max_enumeration)
        unsupported(*b, "too many combinations of bound variables");
    }
    result = std::move(next);
  }

  return result;
}

tla_value_ptrt
tla_loweringt::eval_quantifier(const tla_nodet &node, const env_ptrt &env)
{
  if(node.text == "\\EE" || node.text == "\\AA")
    unsupported(node, "temporal quantifier " + node.text);

  bool exists = node.text == "\\E";
  std::vector<const tla_nodet *> bounds;
  for(std::size_t i = 0; i + 1 < node.operands.size(); i++)
    bounds.push_back(&node.operands[i]);

  // TLC stops at the first element that decides the result; errors in
  // later elements are only reported if that does not happen
  std::vector<exprt> results;
  exprt undecided = true_exprt{};
  for(const auto &c : expand_bounds(bounds, env))
  {
    path_scopet ps1(path, undecided);
    path_scopet ps2(path, c.first);
    auto v = eval_bool(node.operands.back(), c.second);
    auto r = exists ? mk_and(c.first, v) : mk_implies(c.first, v);
    if(exists ? is_true(r) : is_false(r))
      return make_bool(r);
    results.push_back(r);
    undecided = mk_and(undecided, exists ? mk_not(r) : r);
  }

  return make_bool(exists ? mk_disjunction(results) : mk_conjunction(results));
}

tla_value_ptrt
tla_loweringt::eval_case_strict(const tla_nodet &node, const env_ptrt &env)
{
  // CASE p1 -> e1 [] ... [] pn -> en is
  // CHOOSE v : (p1 /\ v = e1) \/ ... \/ (pn /\ v = en)
  // (Specifying Systems, section 16.1.4), so the value is the choice
  // among the values of the arms whose guards are true.
  std::vector<exprt> guards;
  std::vector<tla_value_ptrt> values;
  const tla_nodet *other = nullptr;
  for(const auto &arm : node.operands)
  {
    if(arm.kind == kindt::CASE_OTHER)
    {
      other = &arm.operands[0];
      break;
    }
    guards.push_back(eval_bool(arm.operands[0], env));
    path_scopet ps(path, guards.back());
    values.push_back(eval(arm.operands[1], env));
  }

  exprt::operandst not_guards;
  for(const auto &g : guards)
    not_guards.push_back(mk_not(g));
  const exprt none = mk_conjunction(not_guards);

  tla_value_ptrt other_value;
  if(other != nullptr)
  {
    path_scopet ps(path, none);
    other_value = eval(*other, env);
  }
  else
    add_error(none, node, "no CASE arm applies");

  if(values.empty())
    return other_value != nullptr ? other_value : make_bool(false);

  bool all_constant = true, all_bool = true;
  for(const auto &v : values)
  {
    if(!is_constant(*v))
      all_constant = false;
    if(v->kind != tla_valuet::kindt::BOOL)
      all_bool = false;
  }

  tla_value_ptrt chosen;

  if(all_constant)
  {
    std::vector<std::pair<exprt, tla_value_ptrt>> candidates;
    for(std::size_t i = 0; i < values.size(); i++)
      candidates.emplace_back(guards[i], values[i]);
    chosen = choose_strict(candidates, node);
  }
  else if(all_bool && values.size() <= max_strict_candidates)
  {
    // the choice among Booleans: when the arms disagree, the choice
    // between FALSE and TRUE decides, i.e., the CASE is the disjunction
    // or the conjunction of the arms that apply
    const exprt c =
      choose_among({make_bool(false), make_bool(true)}, node)->expr;
    const std::size_t n = values.size();
    exprt result = false_exprt{};
    for(std::size_t set = 1; set < (std::size_t(1) << n); set++)
    {
      exprt::operandst conjuncts, some, all;
      for(std::size_t i = 0; i < n; i++)
        if(set & (std::size_t(1) << i))
        {
          conjuncts.push_back(guards[i]);
          some.push_back(values[i]->expr);
          all.push_back(values[i]->expr);
        }
        else
          conjuncts.push_back(mk_not(guards[i]));
      exprt condition = mk_conjunction(conjuncts);
      if(is_false(condition))
        continue;
      exprt v = mk_if(c, mk_disjunction(some), mk_conjunction(all));
      result = mk_if(condition, v, result);
    }
    chosen = make_bool(result);
  }
  else
  {
    // values that depend on the state: the choice among different values
    // is beyond the limits of the translation
    std::vector<exprt> overlap;
    for(std::size_t i = 0; i < values.size(); i++)
      for(std::size_t j = i + 1; j < values.size(); j++)
      {
        exprt both = mk_and(guards[i], guards[j]);
        if(is_false(both))
          continue;
        // the comparison must not add errors
        auto wd = wd_errors.size(), ie = init_errors.size(),
             re = relational_errors.size();
        auto messages = error_messages;
        exprt same = equal(values[i], values[j], node);
        if(
          wd_errors.size() != wd || init_errors.size() != ie ||
          relational_errors.size() != re)
        {
          same = false_exprt{};
        }
        wd_errors.resize(wd);
        wd_limits.resize(wd);
        init_errors.resize(ie);
        init_limits.resize(ie);
        relational_errors.resize(re);
        relational_limits.resize(re);
        error_messages = messages;
        overlap.push_back(mk_and(both, mk_not(same)));
      }
    add_limit(
      mk_disjunction(overlap),
      node,
      "CASE with several arms that apply and values that differ "
      "with --tla-strict");
  }

  if(chosen == nullptr)
  {
    // the first arm whose guard is true, as in TLC
    chosen = values.back();
    for(std::size_t i = values.size() - 1; i-- > 0;)
      chosen = ite(guards[i], values[i], chosen, node);
  }

  return other_value != nullptr ? ite(none, other_value, chosen, node) : chosen;
}

tla_value_ptrt
tla_loweringt::eval_case(const tla_nodet &node, const env_ptrt &env)
{
  if(options.strict)
    return eval_case_strict(node, env);

  // TLC takes the first arm whose guard is true
  std::vector<exprt> guards;
  std::vector<tla_value_ptrt> values;
  tla_value_ptrt other;
  exprt none = true_exprt{};

  for(const auto &arm : node.operands)
  {
    if(arm.kind == kindt::CASE_OTHER)
    {
      path_scopet ps(path, none);
      other = eval(arm.operands[0], env);
      break;
    }
    exprt g;
    {
      path_scopet ps(path, none);
      g = eval_bool(arm.operands[0], env);
    }
    exprt taken = mk_and(none, g);
    if(!is_false(taken))
    {
      path_scopet ps(path, taken);
      guards.push_back(g);
      values.push_back(eval(arm.operands[1], env));
    }
    none = mk_and(none, mk_not(g));
    if(is_false(none))
      break;
  }

  if(other == nullptr)
  {
    add_error(none, node, "no CASE arm applies");
    if(values.empty())
      return make_bool(false);
    other = values.back();
  }

  tla_value_ptrt result = other;
  for(std::size_t i = values.size(); i-- > 0;)
    result = ite(guards[i], values[i], result, node);
  return result;
}

tla_value_ptrt
tla_loweringt::eval_choose(const tla_nodet &node, const env_ptrt &env)
{
  const auto &bound = node.operands[0];
  if(bound.operands.size() < 2)
    unsupported(node, "unbounded CHOOSE");

  auto saved = save_context();
  tla_value_ptrt set;
  std::vector<tla_value_ptrt> witnesses;

  try
  {
    // CHOOSE must not depend on the state, as TLC's choice is only
    // determined for constant sets
    mode = modet::CONSTANT;
    path.clear();
    set = normalize(enumerate(eval(bound.operands[1], env), node));
    bool all_int = true;
    for(const auto &e : set->elements)
      if(e.second->kind != tla_valuet::kindt::INT)
        all_int = false;
    for(const auto &e : set->elements)
    {
      // the elements are sorted; TLC stops at the least integer
      if(all_int && !witnesses.empty() && !options.strict)
        break;
      auto inner = bind_pattern(bound.operands[0], e.second, env, node);
      auto p = eval_bool(node.operands[1], inner);
      if(!is_true(e.first) || !p.is_constant())
        throw not_constantt{};
      if(is_true(p))
        witnesses.push_back(e.second);
    }
  }
  catch(const not_constantt &)
  {
    restore_context(saved);
    return eval_choose_symbolic(node, env);
  }
  catch(...)
  {
    restore_context(saved);
    throw;
  }

  restore_context(saved);

  if(witnesses.empty())
  {
    add_error(true_exprt{}, node, "CHOOSE has no element to choose");
    return make_bool(false);
  }

  if(witnesses.size() == 1)
    return witnesses.front();

  if(options.strict)
    return choose_among(witnesses, node);

  // TLC chooses the least element in its order of values; we only
  // know that order for integers
  bool all_int = true;
  for(const auto &w : witnesses)
    if(w->kind != tla_valuet::kindt::INT)
      all_int = false;
  if(!all_int)
    unsupported(
      node, "CHOOSE with more than one possible value of non-integer type");

  auto best = witnesses.front();
  for(const auto &w : witnesses)
    if(*int_constant(*w) < *int_constant(*best))
      best = w;
  return best;
}

tla_value_ptrt
tla_loweringt::eval_choose_symbolic(const tla_nodet &node, const env_ptrt &env)
{
  // The set or the predicate depend on the state.  TLC takes the first
  // element in its order of values that satisfies the predicate.  We
  // know that order for integers; for other values, we report an
  // evaluation error when more than one element qualifies.
  const auto &bound = node.operands[0];
  auto set = eval(bound.operands[1], env);
  expect_set(set, node, "CHOOSE");
  auto elements = enumerate(set, node)->elements;

  bool all_int = true;
  for(const auto &e : elements)
  {
    if(!is_constant(*e.second))
      unsupported(node, "CHOOSE from a set with state-dependent elements");
    if(e.second->kind != tla_valuet::kindt::INT)
      all_int = false;
  }

  std::stable_sort(
    elements.begin(),
    elements.end(),
    [this](const auto &a, const auto &b)
    { return compare(*a.second, *b.second) < 0; });

  // TLC evaluates the predicate until the first element satisfies it;
  // the choice of TLA+ depends on all elements
  const bool first_only = all_int && !options.strict;
  std::vector<exprt> chosen;
  exprt none_yet = true_exprt{};
  for(const auto &e : elements)
  {
    path_scopet ps1(path, first_only ? none_yet : exprt{true_exprt{}});
    path_scopet ps2(path, e.first);
    auto inner = bind_pattern(bound.operands[0], e.second, env, node);
    chosen.push_back(mk_and(e.first, eval_bool(node.operands[1], inner)));
    none_yet = mk_and(none_yet, mk_not(chosen.back()));
  }

  add_error(
    mk_not(mk_disjunction(chosen)), node, "CHOOSE has no element to choose");

  if(options.strict)
  {
    std::vector<std::pair<exprt, tla_value_ptrt>> candidates;
    for(std::size_t i = 0; i < elements.size(); i++)
      candidates.emplace_back(chosen[i], elements[i].second);
    if(auto r = choose_strict(candidates, node))
      return r;
  }
  else if(!all_int)
  {
    std::vector<exprt> two;
    for(std::size_t i = 0; i < chosen.size(); i++)
      for(std::size_t j = i + 1; j < chosen.size(); j++)
        two.push_back(mk_and(chosen[i], chosen[j]));
    add_limit(
      mk_disjunction(two),
      node,
      "CHOOSE with more than one possible value of non-integer type "
      "(TLC's choice depends on its internal order of values)");
  }

  if(elements.empty())
    return make_bool(false);

  tla_value_ptrt result = elements.back().second;
  for(std::size_t i = elements.size() - 1; i-- > 0;)
    result = ite(chosen[i], elements[i].second, result, node);
  return result;
}

tla_value_ptrt tla_loweringt::choose_among(
  std::vector<tla_value_ptrt> candidates,
  const tla_nodet &node)
{
  PRECONDITION(!candidates.empty());
  std::stable_sort(
    candidates.begin(),
    candidates.end(),
    [this](const tla_value_ptrt &a, const tla_value_ptrt &b)
    { return compare(*a, *b) < 0; });
  candidates.erase(
    std::unique(
      candidates.begin(),
      candidates.end(),
      [this](const tla_value_ptrt &a, const tla_value_ptrt &b)
      { return compare(*a, *b) == 0; }),
    candidates.end());

  if(candidates.size() == 1)
    return candidates.front();

  std::string key = "{";
  for(std::size_t i = 0; i < candidates.size(); i++)
    key += (i == 0 ? "" : ", ") + to_string(*candidates[i]);
  key += "}";

  auto it = choices.find(key);
  if(it == choices.end())
  {
    // a frozen state component: the index of the chosen candidate
    std::size_t width = 1;
    while((std::size_t(1) << width) < candidates.size())
      width++;
    signedbv_typet type{width + 1};
    std::string id =
      module_identifier + "::aux::choice" + std::to_string(choices.size());
    add_state_symbol(id, "CHOOSE " + key, type);
    symbol_exprt index{id, type};
    aux_init.push_back(
      binary_relation_exprt{index, ID_ge, from_integer(0, type)});
    aux_init.push_back(binary_relation_exprt{
      index, ID_le, from_integer(candidates.size() - 1, type)});
    aux_trans.push_back(equal_exprt{next_symbol_exprt{id, type}, index});
    it = choices.emplace(key, choicet{index, candidates}).first;
  }

  const auto &choice = it->second;
  tla_value_ptrt result = choice.candidates.back();
  for(std::size_t i = choice.candidates.size() - 1; i-- > 0;)
    result = ite(
      equal_exprt{choice.index, from_integer(i, choice.index.type())},
      choice.candidates[i],
      result,
      node);
  return result;
}

tla_value_ptrt tla_loweringt::choose_strict(
  const std::vector<std::pair<exprt, tla_value_ptrt>> &conditional,
  const tla_nodet &node)
{
  // the distinct values, with the conditions under which they are
  // candidates
  std::vector<std::pair<exprt, tla_value_ptrt>> candidates;
  for(const auto &c : conditional)
  {
    PRECONDITION(is_constant(*c.second));
    bool found = false;
    for(auto &d : candidates)
      if(compare(*d.second, *c.second) == 0)
      {
        d.first = mk_or(d.first, c.first);
        found = true;
        break;
      }
    if(!found && !is_false(c.first))
      candidates.push_back(c);
  }

  if(candidates.empty())
    return nullptr;

  // the candidates that are known
  {
    std::vector<tla_value_ptrt> known;
    bool all_known = true;
    for(const auto &c : candidates)
      if(is_true(c.first))
        known.push_back(c.second);
      else
        all_known = false;
    if(all_known)
      return choose_among(known, node);
  }

  if(candidates.size() > max_strict_candidates)
  {
    std::vector<exprt> two;
    for(std::size_t i = 0; i < candidates.size(); i++)
      for(std::size_t j = i + 1; j < candidates.size(); j++)
        two.push_back(mk_and(candidates[i].first, candidates[j].first));
    add_limit(
      mk_disjunction(two),
      node,
      "choice among more than " + std::to_string(max_strict_candidates) +
        " candidates with --tla-strict");
    return nullptr;
  }

  // one case for each set of candidates; none is an error
  tla_value_ptrt result = candidates.back().second;
  const std::size_t n = candidates.size();
  for(std::size_t set = 1; set < (std::size_t(1) << n); set++)
  {
    exprt::operandst conjuncts;
    std::vector<tla_value_ptrt> values;
    for(std::size_t i = 0; i < n; i++)
      if(set & (std::size_t(1) << i))
      {
        conjuncts.push_back(candidates[i].first);
        values.push_back(candidates[i].second);
      }
      else
        conjuncts.push_back(mk_not(candidates[i].first));
    exprt condition = mk_conjunction(conjuncts);
    if(is_false(condition))
      continue;
    result = ite(condition, choose_among(values, node), result, node);
  }
  return result;
}

tla_value_ptrt tla_loweringt::except_update(
  const tla_value_ptrt &old,
  const tla_nodet &update,
  std::size_t index,
  const env_ptrt &env)
{
  if(index + 1 == update.operands.size())
  {
    // the new value; @ is the old value
    return eval(update.operands.back(), bind_value(env, "@", old));
  }

  const auto &step = update.operands[index];

  if(old->kind != tla_valuet::kindt::FUN)
  {
    add_error(true_exprt{}, step, "EXCEPT applied to " + kind_name(*old));
    return old;
  }

  tla_value_ptrt key;
  if(step.kind == kindt::EXCEPT_FIELD)
    key = make_string(step.text);
  else
  {
    std::vector<tla_value_ptrt> parts;
    for(const auto &op : step.operands)
      parts.push_back(eval(op, env));
    key = parts.size() == 1 ? parts.front() : make_tuple(parts);
  }

  auto values = old->values;

  if(is_constant(*key))
  {
    // a key outside the domain leaves the function unchanged
    auto k = find_key(old->keys, *key);
    if(k.has_value())
      values[*k] = except_update(values[*k], update, index + 1, env);
  }
  else
  {
    for(std::size_t i = 0; i < old->keys.size(); i++)
    {
      exprt match = key->kind == old->keys[i]->kind ||
                        (key->is_set() && old->keys[i]->is_set()) ||
                        mixed_atom_int(*key, *old->keys[i])
                      ? equal(key, old->keys[i], step)
                      : exprt{false_exprt{}};
      if(is_false(match))
        continue;
      path_scopet ps(path, match);
      values[i] = ite(
        match,
        except_update(values[i], update, index + 1, env),
        values[i],
        step);
    }
  }

  return make_fun(old->keys, values);
}

tla_value_ptrt
tla_loweringt::eval_except(const tla_nodet &node, const env_ptrt &env)
{
  auto f = eval(node.operands[0], env);
  for(std::size_t i = 1; i < node.operands.size(); i++)
    f = except_update(f, node.operands[i], 0, env);
  return f;
}

tla_value_ptrt
tla_loweringt::eval_prefix(const tla_nodet &node, const env_ptrt &env)
{
  const auto &op = node.text;
  const auto &arg = node.operands[0];

  if(op == "~")
    return make_bool(mk_not(eval_bool(arg, env)));

  if(op == "-.")
  {
    // -8 fits into 4 bits, while 8 does not
    if(arg.kind == kindt::NUMBER && !options.int_atoms)
      return make_int(-string2integer(arg.text), node);
    auto v = eval(arg, env);
    return arith("-", make_int(0, node), v, node);
  }

  if(op == "SUBSET")
  {
    auto s = eval(arg, env);
    expect_set(s, node, "SUBSET");
    return make_lazy(tla_valuet::lazyt::SUBSET, {s});
  }

  if(op == "UNION")
  {
    auto s = enumerate(eval(arg, env), node);
    std::vector<std::pair<exprt, tla_value_ptrt>> elements;
    for(const auto &e : s->elements)
    {
      expect_set(e.second, node, "UNION");
      auto inner = enumerate(e.second, node);
      for(const auto &x : inner->elements)
        elements.emplace_back(mk_and(e.first, x.first), x.second);
    }
    check_comparable(elements, node);
    return make_set(std::move(elements));
  }

  if(op == "DOMAIN")
  {
    auto f = eval(arg, env);
    if(f->kind != tla_valuet::kindt::FUN)
    {
      add_error(true_exprt{}, node, "DOMAIN of " + kind_name(*f));
      return make_set({});
    }
    std::vector<std::pair<exprt, tla_value_ptrt>> elements;
    for(const auto &k : f->keys)
      elements.emplace_back(true_exprt{}, k);
    return make_set(std::move(elements));
  }

  if(op == "ENABLED")
  {
    if(mode == modet::CONSTANT)
      throw not_constantt{};
    if(node.enabled_instance.empty())
      return make_bool(enabled(arg, env));
    enabled_instancet guard{enabled_instances, node.enabled_instance};
    return make_bool(enabled(arg, env));
  }

  if(op == "UNCHANGED")
  {
    if(mode != modet::RELATIONAL && mode != modet::ACTION)
      unsupported(node, "UNCHANGED outside of an action");
    auto now = eval(arg, env);
    prime_depth++;
    auto next = eval(arg, env);
    prime_depth--;
    return make_bool(equal(next, now, node));
  }

  if(op == "[]" || op == "<>")
    unsupported(node, "temporal operator " + op + " in this context");

  unsupported(node, "operator " + op);
}

tla_value_ptrt
tla_loweringt::eval_infix(const tla_nodet &node, const env_ptrt &env)
{
  const std::string &op = node.text;
  const auto &ops = node.operands;

  if(op == "/\\" || op == "\\/")
    return eval_junction(op == "/\\", ops, env);

  if(op == "=>")
  {
    auto a = eval_bool(ops[0], env);
    if(is_false(a))
      return make_bool(true);
    path_scopet ps(path, a);
    auto b = eval_bool(ops[1], env);
    return make_bool(mk_implies(a, b));
  }

  if(op == "<=>")
  {
    auto a = eval_bool(ops[0], env);
    auto b = eval_bool(ops[1], env);
    return make_bool(mk_equal(a, b));
  }

  if(op == "\\X")
  {
    std::vector<tla_value_ptrt> sets;
    for(const auto &o : ops)
    {
      sets.push_back(eval(o, env));
      expect_set(sets.back(), node, "\\X");
    }
    return make_lazy(tla_valuet::lazyt::PRODUCT, sets);
  }

  // user-defined infix operators
  auto d_it = definitions.find(op);
  if(d_it != definitions.end())
  {
    return apply_definition(
      *d_it->second.def, d_it->second.file, nullptr, node, ops, env);
  }

  if(ops.size() != 2)
    unsupported(node, "operator " + op);

  if(op == "~>" || op == "-+->")
    unsupported(node, "temporal operator " + op + " in this context");

  if(op == "\\cdot")
    unsupported(node, "action composition \\cdot");

  if(op == "\\circ")
    unsupported(node, "the Sequences module (\\o)");

  auto a = eval(ops[0], env);
  auto b = eval(ops[1], env);

  if(op == "=")
    return make_bool(equal(a, b, node));
  if(op == "#")
    return make_bool(mk_not(equal(a, b, node)));
  if(op == "\\in")
    return make_bool(member(a, b, node));
  if(op == "\\notin")
    return make_bool(mk_not(member(a, b, node)));
  if(op == "\\subseteq")
    return make_bool(subseteq(a, b, node));
  if(op == "\\supseteq")
    return make_bool(subseteq(b, a, node));
  if(op == "\\subset")
    return make_bool(
      mk_and(subseteq(a, b, node), mk_not(subseteq(b, a, node))));
  if(op == "\\supset")
    return make_bool(
      mk_and(subseteq(b, a, node), mk_not(subseteq(a, b, node))));
  if(op == "\\cup")
    return set_union(a, b, node);
  if(op == "\\cap")
    return set_intersection(a, b, node);
  if(op == "\\")
    return set_difference(a, b, node);

  if(op == "..")
  {
    expect_int(a, node, "..");
    expect_int(b, node, "..");
    return make_lazy(tla_valuet::lazyt::RANGE, {a, b});
  }

  if(
    op == "+" || op == "-" || op == "*" || op == "\\div" || op == "%" ||
    op == "^" || op == "<" || op == ">" || op == "<=" || op == ">=")
  {
    return arith(op, a, b, node);
  }

  if(op == ":>")
  {
    if(!is_constant(*a))
      unsupported(node, ":> with a state-dependent key");
    return make_fun({a}, {b});
  }

  if(op == "@@")
  {
    if(a->kind != tla_valuet::kindt::FUN || b->kind != tla_valuet::kindt::FUN)
    {
      add_error(true_exprt{}, node, "@@ expects functions");
      return a;
    }
    {
      // the domain of the result is DOMAIN a \cup DOMAIN b
      std::vector<std::pair<exprt, tla_value_ptrt>> domain;
      for(const auto &k : a->keys)
        domain.emplace_back(true_exprt{}, k);
      for(const auto &k : b->keys)
        domain.emplace_back(true_exprt{}, k);
      check_comparable(domain, node);
    }
    auto keys = a->keys;
    auto values = a->values;
    for(std::size_t i = 0; i < b->keys.size(); i++)
      if(!find_key(a->keys, *b->keys[i]).has_value())
      {
        keys.push_back(b->keys[i]);
        values.push_back(b->values[i]);
      }
    return make_fun(keys, values);
  }

  unsupported(node, "operator " + op);
}

tla_value_ptrt tla_loweringt::eval(const tla_nodet &node, const env_ptrt &env)
{
  if(!node.unsupported.empty())
    unsupported(node, node.unsupported);

  if(!node.bound_by_enabled.empty() && prime_depth != 0)
    return enabled_variable_value(node);

  if(++eval_depth > 2000)
  {
    unsupported(
      node, "expression evaluation nested too deeply (recursive definition?)");
  }

  struct depth_guardt
  {
    unsigned &d;
    ~depth_guardt()
    {
      d--;
    }
  } guard{eval_depth};

  switch(node.kind)
  {
  case kindt::IDENT:
    return eval_ident(node, env);

  case kindt::NUMBER:
    return make_int(string2integer(node.text), node);

  case kindt::STRING:
    return make_string(node.text);

  case kindt::AT:
  {
    auto b = lookup(env, "@");
    if(b == nullptr)
      error(node, "@ outside of EXCEPT");
    return b->value;
  }

  case kindt::INFIX:
    return eval_infix(node, env);

  case kindt::PREFIX:
    return eval_prefix(node, env);

  case kindt::POSTFIX:
    if(node.text == "'")
    {
      if(mode == modet::CONSTANT)
      {
        // constants are the same in all states
        if(!is_constant_level(node.operands[0], env, 0))
          throw not_constantt{};
        return eval(node.operands[0], env);
      }
      prime_depth++;
      tla_value_ptrt result;
      try
      {
        result = eval(node.operands[0], env);
      }
      catch(...)
      {
        prime_depth--;
        throw;
      }
      prime_depth--;
      return result;
    }
    unsupported(node, "operator " + node.text);

  case kindt::BULLETS:
    return eval_junction(node.text == "/\\", node.operands, env);

  case kindt::SET_ENUM:
  {
    std::vector<std::pair<exprt, tla_value_ptrt>> elements;
    for(const auto &op : node.operands)
      elements.emplace_back(true_exprt{}, eval(op, env));
    check_comparable(elements, node);
    return make_set(std::move(elements));
  }

  case kindt::SET_FILTER:
  {
    const auto &bound = node.operands[0];
    auto base = eval(bound.operands[1], env);
    expect_set(base, bound, "\\in");

    if(base->kind == tla_valuet::kindt::LAZY_SET)
    {
      // keep it lazy if the predicate does not depend on the state
      auto i = info(node.operands[1], env);
      if(!i.action && !i.temporal && i.variables.empty())
      {
        auto v = std::make_shared<tla_valuet>(tla_valuet::kindt::LAZY_SET);
        v->lazy = tla_valuet::lazyt::FILTER;
        v->args = {base};
        v->closure_node = &node;
        v->closure_env = env;
        v->closure_file = current_file();
        return v;
      }
    }

    std::vector<std::pair<exprt, tla_value_ptrt>> elements;
    auto enumerated = enumerate(base, bound);
    for(const auto &e : enumerated->elements)
    {
      path_scopet ps(path, e.first);
      auto inner = bind_pattern(bound.operands[0], e.second, env, bound);
      auto p = eval_bool(node.operands[1], inner);
      elements.emplace_back(mk_and(e.first, p), e.second);
    }
    return make_set(std::move(elements));
  }

  case kindt::SET_MAP:
  {
    std::vector<const tla_nodet *> bounds;
    for(std::size_t i = 1; i < node.operands.size(); i++)
      bounds.push_back(&node.operands[i]);
    std::vector<std::pair<exprt, tla_value_ptrt>> elements;
    for(const auto &c : expand_bounds(bounds, env))
    {
      path_scopet ps(path, c.first);
      elements.emplace_back(c.first, eval(node.operands[0], c.second));
    }
    check_comparable(elements, node);
    return make_set(std::move(elements));
  }

  case kindt::BOUND:
    UNREACHABLE;

  case kindt::FUN_CONSTR:
  {
    std::vector<const tla_nodet *> bounds;
    for(std::size_t i = 1; i < node.operands.size(); i++)
      bounds.push_back(&node.operands[i]);
    std::vector<tla_value_ptrt> keys, values;
    for(const auto &c : expand_bounds(bounds, env))
    {
      if(!is_true(c.first))
        unsupported(node, "function with a state-dependent domain");
      std::vector<tla_value_ptrt> parts;
      for(const auto *b : bounds)
      {
        const auto &pattern = b->operands[0];
        if(pattern.kind == kindt::IDENT)
          parts.push_back(lookup(c.second, pattern.text)->value);
        else
        {
          std::vector<tla_value_ptrt> t;
          for(const auto &v : pattern.operands)
            t.push_back(lookup(c.second, v.text)->value);
          parts.push_back(make_tuple(t));
        }
      }
      auto key = parts.size() == 1 ? parts.front() : make_tuple(parts);
      if(!is_constant(*key))
        unsupported(node, "function with a state-dependent domain");
      keys.push_back(key);
      values.push_back(eval(node.operands[0], c.second));
    }
    return make_fun(keys, values);
  }

  case kindt::FUN_SET:
  {
    auto d = eval(node.operands[0], env);
    auto r = eval(node.operands[1], env);
    expect_set(d, node, "[S -> T]");
    expect_set(r, node, "[S -> T]");
    return make_lazy(tla_valuet::lazyt::FUNSET, {d, r});
  }

  case kindt::RECORD:
  {
    std::vector<tla_value_ptrt> keys, values;
    for(const auto &f : node.operands)
    {
      keys.push_back(make_string(f.text));
      values.push_back(eval(f.operands[0], env));
    }
    return make_fun(keys, values);
  }

  case kindt::RECORD_SET:
  {
    // sorted by field name, as the keys of records
    std::vector<std::pair<tla_value_ptrt, tla_value_ptrt>> fields;
    for(const auto &f : node.operands)
    {
      auto s = eval(f.operands[0], env);
      expect_set(s, f, "record set");
      fields.emplace_back(make_string(f.text), s);
    }
    std::sort(
      fields.begin(),
      fields.end(),
      [this](const auto &a, const auto &b)
      { return compare(*a.first, *b.first) < 0; });
    std::vector<tla_value_ptrt> keys, sets;
    for(auto &f : fields)
    {
      if(!keys.empty() && compare(*keys.back(), *f.first) == 0)
        error(node, "duplicate field in record set");
      keys.push_back(f.first);
      sets.push_back(f.second);
    }
    return make_lazy(tla_valuet::lazyt::RECSET, sets, keys);
  }

  case kindt::FIELD:
  case kindt::EXCEPT_UPDATE:
  case kindt::EXCEPT_INDEX:
  case kindt::EXCEPT_FIELD:
  case kindt::CASE_ARM:
  case kindt::CASE_OTHER:
    UNREACHABLE;

  case kindt::EXCEPT:
    return eval_except(node, env);

  case kindt::ACTION_BOX:
  case kindt::ACTION_ANGLE:
  {
    if(mode != modet::RELATIONAL && mode != modet::ACTION)
      unsupported(node, "action in a state predicate");
    auto a = eval_bool(node.operands[0], env);
    auto now = eval(node.operands[1], env);
    prime_depth++;
    auto next = eval(node.operands[1], env);
    prime_depth--;
    auto same = equal(next, now, node);
    if(node.kind == kindt::ACTION_BOX)
      return make_bool(mk_or(a, same));
    return make_bool(mk_and(a, mk_not(same)));
  }

  case kindt::TUPLE:
  {
    std::vector<tla_value_ptrt> parts;
    for(const auto &op : node.operands)
      parts.push_back(eval(op, env));
    return make_tuple(parts);
  }

  case kindt::IF:
  {
    auto c = eval_bool(node.operands[0], env);
    if(is_true(c))
      return eval(node.operands[1], env);
    if(is_false(c))
      return eval(node.operands[2], env);
    tla_value_ptrt a, b;
    {
      path_scopet ps(path, c);
      a = eval(node.operands[1], env);
    }
    {
      path_scopet ps(path, mk_not(c));
      b = eval(node.operands[2], env);
    }
    return ite(c, a, b, node);
  }

  case kindt::CASE:
    return eval_case(node, env);

  case kindt::LET:
    return eval(node.operands[0], let_env(node, env));

  case kindt::QUANT:
    return eval_quantifier(node, env);

  case kindt::CHOOSE:
    return eval_choose(node, env);

  case kindt::FUN_APPLY:
  {
    auto f = eval(node.operands[0], env);
    std::vector<tla_value_ptrt> args;
    for(std::size_t i = 1; i < node.operands.size(); i++)
      args.push_back(eval(node.operands[i], env));
    auto arg = args.size() == 1 ? args.front() : make_tuple(args);
    return apply(f, arg, node);
  }

  case kindt::FIELD_ACCESS:
  {
    auto r = eval(node.operands[0], env);
    return apply(r, make_string(node.text), node);
  }

  case kindt::FAIRNESS:
    unsupported(node, "fairness in this context");

  case kindt::INSTANCE_REF:
    unsupported(node, "instance references (" + node.text + ")");

  case kindt::LAMBDA:
    unsupported(node, "LAMBDA");
  }

  UNREACHABLE;
}

exprt tla_loweringt::filter_predicate(
  const tla_valuet &filter,
  const tla_value_ptrt &element,
  const tla_nodet &where)
{
  const auto &node = *static_cast<const tla_nodet *>(filter.closure_node);
  auto env = std::static_pointer_cast<const envt>(filter.closure_env);
  file_scopet fs(file_stack, filter.closure_file);
  const auto &bound = node.operands[0];
  auto inner = bind_pattern(bound.operands[0], element, env, where);
  return eval_bool(node.operands[1], inner);
}
