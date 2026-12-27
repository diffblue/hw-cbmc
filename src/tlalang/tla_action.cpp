/*******************************************************************\

Module: TLA+ Action Evaluation

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Evaluation of TLA+ actions into branches, in the way TLC evaluates
/// them: a branch is a guard over the current state together with a
/// value for each variable that the branch assigns.

#include "tla_lowering_class.h"

#include <ebmc/ebmc_error.h>

using kindt = tla_nodet::kindt;

// ---------------------------------------------------------------------
// syntactic information

tla_loweringt::infot
tla_loweringt::info(const tla_definitiont &def, unsigned depth)
{
  auto it = info_cache.find(&def);
  if(it != info_cache.end())
    return it->second;
  info_cache[&def] = infot{}; // breaks cycles
  auto result = info(def.body_expr(), nullptr, depth + 1);
  for(const auto &b : def.bounds)
  {
    auto i = info(b, nullptr, depth + 1);
    result.action |= i.action;
    result.temporal |= i.temporal;
    result.variables.insert(i.variables.begin(), i.variables.end());
  }
  // parameters shadow variables of the same name
  for(const auto &p : def.parameters)
    result.variables.erase(p);
  info_cache[&def] = result;
  return result;
}

tla_loweringt::infot
tla_loweringt::info(const tla_nodet &node, const env_ptrt &env, unsigned depth)
{
  infot result;

  if(depth > 2000)
    unsupported(node, "definitions nested too deeply");

  auto merge = [&result](const infot &i)
  {
    result.action |= i.action;
    result.temporal |= i.temporal;
    result.variables.insert(i.variables.begin(), i.variables.end());
  };

  switch(node.kind)
  {
  case kindt::IDENT:
  {
    if(auto b = lookup(env, node.text))
    {
      if(b->kind == bindingt::kindt::THUNK)
        merge(info(*b->node, b->env, depth + 1));
      else if(b->kind == bindingt::kindt::DEF)
      {
        auto i = info(b->def->body_expr(), b->env, depth + 1);
        for(const auto &p : b->def->parameters)
          i.variables.erase(p);
        merge(i);
      }
    }
    else if(substitutions.count(node.text))
    {
      auto d = definitions.find(substitutions[node.text]);
      if(d != definitions.end())
        merge(info(*d->second.def, depth + 1));
    }
    else if(constants.count(node.text))
    {
    }
    else if(variable_set.count(node.text))
      result.variables.insert(node.text);
    else
    {
      auto d = definitions.find(node.text);
      if(d != definitions.end())
        merge(info(*d->second.def, depth + 1));
    }
    break;
  }

  case kindt::INFIX:
  {
    auto d = definitions.find(node.text);
    if(d != definitions.end())
      merge(info(*d->second.def, depth + 1));
    if(node.text == "~>" || node.text == "-+->")
      result.temporal = true;
    break;
  }

  case kindt::POSTFIX:
    if(node.text == "'")
    {
      // x' is an action, but the variables under the prime are not
      // unprimed variables
      result.action = true;
      auto i = info(node.operands[0], env, depth + 1);
      result.temporal |= i.temporal;
      return result;
    }
    break;

  case kindt::PREFIX:
    if(node.text == "UNCHANGED")
      result.action = true;
    else if(node.text == "[]" || node.text == "<>")
      result.temporal = true;
    else if(node.text == "ENABLED")
    {
      // a state predicate
      auto i = info(node.operands[0], env, depth + 1);
      result.temporal |= i.temporal;
      result.variables = i.variables;
      return result;
    }
    break;

  case kindt::ACTION_BOX:
  case kindt::ACTION_ANGLE:
    result.action = true;
    break;

  case kindt::FAIRNESS:
    result.temporal = true;
    break;

  case kindt::QUANT:
    if(node.text == "\\EE" || node.text == "\\AA")
      result.temporal = true;
    break;

  case kindt::LET:
  {
    auto inner = let_env(node, env);
    merge(info(node.operands[0], inner, depth + 1));
    return result;
  }

  case kindt::NUMBER:

  case kindt::STRING:

  case kindt::AT:

  case kindt::BULLETS:

  case kindt::SET_ENUM:

  case kindt::SET_FILTER:

  case kindt::SET_MAP:

  case kindt::BOUND:

  case kindt::FUN_CONSTR:

  case kindt::FUN_SET:

  case kindt::RECORD:

  case kindt::RECORD_SET:

  case kindt::FIELD:

  case kindt::EXCEPT:

  case kindt::EXCEPT_UPDATE:

  case kindt::EXCEPT_INDEX:

  case kindt::EXCEPT_FIELD:

  case kindt::TUPLE:

  case kindt::IF:

  case kindt::CASE:

  case kindt::CASE_ARM:

  case kindt::CASE_OTHER:

  case kindt::CHOOSE:

  case kindt::FUN_APPLY:

  case kindt::FIELD_ACCESS:

  case kindt::INSTANCE_REF:

  case kindt::LAMBDA:
    break;
  }

  for(const auto &op : node.operands)
    merge(info(op, env, depth + 1));

  return result;
}

std::optional<std::string> tla_loweringt::primed_variable(
  const tla_nodet &node,
  const env_ptrt &env,
  unsigned depth)
{
  if(depth > 100)
    return {};
  if(node.kind == kindt::POSTFIX && node.text == "'")
    return unprimed_variable(node.operands[0], env, depth + 1);
  if(node.kind == kindt::IDENT && node.operands.empty())
  {
    if(auto b = lookup(env, node.text))
    {
      if(b->kind == bindingt::kindt::THUNK)
        return primed_variable(for_context(*b->node), b->env, depth + 1);
    }
  }
  return {};
}

std::optional<std::string> tla_loweringt::unprimed_variable(
  const tla_nodet &node,
  const env_ptrt &env,
  unsigned depth)
{
  if(depth > 100)
    return {};
  if(!node.bound_by_enabled.empty())
  {
    // a variable of an instantiated module that ENABLED binds
    enabled_variables[node.bound_by_enabled] = &node;
    return node.bound_by_enabled;
  }
  if(node.kind != kindt::IDENT || !node.operands.empty())
    return {};
  if(auto b = lookup(env, node.text))
  {
    if(b->kind == bindingt::kindt::THUNK)
      return unprimed_variable(for_context(*b->node), b->env, depth + 1);
    return {};
  }
  if(substitutions.count(node.text) || constants.count(node.text))
    return {};
  if(variable_set.count(node.text))
    return node.text;
  return {};
}

std::optional<tla_loweringt::resolvedt>
tla_loweringt::resolve_definition(const tla_nodet &node, const env_ptrt &env)
{
  if(node.kind != kindt::IDENT || !node.operands.empty())
    return {};
  if(auto b = lookup(env, node.text))
  {
    if(b->kind == bindingt::kindt::THUNK)
      return resolvedt{&for_context(*b->node), b->env, b->file};
    if(b->kind == bindingt::kindt::DEF && b->def->parameters.empty())
      return resolvedt{&for_context(b->def->body_expr()), b->env, b->file};
    return {};
  }
  std::string name = node.text;
  if(substitutions.count(name))
    name = substitutions[name];
  else if(constants.count(name) || variable_set.count(name))
    return {};
  auto d = definitions.find(name);
  if(
    d != definitions.end() && d->second.def->parameters.empty() &&
    d->second.def->kind == tla_definitiont::kindt::OPERATOR)
  {
    return resolvedt{&d->second.def->body_expr(), nullptr, d->second.file};
  }
  return {};
}

// ---------------------------------------------------------------------
// branches

bool tla_loweringt::needs_split(
  const tla_nodet &node,
  const env_ptrt &env,
  const brancht &in)
{
  auto i = info(node, env);
  if(mode == modet::ACTION)
    return i.action;
  // Init: an unbound variable may be assigned
  for(const auto &v : i.variables)
    if(in.bindings.find(v) == in.bindings.end())
      return true;
  return false;
}

std::vector<tla_loweringt::brancht>
tla_loweringt::guard_branch(exprt condition, const brancht &in)
{
  auto guard = mk_and(in.guard, std::move(condition));
  if(is_false(guard))
    return {};
  brancht out = in;
  out.guard = guard;
  return {out};
}

std::vector<tla_loweringt::brancht> tla_loweringt::eval_action_predicate(
  const tla_nodet &node,
  const env_ptrt &env,
  const brancht &in)
{
  brancht copy = in;
  auto *saved_branch = current_branch;
  current_branch = &copy;
  path.push_back(in.guard);
  exprt c;
  try
  {
    c = eval_bool(node, env);
  }
  catch(...)
  {
    path.pop_back();
    current_branch = saved_branch;
    throw;
  }
  path.pop_back();
  current_branch = saved_branch;
  return guard_branch(c, in);
}

std::vector<tla_loweringt::brancht> tla_loweringt::assign(
  const std::string &var,
  const tla_value_ptrt &value,
  const tla_nodet &node,
  const brancht &in)
{
  auto it = in.bindings.find(var);
  if(it != in.bindings.end())
  {
    // already assigned: a test
    path.push_back(in.guard);
    auto eq = equal(it->second, value, node);
    path.pop_back();
    return guard_branch(eq, in);
  }

  brancht out = in;
  out.bindings[var] = value;

  // In Next, the domain is checked once the branch is complete
  // (trans_formula), as later conjuncts may filter the value, e.g.,
  // x' = x - 1 /\ x' \in S.
  if(mode == modet::INIT)
  {
    out.in_domain[var] = in_domain(var, value, node);
  }

  return {out};
}

void tla_loweringt::subscript_variables(
  const tla_nodet &node,
  const env_ptrt &env,
  std::vector<std::string> &vars,
  std::vector<std::pair<const tla_nodet *, env_ptrt>> &other,
  unsigned depth)
{
  if(depth > 100)
  {
    other.emplace_back(&node, env);
    return;
  }

  if(auto v = unprimed_variable(node, env))
  {
    vars.push_back(*v);
    return;
  }

  if(node.kind == kindt::TUPLE)
  {
    for(const auto &op : node.operands)
      subscript_variables(op, env, vars, other, depth + 1);
    return;
  }

  if(auto r = resolve_definition(node, env))
  {
    file_stack.push_back(r->file);
    subscript_variables(*r->node, r->env, vars, other, depth + 1);
    file_stack.pop_back();
    return;
  }

  other.emplace_back(&node, env);
}

std::vector<tla_loweringt::brancht> tla_loweringt::unchanged(
  const tla_nodet &node,
  const env_ptrt &env,
  const brancht &in)
{
  std::vector<std::string> vars;
  std::vector<std::pair<const tla_nodet *, env_ptrt>> other;
  subscript_variables(node, env, vars, other, 0);

  std::vector<brancht> branches{in};

  for(const auto &v : vars)
  {
    std::vector<brancht> next;
    for(const auto &b : branches)
      for(auto &x : assign(v, variable_value(v, node), node, b))
        next.push_back(std::move(x));
    branches = std::move(next);
  }

  for(const auto &o : other)
  {
    std::vector<brancht> next;
    for(const auto &b : branches)
    {
      brancht copy = b;
      auto *saved = current_branch;
      current_branch = &copy;
      path.push_back(b.guard);
      auto now = eval(*o.first, o.second);
      prime_depth++;
      auto later = eval(*o.first, o.second);
      prime_depth--;
      auto eq = equal(later, now, *o.first);
      path.pop_back();
      current_branch = saved;
      for(auto &x : guard_branch(eq, b))
        next.push_back(std::move(x));
    }
    branches = std::move(next);
  }

  return branches;
}

std::vector<tla_loweringt::brancht> tla_loweringt::eval_action(
  const tla_nodet &node,
  const env_ptrt &env,
  const brancht &in)
{
  if(++eval_depth > 2000)
    unsupported(node, "action evaluation nested too deeply");

  struct depth_guardt
  {
    unsigned &d;
    ~depth_guardt()
    {
      d--;
    }
  } depth_guard{eval_depth};

  if(!needs_split(node, env, in))
    return eval_action_predicate(node, env, in);

  bool is_and = (node.kind == kindt::BULLETS || node.kind == kindt::INFIX) &&
                node.text == "/\\";
  bool is_or = (node.kind == kindt::BULLETS || node.kind == kindt::INFIX) &&
               node.text == "\\/";

  if(is_and)
  {
    std::vector<brancht> branches{in};
    for(const auto &op : node.operands)
    {
      std::vector<brancht> next;
      for(const auto &b : branches)
        for(auto &x : eval_action(op, env, b))
          next.push_back(std::move(x));
      branches = std::move(next);
      if(branches.size() > options.max_enumeration)
        unsupported(node, "too many branches in action");
    }
    return branches;
  }

  if(is_or)
  {
    std::vector<brancht> branches;
    for(const auto &op : node.operands)
      for(auto &x : eval_action(op, env, in))
        branches.push_back(std::move(x));
    return branches;
  }

  switch(node.kind)
  {
  case kindt::QUANT:
  {
    if(node.text != "\\E" && node.text != "\\A")
      unsupported(node, "quantifier " + node.text + " in an action");
    std::vector<const tla_nodet *> bounds;
    for(std::size_t i = 0; i + 1 < node.operands.size(); i++)
      bounds.push_back(&node.operands[i]);

    std::vector<std::pair<exprt, env_ptrt>> combinations;
    {
      brancht copy = in;
      auto *saved = current_branch;
      current_branch = &copy;
      path.push_back(in.guard);
      combinations = expand_bounds(bounds, env);
      path.pop_back();
      current_branch = saved;
    }

    if(node.text == "\\E")
    {
      std::vector<brancht> branches;
      for(const auto &c : combinations)
      {
        brancht b = in;
        b.guard = mk_and(in.guard, c.first);
        if(is_false(b.guard))
          continue;
        for(auto &x : eval_action(node.operands.back(), c.second, b))
          branches.push_back(std::move(x));
      }
      return branches;
    }

    // \A over an action: the conjunction
    std::vector<brancht> branches{in};
    for(const auto &c : combinations)
    {
      if(!is_true(c.first))
        unsupported(node, "\\A over a state-dependent set in an action");
      std::vector<brancht> next;
      for(const auto &b : branches)
        for(auto &x : eval_action(node.operands.back(), c.second, b))
          next.push_back(std::move(x));
      branches = std::move(next);
    }
    return branches;
  }

  case kindt::IF:
  {
    brancht copy = in;
    auto *saved = current_branch;
    current_branch = &copy;
    path.push_back(in.guard);
    exprt c = eval_bool(node.operands[0], env);
    path.pop_back();
    current_branch = saved;

    std::vector<brancht> branches;
    for(auto &b : guard_branch(c, in))
      for(auto &x : eval_action(node.operands[1], env, b))
        branches.push_back(std::move(x));
    for(auto &b : guard_branch(mk_not(c), in))
      for(auto &x : eval_action(node.operands[2], env, b))
        branches.push_back(std::move(x));
    return branches;
  }

  case kindt::CASE:
  {
    if(options.strict)
      return eval_action_case_strict(node, env, in);

    std::vector<brancht> branches;
    exprt none = true_exprt{};
    bool has_other = false;
    for(const auto &arm : node.operands)
    {
      if(arm.kind == kindt::CASE_OTHER)
      {
        has_other = true;
        for(auto &b : guard_branch(none, in))
          for(auto &x : eval_action(arm.operands[0], env, b))
            branches.push_back(std::move(x));
        break;
      }
      brancht copy = in;
      auto *saved = current_branch;
      current_branch = &copy;
      path.push_back(mk_and(in.guard, none));
      exprt g = eval_bool(arm.operands[0], env);
      path.pop_back();
      current_branch = saved;
      for(auto &b : guard_branch(mk_and(none, g), in))
        for(auto &x : eval_action(arm.operands[1], env, b))
          branches.push_back(std::move(x));
      none = mk_and(none, mk_not(g));
    }
    if(!has_other)
    {
      path.push_back(in.guard);
      add_error(none, node, "no CASE arm applies");
      path.pop_back();
    }
    return branches;
  }

  case kindt::LET:
    return eval_action(node.operands[0], let_env(node, env), in);

  case kindt::IDENT:
  {
    if(auto b = lookup(env, node.text))
    {
      if(b->kind == bindingt::kindt::THUNK)
      {
        file_stack.push_back(b->file);
        auto r = eval_action(for_context(*b->node), b->env, in);
        file_stack.pop_back();
        return r;
      }
      if(b->kind == bindingt::kindt::DEF)
      {
        const auto &def = *b->def;
        if(def.parameters.size() != node.operands.size())
          error(node, "wrong number of arguments for " + def.name);
        env_ptrt inner = b->env;
        for(std::size_t i = 0; i < node.operands.size(); i++)
        {
          bindingt t;
          t.kind = bindingt::kindt::THUNK;
          t.node = &node.operands[i];
          t.env = env;
          t.file = current_file();
          inner = bind(inner, def.parameters[i], std::move(t));
        }
        file_stack.push_back(b->file);
        auto r = eval_action(for_context(def.body_expr()), inner, in);
        file_stack.pop_back();
        return r;
      }
      return eval_action_predicate(node, env, in);
    }

    std::string name = node.text;
    if(substitutions.count(name))
      name = substitutions[name];
    else if(constants.count(name))
      return eval_action_predicate(node, env, in);

    if(variable_set.count(name))
    {
      if(mode == modet::INIT || mode == modet::SHAPE)
        unsupported(
          node,
          name + " is used in Init before it is assigned (TLC requires this)");
      return eval_action_predicate(node, env, in);
    }

    auto d = definitions.find(name);
    if(
      d != definitions.end() &&
      d->second.def->kind == tla_definitiont::kindt::OPERATOR)
    {
      const auto &def = *d->second.def;
      if(def.parameters.size() != node.operands.size())
        error(node, "wrong number of arguments for " + def.name);
      env_ptrt inner;
      for(std::size_t i = 0; i < node.operands.size(); i++)
      {
        bindingt t;
        t.kind = bindingt::kindt::THUNK;
        t.node = &node.operands[i];
        t.env = env;
        t.file = current_file();
        inner = bind(inner, def.parameters[i], std::move(t));
      }
      file_stack.push_back(d->second.file);
      auto r = eval_action(def.body_expr(), inner, in);
      file_stack.pop_back();
      return r;
    }

    return eval_action_predicate(node, env, in);
  }

  case kindt::INFIX:
  {
    // user-defined infix operator
    auto d = definitions.find(node.text);
    if(d != definitions.end())
    {
      const auto &def = *d->second.def;
      env_ptrt inner;
      for(std::size_t i = 0; i < node.operands.size(); i++)
      {
        bindingt t;
        t.kind = bindingt::kindt::THUNK;
        t.node = &node.operands[i];
        t.env = env;
        t.file = current_file();
        inner = bind(inner, def.parameters[i], std::move(t));
      }
      file_stack.push_back(d->second.file);
      auto r = eval_action(def.body_expr(), inner, in);
      file_stack.pop_back();
      return r;
    }

    if(node.text == "=" || node.text == "\\in")
    {
      std::optional<std::string> var =
        mode == modet::ACTION ? primed_variable(node.operands[0], env)
                              : unprimed_variable(node.operands[0], env);

      if(var.has_value() && in.bindings.find(*var) == in.bindings.end())
      {
        brancht copy = in;
        auto *saved = current_branch;
        current_branch = &copy;
        path.push_back(in.guard);
        tla_value_ptrt rhs;
        try
        {
          rhs = eval(node.operands[1], env);
        }
        catch(...)
        {
          path.pop_back();
          current_branch = saved;
          throw;
        }

        std::vector<brancht> result;

        if(node.text == "=")
        {
          path.pop_back();
          current_branch = saved;
          return assign(*var, rhs, node, in);
        }

        expect_set(rhs, node, "\\in");

        if(mode == modet::SHAPE)
        {
          path.pop_back();
          current_branch = saved;
          auto r = repr_of_set(rhs, node);
          tla_reprt repr;
          if(r.has_value())
            repr = *r;
          else
          {
            repr.kind = tla_reprt::kindt::INT;
            repr.lo = int_min();
            repr.hi = int_max();
          }
          brancht out = in;
          out.bindings[*var] = make_state_value(
            repr,
            "tla::shape::" + *var + "#" + std::to_string(aux_counter++),
            false);
          return {out};
        }

        // Init: a small set is enumerated, so that the domain is
        // checked per value, after the later conjuncts of the branch
        std::optional<tla_value_ptrt> small;
        if(mode == modet::INIT)
        {
          auto saved_context = save_context();
          try
          {
            if(
              rhs->kind == tla_valuet::kindt::SET ||
              repr_size_at_most(rhs, 1000))
              small = enumerate(rhs, node);
          }
          catch(const ebmc_errort &)
          {
            restore_context(saved_context);
          }
          if(small.has_value() && (*small)->elements.size() > 1000)
            small.reset();
        }

        if(mode == modet::INIT && !small.has_value())
        {
          // bind the variable to its state symbols, constrained by
          // membership, rather than enumerating the set
          auto value = state_values.at(*var);
          auto m = member(value, rhs, node);
          exprt ok = true_exprt{};
          if(domains.count(*var))
            ok = subseteq(rhs, domains.at(*var), node);
          else
          {
            // no type invariant: the set must fit the representation
            auto e = enumerate(rhs, node);
            std::vector<exprt> c;
            for(const auto &x : e->elements)
              c.push_back(
                mk_implies(x.first, in_repr(reprs.at(*var), x.second, node)));
            ok = mk_conjunction(c);
          }
          path.pop_back();
          current_branch = saved;
          brancht out = in;
          out.guard = mk_and(in.guard, m);
          out.bindings[*var] = value;
          out.self_bound.insert(*var);
          out.in_domain[*var] = ok;
          return {out};
        }

        // Next, and small sets in Init: enumerate
        auto elements = small.has_value() ? *small : enumerate(rhs, node);
        path.pop_back();
        current_branch = saved;
        for(const auto &e : elements->elements)
        {
          brancht b = in;
          b.guard = mk_and(in.guard, e.first);
          if(is_false(b.guard))
            continue;
          for(auto &x : assign(*var, e.second, node, b))
            result.push_back(std::move(x));
        }
        return result;
      }
    }

    return eval_action_predicate(node, env, in);
  }

  case kindt::PREFIX:
    if(node.text == "UNCHANGED" && mode == modet::ACTION)
      return unchanged(node.operands[0], env, in);
    return eval_action_predicate(node, env, in);

  case kindt::ACTION_BOX:
  {
    if(mode != modet::ACTION)
      unsupported(node, "[A]_v outside of an action");
    auto branches = eval_action(node.operands[0], env, in);
    for(auto &x : unchanged(node.operands[1], env, in))
      branches.push_back(std::move(x));
    return branches;
  }

  case kindt::ACTION_ANGLE:
  {
    if(mode != modet::ACTION)
      unsupported(node, "<<A>>_v outside of an action");
    std::vector<brancht> result;
    for(auto &b : eval_action(node.operands[0], env, in))
    {
      brancht copy = b;
      auto *saved = current_branch;
      current_branch = &copy;
      path.push_back(b.guard);
      auto now = eval(node.operands[1], env);
      prime_depth++;
      auto later = eval(node.operands[1], env);
      prime_depth--;
      auto same = equal(later, now, node);
      path.pop_back();
      current_branch = saved;
      for(auto &x : guard_branch(mk_not(same), b))
        result.push_back(std::move(x));
    }
    return result;
  }

  case kindt::NUMBER:

  case kindt::STRING:

  case kindt::AT:

  case kindt::POSTFIX:

  case kindt::BULLETS:

  case kindt::SET_ENUM:

  case kindt::SET_FILTER:

  case kindt::SET_MAP:

  case kindt::BOUND:

  case kindt::FUN_CONSTR:

  case kindt::FUN_SET:

  case kindt::RECORD:

  case kindt::RECORD_SET:

  case kindt::FIELD:

  case kindt::EXCEPT:

  case kindt::EXCEPT_UPDATE:

  case kindt::EXCEPT_INDEX:

  case kindt::EXCEPT_FIELD:

  case kindt::TUPLE:

  case kindt::CASE_ARM:

  case kindt::CASE_OTHER:

  case kindt::CHOOSE:

  case kindt::FUN_APPLY:

  case kindt::FIELD_ACCESS:

  case kindt::FAIRNESS:

  case kindt::INSTANCE_REF:

  case kindt::LAMBDA:
    return eval_action_predicate(node, env, in);
  }

  UNREACHABLE;
}

std::vector<tla_loweringt::brancht> tla_loweringt::eval_action_case_strict(
  const tla_nodet &node,
  const env_ptrt &env,
  const brancht &in)
{
  // The CASE is the choice among the truth values of the arms whose
  // guards are true (Specifying Systems, section 16.1.4).  When they
  // differ, the choice between FALSE and TRUE decides: the CASE is the
  // disjunction of these arms if TRUE is chosen, and their conjunction
  // otherwise.
  std::vector<exprt> guards;
  std::vector<const tla_nodet *> arms;
  const tla_nodet *other = nullptr;
  for(const auto &arm : node.operands)
  {
    if(arm.kind == kindt::CASE_OTHER)
    {
      other = &arm.operands[0];
      break;
    }
    brancht copy = in;
    auto *saved = current_branch;
    current_branch = &copy;
    path.push_back(in.guard);
    guards.push_back(eval_bool(arm.operands[0], env));
    path.pop_back();
    current_branch = saved;
    arms.push_back(&arm.operands[1]);
  }

  exprt::operandst not_guards;
  for(const auto &g : guards)
    not_guards.push_back(mk_not(g));
  const exprt none = mk_conjunction(not_guards);

  std::vector<brancht> branches;
  const std::size_t n = arms.size();

  if(n > max_strict_candidates)
  {
    std::vector<exprt> two;
    for(std::size_t i = 0; i < n; i++)
      for(std::size_t j = i + 1; j < n; j++)
        two.push_back(mk_and(guards[i], guards[j]));
    path.push_back(in.guard);
    add_limit(
      mk_disjunction(two),
      node,
      "CASE with more than " + std::to_string(max_strict_candidates) +
        " arms that may apply together with --tla-strict");
    path.pop_back();
    // the first arm whose guard is true
    exprt earlier = true_exprt{};
    for(std::size_t i = 0; i < n; i++)
    {
      for(auto &b : guard_branch(mk_and(earlier, guards[i]), in))
        for(auto &x : eval_action(*arms[i], env, b))
          branches.push_back(std::move(x));
      earlier = mk_and(earlier, mk_not(guards[i]));
    }
  }
  else
  {
    for(std::size_t set = 1; set < (std::size_t(1) << n); set++)
    {
      exprt::operandst conjuncts;
      std::vector<std::size_t> members;
      for(std::size_t i = 0; i < n; i++)
        if(set & (std::size_t(1) << i))
        {
          conjuncts.push_back(guards[i]);
          members.push_back(i);
        }
        else
          conjuncts.push_back(mk_not(guards[i]));
      for(auto &b : guard_branch(mk_conjunction(conjuncts), in))
      {
        if(members.size() == 1)
        {
          for(auto &x : eval_action(*arms[members.front()], env, b))
            branches.push_back(std::move(x));
          continue;
        }
        const exprt c =
          choose_among({make_bool(false), make_bool(true)}, node)->expr;
        // TRUE is chosen: the disjunction
        for(auto &t : guard_branch(c, b))
          for(auto i : members)
            for(auto &x : eval_action(*arms[i], env, t))
              branches.push_back(std::move(x));
        // FALSE is chosen: the conjunction
        for(auto &f : guard_branch(mk_not(c), b))
        {
          std::vector<brancht> all{f};
          for(auto i : members)
          {
            std::vector<brancht> next;
            for(const auto &x : all)
              for(auto &y : eval_action(*arms[i], env, x))
                next.push_back(std::move(y));
            all = std::move(next);
          }
          for(auto &x : all)
            branches.push_back(std::move(x));
        }
      }
    }
  }

  if(other != nullptr)
  {
    for(auto &b : guard_branch(none, in))
      for(auto &x : eval_action(*other, env, b))
        branches.push_back(std::move(x));
  }
  else
  {
    path.push_back(in.guard);
    add_error(none, node, "no CASE arm applies");
    path.pop_back();
  }

  return branches;
}

exprt tla_loweringt::enabled(const tla_nodet &action, const env_ptrt &env)
{
  auto saved = save_context();
  mode = modet::ACTION;
  prime_depth = 0;
  current_branch = nullptr;
  std::vector<brancht> branches;
  try
  {
    branches = eval_action(action, env, brancht{});
  }
  catch(...)
  {
    restore_context(saved);
    throw;
  }
  restore_context(saved);
  std::vector<exprt> guards;
  for(const auto &b : branches)
    guards.push_back(b.guard);
  return mk_disjunction(guards);
}

exprt tla_loweringt::enabled_angle(
  const tla_nodet &action,
  const tla_nodet &subscript,
  const env_ptrt &env)
{
  auto saved = save_context();
  mode = modet::ACTION;
  prime_depth = 0;
  current_branch = nullptr;
  std::vector<exprt> guards;
  try
  {
    auto branches = eval_action(action, env, brancht{});
    std::vector<std::string> vars;
    std::vector<std::pair<const tla_nodet *, env_ptrt>> other;
    subscript_variables(subscript, env, vars, other, 0);
    for(auto &b : branches)
    {
      // a variable that the action does not assign can change
      bool free = false;
      std::vector<exprt> same;
      for(const auto &v : vars)
      {
        auto it = b.bindings.find(v);
        if(it == b.bindings.end())
          free = true;
        else
          same.push_back(equal(it->second, current_value(v), subscript));
      }
      for(const auto &o : other)
      {
        current_branch = &b;
        path = {b.guard};
        auto now = eval(*o.first, o.second);
        prime_depth++;
        auto later = eval(*o.first, o.second);
        prime_depth--;
        same.push_back(equal(later, now, *o.first));
      }
      if(free)
        guards.push_back(b.guard);
      else
        guards.push_back(mk_and(b.guard, mk_not(mk_conjunction(same))));
    }
  }
  catch(...)
  {
    restore_context(saved);
    throw;
  }
  restore_context(saved);
  return mk_disjunction(guards);
}

bool tla_loweringt::repr_size_at_most(
  const tla_value_ptrt &set,
  std::size_t limit)
{
  // a cheap upper bound on the size of a lazy set
  if(set->kind != tla_valuet::kindt::LAZY_SET)
    return set->kind == tla_valuet::kindt::SET && set->elements.size() <= limit;
  using lazyt = tla_valuet::lazyt;
  switch(set->lazy)
  {
  case lazyt::NAT:
  case lazyt::INT:
  case lazyt::STRING:
    return false;
  case lazyt::RANGE:
    return set->args[1]->hi - set->args[0]->lo < limit;
  case lazyt::DIFF:
  case lazyt::FILTER:
    return repr_size_at_most(set->args[0], limit);
  case lazyt::SUBSET:
  {
    if(!repr_size_at_most(set->args[0], 20))
      return false;
    auto n = set->args[0]->kind == tla_valuet::kindt::SET
               ? set->args[0]->elements.size()
               : std::size_t(20);
    return (std::size_t(1) << n) <= limit;
  }
  case lazyt::FUNSET:
  case lazyt::RECSET:
  case lazyt::PRODUCT:
  {
    // enumerating checks the limit precisely; allow it if the
    // components are small
    for(const auto &a : set->args)
      if(!repr_size_at_most(a, limit))
        return false;
    return true;
  }
  }
  return false;
}
