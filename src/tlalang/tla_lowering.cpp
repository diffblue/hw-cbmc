/*******************************************************************\

Module: TLA+ to Transition System

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ to Transition System
///
/// The behaviours of Init /\ [][Next]_vars are encoded as
///
///   INIT  == Init
///   TRANS == (Constraint /\ Next) \/ UNCHANGED vars
///
/// so that the transition relation is left-total, as the engines
/// require.  Deadlock is checked as the invariant `deadlock', which says
/// that some branch of Next is enabled, unless CHECK_DEADLOCK is FALSE.
/// Evaluation errors (TLC errors) are checked by the invariant
/// `well_defined'.  See doc/tla-subset.md.

#include "tla_lowering.h"
#include "tla_lowering_class.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/mathematical_expr.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/transition_system.h>
#include <temporal-logic/ltl.h>
#include <temporal-logic/temporal_logic.h>
#include <trans-word-level/next_symbol.h>
#include <verilog/verilog_types.h>

#include "tla_language.h"
#include "tla_parser.h"

#include <algorithm>
#include <cmath>

using kindt = tla_nodet::kindt;

// ---------------------------------------------------------------------
// representations of state variables

std::size_t
tla_loweringt::int_bits(const mp_integer &lo, const mp_integer &hi) const
{
  for(std::size_t w = 1; w < options.int_width; w++)
  {
    auto min = -power(2, w - 1), max = power(2, w - 1) - 1;
    if(lo >= min && hi <= max)
      return w;
  }
  return options.int_width;
}

std::string tla_loweringt::key_text(const tla_valuet &v) const
{
  if(auto c = atom_constant(v))
  {
    auto t = atom_text(*c);
    if(!t.empty() && t[0] == '"')
      return t.substr(1, t.size() - 2);
    return t;
  }
  if(v.kind == tla_valuet::kindt::FUN)
  {
    // tuples and records
    std::string r = "<<";
    for(std::size_t i = 0; i < v.values.size(); i++)
    {
      if(i != 0)
        r += ",";
      r += key_text(*v.values[i]);
    }
    return r + ">>";
  }
  if(v.kind == tla_valuet::kindt::SET)
  {
    std::string r = "{";
    for(std::size_t i = 0; i < v.elements.size(); i++)
    {
      if(i != 0)
        r += ",";
      r += key_text(*v.elements[i].second);
    }
    return r + "}";
  }
  return to_string(v);
}

void tla_loweringt::components(
  const tla_reprt &repr,
  const std::string &suffix,
  std::vector<componentt> &out) const
{
  switch(repr.kind)
  {
  case tla_reprt::kindt::BOOL:
    out.push_back({suffix, bool_typet{}});
    break;
  case tla_reprt::kindt::INT:
    out.push_back({suffix, signedbv_typet{int_bits(repr.lo, repr.hi)}});
    break;
  case tla_reprt::kindt::ATOM:
    out.push_back({suffix, atom_type()});
    break;
  case tla_reprt::kindt::SET:
    for(const auto &u : repr.universe)
      out.push_back({suffix + "{" + key_text(*u) + "}", bool_typet{}});
    break;
  case tla_reprt::kindt::FUN:
    for(std::size_t i = 0; i < repr.keys.size(); i++)
      components(
        repr.ranges[i], suffix + "[" + key_text(*repr.keys[i]) + "]", out);
    break;
  }
}

tla_value_ptrt tla_loweringt::make_state_value(
  const tla_reprt &repr,
  const std::string &identifier,
  bool next,
  bool assume_range) const
{
  auto sym = [next](const std::string &id, const typet &type) -> exprt
  {
    if(next)
      return next_symbol_exprt{id, type};
    return symbol_exprt{id, type};
  };

  switch(repr.kind)
  {
  case tla_reprt::kindt::BOOL:
    return make_bool(sym(identifier, bool_typet{}));
  case tla_reprt::kindt::INT:
  {
    auto width = int_bits(repr.lo, repr.hi);
    auto s = sym(identifier, signedbv_typet{width});
    if(assume_range)
      return make_int(
        typecast_exprt::conditional_cast(s, int_type()), repr.lo, repr.hi);
    return make_int(
      typecast_exprt::conditional_cast(s, int_type()),
      -power(2, width - 1),
      power(2, width - 1) - 1);
  }
  case tla_reprt::kindt::ATOM:
    return make_atom(sym(identifier, atom_type()), repr.atoms);
  case tla_reprt::kindt::SET:
  {
    std::vector<std::pair<exprt, tla_value_ptrt>> elements;
    for(const auto &u : repr.universe)
      elements.emplace_back(
        sym(identifier + "{" + key_text(*u) + "}", bool_typet{}), u);
    auto v = std::make_shared<tla_valuet>(tla_valuet::kindt::SET);
    v->elements = std::move(elements);
    return v;
  }
  case tla_reprt::kindt::FUN:
  {
    std::vector<tla_value_ptrt> values;
    for(std::size_t i = 0; i < repr.keys.size(); i++)
      values.push_back(make_state_value(
        repr.ranges[i],
        identifier + "[" + key_text(*repr.keys[i]) + "]",
        next,
        assume_range));
    return make_fun(repr.keys, values);
  }
  }
  UNREACHABLE;
}

std::string tla_loweringt::repr_text(const tla_reprt &repr) const
{
  switch(repr.kind)
  {
  case tla_reprt::kindt::BOOL:
    return "BOOLEAN";
  case tla_reprt::kindt::INT:
    return integer2string(repr.lo) + ".." + integer2string(repr.hi);
  case tla_reprt::kindt::ATOM:
  {
    std::string r = "{";
    for(std::size_t i = 0; i < repr.atoms.size(); i++)
      r += (i == 0 ? "" : ", ") + atom_text(repr.atoms[i]);
    return r + "}";
  }
  case tla_reprt::kindt::SET:
  {
    std::string r = "SUBSET {";
    for(std::size_t i = 0; i < repr.universe.size(); i++)
      r += (i == 0 ? "" : ", ") + to_string(*repr.universe[i]);
    return r + "}";
  }
  case tla_reprt::kindt::FUN:
  {
    std::string r = "[";
    for(std::size_t i = 0; i < repr.keys.size(); i++)
      r += (i == 0 ? "" : ", ") + to_string(*repr.keys[i]) + " :> " +
           repr_text(repr.ranges[i]);
    return r + "]";
  }
  }
  return "?";
}

std::optional<tla_reprt>
tla_loweringt::join(const tla_reprt &a, const tla_reprt &b)
{
  if(
    options.int_atoms &&
    ((a.kind == tla_reprt::kindt::ATOM && b.kind == tla_reprt::kindt::INT) ||
     (a.kind == tla_reprt::kindt::INT && b.kind == tla_reprt::kindt::ATOM)))
  {
    // the integers of the range become atoms
    const auto &atoms = a.kind == tla_reprt::kindt::ATOM ? a : b;
    const auto &range = a.kind == tla_reprt::kindt::INT ? a : b;
    if(range.hi - range.lo > 1024)
      return {};
    tla_reprt r = atoms;
    for(mp_integer i = range.lo; i <= range.hi; ++i)
    {
      auto it = atom_numbers.find(integer2string(i));
      if(it == atom_numbers.end())
        return {};
      if(std::find(r.atoms.begin(), r.atoms.end(), it->second) == r.atoms.end())
        r.atoms.push_back(it->second);
    }
    std::sort(r.atoms.begin(), r.atoms.end());
    return r;
  }

  if(a.kind != b.kind)
  {
    // an empty set has no element type
    return {};
  }

  tla_reprt r = a;
  switch(a.kind)
  {
  case tla_reprt::kindt::BOOL:
    return r;
  case tla_reprt::kindt::INT:
    r.lo = std::min(a.lo, b.lo);
    r.hi = std::max(a.hi, b.hi);
    return r;
  case tla_reprt::kindt::ATOM:
    for(auto x : b.atoms)
      if(std::find(r.atoms.begin(), r.atoms.end(), x) == r.atoms.end())
        r.atoms.push_back(x);
    std::sort(r.atoms.begin(), r.atoms.end());
    return r;
  case tla_reprt::kindt::SET:
  {
    for(const auto &u : b.universe)
      if(!find_key(r.universe, *u).has_value())
        r.universe.push_back(u);
    std::stable_sort(
      r.universe.begin(),
      r.universe.end(),
      [this](const tla_value_ptrt &x, const tla_value_ptrt &y)
      { return compare(*x, *y) < 0; });
    return r;
  }
  case tla_reprt::kindt::FUN:
  {
    if(a.keys.size() != b.keys.size())
      return {};
    for(std::size_t i = 0; i < a.keys.size(); i++)
    {
      if(compare(*a.keys[i], *b.keys[i]) != 0)
        return {};
      auto j = join(a.ranges[i], b.ranges[i]);
      if(!j.has_value())
        return {};
      r.ranges[i] = *j;
    }
    return r;
  }
  }
  return {};
}

void tla_loweringt::widen(tla_reprt &r) const
{
  switch(r.kind)
  {
  case tla_reprt::kindt::BOOL:
    break;
  case tla_reprt::kindt::INT:
    r.lo = int_min();
    r.hi = int_max();
    break;
  case tla_reprt::kindt::ATOM:
    r.atoms.clear();
    for(std::size_t i = 0; i < atom_names.size(); i++)
      r.atoms.push_back(i);
    break;
  case tla_reprt::kindt::SET:
  {
    bool atoms = !r.universe.empty();
    for(const auto &u : r.universe)
      if(u->kind != tla_valuet::kindt::ATOM)
        atoms = false;
    if(atoms)
    {
      r.universe.clear();
      for(std::size_t i = 0; i < atom_names.size(); i++)
        r.universe.push_back(make_atom(i));
    }
    break;
  }
  case tla_reprt::kindt::FUN:
    for(auto &x : r.ranges)
      widen(x);
    break;
  }
}

std::optional<tla_reprt> tla_loweringt::repr_of_value(const tla_valuet &v)
{
  tla_reprt r;
  switch(v.kind)
  {
  case tla_valuet::kindt::BOOL:
    r.kind = tla_reprt::kindt::BOOL;
    return r;
  case tla_valuet::kindt::INT:
    r.kind = tla_reprt::kindt::INT;
    r.lo = v.lo;
    r.hi = v.hi;
    return r;
  case tla_valuet::kindt::ATOM:
    r.kind = tla_reprt::kindt::ATOM;
    if(auto c = atom_constant(v))
      r.atoms.push_back(*c);
    else if(!v.atoms.empty())
      r.atoms = v.atoms;
    else
      for(std::size_t i = 0; i < atom_names.size(); i++)
        r.atoms.push_back(i);
    return r;
  case tla_valuet::kindt::SET:
  {
    r.kind = tla_reprt::kindt::SET;
    for(const auto &e : v.elements)
    {
      if(is_false(e.first))
        continue;
      if(is_constant(*e.second))
      {
        if(!find_key(r.universe, *e.second).has_value())
          r.universe.push_back(e.second);
      }
      else
      {
        // symbolic elements: all values of their representation
        auto er = repr_of_value(*e.second);
        if(!er.has_value())
          return {};
        auto values = enumerate_repr(*er, 4096);
        if(!values.has_value())
          return {};
        for(const auto &x : *values)
          if(!find_key(r.universe, *x).has_value())
            r.universe.push_back(x);
        if(r.universe.size() > 4096)
          return {};
      }
    }
    std::stable_sort(
      r.universe.begin(),
      r.universe.end(),
      [this](const tla_value_ptrt &x, const tla_value_ptrt &y)
      { return compare(*x, *y) < 0; });
    return r;
  }
  case tla_valuet::kindt::FUN:
  {
    r.kind = tla_reprt::kindt::FUN;
    r.keys = v.keys;
    for(const auto &x : v.values)
    {
      auto sub = repr_of_value(*x);
      if(!sub.has_value())
        return {};
      r.ranges.push_back(*sub);
    }
    return r;
  }
  case tla_valuet::kindt::LAZY_SET:
    return {};
  }
  return {};
}

std::optional<tla_reprt>
tla_loweringt::repr_of_set(const tla_value_ptrt &s, const tla_nodet &node)
{
  tla_reprt r;

  if(s->kind == tla_valuet::kindt::SET)
  {
    std::optional<tla_reprt> result;
    for(const auto &e : s->elements)
    {
      std::optional<tla_reprt> x;
      if(e.second->kind == tla_valuet::kindt::LAZY_SET)
      {
        // a set of sets, e.g., {1..2, 3..4}
        if(!is_constant(*e.second))
          return {};
        x = repr_of_value(*enumerate(e.second, node));
      }
      else
        x = repr_of_value(*e.second);
      if(!x.has_value())
        return {};
      if(!result.has_value())
        result = x;
      else
      {
        result = join(*result, *x);
        if(!result.has_value())
          return {};
      }
    }
    return result;
  }

  if(s->kind != tla_valuet::kindt::LAZY_SET)
    return {};

  switch(s->lazy)
  {
  case tla_valuet::lazyt::DIFF:
  case tla_valuet::lazyt::FILTER:
    return repr_of_set(s->args[0], node);
  case tla_valuet::lazyt::NAT:
    r.kind = tla_reprt::kindt::INT;
    r.lo = 0;
    r.hi = int_max();
    return r;
  case tla_valuet::lazyt::INT:
    r.kind = tla_reprt::kindt::INT;
    r.lo = int_min();
    r.hi = int_max();
    return r;
  case tla_valuet::lazyt::STRING:
    r.kind = tla_reprt::kindt::ATOM;
    for(std::size_t i = 0; i < atom_names.size(); i++)
      if(is_string_atom(i))
        r.atoms.push_back(i);
    return r;
  case tla_valuet::lazyt::RANGE:
    r.kind = tla_reprt::kindt::INT;
    r.lo = s->args[0]->lo;
    r.hi = s->args[1]->hi;
    if(r.hi < r.lo)
      return {};
    return r;
  case tla_valuet::lazyt::FUNSET:
  {
    auto d = enumerate(s->args[0], node);
    auto range = repr_of_set(s->args[1], node);
    if(!range.has_value())
      return {};
    r.kind = tla_reprt::kindt::FUN;
    std::vector<tla_value_ptrt> keys;
    for(const auto &e : d->elements)
    {
      if(!is_true(e.first) || !is_constant(*e.second))
        return {};
      keys.push_back(e.second);
    }
    // sorted, as the keys of function values
    auto f = make_fun(keys, keys);
    r.keys = f->keys;
    r.ranges.assign(r.keys.size(), *range);
    return r;
  }
  case tla_valuet::lazyt::RECSET:
  case tla_valuet::lazyt::PRODUCT:
  {
    r.kind = tla_reprt::kindt::FUN;
    for(std::size_t i = 0; i < s->args.size(); i++)
    {
      auto sub = repr_of_set(s->args[i], node);
      if(!sub.has_value())
        return {};
      r.ranges.push_back(*sub);
      if(s->lazy == tla_valuet::lazyt::RECSET)
        r.keys.push_back(s->keys[i]);
      else
        r.keys.push_back(
          make_int(from_integer(i + 1, int_type()), i + 1, i + 1));
    }
    return r;
  }
  case tla_valuet::lazyt::SUBSET:
  {
    auto base = enumerate(s->args[0], node);
    r.kind = tla_reprt::kindt::SET;
    for(const auto &e : base->elements)
    {
      if(!is_constant(*e.second))
        return {};
      if(!is_false(e.first) && !find_key(r.universe, *e.second).has_value())
        r.universe.push_back(e.second);
    }
    if(r.universe.size() > 4096)
      unsupported(
        node, "set-valued variable over a universe that is too large");
    return r;
  }
  }

  return {};
}

exprt tla_loweringt::in_repr(
  const tla_reprt &repr,
  const tla_value_ptrt &v,
  const tla_nodet &node)
{
  switch(repr.kind)
  {
  case tla_reprt::kindt::BOOL:
    return v->kind == tla_valuet::kindt::BOOL ? exprt{true_exprt{}}
                                              : exprt{false_exprt{}};
  case tla_reprt::kindt::INT:
  {
    if(v->kind != tla_valuet::kindt::INT)
      return false_exprt{};
    exprt c1 = v->lo >= repr.lo
                 ? exprt{true_exprt{}}
                 : exprt{binary_relation_exprt{
                     v->expr, ID_ge, from_integer(repr.lo, int_type())}};
    exprt c2 = v->hi <= repr.hi
                 ? exprt{true_exprt{}}
                 : exprt{binary_relation_exprt{
                     v->expr, ID_le, from_integer(repr.hi, int_type())}};
    if(v->hi < repr.lo || v->lo > repr.hi)
      return false_exprt{};
    return mk_and(c1, c2);
  }
  case tla_reprt::kindt::ATOM:
  {
    if(options.int_atoms && v->kind == tla_valuet::kindt::INT)
      return in_repr(
        repr, make_atom(int_to_atom(*v, node), int_atoms(*v, node)), node);
    if(v->kind != tla_valuet::kindt::ATOM)
      return false_exprt{};
    if(auto c = atom_constant(*v))
      return std::find(repr.atoms.begin(), repr.atoms.end(), *c) !=
                 repr.atoms.end()
               ? exprt{true_exprt{}}
               : exprt{false_exprt{}};
    if(repr.atoms.size() == atom_names.size())
    {
      if((std::size_t(1) << atom_width) == atom_names.size())
        return true_exprt{};
      return binary_relation_exprt{
        v->expr, ID_lt, from_integer(atom_names.size(), atom_type())};
    }
    std::vector<exprt> d;
    for(auto a : repr.atoms)
      d.push_back(mk_equal(v->expr, from_integer(a, atom_type())));
    return mk_disjunction(d);
  }
  case tla_reprt::kindt::SET:
  {
    if(!v->is_set())
      return false_exprt{};
    std::vector<std::pair<exprt, tla_value_ptrt>> u;
    for(const auto &x : repr.universe)
      u.emplace_back(true_exprt{}, x);
    return subseteq(v, make_set(std::move(u)), node);
  }
  case tla_reprt::kindt::FUN:
  {
    if(v->kind != tla_valuet::kindt::FUN || v->keys.size() != repr.keys.size())
      return false_exprt{};
    std::vector<exprt> c;
    for(std::size_t i = 0; i < repr.keys.size(); i++)
    {
      if(compare(*v->keys[i], *repr.keys[i]) != 0)
        return false_exprt{};
      c.push_back(in_repr(repr.ranges[i], v->values[i], node));
    }
    return mk_conjunction(c);
  }
  }
  UNREACHABLE;
}

exprt tla_loweringt::in_domain(
  const std::string &var,
  const tla_value_ptrt &v,
  const tla_nodet &node)
{
  auto d = domains.find(var);
  if(d != domains.end())
    return mk_and(member(v, d->second, node), in_repr(reprs.at(var), v, node));
  return in_repr(reprs.at(var), v, node);
}

exprt tla_loweringt::state_equal(
  const tla_reprt &repr,
  const tla_value_ptrt &state,
  const tla_value_ptrt &v,
  const tla_nodet &node)
{
  switch(repr.kind)
  {
  case tla_reprt::kindt::BOOL:
  case tla_reprt::kindt::INT:
  case tla_reprt::kindt::ATOM:
    if(
      options.int_atoms && state->kind == tla_valuet::kindt::ATOM &&
      v->kind == tla_valuet::kindt::INT)
      return mk_equal(state->expr, int_to_atom(*v, node));
    if(v->kind != state->kind)
      return false_exprt{};
    if(repr.kind == tla_reprt::kindt::INT)
    {
      // compare at the width of the state symbol
      const exprt &s = state->expr.id() == ID_typecast
                         ? to_typecast_expr(state->expr).op()
                         : state->expr;
      return mk_equal(s, typecast_exprt::conditional_cast(v->expr, s.type()));
    }
    return mk_equal(state->expr, v->expr);
  case tla_reprt::kindt::SET:
  {
    std::vector<exprt> c;
    for(const auto &e : state->elements)
      c.push_back(mk_equal(e.first, member(e.second, v, node)));
    return mk_conjunction(c);
  }
  case tla_reprt::kindt::FUN:
  {
    if(v->kind != tla_valuet::kindt::FUN)
      return false_exprt{};
    std::vector<exprt> c;
    for(std::size_t i = 0; i < repr.keys.size(); i++)
    {
      auto k = find_key(v->keys, *repr.keys[i]);
      if(!k.has_value())
        return false_exprt{};
      c.push_back(
        state_equal(repr.ranges[i], state->values[i], v->values[*k], node));
    }
    return mk_conjunction(c);
  }
  }
  UNREACHABLE;
}

// ---------------------------------------------------------------------
// setup

std::string tla_loweringt::var_identifier(const std::string &name) const
{
  return module_identifier + "::var::" + name;
}

void tla_loweringt::add_state_symbol(
  const std::string &identifier,
  const std::string &pretty,
  const typet &type)
{
  symbolt symbol{identifier, type, "TLA"};
  symbol.base_name = pretty;
  symbol.pretty_name = pretty;
  symbol.module = module_identifier;
  symbol.is_state_var = true;
  symbol.is_input = false;
  symbol.value = nil_exprt{};
  symbol_table.add(symbol);
}

namespace
{
/// the names that a module and the modules it extends or instantiates
/// without WITH declare and define
struct level_contextt
{
  std::set<std::string> variables;
  std::map<std::string, const tla_definitiont *> definitions;
  std::map<const tla_definitiont *, bool> cache;
};

level_contextt
level_context(const std::vector<tla_modulet> &modules, const std::string &name)
{
  level_contextt result;
  std::set<std::string> visited;
  std::vector<std::string> todo{name};
  while(!todo.empty())
  {
    auto n = todo.back();
    todo.pop_back();
    if(!visited.insert(n).second)
      continue;
    for(const auto &m : modules)
      if(m.name == n)
      {
        for(const auto &v : m.variables)
          result.variables.insert(v.name);
        for(const auto &d : m.definitions)
          result.definitions.emplace(d.name, &d);
        for(const auto &e : m.extends)
          todo.push_back(e);
        for(const auto &i : m.instances)
          if(i.substitutions.empty())
            todo.push_back(i.module);
      }
  }
  return result;
}

/// syntactic level check: no variables and no nonconstant operators,
/// also not in the definitions that are used
bool constant_level(
  const tla_nodet &node,
  level_contextt &context,
  unsigned depth)
{
  using kindt = tla_nodet::kindt;
  if(depth > 200)
    return false;
  switch(node.kind)
  {
  case kindt::POSTFIX:
  case kindt::ACTION_BOX:
  case kindt::ACTION_ANGLE:
  case kindt::FAIRNESS:
    return false;
  case kindt::PREFIX:
    if(
      node.text == "ENABLED" || node.text == "UNCHANGED" || node.text == "[]" ||
      node.text == "<>")
      return false;
    break;
  case kindt::INFIX:
    if(node.text == "~>" || node.text == "-+->" || node.text == "\\cdot")
      return false;
    break;
  case kindt::IDENT:
  {
    if(context.variables.count(node.text))
      return false;
    auto d = context.definitions.find(node.text);
    if(d != context.definitions.end())
    {
      auto c = context.cache.find(d->second);
      if(c == context.cache.end())
      {
        context.cache[d->second] = true; // breaks cycles
        bool result = true;
        for(const auto &b : d->second->body)
          result = result && constant_level(b, context, depth + 1);
        c = context.cache.insert_or_assign(d->second, result).first;
      }
      if(!c->second)
        return false;
    }
    break;
  }
  case kindt::LET:
    for(const auto &d : node.definitions)
      for(const auto &b : d.body)
        if(!constant_level(b, context, depth + 1))
          return false;
    break;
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
  case kindt::QUANT:
  case kindt::CHOOSE:
  case kindt::FUN_APPLY:
  case kindt::FIELD_ACCESS:
  case kindt::INSTANCE_REF:
  case kindt::LAMBDA:
    break;
  }
  for(const auto &op : node.operands)
    if(!constant_level(op, context, depth + 1))
      return false;
  return true;
}
} // namespace

void tla_loweringt::check_instance_levels()
{
  // Specifying Systems, section 17.5.5: if the instantiated module is
  // not a constant module, a CONSTANT must be substituted by a
  // constant-level expression; substituting a variable for a constant
  // does not preserve validity (section 17.8)
  for(const auto &m : modules)
  {
    auto context = level_context(modules, m.name);

    auto check = [&](
                   const std::string &target,
                   const std::vector<std::pair<std::string, tla_nodet>> &with,
                   unsigned line,
                   unsigned column)
    {
      auto n = level_context(modules, target);
      bool constant_module = n.variables.empty();
      for(const auto &d : n.definitions)
        if(constant_module)
          constant_module = constant_level(
            tla_nodet{kindt::IDENT, d.first, d.second->line, d.second->column},
            n,
            0);
      if(constant_module)
        return;
      std::set<std::string> constants;
      std::vector<std::string> todo{target};
      std::set<std::string> visited;
      while(!todo.empty())
      {
        auto t = todo.back();
        todo.pop_back();
        if(!visited.insert(t).second)
          continue;
        for(const auto &x : modules)
          if(x.name == t)
          {
            for(const auto &c : x.constants)
              constants.insert(c.name);
            for(const auto &e : x.extends)
              todo.push_back(e);
            for(const auto &i : x.instances)
              if(i.substitutions.empty())
                todo.push_back(i.module);
          }
      }
      for(const auto &c : constants)
      {
        const tla_nodet *e = nullptr;
        for(const auto &w : with)
          if(w.first == c)
            e = &w.second;
        // without WITH, the symbol of the same name
        tla_nodet same{kindt::IDENT, c, line, column};
        if(!constant_level(e != nullptr ? *e : same, context, 0))
        {
          file_stack.push_back(m.file);
          error(
            e != nullptr ? *e : same,
            "level error in INSTANCE of " + target + ": the constant " + c +
              " is substituted by an expression that is not constant, "
              "and " +
              target + " is not a constant module");
        }
      }
    };

    for(const auto &n : m.named_instances)
      check(n.instance_module, n.instance_substitutions, n.line, n.column);
    for(const auto &i : m.instances)
      check(i.module, i.substitutions, i.line, i.column);
  }
}

void tla_loweringt::setup_globals()
{
  const auto &root = modules.front();
  module_identifier = "tla::" + root.name;

  merged_modules = tla_merged_modules(modules);

  check_instance_levels();

  instance_definitions = tla_instantiate(
    modules,
    merged_modules,
    [this](const tla_nodet &n, const std::string &file, const std::string &what)
    {
      file_stack.push_back(file);
      unsupported(n, what);
    });

  for(const auto &i : instance_definitions)
  {
    auto r =
      definitions.insert({i.first.name, global_deft{&i.first, i.second}});
    if(!r.second)
    {
      file_stack.push_back(i.second);
      tla_nodet n{kindt::IDENT, i.first.name, i.first.line, i.first.column};
      error(n, "multiple definitions of " + i.first.name);
    }
    collect_atoms(i.first);
  }

  for(const auto &m : modules)
  {
    if(merged_modules.count(m.name) == 0)
      continue;

    for(const auto &e : m.extends)
      extended_modules.insert(e);

    for(const auto &d : m.definitions)
    {
      auto r = definitions.insert({d.name, global_deft{&d, m.file}});
      if(!r.second && r.first->second.def != &d)
      {
        file_stack.push_back(m.file);
        tla_nodet n{kindt::IDENT, d.name, d.line, d.column};
        error(n, "multiple definitions of " + d.name);
      }
    }

    // a named assumption is also a definition
    for(const auto &a : m.assumptions)
    {
      if(a.name.empty())
        continue;
      tla_definitiont d;
      d.name = a.name;
      d.body = a.expr;
      d.line = a.line;
      d.column = a.column;
      assumption_definitions.push_back(std::move(d));
      const auto &def = assumption_definitions.back();
      if(!definitions.insert({def.name, global_deft{&def, m.file}}).second)
      {
        file_stack.push_back(m.file);
        tla_nodet n{kindt::IDENT, a.name, a.line, a.column};
        error(n, "multiple definitions of " + a.name);
      }
    }

    for(const auto &v : m.variables)
    {
      if(variable_set.insert(v.name).second)
      {
        variables.push_back(v.name);
        if(!v.type_annotation.empty())
        {
          variable_annotations[v.name] = v.type_annotation;
          annotation_files[v.name] = m.file;
          annotation_locations[v.name] = {v.line, v.column};
        }
      }
    }

    for(const auto &d : m.definitions)
      collect_atoms(d);
    for(const auto &a : m.assumptions)
      collect_atoms(a.expr.front());
  }

  // atoms from the configuration
  std::function<void(const tla_config_valuet &)> config_atoms =
    [&](const tla_config_valuet &v)
  {
    std::string name;
    if(v.kind == tla_config_valuet::kindt::INT && options.int_atoms)
      name = integer2string(string2integer(v.text));
    else if(v.kind == tla_config_valuet::kindt::STRING)
      name = '"' + v.text + '"';
    else if(v.kind == tla_config_valuet::kindt::MODEL_VALUE)
      name = v.text;
    for(const auto &e : v.elements)
      config_atoms(e);
    if(!name.empty() && atom_numbers.find(name) == atom_numbers.end())
    {
      atom_numbers[name] = atom_names.size();
      atom_names.push_back(name);
    }
  };

  for(const auto &c : config.constants)
    if(c.value.has_value())
      config_atoms(*c.value);

  atom_width = 1;
  while((std::size_t(1) << atom_width) < atom_names.size())
    atom_width++;
}

void tla_loweringt::setup_constants()
{
  std::set<std::string> declared;
  for(const auto &m : modules)
    if(merged_modules.count(m.name) != 0)
      for(const auto &c : m.constants)
        declared.insert(c.name);

  std::function<tla_value_ptrt(const tla_config_valuet &)> convert =
    [&](const tla_config_valuet &v) -> tla_value_ptrt
  {
    tla_nodet dummy{kindt::IDENT, "", 0, 0};
    switch(v.kind)
    {
    case tla_config_valuet::kindt::INT:
      return make_int(string2integer(v.text), dummy);
    case tla_config_valuet::kindt::STRING:
      return make_string(v.text);
    case tla_config_valuet::kindt::BOOL:
      return make_bool(v.text == "TRUE");
    case tla_config_valuet::kindt::MODEL_VALUE:
      return make_atom(atom_number(v.text));
    case tla_config_valuet::kindt::SET:
    {
      std::vector<std::pair<exprt, tla_value_ptrt>> elements;
      for(const auto &e : v.elements)
        elements.emplace_back(true_exprt{}, convert(e));
      return make_set(std::move(elements));
    }
    }
    UNREACHABLE;
  };

  file_stack.push_back(config.file);

  for(const auto &c : config.constants)
  {
    // built-in operators, such as Nat, can be overridden, too
    static const std::set<std::string> builtins = {
      "BOOLEAN",
      "STRING",
      "Nat",
      "Int",
      "Cardinality",
      "IsFiniteSet",
      "Print",
      "PrintT",
      "Assert"};
    if(
      !declared.count(c.name) && !definitions.count(c.name) &&
      !builtins.count(c.name))
      message.warning() << config.file << ": " << c.name
                        << " is neither a constant nor a definition"
                        << messaget::eom;

    if(c.value.has_value())
    {
      // this may also override a definition, e.g., NoVal = NoVal
      constants[c.name] = convert(*c.value);
    }
    else
    {
      if(!definitions.count(c.substitution))
        config_error(
          "substitution " + c.name + " <- " + c.substitution +
          ": no such definition");
      substitutions[c.name] = c.substitution;
      // an overridden definition is no longer constant-level-cached
      constant_cache.erase(c.name);
    }
  }

  file_stack.pop_back();
}

void tla_loweringt::check_assumptions()
{
  for(const auto &m : modules)
  {
    if(merged_modules.count(m.name) == 0)
      continue;

    for(const auto &a : m.assumptions)
    {
      // TLC does not check an AXIOM, which, as an ASSUME, is an
      // assumption of the module
      if(a.axiom && !options.strict)
        continue;
      file_stack.push_back(m.file);
      tla_nodet where{kindt::IDENT, a.name, a.line, a.column};
      mode = modet::CONSTANT;
      exprt v;
      try
      {
        v = eval_bool(a.expr.front(), nullptr);
      }
      catch(const not_constantt &)
      {
        unsupported(where, "ASSUME that is not constant");
      }
      if(!v.is_constant())
      {
        // with --tla-strict, a CHOOSE gives a value that depends on the
        // choice, which the assumption would constrain
        unsupported(
          where,
          options.strict ? "ASSUME that depends on a choice with --tla-strict"
                         : "ASSUME that is not constant");
      }
      if(is_false(v))
        error(
          where,
          "assumption " + (a.name.empty() ? std::string{} : a.name + " ") +
            "is false");
      file_stack.pop_back();
    }
  }
}

const tla_definitiont &
tla_loweringt::config_definition(const std::string &name, const char *what)
{
  auto d = definitions.find(name);
  if(d == definitions.end())
    config_error(std::string(what) + " " + name + " is not defined");
  if(!d->second.def->parameters.empty())
    config_error(std::string(what) + " " + name + " must not have parameters");
  return *d->second.def;
}

// ---------------------------------------------------------------------
// the specification

void tla_loweringt::split_spec(
  const tla_nodet &node,
  const env_ptrt &env,
  unsigned depth)
{
  if(depth > 100)
    unsupported(node, "specification nested too deeply");

  {
    auto i = info(node, env);
    if(!i.temporal && !i.action)
    {
      if(spec.init != nullptr)
        unsupported(
          node, "more than one initial predicate in the specification");
      spec.init = &node;
      spec.init_env = env;
      spec.init_file = current_file();
      return;
    }
  }

  if(
    (node.kind == kindt::INFIX || node.kind == kindt::BULLETS) &&
    node.text == "/\\")
  {
    for(const auto &op : node.operands)
      split_spec(op, env, depth + 1);
    return;
  }

  if(auto r = resolve_definition(node, env))
  {
    file_stack.push_back(r->file);
    split_spec(*r->node, r->env, depth + 1);
    file_stack.pop_back();
    return;
  }

  if(
    node.kind == kindt::PREFIX && node.text == "[]" &&
    node.operands[0].kind == kindt::ACTION_BOX)
  {
    if(spec.next != nullptr)
      unsupported(node, "more than one [][Next]_vars in the specification");
    spec.next = &node.operands[0].operands[0];
    spec.next_env = env;
    spec.next_file = current_file();
    spec.next_subscript = &node.operands[0].operands[1];
    return;
  }

  auto i = info(node, env);

  if(i.temporal)
  {
    spec.fairness.emplace_back(&node, env);
    spec.fairness_files.push_back(current_file());
    return;
  }

  if(i.action)
    unsupported(node, "action in the specification outside of [][...]_v");

  if(spec.init != nullptr)
    unsupported(node, "more than one initial predicate in the specification");
  spec.init = &node;
  spec.init_env = env;
  spec.init_file = current_file();
}

void tla_loweringt::find_spec()
{
  if(!config.specification.empty())
  {
    if(!config.init.empty() || !config.next.empty())
      config_error("SPECIFICATION together with INIT/NEXT");
    const auto &def = config_definition(config.specification, "SPECIFICATION");
    file_stack.push_back(definitions.at(def.name).file);
    split_spec(def.body_expr(), nullptr, 0);
    file_stack.pop_back();
    if(spec.init == nullptr)
      config_error("the specification has no initial predicate");
    if(spec.next == nullptr)
      config_error("the specification has no [][Next]_vars");
  }
  else
  {
    if(config.init.empty() || config.next.empty())
      config_error("the configuration needs SPECIFICATION or INIT and NEXT");
    const auto &init = config_definition(config.init, "INIT");
    const auto &next = config_definition(config.next, "NEXT");
    spec.init = &init.body_expr();
    spec.init_file = definitions.at(init.name).file;
    spec.next = &next.body_expr();
    spec.next_file = definitions.at(next.name).file;
  }

  if(spec.next_subscript != nullptr)
  {
    std::vector<std::string> vars;
    std::vector<std::pair<const tla_nodet *, env_ptrt>> other;
    file_stack.push_back(spec.next_file);
    subscript_variables(*spec.next_subscript, spec.next_env, vars, other, 0);
    // [Next]_v allows the steps that leave v unchanged, which may change
    // the variables that v does not determine; TLC ignores them (with a
    // warning), and ebmc rejects such a subscript
    std::set<std::string> covered(vars.begin(), vars.end());
    if(!other.empty())
      unsupported(
        *spec.next_subscript,
        "subscript of [][Next]_v that is not a tuple of variables");
    for(const auto &v : variables)
      if(!covered.count(v))
      {
        unsupported(
          *spec.next_subscript,
          "subscript of [][Next]_v without the variable " + v +
            " (it allows steps that change " + v + ")");
      }
    file_stack.pop_back();
  }
}

// ---------------------------------------------------------------------
// variable domains

void tla_loweringt::collect_type_conjuncts(
  const tla_nodet &node,
  const env_ptrt &env,
  unsigned depth,
  std::map<std::string, std::vector<const tla_nodet *>> &result,
  std::map<std::string, std::string> &files)
{
  if(depth > 50)
    return;

  if(
    (node.kind == kindt::INFIX || node.kind == kindt::BULLETS) &&
    node.text == "/\\")
  {
    for(const auto &op : node.operands)
      collect_type_conjuncts(op, env, depth + 1, result, files);
    return;
  }

  if(auto r = resolve_definition(node, env))
  {
    if(r->env == nullptr)
    {
      file_stack.push_back(r->file);
      collect_type_conjuncts(*r->node, r->env, depth + 1, result, files);
      file_stack.pop_back();
    }
    return;
  }

  if(
    node.kind == kindt::INFIX &&
    (node.text == "\\in" || node.text == "\\subseteq"))
  {
    if(auto v = unprimed_variable(node.operands[0], env))
    {
      result[*v].push_back(&node);
      files[*v + "#" + std::to_string(result[*v].size())] = current_file();
    }
  }
}

void tla_loweringt::type_invariants()
{
  // only the configured invariants: a definition that TLC does not
  // check must not restrict the values of a variable
  std::vector<std::string> candidates = config.invariants;

  std::map<std::string, std::vector<const tla_nodet *>> conjuncts;
  std::map<std::string, std::string> files;

  for(const auto &c : candidates)
  {
    auto d = definitions.find(c);
    if(d == definitions.end() || !d->second.def->parameters.empty())
      continue;
    std::map<std::string, std::size_t> before;
    for(const auto &[v, list] : conjuncts)
      before[v] = list.size();
    file_stack.push_back(d->second.file);
    collect_type_conjuncts(
      d->second.def->body_expr(), nullptr, 0, conjuncts, files);
    file_stack.pop_back();
    for(const auto &[v, list] : conjuncts)
      for(std::size_t k = before[v]; k < list.size(); k++)
        sources[v + "#" + std::to_string(k + 1)] = c;
  }

  // @type annotations that are constant set expressions take precedence
  for(const auto &[v, text] : variable_annotations)
  {
    auto saved = save_context();
    file_stack.push_back(annotation_files[v]);
    auto l = annotation_locations[v];
    std::optional<tla_reprt> r;
    tla_value_ptrt set;
    try
    {
      annotation_nodes.push_back(
        tla_parse_expression(text, annotation_files[v], l.first, l.second));
      mode = modet::CONSTANT;
      path.clear();
      set = eval(annotation_nodes.back(), nullptr);
      if(set->is_set())
        r = repr_of_set(set, annotation_nodes.back());
    }
    catch(const not_constantt &)
    {
    }
    catch(const ebmc_errort &)
    {
    }
    restore_context(saved);
    if(r.has_value() && !is_empty_domain(set, annotation_nodes.back()))
    {
      reprs[v] = *r;
      domains[v] = set;
    }
    else
      message.warning() << "@type annotation of " << v << " (" << text
                        << ") is not a constant set expression and is ignored"
                        << messaget::eom;
  }

  for(const auto &v : variables)
  {
    if(reprs.count(v))
      continue;
    auto it = conjuncts.find(v);
    if(it == conjuncts.end())
      continue;
    // TLC checks all of the configured invariants, so any of the
    // conjuncts may give the domain; take the smallest one
    std::optional<double> best_size;
    std::size_t index = 0;
    for(const auto *n : it->second)
    {
      index++;
      auto saved = save_context();
      file_stack.push_back(files[v + "#" + std::to_string(index)]);
      mode = modet::CONSTANT;
      path.clear();
      tla_value_ptrt set;
      std::optional<tla_reprt> r;
      try
      {
        set = eval(n->operands[1], nullptr);
        if(set->is_set())
        {
          if(n->text == "\\subseteq")
            set = make_lazy(tla_valuet::lazyt::SUBSET, {set});
          r = repr_of_set(set, *n);
        }
      }
      catch(const not_constantt &)
      {
      }
      catch(const ebmc_errort &e)
      {
        // unsupported in the type invariant; it is reported
        // when the invariant is checked
        domain_failures[v] = location(*n).as_string() + ": " + e.what();
      }
      restore_context(saved);
      if(!r.has_value() && !domain_failures.count(v))
      {
        domain_failures[v] =
          location(*n).as_string() + ": the set is not a constant";
      }
      if(r.has_value() && !is_empty_domain(set, *n))
      {
        double size = repr_bits(*r);
        if(best_size.has_value() && *best_size <= size)
          continue;
        best_size = size;
        reprs[v] = *r;
        domains[v] = set;
        domain_sources[v] = sources[v + "#" + std::to_string(index)];
      }
    }
  }
}

double tla_loweringt::repr_bits(const tla_reprt &r)
{
  // the logarithm of the number of values
  switch(r.kind)
  {
  case tla_reprt::kindt::BOOL:
    return 1;
  case tla_reprt::kindt::INT:
  {
    double bits = 0;
    for(mp_integer n = r.hi - r.lo; n > 0; n /= 2)
      bits++;
    return bits;
  }
  case tla_reprt::kindt::ATOM:
    return r.atoms.empty() ? 0 : std::log2(double(r.atoms.size()));
  case tla_reprt::kindt::SET:
    return double(r.universe.size());
  case tla_reprt::kindt::FUN:
  {
    double sum = 0;
    for(const auto &x : r.ranges)
      sum += repr_bits(x);
    return sum;
  }
  }
  UNREACHABLE;
}

bool tla_loweringt::is_empty_domain(
  const tla_value_ptrt &set,
  const tla_nodet &node)
{
  // an empty domain would make the state invariant (INVAR) false, and
  // all properties vacuously true
  auto saved = save_context();
  mode = modet::CONSTANT;
  path.clear();
  bool empty = false, known = false;
  try
  {
    auto e = enumerate(set, node);
    known = true;
    empty = e->elements.empty();
  }
  catch(const not_constantt &)
  {
  }
  catch(const ebmc_errort &)
  {
  }
  restore_context(saved);
  if(known)
    return empty;
  // too large to enumerate: only accept sets that are known non-empty
  using lazyt = tla_valuet::lazyt;
  if(set->kind == tla_valuet::kindt::LAZY_SET)
  {
    switch(set->lazy)
    {
    case lazyt::NAT:
    case lazyt::INT:
    case lazyt::STRING:
    case lazyt::SUBSET:
      return false;
    case lazyt::RANGE:
      return set->args[0]->hi > set->args[1]->lo;
    case lazyt::FUNSET:
    case lazyt::RECSET:
    case lazyt::PRODUCT:
    case lazyt::DIFF:
    case lazyt::FILTER:
      return true;
    }
  }
  return true;
}

bool tla_loweringt::has_large_int(const tla_reprt &r) const
{
  switch(r.kind)
  {
  case tla_reprt::kindt::BOOL:
  case tla_reprt::kindt::ATOM:
  case tla_reprt::kindt::SET:
    return false;
  case tla_reprt::kindt::INT:
    return r.hi - r.lo > 1024;
  case tla_reprt::kindt::FUN:
    for(const auto &x : r.ranges)
      if(has_large_int(x))
        return true;
    return false;
  }
  return false;
}

bool tla_loweringt::repr_equal(const tla_reprt &a, const tla_reprt &b) const
{
  if(a.kind != b.kind)
    return false;
  switch(a.kind)
  {
  case tla_reprt::kindt::BOOL:
    return true;
  case tla_reprt::kindt::INT:
    return a.lo == b.lo && a.hi == b.hi;
  case tla_reprt::kindt::ATOM:
    return a.atoms == b.atoms;
  case tla_reprt::kindt::SET:
    if(a.universe.size() != b.universe.size())
      return false;
    for(std::size_t i = 0; i < a.universe.size(); i++)
      if(compare(*a.universe[i], *b.universe[i]) != 0)
        return false;
    return true;
  case tla_reprt::kindt::FUN:
    if(a.keys.size() != b.keys.size())
      return false;
    for(std::size_t i = 0; i < a.keys.size(); i++)
      if(
        compare(*a.keys[i], *b.keys[i]) != 0 ||
        !repr_equal(a.ranges[i], b.ranges[i]))
        return false;
    return true;
  }
  return false;
}

std::optional<std::vector<tla_value_ptrt>>
tla_loweringt::enumerate_repr(const tla_reprt &r, std::size_t limit)
{
  std::vector<tla_value_ptrt> result;
  switch(r.kind)
  {
  case tla_reprt::kindt::BOOL:
    return std::vector<tla_value_ptrt>{make_bool(false), make_bool(true)};
  case tla_reprt::kindt::INT:
    if(r.hi - r.lo + 1 > limit)
      return {};
    for(mp_integer i = r.lo; i <= r.hi; i += 1)
      result.push_back(make_int(from_integer(i, int_type()), i, i));
    return result;
  case tla_reprt::kindt::ATOM:
    for(auto a : r.atoms)
      result.push_back(make_atom(a));
    return result;
  case tla_reprt::kindt::SET:
  {
    std::size_t n = r.universe.size();
    if(n > 16 || (std::size_t(1) << n) > limit)
      return {};
    for(std::size_t mask = 0; mask < (std::size_t(1) << n); mask++)
    {
      std::vector<std::pair<exprt, tla_value_ptrt>> elements;
      for(std::size_t i = 0; i < n; i++)
        if(mask & (std::size_t(1) << i))
          elements.emplace_back(true_exprt{}, r.universe[i]);
      result.push_back(make_set(std::move(elements)));
    }
    return result;
  }
  case tla_reprt::kindt::FUN:
  {
    std::vector<std::vector<tla_value_ptrt>> ranges;
    std::size_t count = 1;
    for(const auto &x : r.ranges)
    {
      auto e = enumerate_repr(x, limit);
      if(!e.has_value())
        return {};
      count *= e->size();
      if(count > limit)
        return {};
      ranges.push_back(std::move(*e));
    }
    if(count == 0)
      return result;
    std::vector<std::size_t> index(ranges.size(), 0);
    while(true)
    {
      std::vector<tla_value_ptrt> values;
      for(std::size_t i = 0; i < ranges.size(); i++)
        values.push_back(ranges[i][index[i]]);
      result.push_back(make_fun(r.keys, values));
      std::size_t i = 0;
      while(i < ranges.size())
      {
        if(++index[i] < ranges[i].size())
          break;
        index[i] = 0;
        i++;
      }
      if(i == ranges.size())
        break;
    }
    return result;
  }
  }
  return {};
}

void tla_loweringt::infer_shapes(const tla_nodet &init, const env_ptrt &env)
{
  // variables without a type invariant, and those whose type invariant
  // gives a large integer range, are refined using Init and Next
  std::vector<std::string> missing;
  for(const auto &v : variables)
    if(!reprs.count(v) || has_large_int(reprs.at(v)))
    {
      missing.push_back(v);
      refinable.insert(v);
    }

  if(missing.empty())
    return;

  mode = modet::SHAPE;
  prime_depth = 0;
  path.clear();
  file_stack.push_back(spec.init_file);
  auto branches = eval_action(init, env, brancht{});
  file_stack.pop_back();

  for(const auto &v : missing)
  {
    std::optional<tla_reprt> r;
    bool ok = true;
    for(const auto &b : branches)
    {
      auto it = b.bindings.find(v);
      if(it == b.bindings.end())
        continue;
      auto x = repr_of_value(*it->second);
      if(!x.has_value())
      {
        ok = false;
        break;
      }
      if(!r.has_value())
        r = x;
      else
      {
        r = join(*r, *x);
        if(!r.has_value())
        {
          ok = false;
          break;
        }
      }
    }
    if(reprs.count(v))
    {
      // a type invariant with a large range: start from Init if that
      // has the same shape
      if(!ok || !r.has_value() || !join(*r, reprs.at(v)).has_value())
        refinable.erase(v);
      else
        reprs[v] = *r;
      continue;
    }
    if(!ok || !r.has_value())
    {
      file_stack.push_back(spec.init_file);
      auto failure = domain_failures.find(v);
      unsupported(
        init,
        "cannot determine a finite set of values for variable " + v +
          (failure == domain_failures.end()
             ? "; add a conjunct " + v + " \\in S to a type invariant (TypeOK)"
             : "; the type invariant cannot be used (" + failure->second +
                 ")"));
    }
    reprs[v] = *r;
  }
}

void tla_loweringt::refine_with_next()
{
  if(refinable.empty())
    return;

  // the type invariant representations, used for widening
  std::map<std::string, tla_reprt> limits;
  for(const auto &v : refinable)
  {
    auto d = domains.find(v);
    if(d != domains.end())
    {
      tla_nodet where{kindt::IDENT, v, 0, 0};
      file_stack.push_back(config.file);
      auto r = repr_of_set(d->second, where);
      file_stack.pop_back();
      if(r.has_value())
        limits[v] = *r;
    }
  }

  auto widen_var = [&](const std::string &v)
  {
    auto l = limits.find(v);
    if(l != limits.end())
      reprs[v] = l->second;
    else
    {
      widen(reprs[v]);
      widened_variables.insert(v);
    }
  };

  // forget the errors found while iterating
  auto wd = wd_errors.size(), ie = init_errors.size(),
       re = relational_errors.size();
  auto messages = error_messages;

  const unsigned max_iterations = 10, max_widened = 3;
  std::set<std::string> widened;

  for(unsigned iteration = 0; iteration < max_iterations + max_widened;
      iteration++)
  {
    for(const auto &v : variables)
      state_values[v] = make_state_value(reprs.at(v), var_identifier(v), false);

    mode = modet::ACTION;
    prime_depth = 0;
    path.clear();
    file_stack.push_back(spec.next_file);
    auto branches = eval_action(*spec.next, spec.next_env, brancht{});
    file_stack.pop_back();

    bool changed = false;
    for(const auto &v : std::set<std::string>(refinable))
    {
      tla_reprt r = reprs.at(v);
      bool ok = true;
      for(const auto &b : branches)
      {
        auto it = b.bindings.find(v);
        if(it == b.bindings.end())
          continue;
        auto x = repr_of_value(*it->second);
        std::optional<tla_reprt> j;
        if(x.has_value())
          j = join(r, *x);
        if(!j.has_value())
        {
          ok = false;
          break;
        }
        r = *j;
      }
      if(!ok)
      {
        // the shapes differ, or a set has no finite universe; the
        // variable cannot be represented
        tla_nodet where{kindt::IDENT, v, spec.next->line, spec.next->column};
        file_stack.push_back(spec.next_file);
        unsupported(
          where,
          "variable " + v +
            " takes values of different types or shapes (e.g., a model "
            "value and a tuple), or sets without a finite universe; add a "
            "type invariant");
      }
      if(!repr_equal(r, reprs.at(v)))
      {
        changed = true;
        if(iteration + 1 >= max_iterations && !widened.count(v))
        {
          widen_var(v);
          widened.insert(v);
        }
        else
          reprs[v] = r;
      }
    }

    if(!changed)
      break;
  }

  wd_errors.resize(wd);
  wd_limits.resize(wd);
  init_errors.resize(ie);
  init_limits.resize(ie);
  relational_errors.resize(re);
  relational_limits.resize(re);
  error_messages = messages;
}

// ---------------------------------------------------------------------
// INIT and TRANS

exprt tla_loweringt::init_formula()
{
  mode = modet::INIT;
  prime_depth = 0;
  path.clear();
  file_stack.push_back(spec.init_file);
  auto branches = eval_action(*spec.init, spec.init_env, brancht{});
  file_stack.pop_back();

  tla_nodet where{kindt::IDENT, "Init", spec.init->line, spec.init->column};

  std::vector<exprt> disjuncts, errors, limits;
  for(std::size_t i = 0; i < init_errors.size(); i++)
    (init_limits[i] ? limits : errors).push_back(init_errors[i]);
  for(const auto &b : branches)
  {
    std::vector<exprt> conjuncts{b.guard};
    for(const auto &v : variables)
    {
      auto it = b.bindings.find(v);
      if(it == b.bindings.end())
      {
        errors.push_back(b.guard);
        message.warning() << "Init may not assign " << v << messaget::eom;
        continue;
      }
      exprt ok = b.in_domain.count(v) ? b.in_domain.at(v) : exprt{true_exprt{}};
      // a value outside a domain that a configured invariant gives
      // violates the invariant; outside another domain, it is beyond
      // the limits of the translation
      if(!is_true(ok))
        (domain_sources.count(v) ? errors : limits)
          .push_back(mk_and(b.guard, mk_not(ok)));
      if(!b.self_bound.count(v))
      {
        file_stack.push_back(spec.init_file);
        auto eq =
          state_equal(reprs.at(v), state_values.at(v), it->second, where);
        file_stack.pop_back();
        conjuncts.push_back(mk_or(mk_not(ok), eq));
      }
    }
    disjuncts.push_back(mk_conjunction(conjuncts));
  }

  exprt init_error = mk_disjunction(errors);
  exprt init_limit = mk_disjunction(limits);

  if(is_true(init_error) || is_true(init_limit))
  {
    // every initial state is an error; report it now
    file_stack.push_back(spec.init_file);
    error(
      *spec.init,
      "evaluation error in Init" + (error_messages.empty()
                                      ? std::string{}
                                      : ": " + *error_messages.begin()));
  }

  exprt result = mk_disjunction(disjuncts);

  // state bits that are set in initial states with errors
  auto init_flag = [this](const exprt &condition, const char *name, bool limit)
  {
    if(is_false(condition))
      return;
    std::string id = module_identifier + "::aux::" + name;
    add_state_symbol(id, std::string{"tla_"} + name, bool_typet{});
    symbol_exprt flag{id, bool_typet{}};
    aux_init.push_back(equal_exprt{flag, condition});
    aux_trans.push_back(
      equal_exprt{next_symbol_exprt{id, bool_typet{}}, false_exprt{}});
    push_wd(flag, limit);
  };
  init_flag(init_error, "init_error", false);
  init_flag(init_limit, "init_limit", true);

  return result;
}

void tla_loweringt::encode_components(
  const tla_reprt &repr,
  const tla_value_ptrt &v,
  const tla_nodet &node,
  std::vector<exprt> &out)
{
  // in the order of components(); values outside the representation
  // are reported by well_defined, and are encoded arbitrarily
  switch(repr.kind)
  {
  case tla_reprt::kindt::BOOL:
    out.push_back(
      v->kind == tla_valuet::kindt::BOOL ? v->expr : exprt{false_exprt{}});
    return;
  case tla_reprt::kindt::INT:
  {
    signedbv_typet type{int_bits(repr.lo, repr.hi)};
    out.push_back(
      v->kind == tla_valuet::kindt::INT
        ? typecast_exprt::conditional_cast(v->expr, type)
        : from_integer(0, type));
    return;
  }
  case tla_reprt::kindt::ATOM:
    out.push_back(
      v->kind == tla_valuet::kindt::ATOM ? v->expr
                                         : from_integer(0, atom_type()));
    return;
  case tla_reprt::kindt::SET:
    for(const auto &u : repr.universe)
      out.push_back(v->is_set() ? member(u, v, node) : exprt{false_exprt{}});
    return;
  case tla_reprt::kindt::FUN:
    for(std::size_t i = 0; i < repr.keys.size(); i++)
    {
      std::optional<std::size_t> k;
      if(v->kind == tla_valuet::kindt::FUN)
        k = find_key(v->keys, *repr.keys[i]);
      if(k.has_value())
        encode_components(repr.ranges[i], v->values[*k], node, out);
      else
      {
        // any value of the right shape
        std::vector<componentt> comps;
        components(repr.ranges[i], "", comps);
        for(const auto &c : comps)
          out.push_back(
            c.type.id() == ID_bool ? exprt{false_exprt{}}
                                   : from_integer(0, c.type));
      }
    }
    return;
  }
}

exprt tla_loweringt::trans_formula(exprt &enabled_next)
{
  // CONSTRAINT: states that violate it have no successors, and TLC
  // does not evaluate Next in them
  exprt constraint = true_exprt{};
  for(const auto &c : config.constraints)
  {
    const auto &def = config_definition(c, "CONSTRAINT");
    mode = modet::STATE;
    path.clear();
    file_stack.push_back(definitions.at(c).file);
    constraint = mk_and(constraint, eval_bool(def.body_expr(), nullptr));
    file_stack.pop_back();
  }

  // errors while evaluating Next only matter where the constraint holds
  mode = modet::ACTION;
  prime_depth = 0;
  path = {constraint};
  file_stack.push_back(spec.next_file);
  auto branches = eval_action(*spec.next, spec.next_env, brancht{constraint});
  file_stack.pop_back();
  path.clear();

  tla_nodet where{kindt::IDENT, "Next", spec.next->line, spec.next->column};

  // the state components, in order
  std::vector<std::pair<std::string, typet>> state_components;
  for(const auto &v : variables)
  {
    std::vector<componentt> comps;
    components(reprs.at(v), "", comps);
    for(const auto &c : comps)
      state_components.emplace_back(var_identifier(v) + c.suffix, c.type);
  }

  // the complete branches, with the next value of each component
  std::vector<exprt> guards, complete_guards;
  std::vector<std::vector<exprt>> values;

  // for each complete branch, the condition under which it leaves the
  // domain that a configured invariant gives a variable
  std::vector<exprt> complete_exits;

  for(const auto &b : branches)
  {
    guards.push_back(b.guard);
    std::vector<exprt> next;
    exprt::operandst exits;
    bool complete = true;
    for(const auto &v : variables)
    {
      auto it = b.bindings.find(v);
      if(it == b.bindings.end())
      {
        // TLC reports an error when it evaluates such a branch
        push_wd(b.guard, false);
        auto l = location(*spec.next);
        std::string m =
          l.as_string() + ": a branch of Next does not assign " + v;
        if(error_messages.insert(m).second)
          message.debug() << "possible evaluation error, " << m
                          << messaget::eom;
        complete = false;
        break;
      }
      file_stack.push_back(spec.next_file);
      path = {constraint, b.guard};
      exprt outside = mk_not(in_domain(v, it->second, where));
      if(domain_sources.count(v))
      {
        // TLC reports the invariant that gives the domain as violated
        // in the successor state; this is added to that invariant
        domain_errors[v].push_back(
          mk_and(constraint, mk_and(b.guard, outside)));
        exits.push_back(outside);
      }
      else
      {
        add_limit(
          outside,
          *spec.next,
          "value of " + v + "' is outside of its domain " +
            repr_text(reprs.at(v)));
      }
      path.clear();
      encode_components(reprs.at(v), it->second, where, next);
      file_stack.pop_back();
    }
    if(complete)
    {
      complete_guards.push_back(mk_and(constraint, b.guard));
      values.push_back(std::move(next));
      complete_exits.push_back(mk_disjunction(exits));
    }
  }

  enabled_next = mk_implies(constraint, mk_disjunction(guards));

  // The transition relation is functional: an input selects a branch.
  // If the selected branch is not enabled, the step stutters, which
  // TLA+ always allows.  This form is supported by all engines,
  // including the netlist-based ones.
  // one more value than branches, for stuttering
  std::size_t width = 1;
  while((std::size_t(1) << width) < complete_guards.size() + 1)
    width++;
  signedbv_typet select_type{width + 1};
  std::string select_id = module_identifier + "::input::branch";
  {
    symbolt symbol{select_id, select_type, "TLA"};
    symbol.base_name = "tla_branch";
    symbol.pretty_name = "tla_branch";
    symbol.module = module_identifier;
    symbol.is_input = true;
    symbol.is_state_var = false;
    symbol_table.add(symbol);
  }
  symbol_exprt select{select_id, select_type};

  std::vector<exprt> taken;
  for(std::size_t b = 0; b < complete_guards.size(); b++)
    taken.push_back(mk_and(
      equal_exprt{select, from_integer(b, select_type)}, complete_guards[b]));

  // The successor of a step that leaves such a domain is encoded
  // arbitrarily, and TLC stops at the violation of the invariant, so the
  // states after the step are masked like those after an evaluation
  // error.
  {
    exprt::operandst exits;
    for(std::size_t b = 0; b < complete_guards.size(); b++)
      exits.push_back(mk_and(taken[b], complete_exits[b]));
    domain_exit_step = mk_disjunction(exits);
  }

  std::vector<exprt> conjuncts;
  for(std::size_t i = 0; i < state_components.size(); i++)
  {
    const auto &[id, type] = state_components[i];
    exprt value = symbol_exprt{id, type};
    for(std::size_t b = complete_guards.size(); b-- > 0;)
      value = mk_if(taken[b], values[b][i], value);
    conjuncts.push_back(equal_exprt{next_symbol_exprt{id, type}, value});
  }

  return mk_conjunction(conjuncts);
}

// ---------------------------------------------------------------------
// properties

void tla_loweringt::add_property(
  const std::string &name,
  exprt expr,
  const std::string &text,
  const std::vector<std::string> &required)
{
  symbolt symbol;
  symbol.base_name = name;
  symbol.name = module_identifier + "::property::" + name;
  symbol.pretty_name = name;
  symbol.module = module_identifier;
  symbol.type = bool_typet{};
  symbol.is_property = true;
  symbol.mode = "TLA";
  symbol.value = std::move(expr);
  symbol.location.set_comment(text);
  // the properties a proof of this one relies on
  if(!required.empty())
  {
    auto &sub = symbol.location.add(ID_requires).get_sub();
    for(const auto &r : required)
      sub.emplace_back(module_identifier + "::property::" + r);
  }
  if(symbol_table.add(symbol))
    config_error("property " + name + " is given twice");
}

exprt tla_loweringt::relational(const tla_nodet &node, const env_ptrt &env)
{
  auto saved = save_context();
  mode = modet::RELATIONAL;
  prime_depth = 0;
  path.clear();
  exprt result;
  try
  {
    result = eval_bool(node, env);
  }
  catch(...)
  {
    restore_context(saved);
    throw;
  }
  restore_context(saved);
  return result;
}

exprt tla_loweringt::action_aux(
  const tla_nodet &action,
  const env_ptrt &env,
  bool initial)
{
  // a state bit that holds iff the previous step satisfied the action
  std::string id =
    module_identifier + "::aux::step" + std::to_string(aux_counter++);
  add_state_symbol(
    id, "tla_step" + std::to_string(aux_counter - 1), bool_typet{});
  symbol_exprt bit{id, bool_typet{}};
  aux_init.push_back(initial ? exprt{bit} : exprt{not_exprt{bit}});
  aux_trans.push_back(
    equal_exprt{next_symbol_exprt{id, bool_typet{}}, relational(action, env)});
  return bit;
}

exprt tla_loweringt::fairness_formula(
  const tla_nodet &node,
  const env_ptrt &env)
{
  if(!node.unsupported.empty())
    unsupported(node, node.unsupported);

  // WF_v(A) == <>[]ENABLED <<A>>_v => []<><<A>>_v
  // SF_v(A) == []<>ENABLED <<A>>_v => []<><<A>>_v
  const auto &subscript = node.operands[0];
  const auto &action = node.operands[1];

  auto saved = save_context();
  mode = modet::STATE;
  path.clear();
  exprt en;
  if(node.operands.size() == 4)
  {
    // of an instantiated module: the subscript and the action for inside
    // ENABLED (tla_instance.h)
    enabled_instancet guard{enabled_instances, node.enabled_instance};
    en = enabled_angle(node.operands[3], node.operands[2], env);
  }
  else
    en = enabled_angle(action, subscript, env);
  restore_context(saved);

  tla_nodet angle{kindt::ACTION_ANGLE, "", node.line, node.column};
  angle.operands.push_back(action);
  angle.operands.push_back(subscript);
  exprt taken = action_aux(angle, env, false);

  exprt premise = node.text == "WF" ? exprt{F_exprt{G_exprt{en}}}
                                    : exprt{G_exprt{F_exprt{en}}};
  return implies_exprt{premise, G_exprt{F_exprt{taken}}};
}

exprt tla_loweringt::temporal(
  const tla_nodet &node,
  const env_ptrt &env,
  unsigned depth)
{
  if(depth > 200)
    unsupported(node, "temporal formula nested too deeply");

  auto i = info(node, env);

  if(!i.temporal)
  {
    if(i.action)
      unsupported(node, "action used as a temporal formula");
    auto saved = save_context();
    mode = modet::STATE;
    path.clear();
    exprt r = eval_bool(node, env);
    restore_context(saved);
    return r;
  }

  switch(node.kind)
  {
  case kindt::INFIX:
  case kindt::BULLETS:
  {
    const auto &op = node.text;
    if(op == "/\\" || op == "\\/")
    {
      exprt::operandst ops;
      for(const auto &o : node.operands)
        ops.push_back(temporal(o, env, depth + 1));
      return op == "/\\" ? exprt{and_exprt{ops}} : exprt{or_exprt{ops}};
    }
    if(op == "=>")
      return implies_exprt{
        temporal(node.operands[0], env, depth + 1),
        temporal(node.operands[1], env, depth + 1)};
    if(op == "<=>")
    {
      auto a = temporal(node.operands[0], env, depth + 1);
      auto b = temporal(node.operands[1], env, depth + 1);
      return and_exprt{implies_exprt{a, b}, implies_exprt{b, a}};
    }
    if(op == "~>")
      return G_exprt{implies_exprt{
        temporal(node.operands[0], env, depth + 1),
        F_exprt{temporal(node.operands[1], env, depth + 1)}}};
    auto d = definitions.find(op);
    if(d != definitions.end())
    {
      const auto &def = *d->second.def;
      env_ptrt inner;
      for(std::size_t k = 0; k < node.operands.size(); k++)
      {
        bindingt t;
        t.kind = bindingt::kindt::THUNK;
        t.node = &node.operands[k];
        t.env = env;
        t.file = current_file();
        inner = bind(inner, def.parameters[k], std::move(t));
      }
      file_stack.push_back(d->second.file);
      auto r = temporal(def.body_expr(), inner, depth + 1);
      file_stack.pop_back();
      return r;
    }
    unsupported(node, "temporal operator " + op);
  }

  case kindt::PREFIX:
    if(node.text == "~")
      return not_exprt{temporal(node.operands[0], env, depth + 1)};
    if(node.text == "[]")
    {
      const auto &op = node.operands[0];
      if(op.kind == kindt::ACTION_BOX)
        return G_exprt{action_aux(op, env, true)};
      return G_exprt{temporal(op, env, depth + 1)};
    }
    if(node.text == "<>")
    {
      const auto &op = node.operands[0];
      if(op.kind == kindt::ACTION_ANGLE)
        return F_exprt{action_aux(op, env, false)};
      return F_exprt{temporal(op, env, depth + 1)};
    }
    unsupported(node, "operator " + node.text + " in a temporal formula");

  case kindt::FAIRNESS:
    return fairness_formula(node, env);

  case kindt::QUANT:
  {
    if(node.text != "\\A" && node.text != "\\E")
      unsupported(node, "temporal quantifier " + node.text);
    std::vector<const tla_nodet *> bounds;
    for(std::size_t k = 0; k + 1 < node.operands.size(); k++)
      bounds.push_back(&node.operands[k]);
    auto saved = save_context();
    mode = modet::CONSTANT;
    path.clear();
    std::vector<std::pair<exprt, env_ptrt>> combinations;
    try
    {
      combinations = expand_bounds(bounds, env);
    }
    catch(const not_constantt &)
    {
      restore_context(saved);
      unsupported(
        node, "quantifier over a state-dependent set in a temporal formula");
    }
    catch(...)
    {
      restore_context(saved);
      throw;
    }
    restore_context(saved);
    exprt::operandst ops;
    for(const auto &c : combinations)
    {
      if(!is_true(c.first))
        unsupported(
          node, "quantifier over a state-dependent set in a temporal formula");
      ops.push_back(temporal(node.operands.back(), c.second, depth + 1));
    }
    if(node.text == "\\A")
      return ops.empty() ? exprt{true_exprt{}} : exprt{and_exprt{ops}};
    return ops.empty() ? exprt{false_exprt{}} : exprt{or_exprt{ops}};
  }

  case kindt::LET:
    return temporal(node.operands[0], let_env(node, env), depth + 1);

  case kindt::IDENT:
  {
    if(auto b = lookup(env, node.text))
    {
      if(b->kind == bindingt::kindt::THUNK)
      {
        file_stack.push_back(b->file);
        auto r = temporal(*b->node, b->env, depth + 1);
        file_stack.pop_back();
        return r;
      }
      if(b->kind == bindingt::kindt::DEF)
      {
        const auto &def = *b->def;
        env_ptrt inner = b->env;
        for(std::size_t k = 0; k < node.operands.size(); k++)
        {
          bindingt t;
          t.kind = bindingt::kindt::THUNK;
          t.node = &node.operands[k];
          t.env = env;
          t.file = current_file();
          inner = bind(inner, def.parameters[k], std::move(t));
        }
        file_stack.push_back(b->file);
        auto r = temporal(def.body_expr(), inner, depth + 1);
        file_stack.pop_back();
        return r;
      }
    }
    std::string name = node.text;
    if(substitutions.count(name))
      name = substitutions[name];
    auto d = definitions.find(name);
    if(d != definitions.end())
    {
      const auto &def = *d->second.def;
      if(def.parameters.size() != node.operands.size())
        error(node, "wrong number of arguments for " + def.name);
      env_ptrt inner;
      for(std::size_t k = 0; k < node.operands.size(); k++)
      {
        bindingt t;
        t.kind = bindingt::kindt::THUNK;
        t.node = &node.operands[k];
        t.env = env;
        t.file = current_file();
        inner = bind(inner, def.parameters[k], std::move(t));
      }
      file_stack.push_back(d->second.file);
      auto r = temporal(def.body_expr(), inner, depth + 1);
      file_stack.pop_back();
      return r;
    }
    unsupported(node, "temporal formula " + node.text);
  }

  case kindt::IF:
  {
    auto saved = save_context();
    mode = modet::CONSTANT;
    path.clear();
    exprt c;
    try
    {
      c = eval_bool(node.operands[0], env);
    }
    catch(const not_constantt &)
    {
      // a state predicate: evaluated at the current position
      restore_context(saved);
      if(info(node.operands[0], env).temporal)
        unsupported(node, "IF with a temporal condition");
      auto saved2 = save_context();
      mode = modet::STATE;
      path.clear();
      c = eval_bool(node.operands[0], env);
      restore_context(saved2);
      auto a = temporal(node.operands[1], env, depth + 1);
      auto b = temporal(node.operands[2], env, depth + 1);
      return or_exprt{and_exprt{c, a}, and_exprt{not_exprt{c}, b}};
    }
    catch(...)
    {
      restore_context(saved);
      throw;
    }
    restore_context(saved);
    if(is_true(c))
      return temporal(node.operands[1], env, depth + 1);
    if(is_false(c))
      return temporal(node.operands[2], env, depth + 1);
    unsupported(
      node, "IF with a state-dependent condition in a temporal formula");
  }

  case kindt::NUMBER:

  case kindt::STRING:

  case kindt::AT:

  case kindt::POSTFIX:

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

  case kindt::ACTION_BOX:

  case kindt::ACTION_ANGLE:

  case kindt::TUPLE:

  case kindt::CASE:

  case kindt::CASE_ARM:

  case kindt::CASE_OTHER:

  case kindt::CHOOSE:

  case kindt::FUN_APPLY:

  case kindt::FIELD_ACCESS:

  case kindt::INSTANCE_REF:

  case kindt::LAMBDA:
    unsupported(node, "this temporal formula");
  }

  UNREACHABLE;
}

// ---------------------------------------------------------------------

transition_systemt tla_loweringt::operator()()
{
  if(!config.action_constraints.empty())
    config_error("unsupported: ACTION_CONSTRAINT");
  if(!config.postconditions.empty())
    config_error("unsupported: POSTCONDITION");
  // a CONSTRAINT restricts the behaviours that TLC explores, which is
  // not part of the meaning of the specification
  if(options.strict && !config.constraints.empty())
    config_error("unsupported: CONSTRAINT with --tla-strict");

  for(const auto &m : modules)
  {
    std::vector<std::string> imports = m.extends;
    for(const auto &i : m.instances)
      imports.push_back(i.module);
    for(const auto &i : m.named_instances)
      imports.push_back(i.instance_module);
    for(const auto &e : imports)
    {
      static const std::set<std::string> unsupported_modules = {
        "Bags",
        "Reals",
        "Json",
        "Randomization",
        "TLCExt",
        "RealTime",
        "Toolbox",
        "SequencesExt",
        "Functions",
        "FiniteSetsExt",
        "Folds",
        "Graphs",
        "Bitwise",
        "IOUtils",
        "CSV",
        "VectorClocks",
        "Combinatorics",
        "Relation",
        "Statistics",
        "BagsExt",
        "DyadicRationals",
        "UndirectedGraphs",
        "HTML",
        "SVG",
        "ShiViz",
        "GraphViz",
        "DifferentialEquations",
        "CBOR"};
      if(unsupported_modules.count(e))
      {
        file_stack.push_back(m.file);
        tla_nodet n{kindt::IDENT, e, m.line, 1};
        unsupported(n, "module " + e);
      }
    }
  }

  setup_globals();
  setup_constants();
  check_assumptions();

  if(config.specification.empty() && config.init.empty() && config.next.empty())
  {
    // TLC only checks the assumptions
    if(!config.invariants.empty() || !config.properties.empty())
      config_error("the configuration needs SPECIFICATION or INIT and NEXT");
    add_property("assumptions", G_exprt{true_exprt{}}, "all ASSUMEs hold");
    return empty_system();
  }

  find_spec();
  type_invariants();

  // errors are not recorded while the shapes are inferred, so
  // definitions are not cached then
  cache_enabled = false;
  infer_shapes(*spec.init, spec.init_env);
  refine_with_next();
  cache_enabled = true;

  // the state symbols
  for(const auto &v : variables)
  {
    std::vector<componentt> comps;
    components(reprs.at(v), "", comps);
    for(const auto &c : comps)
      add_state_symbol(var_identifier(v) + c.suffix, v + c.suffix, c.type);
    state_values[v] = make_state_value(reprs.at(v), var_identifier(v), false);
    next_values[v] = make_state_value(reprs.at(v), var_identifier(v), true);
    message.debug() << "variable " << v << " \\in " << repr_text(reprs.at(v))
                    << messaget::eom;
  }

  const std::size_t errors_before_init = wd_errors.size();
  exprt init = init_formula();
  const std::size_t errors_after_init = wd_errors.size();
  exprt enabled_next;
  exprt trans = trans_formula(enabled_next);

  // The properties are checked on the behaviours without evaluation
  // errors, as TLC stops at the first error: a property is not
  // refuted by a state that TLC does not reach, or whose evaluation
  // fails.  A proof of a property is therefore only a proof when
  // well_defined and within_limits are proved, too, and when the
  // configured invariants that give the domains of variables are
  // proved, as the states after steps that leave those domains are not
  // checked (see ebmc_propertiest::apply_requirements).
  std::vector<std::string> domain_invariants;
  for(const auto &name : config.invariants)
    for(const auto &[v, source] : domain_sources)
      if(
        source == name &&
        std::find(domain_invariants.begin(), domain_invariants.end(), name) ==
          domain_invariants.end())
      {
        domain_invariants.push_back(name);
      }

  // whether there is a property within_limits; known once all errors
  // have been recorded, which is before the properties are added
  bool has_limits = false;
  auto requirements = [&domain_invariants, &has_limits](const std::string &name)
  {
    std::vector<std::string> result;
    if(name != "well_defined")
      result.push_back("well_defined");
    if(has_limits && name != "within_limits")
      result.push_back("within_limits");
    for(const auto &d : domain_invariants)
      if(d != name)
        result.push_back(d);
    return result;
  };

  // invariants, with the end of the errors found while evaluating each
  const std::size_t invariant_errors_begin = wd_errors.size();
  std::vector<std::pair<exprt, std::size_t>> invariants;
  for(const auto &name : config.invariants)
  {
    const auto &def = config_definition(name, "INVARIANT");
    mode = modet::STATE;
    prime_depth = 0;
    path.clear();
    file_stack.push_back(definitions.at(name).file);
    if(is_temporal(def.body_expr(), nullptr))
      unsupported(def.body_expr(), "temporal formula as INVARIANT " + name);
    exprt p = eval_bool(def.body_expr(), nullptr);
    file_stack.pop_back();
    for(const auto &[v, source] : domain_sources)
      if(source == name && domain_errors.count(v))
        p = mk_and(p, mk_not(mk_disjunction(domain_errors.at(v))));
    invariants.emplace_back(p, wd_errors.size());
  }

  // temporal properties
  std::vector<exprt> properties;
  exprt::operandst fairness;
  if(!config.properties.empty())
  {
    for(std::size_t k = 0; k < spec.fairness.size(); k++)
    {
      file_stack.push_back(spec.fairness_files[k]);
      fairness.push_back(
        temporal(*spec.fairness[k].first, spec.fairness[k].second));
      file_stack.pop_back();
    }

    for(const auto &name : config.properties)
    {
      const auto &def = config_definition(name, "PROPERTY");
      file_stack.push_back(definitions.at(name).file);
      properties.push_back(temporal(def.body_expr(), nullptr));
      file_stack.pop_back();
    }
  }

  // errors in action properties: state bits that are set after a step
  // with an error
  exprt step_error = false_exprt{};
  for(const bool limit : {false, true})
  {
    exprt::operandst conditions;
    for(std::size_t i = 0; i < relational_errors.size(); i++)
      if(relational_limits[i] == limit)
        conditions.push_back(relational_errors[i]);
    if(conditions.empty())
      continue;
    const std::string name = limit ? "step_limit" : "step_error";
    std::string id = module_identifier + "::aux::" + name;
    add_state_symbol(id, "tla_" + name, bool_typet{});
    symbol_exprt flag{id, bool_typet{}};
    aux_init.push_back(not_exprt{flag});
    aux_trans.push_back(equal_exprt{
      next_symbol_exprt{id, bool_typet{}}, mk_disjunction(conditions)});
    push_wd(flag, limit);
    step_error = mk_or(step_error, flag);
  }

  const exprt any_error = mk_disjunction(wd_errors);
  exprt::operandst tlc_errors, limit_errors;
  for(std::size_t i = 0; i < wd_errors.size(); i++)
    (wd_limits[i] ? limit_errors : tlc_errors).push_back(wd_errors[i]);
  has_limits = !limit_errors.empty();

  // a state bit that is set after a state with an error, and after a
  // step that leaves a domain that a configured invariant gives
  exprt error_seen = false_exprt{};
  if(!is_false(any_error) || !is_false(domain_exit_step))
  {
    std::string id = module_identifier + "::aux::error_seen";
    add_state_symbol(id, "tla_error_seen", bool_typet{});
    symbol_exprt flag{id, bool_typet{}};
    aux_init.push_back(not_exprt{flag});
    aux_trans.push_back(equal_exprt{
      next_symbol_exprt{id, bool_typet{}},
      mk_or(flag, mk_or(any_error, domain_exit_step))});
    error_seen = flag;
  }

  // TLC checks the invariants of a state in the order of the
  // configuration, after evaluating Init (for initial states) and the
  // step that reaches the state, and before evaluating Next in it
  exprt::operandst before_invariant{error_seen, step_error};
  for(std::size_t i = errors_before_init; i < errors_after_init; i++)
    before_invariant.push_back(wd_errors[i]);
  {
    std::size_t begin = invariant_errors_begin;
    for(std::size_t k = 0; k < invariants.size(); k++)
    {
      const auto &name = config.invariants[k];
      const auto &[p, end] = invariants[k];
      // the errors of this invariant, and of those before it
      for(std::size_t i = begin; i < end; i++)
        before_invariant.push_back(wd_errors[i]);
      begin = end;
      add_property(
        name,
        G_exprt{mk_or(mk_disjunction(before_invariant), p)},
        "invariant " + name,
        requirements(name));
    }
  }

  for(std::size_t k = 0; k < properties.size(); k++)
  {
    const auto &name = config.properties[k];
    exprt p = properties[k];
    // only behaviours without errors
    if(
      fairness.empty() && p.id() == ID_G &&
      !has_temporal_operator(to_G_expr(p).op()))
    {
      // a safety property, e.g., [][A]_v; keep the form G p, which all
      // engines support; an error in the step is flagged in the state
      // after the step
      p = G_exprt{mk_or(mk_or(error_seen, step_error), to_G_expr(p).op())};
    }
    else
    {
      exprt::operandst assumptions = fairness;
      if(!is_false(error_seen))
        assumptions.push_back(G_exprt{mk_not(error_seen)});
      if(!assumptions.empty())
        p = implies_exprt{conjunction(assumptions), p};
    }
    add_property(name, p, "property " + name, requirements(name));
  }

  if(config.check_deadlock)
  {
    add_property(
      "deadlock",
      G_exprt{mk_or(mk_or(error_seen, any_error), enabled_next)},
      "no deadlock",
      requirements("deadlock"));
  }

  // must be last, as the other parts add errors; the states after an
  // error or a limit are not checked, and a limit in a state with a TLC
  // error does not matter, as TLC stops there
  const exprt tlc_error = mk_disjunction(tlc_errors);
  add_property(
    "well_defined",
    G_exprt{mk_or(error_seen, mk_not(tlc_error))},
    "no TLC evaluation errors",
    requirements("well_defined"));

  if(has_limits)
  {
    add_property(
      "within_limits",
      G_exprt{mk_or(
        error_seen, mk_or(tlc_error, mk_not(mk_disjunction(limit_errors))))},
      "within the limits of the translation",
      requirements("within_limits"));
  }

  for(const auto &e : aux_init)
    init = mk_and(init, e);
  for(const auto &e : aux_trans)
    trans = mk_and(trans, e);

  transition_systemt result;

  symbolt module_symbol;
  module_symbol.name = module_identifier;
  module_symbol.base_name = modules.front().name;
  module_symbol.pretty_name = modules.front().name;
  module_symbol.module = module_identifier;
  module_symbol.type = module_typet{};
  module_symbol.mode = "TLA";
  // the state invariant: every variable is within its domain; this
  // holds for all states, as leaving the domain is an error
  // (well_defined), and helps induction
  exprt invar = true_exprt{};
  {
    mode = modet::STATE;
    path.clear();
    tla_nodet where{kindt::IDENT, "", 0, 0};
    file_stack.push_back(config.file);
    for(const auto &v : variables)
    {
      auto raw = make_state_value(reprs.at(v), var_identifier(v), false, false);
      invar = mk_and(invar, in_domain(v, raw, where));
    }
    file_stack.pop_back();
  }

  module_symbol.value =
    transt{ID_trans, invar, init, trans, module_symbol.type};

  symbol_table.add(module_symbol);

  // the names of the atoms, for printing values
  for(std::size_t i = 0; i < atom_names.size(); i++)
  {
    symbolt atom;
    atom.name = tla_atom_identifier(i);
    atom.base_name = atom_names[i];
    atom.pretty_name = atom_names[i];
    atom.type = atom_type();
    atom.mode = "TLA";
    atom.value = from_integer(i, atom_type());
    atom.is_macro = true;
    symbol_table.add(atom);
  }

  result.symbol_table = std::move(symbol_table);
  result.main_symbol = result.symbol_table.lookup(module_identifier);
  result.trans_expr = to_trans_expr(result.main_symbol->value);

  return result;
}

transition_systemt tla_loweringt::empty_system()
{
  symbolt module_symbol;
  module_symbol.name = module_identifier;
  module_symbol.base_name = modules.front().name;
  module_symbol.pretty_name = modules.front().name;
  module_symbol.module = module_identifier;
  module_symbol.type = module_typet{};
  module_symbol.mode = "TLA";
  module_symbol.value = transt{
    ID_trans, true_exprt{}, true_exprt{}, true_exprt{}, module_symbol.type};
  symbol_table.add(module_symbol);
  transition_systemt result;
  result.symbol_table = std::move(symbol_table);
  result.main_symbol = result.symbol_table.lookup(module_identifier);
  result.trans_expr = to_trans_expr(result.main_symbol->value);
  return result;
}

transition_systemt tla_lowering(
  const std::vector<tla_modulet> &modules,
  const tla_configt &config,
  const tla_lowering_optionst &options,
  message_handlert &message_handler)
{
  try
  {
    return tla_loweringt{modules, config, options, message_handler}();
  }
  catch(const tla_needs_int_atomst &)
  {
    auto with_atoms = options;
    with_atoms.int_atoms = true;
    return tla_loweringt{modules, config, with_atoms, message_handler}();
  }
}
