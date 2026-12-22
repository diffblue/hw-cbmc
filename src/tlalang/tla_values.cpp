/*******************************************************************\

Module: Symbolic TLA+ Values

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Operations on symbolic TLA+ values

#include "tla_lowering_class.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>

#include <ebmc/ebmc_error.h>

#include <algorithm>
#include <map>
#include <set>

// ---------------------------------------------------------------------
// errors

source_locationt tla_loweringt::location(const tla_nodet &node) const
{
  return tla_location(
    file_stack.empty() ? config.file : current_file(), node.line, node.column);
}

void tla_loweringt::unsupported(const tla_nodet &node, const std::string &what)
{
  throw ebmc_errort{}.with_location(location(node)).with_exit_code(2)
    << "unsupported: " << what;
}

std::string tla_loweringt::widening_hint() const
{
  if(widened_variables.empty())
    return {};
  std::string names;
  for(const auto &v : widened_variables)
    names += (names.empty() ? "" : ", ") + v;
  return "; the domain of " + names +
         " was widened to all integers of --tla-int-width bits, as Init and "
         "Next did not reach a fixpoint (guards are not taken into account); "
         "add a type invariant (TypeOK) with " +
         (widened_variables.size() == 1 ? *widened_variables.begin()
                                        : std::string("each variable")) +
         " \\in lo..hi";
}

void tla_loweringt::error(const tla_nodet &node, const std::string &text)
{
  throw ebmc_errort{}.with_location(location(node)).with_exit_code(2) << text;
}

void tla_loweringt::config_error(const std::string &text)
{
  source_locationt l;
  l.set_file(config.file);
  throw ebmc_errort{}.with_location(l).with_exit_code(2) << text;
}

void tla_loweringt::add_error(
  exprt condition,
  const tla_nodet &node,
  const std::string &text)
{
  add_condition(std::move(condition), node, text, false);
}

void tla_loweringt::add_limit(
  exprt condition,
  const tla_nodet &node,
  const std::string &text)
{
  add_condition(std::move(condition), node, text, true);
}

void tla_loweringt::add_condition(
  exprt condition,
  const tla_nodet &node,
  const std::string &text,
  bool limit)
{
  for(auto it = path.rbegin(); it != path.rend(); it++)
    condition = mk_and(*it, condition);

  if(is_false(condition))
    return;

  switch(mode)
  {
  case modet::CONSTANT:
    if(is_true(condition))
      error(node, (limit ? "unsupported: " : "evaluation error: ") + text);
    throw not_constantt{};
  case modet::SHAPE:
    // reported when Init is evaluated for real
    return;
  case modet::INIT:
    init_errors.push_back(condition);
    init_limits.push_back(limit);
    break;
  case modet::STATE:
  case modet::ACTION:
    push_wd(condition, limit);
    break;
  case modet::RELATIONAL:
    relational_errors.push_back(condition);
    relational_limits.push_back(limit);
    break;
  }

  auto l = location(node);
  std::string m = l.as_string() + ": " + text;
  if(error_messages.insert(m).second)
    message.debug() << "possible evaluation error, " << m << messaget::eom;
}

// ---------------------------------------------------------------------
// expressions

typet tla_loweringt::int_type() const
{
  return signedbv_typet{options.int_width};
}

typet tla_loweringt::atom_type() const
{
  return unsignedbv_typet{atom_width};
}

mp_integer tla_loweringt::int_min() const
{
  return -power(2, options.int_width - 1);
}

mp_integer tla_loweringt::int_max() const
{
  return power(2, options.int_width - 1) - 1;
}

bool tla_loweringt::is_true(const exprt &e)
{
  return e.id() == ID_constant && e.type().id() == ID_bool &&
         to_constant_expr(e).get_value() == ID_true;
}

bool tla_loweringt::is_false(const exprt &e)
{
  return e.id() == ID_constant && e.type().id() == ID_bool &&
         to_constant_expr(e).get_value() == ID_false;
}

exprt tla_loweringt::mk_and(exprt a, exprt b)
{
  if(is_false(a) || is_false(b))
    return false_exprt{};
  if(is_true(a))
    return b;
  if(is_true(b))
    return a;
  if(a == b)
    return a;
  if(
    (a.id() == ID_not && to_not_expr(a).op() == b) ||
    (b.id() == ID_not && to_not_expr(b).op() == a))
  {
    return false_exprt{};
  }
  return and_exprt{std::move(a), std::move(b)};
}

exprt tla_loweringt::mk_or(exprt a, exprt b)
{
  if(is_true(a) || is_true(b))
    return true_exprt{};
  if(is_false(a))
    return b;
  if(is_false(b))
    return a;
  if(a == b)
    return a;
  if(
    (a.id() == ID_not && to_not_expr(a).op() == b) ||
    (b.id() == ID_not && to_not_expr(b).op() == a))
  {
    return true_exprt{};
  }
  return or_exprt{std::move(a), std::move(b)};
}

exprt tla_loweringt::mk_not(exprt a)
{
  if(is_true(a))
    return false_exprt{};
  if(is_false(a))
    return true_exprt{};
  if(a.id() == ID_not)
    return to_not_expr(a).op();
  return not_exprt{std::move(a)};
}

exprt tla_loweringt::mk_implies(exprt a, exprt b)
{
  return mk_or(mk_not(std::move(a)), std::move(b));
}

exprt tla_loweringt::mk_conjunction(const std::vector<exprt> &ops)
{
  exprt::operandst result;
  for(const auto &op : ops)
  {
    if(is_false(op))
      return false_exprt{};
    if(!is_true(op))
      result.push_back(op);
  }
  if(result.empty())
    return true_exprt{};
  if(result.size() == 1)
    return result.front();
  return and_exprt{std::move(result)};
}

exprt tla_loweringt::mk_disjunction(const std::vector<exprt> &ops)
{
  exprt::operandst result;
  for(const auto &op : ops)
  {
    if(is_true(op))
      return true_exprt{};
    if(!is_false(op))
      result.push_back(op);
  }
  if(result.empty())
    return false_exprt{};
  if(result.size() == 1)
    return result.front();
  return or_exprt{std::move(result)};
}

exprt tla_loweringt::mk_if(exprt c, exprt a, exprt b)
{
  if(is_true(c))
    return a;
  if(is_false(c))
    return b;
  if(a == b)
    return a;
  if(a.type().id() == ID_bool)
  {
    if(is_true(a) && is_false(b))
      return c;
    if(is_false(a) && is_true(b))
      return mk_not(c);
  }
  return if_exprt{std::move(c), std::move(a), std::move(b)};
}

exprt tla_loweringt::mk_equal(exprt a, exprt b)
{
  if(a == b)
    return true_exprt{};
  if(a.is_constant() && b.is_constant())
    return false_exprt{}; // distinct constants of the same type
  if(a.type().id() == ID_bool)
  {
    if(is_true(a))
      return b;
    if(is_true(b))
      return a;
    if(is_false(a))
      return mk_not(b);
    if(is_false(b))
      return mk_not(a);
  }
  return equal_exprt{std::move(a), std::move(b)};
}

// ---------------------------------------------------------------------
// value construction

tla_value_ptrt tla_loweringt::make_bool(exprt e) const
{
  auto v = std::make_shared<tla_valuet>(tla_valuet::kindt::BOOL);
  v->expr = std::move(e);
  return v;
}

tla_value_ptrt tla_loweringt::make_bool(bool b) const
{
  return make_bool(b ? exprt{true_exprt{}} : exprt{false_exprt{}});
}

tla_value_ptrt
tla_loweringt::make_int(const mp_integer &i, const tla_nodet &node)
{
  if(i < int_min() || i > int_max())
  {
    // TLC's integers have 32 bits; those of TLA+ are not bounded
    add_condition(
      true_exprt{},
      node,
      "integer " + integer2string(i) + " does not fit into " +
        std::to_string(options.int_width) + " bits (see --tla-int-width)",
      options.strict || options.int_width != 32);
    return make_int(from_integer(0, int_type()), 0, 0);
  }
  return make_int(from_integer(i, int_type()), i, i);
}

tla_value_ptrt
tla_loweringt::make_int(exprt e, mp_integer lo, mp_integer hi) const
{
  auto v = std::make_shared<tla_valuet>(tla_valuet::kindt::INT);
  if(e.is_constant())
  {
    auto c = numeric_cast_v<mp_integer>(to_constant_expr(e));
    lo = hi = c;
  }
  v->expr = std::move(e);
  v->lo = std::max(lo, int_min());
  v->hi = std::min(hi, int_max());
  return v;
}

tla_value_ptrt tla_loweringt::make_atom(std::size_t n) const
{
  auto v = std::make_shared<tla_valuet>(tla_valuet::kindt::ATOM);
  v->expr = from_integer(n, atom_type());
  return v;
}

tla_value_ptrt tla_loweringt::make_atom(exprt e) const
{
  auto v = std::make_shared<tla_valuet>(tla_valuet::kindt::ATOM);
  v->expr = std::move(e);
  return v;
}

tla_value_ptrt
tla_loweringt::make_atom(exprt e, std::vector<std::size_t> atoms) const
{
  auto v = std::make_shared<tla_valuet>(tla_valuet::kindt::ATOM);
  v->expr = std::move(e);
  std::sort(atoms.begin(), atoms.end());
  atoms.erase(std::unique(atoms.begin(), atoms.end()), atoms.end());
  v->atoms = std::move(atoms);
  return v;
}

std::vector<std::size_t>
tla_loweringt::possible_atoms(const tla_valuet &v) const
{
  if(auto c = atom_constant(v))
    return {*c};
  return v.atoms;
}

tla_value_ptrt tla_loweringt::make_string(const std::string &s) const
{
  return make_atom(atom_number('"' + s + '"'));
}

tla_value_ptrt tla_loweringt::make_set(
  std::vector<std::pair<exprt, tla_value_ptrt>> elements) const
{
  auto v = std::make_shared<tla_valuet>(tla_valuet::kindt::SET);
  for(auto &e : elements)
    if(!is_false(e.first))
      v->elements.push_back(std::move(e));
  return normalize(v);
}

tla_value_ptrt tla_loweringt::make_fun(
  std::vector<tla_value_ptrt> keys,
  std::vector<tla_value_ptrt> values) const
{
  PRECONDITION(keys.size() == values.size());
  // keep the keys sorted, and drop duplicates (the first wins)
  std::vector<std::size_t> order(keys.size());
  for(std::size_t i = 0; i < order.size(); i++)
    order[i] = i;
  std::stable_sort(
    order.begin(),
    order.end(),
    [this, &keys](std::size_t a, std::size_t b)
    { return compare(*keys[a], *keys[b]) < 0; });
  auto v = std::make_shared<tla_valuet>(tla_valuet::kindt::FUN);
  for(auto i : order)
  {
    if(!v->keys.empty() && compare(*v->keys.back(), *keys[i]) == 0)
      continue;
    v->keys.push_back(keys[i]);
    v->values.push_back(values[i]);
  }
  return v;
}

tla_value_ptrt
tla_loweringt::make_tuple(std::vector<tla_value_ptrt> components) const
{
  std::vector<tla_value_ptrt> keys;
  for(std::size_t i = 0; i < components.size(); i++)
    keys.push_back(make_int(from_integer(i + 1, int_type()), i + 1, i + 1));
  return make_fun(std::move(keys), std::move(components));
}

tla_value_ptrt tla_loweringt::make_lazy(
  tla_valuet::lazyt lazy,
  std::vector<tla_value_ptrt> args,
  std::vector<tla_value_ptrt> keys) const
{
  auto v = std::make_shared<tla_valuet>(tla_valuet::kindt::LAZY_SET);
  v->lazy = lazy;
  v->args = std::move(args);
  v->keys = std::move(keys);
  return v;
}

std::optional<mp_integer> tla_loweringt::int_constant(const tla_valuet &v)
{
  if(v.kind == tla_valuet::kindt::INT && v.expr.is_constant())
    return numeric_cast_v<mp_integer>(to_constant_expr(v.expr));
  return {};
}

std::optional<std::size_t> tla_loweringt::atom_constant(const tla_valuet &v)
{
  if(v.kind == tla_valuet::kindt::ATOM && v.expr.is_constant())
    return numeric_cast_v<std::size_t>(to_constant_expr(v.expr));
  return {};
}

bool tla_loweringt::is_constant(const tla_valuet &v)
{
  switch(v.kind)
  {
  case tla_valuet::kindt::BOOL:
  case tla_valuet::kindt::INT:
  case tla_valuet::kindt::ATOM:
    return v.expr.is_constant();
  case tla_valuet::kindt::SET:
    for(const auto &e : v.elements)
      if(!is_true(e.first) || !is_constant(*e.second))
        return false;
    return true;
  case tla_valuet::kindt::FUN:
    for(const auto &x : v.values)
      if(!is_constant(*x))
        return false;
    return true;
  case tla_valuet::kindt::LAZY_SET:
    for(const auto &x : v.args)
      if(!is_constant(*x))
        return false;
    return true;
  }
  return false;
}

int tla_loweringt::compare(const tla_valuet &a, const tla_valuet &b) const
{
  // a total order on constant values; symbolic values compare by
  // their expressions, which only matters for sorting
  if(options.int_atoms)
  {
    // an atom that stands for an integer is equal to the integer
    auto as_int = [this](const tla_valuet &v) -> std::optional<mp_integer>
    {
      if(auto i = int_constant(v))
        return i;
      if(auto n = atom_constant(v))
        return int_atom_value(*n);
      return {};
    };
    auto x = as_int(a), y = as_int(b);
    if(x.has_value() && y.has_value())
      return *x < *y ? -1 : (*y < *x ? 1 : 0);
    auto ka = x.has_value() ? tla_valuet::kindt::INT : a.kind;
    auto kb = y.has_value() ? tla_valuet::kindt::INT : b.kind;
    if(ka != kb)
      return int(ka) < int(kb) ? -1 : 1;
  }
  if(a.kind != b.kind)
    return int(a.kind) < int(b.kind) ? -1 : 1;

  switch(a.kind)
  {
  case tla_valuet::kindt::BOOL:
  case tla_valuet::kindt::ATOM:
  case tla_valuet::kindt::INT:
  {
    if(a.expr.is_constant() && b.expr.is_constant())
    {
      if(a.kind == tla_valuet::kindt::INT)
      {
        auto x = *int_constant(a), y = *int_constant(b);
        return x < y ? -1 : (y < x ? 1 : 0);
      }
      if(a.kind == tla_valuet::kindt::ATOM)
      {
        auto x = atom_text(*atom_constant(a)), y = atom_text(*atom_constant(b));
        return x < y ? -1 : (y < x ? 1 : 0);
      }
      bool x = is_true(a.expr), y = is_true(b.expr);
      return x == y ? 0 : (x ? 1 : -1);
    }
    if(a.expr == b.expr)
      return 0;
    return a.expr < b.expr ? -1 : 1;
  }
  case tla_valuet::kindt::LAZY_SET:
  {
    if(a.lazy != b.lazy)
      return int(a.lazy) < int(b.lazy) ? -1 : 1;
    if(a.args.size() != b.args.size())
      return a.args.size() < b.args.size() ? -1 : 1;
    for(std::size_t i = 0; i < a.args.size(); i++)
      if(int c = compare(*a.args[i], *b.args[i]))
        return c;
    for(std::size_t i = 0; i < a.keys.size() && i < b.keys.size(); i++)
      if(int c = compare(*a.keys[i], *b.keys[i]))
        return c;
    if(a.closure_node != b.closure_node || a.closure_env != b.closure_env)
      return std::less<const void *>{}(a.closure_node, b.closure_node) ||
                 (a.closure_node == b.closure_node &&
                  std::less<const void *>{}(
                    a.closure_env.get(), b.closure_env.get()))
               ? -1
               : 1;
    return 0;
  }
  case tla_valuet::kindt::SET:
  {
    const auto &x = a.elements, &y = b.elements;
    if(x.size() != y.size())
      return x.size() < y.size() ? -1 : 1;
    for(std::size_t i = 0; i < x.size(); i++)
    {
      if(x[i].first != y[i].first)
        return x[i].first < y[i].first ? -1 : 1;
      if(int c = compare(*x[i].second, *y[i].second))
        return c;
    }
    return 0;
  }
  case tla_valuet::kindt::FUN:
    if(a.keys.size() != b.keys.size())
      return a.keys.size() < b.keys.size() ? -1 : 1;
    for(std::size_t i = 0; i < a.keys.size(); i++)
      if(int c = compare(*a.keys[i], *b.keys[i]))
        return c;
    for(std::size_t i = 0; i < a.values.size(); i++)
      if(int c = compare(*a.values[i], *b.values[i]))
        return c;
    return 0;
  }

  return 0;
}

tla_value_ptrt tla_loweringt::normalize(const tla_value_ptrt &v) const
{
  if(v->kind != tla_valuet::kindt::SET)
    return v;

  bool constant = true;
  for(const auto &e : v->elements)
    if(!is_true(e.first) || !is_constant(*e.second))
      constant = false;

  if(!constant)
    return v;

  auto elements = v->elements;
  std::stable_sort(
    elements.begin(),
    elements.end(),
    [this](const auto &a, const auto &b)
    { return compare(*a.second, *b.second) < 0; });
  auto result = std::make_shared<tla_valuet>(tla_valuet::kindt::SET);
  for(auto &e : elements)
    if(
      result->elements.empty() ||
      compare(*result->elements.back().second, *e.second) != 0)
      result->elements.push_back(std::move(e));
  return result;
}

std::optional<std::size_t> tla_loweringt::find_key(
  const std::vector<tla_value_ptrt> &keys,
  const tla_valuet &key) const
{
  for(std::size_t i = 0; i < keys.size(); i++)
    if(compare(*keys[i], key) == 0)
      return i;
  return {};
}

std::string tla_loweringt::kind_name(const tla_valuet &v) const
{
  switch(v.kind)
  {
  case tla_valuet::kindt::BOOL:
    return "a Boolean";
  case tla_valuet::kindt::INT:
    return "an integer";
  case tla_valuet::kindt::ATOM:
    return "a string or model value";
  case tla_valuet::kindt::SET:
  case tla_valuet::kindt::LAZY_SET:
    return "a set";
  case tla_valuet::kindt::FUN:
    return "a function";
  }
  return "a value";
}

std::string tla_loweringt::to_string(const tla_valuet &v) const
{
  switch(v.kind)
  {
  case tla_valuet::kindt::BOOL:
    if(is_true(v.expr))
      return "TRUE";
    if(is_false(v.expr))
      return "FALSE";
    return "<Boolean>";
  case tla_valuet::kindt::INT:
    if(auto c = int_constant(v))
      return integer2string(*c);
    return "<integer>";
  case tla_valuet::kindt::ATOM:
    if(auto c = atom_constant(v))
      return atom_text(*c);
    return "<atom>";
  case tla_valuet::kindt::SET:
  {
    std::string r = "{";
    bool first = true;
    for(const auto &e : v.elements)
    {
      if(!first)
        r += ", ";
      first = false;
      r += to_string(*e.second);
      if(!is_true(e.first))
        r += "?";
    }
    return r + "}";
  }
  case tla_valuet::kindt::LAZY_SET:
    return "<set>";
  case tla_valuet::kindt::FUN:
  {
    std::string r = "(";
    bool first = true;
    for(std::size_t i = 0; i < v.keys.size(); i++)
    {
      if(!first)
        r += " @@ ";
      first = false;
      r += to_string(*v.keys[i]) + " :> " + to_string(*v.values[i]);
    }
    return r + ")";
  }
  }
  return "?";
}

// ---------------------------------------------------------------------
// checks

tla_value_ptrt
tla_loweringt::expect_bool(const tla_value_ptrt &v, const tla_nodet &node)
{
  if(v->kind != tla_valuet::kindt::BOOL)
  {
    add_error(
      true_exprt{}, node, "expected a Boolean, but got " + kind_name(*v));
    return make_bool(false);
  }
  return v;
}

const tla_valuet &tla_loweringt::expect_int(
  const tla_value_ptrt &v,
  const tla_nodet &node,
  const char *what)
{
  if(v->kind == tla_valuet::kindt::ATOM && options.int_atoms)
  {
    auto i = atom_to_int(v, node);
    if(i->kind == tla_valuet::kindt::INT)
    {
      converted_values.push_back(i);
      return *converted_values.back();
    }
  }
  if(v->kind != tla_valuet::kindt::INT)
  {
    error(
      node,
      std::string("type error: ") + what + " expects an integer, but got " +
        kind_name(*v));
  }
  return *v;
}

void tla_loweringt::expect_set(
  const tla_value_ptrt &v,
  const tla_nodet &node,
  const char *what)
{
  if(!v->is_set())
  {
    error(
      node,
      std::string("type error: ") + what + " expects a set, but got " +
        kind_name(*v));
  }
}

// ---------------------------------------------------------------------
// comparisons

exprt tla_loweringt::is_string_value(const tla_valuet &atom) const
{
  PRECONDITION(atom.kind == tla_valuet::kindt::ATOM);
  if(auto c = atom_constant(atom))
    return is_string_atom(*c) ? exprt{true_exprt{}} : exprt{false_exprt{}};
  std::vector<exprt> is_string;
  for(std::size_t i = 0; i < atom_names.size(); i++)
    if(is_string_atom(i))
      is_string.push_back(mk_equal(atom.expr, from_integer(i, atom_type())));
  return mk_disjunction(is_string);
}

std::string tla_loweringt::type_signature(const tla_valuet &v) const
{
  // the type of a value, which does not depend on the state; empty if
  // it does, e.g., for an atom that may be a string or a model value
  if(v.signature.has_value())
    return *v.signature;

  std::string r;
  // true if the elements, keys and values have one type each
  bool homogeneous = true;
  auto same =
    [&homogeneous](const std::set<std::string> &types, const tla_valuet &x)
  {
    if(types.size() > 1 || !x.homogeneous)
      homogeneous = false;
  };
  switch(v.kind)
  {
  case tla_valuet::kindt::BOOL:
    r = "B";
    break;
  case tla_valuet::kindt::INT:
    r = "I";
    break;
  case tla_valuet::kindt::ATOM:
  {
    // strings and model values compare differently with other values
    auto atoms = possible_atoms(v);
    bool strings = false, others = false;
    for(auto a : atoms)
      (is_string_atom(a) ? strings : others) = true;
    if(strings != others)
      r = strings ? "S" : "M";
    break;
  }
  case tla_valuet::kindt::SET:
  {
    std::set<std::string> elements;
    bool constant = true;
    for(const auto &e : v.elements)
    {
      auto s = type_signature(*e.second);
      if(s.empty())
      {
        constant = false;
        break;
      }
      elements.insert(std::move(s));
    }
    if(constant)
    {
      for(const auto &e : v.elements)
        same(elements, *e.second);
      r = "{";
      for(const auto &e : elements)
        r += e + ",";
      r += "}";
    }
    break;
  }
  case tla_valuet::kindt::FUN:
  {
    // the keys (which are constants) and the type of the value of each
    // key; functions with the same signature have the same domain
    r = "[";
    for(std::size_t i = 0; i < v.keys.size(); i++)
    {
      auto s = type_signature(*v.values[i]);
      if(s.empty())
      {
        r.clear();
        break;
      }
      if(!v.values[i]->homogeneous)
        homogeneous = false;
      r += to_string(*v.keys[i]) + ":" + s + ",";
    }
    if(!r.empty())
      r += "]";
    break;
  }
  case tla_valuet::kindt::LAZY_SET:
    break;
  }
  v.signature = r;
  v.homogeneous = !r.empty() && homogeneous;
  return r;
}

exprt tla_loweringt::incomparable_elements(
  const std::vector<std::pair<exprt, tla_value_ptrt>> &a,
  const std::vector<std::pair<exprt, tla_value_ptrt>> &b) const
{
  // one representative per type signature, as the number of pairs
  // would be quadratic otherwise
  auto representatives =
    [this](const std::vector<std::pair<exprt, tla_value_ptrt>> &elements)
  {
    // Values with the same signature compare in the same way with
    // other values, unless they contain sets, whose elements may be
    // guarded; those are grouped only when they are constant.
    std::vector<std::pair<exprt, const tla_valuet *>> result;
    std::map<std::string, std::size_t> seen;
    for(const auto &e : elements)
    {
      auto s = type_signature(*e.second);
      bool group = !s.empty() && e.second->homogeneous &&
                   (s.find('{') == std::string::npos ||
                    (is_true(e.first) && is_constant(*e.second)));
      if(group)
      {
        auto it = seen.find(s);
        if(it != seen.end())
        {
          auto &g = result[it->second].first;
          g = mk_or(g, e.first);
          continue;
        }
        seen[s] = result.size();
      }
      result.emplace_back(e.first, e.second.get());
    }
    return result;
  };

  auto x = representatives(a), y = representatives(b);
  std::vector<exprt> disjuncts;
  for(const auto &e : x)
    for(const auto &f : y)
    {
      auto c = incomparable(*e.second, *f.second);
      if(!is_false(c))
        disjuncts.push_back(mk_and(e.first, mk_and(f.first, c)));
    }
  return mk_disjunction(disjuncts);
}

std::pair<std::size_t, std::size_t>
tla_loweringt::set_size_bounds(const tla_valuet &s) const
{
  PRECONDITION(s.kind == tla_valuet::kindt::SET);
  if(is_constant(s))
  {
    // the number of distinct elements
    std::vector<const tla_valuet *> v;
    for(const auto &e : s.elements)
      v.push_back(e.second.get());
    std::sort(
      v.begin(),
      v.end(),
      [this](const tla_valuet *x, const tla_valuet *y)
      { return compare(*x, *y) < 0; });
    std::size_t n = 0;
    for(std::size_t i = 0; i < v.size(); i++)
      if(i == 0 || compare(*v[i - 1], *v[i]) != 0)
        n++;
    return {n, n};
  }
  const std::size_t max = s.elements.size();
  for(const auto &e : s.elements)
    if(is_true(e.first))
      return {1, max};
  return {0, max};
}

bool tla_loweringt::set_sizes_differ(const tla_valuet &a, const tla_valuet &b)
  const
{
  if(a.kind != tla_valuet::kindt::SET || b.kind != tla_valuet::kindt::SET)
    return false;
  const auto sa = set_size_bounds(a), sb = set_size_bounds(b);
  return sa.second < sb.first || sb.second < sa.first;
}

exprt tla_loweringt::incomparable(const tla_valuet &a, const tla_valuet &b)
  const
{
  using kindt = tla_valuet::kindt;

  {
    // the common case: values of the same type
    auto sa = type_signature(a);
    if(!sa.empty() && a.homogeneous && sa == type_signature(b))
      return false_exprt{};
  }

  if(a.is_set() && b.is_set())
  {
    if(a.kind != kindt::SET || b.kind != kindt::SET)
      return false_exprt{};
    // TLC compares sets of different sizes, e.g., {1} # {"a", "b"}
    // (Specifying Systems, section 14.7.2, rule 3)
    if(set_sizes_differ(a, b))
      return false_exprt{};
    return incomparable_elements(a.elements, b.elements);
  }

  if(a.kind != b.kind)
  {
    if(
      options.int_atoms &&
      ((a.is_atom() && b.is_int()) || (a.is_int() && b.is_atom())))
      return is_string_value(a.is_atom() ? a : b);
    // model values can be compared with everything
    if(a.kind == kindt::ATOM)
      return is_string_value(a);
    if(b.kind == kindt::ATOM)
      return is_string_value(b);
    return true_exprt{};
  }

  if(a.kind == kindt::FUN)
  {
    bool same_keys = a.keys.size() == b.keys.size();
    for(std::size_t i = 0; same_keys && i < a.keys.size(); i++)
      same_keys = compare(*a.keys[i], *b.keys[i]) == 0;
    if(same_keys)
    {
      std::vector<exprt> disjuncts;
      for(std::size_t i = 0; i < a.values.size(); i++)
        disjuncts.push_back(incomparable(*a.values[i], *b.values[i]));
      return mk_disjunction(disjuncts);
    }
    // different domains: TLC compares the keys, which are constants;
    // usually, they all have the same type
    {
      bool same_type = true;
      const auto &first = a.keys.empty() ? b.keys : a.keys;
      if(!first.empty())
      {
        auto s = type_signature(*first.front());
        for(const auto *keys : {&a.keys, &b.keys})
          for(const auto &k : *keys)
            if(!k->homogeneous || type_signature(*k) != s)
              same_type = false;
      }
      if(same_type)
        return false_exprt{};
    }
    std::vector<std::pair<exprt, tla_value_ptrt>> ka, kb;
    for(const auto &k : a.keys)
      ka.emplace_back(true_exprt{}, k);
    for(const auto &k : b.keys)
      kb.emplace_back(true_exprt{}, k);
    return incomparable_elements(ka, kb);
  }

  return false_exprt{};
}

void tla_loweringt::check_comparable(
  const std::vector<std::pair<exprt, tla_value_ptrt>> &elements,
  const tla_nodet &node)
{
  if(elements.size() < 2)
    return;
  // quick exit: all elements have the same type
  {
    const std::string first = type_signature(*elements.front().second);
    bool same = !first.empty() && elements.front().second->homogeneous;
    for(const auto &e : elements)
      if(!same || type_signature(*e.second) != first)
      {
        same = false;
        break;
      }
    if(same)
      return;
  }
  add_error(
    incomparable_elements(elements, elements),
    node,
    "set of values that cannot be compared");
}

exprt tla_loweringt::equal(
  const tla_value_ptrt &a,
  const tla_value_ptrt &b,
  const tla_nodet &node)
{
  if(a == b)
    return true_exprt{};

  if(a->is_set() && b->is_set())
  {
    // sets of different sizes are different, and TLC compares them even
    // when their elements cannot be compared
    if(set_sizes_differ(*a, *b))
      return false_exprt{};
    if(is_constant(*a) && is_constant(*b))
    {
      if(a->kind == tla_valuet::kindt::SET && b->kind == tla_valuet::kindt::SET)
      {
        add_error(
          incomparable(*a, *b),
          node,
          "comparing sets of values that cannot be compared");
        return compare(*a, *b) == 0 ? exprt{true_exprt{}}
                                    : exprt{false_exprt{}};
      }
    }
    return mk_and(subseteq(a, b, node), subseteq(b, a, node));
  }

  if(mixed_atom_int(*a, *b))
  {
    // an integer is compared with an atom that may stand for an integer
    const auto &atom = a->is_atom() ? *a : *b;
    const auto &integer = a->is_atom() ? *b : *a;
    std::vector<exprt> is_string;
    for(std::size_t i = 0; i < atom_names.size(); i++)
      if(is_string_atom(i))
        is_string.push_back(mk_equal(atom.expr, from_integer(i, atom_type())));
    add_error(
      mk_disjunction(is_string), node, "comparing a string with an integer");
    return mk_equal(atom.expr, int_to_atom(integer, node));
  }

  if(a->kind != b->kind)
  {
    // model values are different from everything else; TLC reports an
    // error for other comparisons, including strings with non-strings
    exprt error_condition = true_exprt{};
    const tla_valuet *atom = a->kind == tla_valuet::kindt::ATOM   ? a.get()
                             : b->kind == tla_valuet::kindt::ATOM ? b.get()
                                                                  : nullptr;
    if(atom != nullptr)
    {
      std::vector<exprt> is_string;
      for(std::size_t i = 0; i < atom_names.size(); i++)
        if(is_string_atom(i))
          is_string.push_back(
            mk_equal(atom->expr, from_integer(i, atom_type())));
      error_condition = mk_disjunction(is_string);
    }
    add_error(
      error_condition,
      node,
      "comparing " + kind_name(*a) + " with " + kind_name(*b));
    return false_exprt{};
  }

  switch(a->kind)
  {
  case tla_valuet::kindt::BOOL:
  case tla_valuet::kindt::INT:
  case tla_valuet::kindt::ATOM:
    return mk_equal(a->expr, b->expr);

  case tla_valuet::kindt::FUN:
  {
    bool same_keys = a->keys.size() == b->keys.size();
    for(std::size_t i = 0; same_keys && i < a->keys.size(); i++)
      same_keys = compare(*a->keys[i], *b->keys[i]) == 0;
    if(!same_keys)
    {
      // TLC compares the domains, e.g., a record with a tuple
      add_error(
        incomparable(*a, *b),
        node,
        "comparing functions whose domains cannot be compared");
      return false_exprt{};
    }
    std::vector<exprt> conjuncts;
    for(std::size_t i = 0; i < a->values.size(); i++)
    {
      auto e = equal(a->values[i], b->values[i], node);
      if(is_false(e))
        return e;
      conjuncts.push_back(e);
    }
    return mk_conjunction(conjuncts);
  }

  case tla_valuet::kindt::SET:
  case tla_valuet::kindt::LAZY_SET:
    UNREACHABLE;
  }

  UNREACHABLE;
}

exprt tla_loweringt::member(
  const tla_value_ptrt &e,
  const tla_value_ptrt &s,
  const tla_nodet &node)
{
  if(!s->is_set())
  {
    add_error(
      true_exprt{},
      node,
      "\\in expects a set on the right, but got " + kind_name(*s));
    return false_exprt{};
  }

  if(s->kind == tla_valuet::kindt::SET)
  {
    // fast path for constant elements
    if(is_constant(*e))
    {
      bool all_constant = true;
      for(const auto &x : s->elements)
        if(
          !is_true(x.first) || !is_constant(*x.second) ||
          (x.second->kind != e->kind && !(x.second->is_set() && e->is_set())))
          all_constant = false;
      if(all_constant)
      {
        for(const auto &x : s->elements)
          if(compare(*x.second, *e) == 0)
            return true_exprt{};
        // the elements have the kind of e, but may contain values
        // that cannot be compared, e.g., <<1>> \in {<<"a">>}
        add_error(
          incomparable_elements({{true_exprt{}, e}}, s->elements),
          node,
          "comparing values that cannot be compared");
        return false_exprt{};
      }
    }

    std::vector<exprt> disjuncts;
    for(const auto &x : s->elements)
    {
      // equal() reports an error where TLC does, e.g., for a string
      // compared with an integer
      path.push_back(x.first);
      auto eq = mk_and(x.first, equal(e, x.second, node));
      path.pop_back();
      if(is_true(eq))
        return eq;
      disjuncts.push_back(eq);
    }
    return mk_disjunction(disjuncts);
  }

  // An integer that is represented as an atom (options.int_atoms) is in
  // Nat, Int or a range when the integer that it stands for is; a model
  // value or a string is not.
  if(
    options.int_atoms && e->kind == tla_valuet::kindt::ATOM &&
    (s->lazy == tla_valuet::lazyt::NAT || s->lazy == tla_valuet::lazyt::INT ||
     s->lazy == tla_valuet::lazyt::RANGE))
  {
    std::vector<exprt> disjuncts;
    for(auto a : possible_atoms(*e))
      if(auto i = int_atom_value(a))
        disjuncts.push_back(mk_and(
          mk_equal(e->expr, from_integer(a, atom_type())),
          member(make_int(*i, node), s, node)));
    return mk_disjunction(disjuncts);
  }

  switch(s->lazy)
  {
  case tla_valuet::lazyt::NAT:
    if(e->kind != tla_valuet::kindt::INT)
      return false_exprt{};
    if(e->lo >= 0)
      return true_exprt{};
    if(e->hi < 0)
      return false_exprt{};
    return binary_relation_exprt{e->expr, ID_ge, from_integer(0, int_type())};

  case tla_valuet::lazyt::INT:
    return e->kind == tla_valuet::kindt::INT ? exprt{true_exprt{}}
                                             : exprt{false_exprt{}};

  case tla_valuet::lazyt::STRING:
  {
    if(e->kind != tla_valuet::kindt::ATOM)
      return false_exprt{};
    if(auto c = atom_constant(*e))
      return is_string_atom(*c) ? exprt{true_exprt{}} : exprt{false_exprt{}};
    std::vector<exprt> disjuncts;
    for(std::size_t i = 0; i < atom_names.size(); i++)
      if(is_string_atom(i))
        disjuncts.push_back(mk_equal(e->expr, from_integer(i, atom_type())));
    return mk_disjunction(disjuncts);
  }

  case tla_valuet::lazyt::RANGE:
  {
    if(e->kind != tla_valuet::kindt::INT)
      return false_exprt{};
    const auto &lo = *s->args[0], &hi = *s->args[1];
    exprt c1 = lo.hi <= e->lo ? exprt{true_exprt{}}
               : lo.lo > e->hi
                 ? exprt{false_exprt{}}
                 : exprt{binary_relation_exprt{lo.expr, ID_le, e->expr}};
    exprt c2 = e->hi <= hi.lo ? exprt{true_exprt{}}
               : e->lo > hi.hi
                 ? exprt{false_exprt{}}
                 : exprt{binary_relation_exprt{e->expr, ID_le, hi.expr}};
    return mk_and(c1, c2);
  }

  case tla_valuet::lazyt::FUNSET:
  {
    if(e->kind != tla_valuet::kindt::FUN)
      return false_exprt{};
    auto d = domain_equal(e->keys, s->args[0], node);
    if(is_false(d))
      return d;
    std::vector<exprt> conjuncts{d};
    for(const auto &v : e->values)
    {
      auto m = member(v, s->args[1], node);
      if(is_false(m))
        return m;
      conjuncts.push_back(m);
    }
    return mk_conjunction(conjuncts);
  }

  case tla_valuet::lazyt::RECSET:
  {
    if(e->kind != tla_valuet::kindt::FUN || e->keys.size() != s->keys.size())
      return false_exprt{};
    std::vector<exprt> conjuncts;
    for(std::size_t i = 0; i < s->keys.size(); i++)
    {
      auto k = find_key(e->keys, *s->keys[i]);
      if(!k.has_value())
        return false_exprt{};
      auto m = member(e->values[*k], s->args[i], node);
      if(is_false(m))
        return m;
      conjuncts.push_back(m);
    }
    return mk_conjunction(conjuncts);
  }

  case tla_valuet::lazyt::SUBSET:
    if(!e->is_set())
      return false_exprt{};
    return subseteq(e, s->args[0], node);

  case tla_valuet::lazyt::DIFF:
    return mk_and(
      member(e, s->args[0], node), mk_not(member(e, s->args[1], node)));

  case tla_valuet::lazyt::FILTER:
  {
    auto m = member(e, s->args[0], node);
    if(is_false(m))
      return m;
    path.push_back(m);
    auto p = filter_predicate(*s, e, node);
    path.pop_back();
    return mk_and(m, p);
  }

  case tla_valuet::lazyt::PRODUCT:
  {
    if(e->kind != tla_valuet::kindt::FUN || e->keys.size() != s->args.size())
      return false_exprt{};
    std::vector<exprt> conjuncts;
    for(std::size_t i = 0; i < s->args.size(); i++)
    {
      auto c = int_constant(*e->keys[i]);
      if(!c.has_value() || *c != mp_integer(i + 1))
        return false_exprt{};
      auto m = member(e->values[i], s->args[i], node);
      if(is_false(m))
        return m;
      conjuncts.push_back(m);
    }
    return mk_conjunction(conjuncts);
  }
  }

  UNREACHABLE;
}

exprt tla_loweringt::domain_equal(
  const std::vector<tla_value_ptrt> &keys,
  const tla_value_ptrt &set,
  const tla_nodet &node)
{
  std::vector<std::pair<exprt, tla_value_ptrt>> elements;
  for(const auto &k : keys)
    elements.emplace_back(true_exprt{}, k);
  auto d = make_set(std::move(elements));
  if(set->kind == tla_valuet::kindt::LAZY_SET && is_constant(*set))
  {
    auto s = enumerate(set, node);
    return equal(d, s, node);
  }
  return equal(d, set, node);
}

exprt tla_loweringt::subseteq(
  const tla_value_ptrt &a,
  const tla_value_ptrt &b,
  const tla_nodet &node)
{
  if(!a->is_set() || !b->is_set())
  {
    add_error(true_exprt{}, node, "\\subseteq expects sets");
    return false_exprt{};
  }

  if(a == b)
    return true_exprt{};

  if(a->kind == tla_valuet::kindt::LAZY_SET)
  {
    using lazyt = tla_valuet::lazyt;
    if(is_constant(*a) && is_constant(*b) && compare(*a, *b) == 0)
      return true_exprt{};
    if(a->lazy == lazyt::DIFF || a->lazy == lazyt::FILTER)
    {
      // a subset of the base is a subset of b if the base is
      auto base = subseteq(a->args[0], b, node);
      if(is_true(base))
        return base;
    }
    if(b->kind == tla_valuet::kindt::LAZY_SET)
    {
      // a few structural cases for infinite sets
      if(
        b->lazy == lazyt::INT &&
        (a->lazy == lazyt::NAT || a->lazy == lazyt::INT))
        return true_exprt{};
      if(a->lazy == lazyt::NAT && b->lazy == lazyt::NAT)
        return true_exprt{};
      if(a->lazy == lazyt::STRING && b->lazy == lazyt::STRING)
        return true_exprt{};
      if(a->lazy == lazyt::SUBSET && b->lazy == lazyt::SUBSET)
        return subseteq(a->args[0], b->args[0], node);
    }
    if(
      a->lazy == tla_valuet::lazyt::NAT || a->lazy == tla_valuet::lazyt::INT ||
      a->lazy == tla_valuet::lazyt::STRING)
    {
      unsupported(node, "comparing infinite sets");
    }
    return subseteq(enumerate(a, node), b, node);
  }

  std::vector<exprt> conjuncts;
  for(const auto &x : a->elements)
  {
    auto c = mk_implies(x.first, member(x.second, b, node));
    if(is_false(c))
      return c;
    conjuncts.push_back(c);
  }
  return mk_conjunction(conjuncts);
}

// ---------------------------------------------------------------------
// enumeration

tla_value_ptrt
tla_loweringt::enumerate(const tla_value_ptrt &s, const tla_nodet &node)
{
  if(s->kind == tla_valuet::kindt::SET)
    return s;

  if(s->kind != tla_valuet::kindt::LAZY_SET)
  {
    add_error(true_exprt{}, node, "expected a set, but got " + kind_name(*s));
    return make_set({});
  }

  const std::size_t limit = options.max_enumeration;
  std::vector<std::pair<exprt, tla_value_ptrt>> result;

  switch(s->lazy)
  {
  case tla_valuet::lazyt::NAT:
    unsupported(node, "enumerating the infinite set Nat");
  case tla_valuet::lazyt::INT:
    unsupported(node, "enumerating the infinite set Int");
  case tla_valuet::lazyt::STRING:
    unsupported(node, "enumerating the infinite set STRING");

  case tla_valuet::lazyt::RANGE:
  {
    const auto &lo = *s->args[0], &hi = *s->args[1];
    if(hi.hi < lo.lo)
      return make_set({});
    if(hi.hi - lo.lo + 1 > limit)
      unsupported(
        node,
        "enumerating a range with more than " + std::to_string(limit) +
          " elements" +
          (lo.expr.is_constant() && hi.expr.is_constant() ? std::string{}
                                                          : widening_hint()));
    bool constant = lo.expr.is_constant() && hi.expr.is_constant();
    for(mp_integer i = lo.lo; i <= hi.hi; i += 1)
    {
      auto v = make_int(from_integer(i, int_type()), i, i);
      exprt guard = true_exprt{};
      if(!constant)
      {
        if(i < lo.hi)
          guard = mk_and(guard, binary_relation_exprt{lo.expr, ID_le, v->expr});
        if(i > hi.lo)
          guard = mk_and(guard, binary_relation_exprt{v->expr, ID_le, hi.expr});
      }
      result.emplace_back(guard, v);
    }
    return make_set(std::move(result));
  }

  case tla_valuet::lazyt::FUNSET:
  case tla_valuet::lazyt::RECSET:
  case tla_valuet::lazyt::PRODUCT:
  {
    // keys and the sets of their values
    std::vector<tla_value_ptrt> keys;
    std::vector<tla_value_ptrt> sets;
    if(s->lazy == tla_valuet::lazyt::FUNSET)
    {
      auto d = enumerate(s->args[0], node);
      for(const auto &x : d->elements)
      {
        if(!is_true(x.first) || !is_constant(*x.second))
          unsupported(node, "function sets with a state-dependent domain");
        keys.push_back(x.second);
        sets.push_back(enumerate(s->args[1], node));
      }
    }
    else if(s->lazy == tla_valuet::lazyt::RECSET)
    {
      keys = s->keys;
      for(const auto &a : s->args)
        sets.push_back(enumerate(a, node));
    }
    else
    {
      for(std::size_t i = 0; i < s->args.size(); i++)
      {
        keys.push_back(make_int(from_integer(i + 1, int_type()), i + 1, i + 1));
        sets.push_back(enumerate(s->args[i], node));
      }
    }

    mp_integer count = 1;
    for(const auto &x : sets)
    {
      count *= x->elements.size();
      if(count > limit)
        unsupported(
          node,
          "enumerating a set with more than " + std::to_string(limit) +
            " elements");
    }

    std::vector<std::size_t> index(sets.size(), 0);
    if(count == 0)
      return make_set({});
    while(true)
    {
      exprt guard = true_exprt{};
      std::vector<tla_value_ptrt> values;
      for(std::size_t i = 0; i < sets.size(); i++)
      {
        const auto &x = sets[i]->elements[index[i]];
        guard = mk_and(guard, x.first);
        values.push_back(x.second);
      }
      result.emplace_back(guard, make_fun(keys, values));
      // next combination
      std::size_t i = 0;
      while(i < sets.size())
      {
        if(++index[i] < sets[i]->elements.size())
          break;
        index[i] = 0;
        i++;
      }
      if(i == sets.size())
        break;
    }
    return make_set(std::move(result));
  }

  case tla_valuet::lazyt::DIFF:
  {
    auto a = enumerate(s->args[0], node);
    for(const auto &e : a->elements)
      result.emplace_back(
        mk_and(e.first, mk_not(member(e.second, s->args[1], node))), e.second);
    return make_set(std::move(result));
  }

  case tla_valuet::lazyt::FILTER:
  {
    auto a = enumerate(s->args[0], node);
    for(const auto &e : a->elements)
    {
      path.push_back(e.first);
      auto p = filter_predicate(*s, e.second, node);
      path.pop_back();
      result.emplace_back(mk_and(e.first, p), e.second);
    }
    return make_set(std::move(result));
  }

  case tla_valuet::lazyt::SUBSET:
  {
    auto base = enumerate(s->args[0], node);
    std::size_t n = base->elements.size();
    if(n > 20 || (mp_integer(1) << n) > limit)
      unsupported(
        node,
        "SUBSET of a set with " + std::to_string(n) + " elements is too large");
    for(std::size_t mask = 0; mask < (std::size_t(1) << n); mask++)
    {
      exprt guard = true_exprt{};
      std::vector<std::pair<exprt, tla_value_ptrt>> elements;
      for(std::size_t i = 0; i < n; i++)
        if(mask & (std::size_t(1) << i))
        {
          guard = mk_and(guard, base->elements[i].first);
          elements.emplace_back(true_exprt{}, base->elements[i].second);
        }
      result.emplace_back(guard, make_set(std::move(elements)));
    }
    return make_set(std::move(result));
  }
  }

  UNREACHABLE;
}

// ---------------------------------------------------------------------
// conditional values

tla_value_ptrt tla_loweringt::ite(
  const exprt &c,
  const tla_value_ptrt &a,
  const tla_value_ptrt &b,
  const tla_nodet &node)
{
  if(is_true(c))
    return a;
  if(is_false(c))
    return b;
  if(a == b)
    return a;

  if(a->is_set() && b->is_set())
  {
    auto x = enumerate(a, node), y = enumerate(b, node);
    std::vector<std::pair<exprt, tla_value_ptrt>> elements;
    for(const auto &e : x->elements)
      elements.emplace_back(mk_and(c, e.first), e.second);
    for(const auto &e : y->elements)
      elements.emplace_back(mk_and(mk_not(c), e.first), e.second);
    return make_set(std::move(elements));
  }

  if(a->kind != b->kind)
  {
    if((a->is_atom() && b->is_int()) || (a->is_int() && b->is_atom()))
    {
      // the integer becomes an atom, see tla_lowering_optionst
      if(!options.int_atoms)
        throw tla_needs_int_atomst{};
      exprt ea = a->is_atom() ? a->expr : int_to_atom(*a, node);
      exprt eb = b->is_atom() ? b->expr : int_to_atom(*b, node);
      auto pa = a->is_atom() ? possible_atoms(*a) : int_atoms(*a, node);
      auto pb = b->is_atom() ? possible_atoms(*b) : int_atoms(*b, node);
      if(pa.empty() || pb.empty())
        return make_atom(mk_if(c, ea, eb));
      pa.insert(pa.end(), pb.begin(), pb.end());
      return make_atom(mk_if(c, ea, eb), std::move(pa));
    }
    unsupported(
      node,
      "conditional value that is " + kind_name(*a) + " or " + kind_name(*b));
  }

  switch(a->kind)
  {
  case tla_valuet::kindt::BOOL:
    return make_bool(mk_if(c, a->expr, b->expr));
  case tla_valuet::kindt::INT:
    return make_int(
      mk_if(c, a->expr, b->expr),
      std::min(a->lo, b->lo),
      std::max(a->hi, b->hi));
  case tla_valuet::kindt::ATOM:
  {
    auto pa = possible_atoms(*a), pb = possible_atoms(*b);
    if(pa.empty() || pb.empty())
      return make_atom(mk_if(c, a->expr, b->expr));
    pa.insert(pa.end(), pb.begin(), pb.end());
    return make_atom(mk_if(c, a->expr, b->expr), std::move(pa));
  }
  case tla_valuet::kindt::FUN:
  {
    if(a->keys.size() != b->keys.size())
      unsupported(
        node, "conditional value of functions with different domains");
    for(std::size_t i = 0; i < a->keys.size(); i++)
      if(compare(*a->keys[i], *b->keys[i]) != 0)
        unsupported(
          node, "conditional value of functions with different domains");
    std::vector<tla_value_ptrt> values;
    for(std::size_t i = 0; i < a->values.size(); i++)
      values.push_back(ite(c, a->values[i], b->values[i], node));
    return make_fun(a->keys, values);
  }
  case tla_valuet::kindt::SET:
  case tla_valuet::kindt::LAZY_SET:
    UNREACHABLE;
  }

  UNREACHABLE;
}

tla_value_ptrt tla_loweringt::apply(
  const tla_value_ptrt &f,
  const tla_value_ptrt &arg,
  const tla_nodet &node)
{
  if(f->kind != tla_valuet::kindt::FUN)
  {
    add_error(true_exprt{}, node, "function application to " + kind_name(*f));
    return make_bool(false);
  }

  if(is_constant(*arg))
  {
    auto k = find_key(f->keys, *arg);
    if(k.has_value())
      return f->values[*k];
    add_error(
      true_exprt{},
      node,
      "applying a function to " + to_string(*arg) +
        ", which is not in its domain");
    return f->values.empty() ? make_bool(false) : f->values.front();
  }

  if(f->values.empty())
  {
    add_error(true_exprt{}, node, "applying a function with empty domain");
    return make_bool(false);
  }

  std::vector<exprt> matches;
  for(const auto &k : f->keys)
    matches.push_back(
      arg->kind == k->kind || (arg->is_set() && k->is_set()) ||
          mixed_atom_int(*arg, *k)
        ? equal(arg, k, node)
        : exprt{false_exprt{}});

  add_error(
    mk_not(mk_disjunction(matches)),
    node,
    "applying a function to a value that is not in its domain");

  tla_value_ptrt result = f->values.back();
  for(std::size_t i = f->keys.size() - 1; i-- > 0;)
    result = ite(matches[i], f->values[i], result, node);
  return result;
}

tla_value_ptrt
tla_loweringt::cardinality(const tla_value_ptrt &s, const tla_nodet &node)
{
  auto e = enumerate(s, node);
  const auto &elements = e->elements;

  if(is_constant(*e))
    return make_int(mp_integer(elements.size()), node);

  // count the first occurrence of each element
  exprt sum = from_integer(0, int_type());
  for(std::size_t i = 0; i < elements.size(); i++)
  {
    exprt first = elements[i].first;
    for(std::size_t j = 0; j < i; j++)
    {
      if(
        elements[j].second->kind != elements[i].second->kind &&
        !(elements[j].second->is_set() && elements[i].second->is_set()))
        continue;
      first = mk_and(
        first,
        mk_not(mk_and(
          elements[j].first,
          equal(elements[j].second, elements[i].second, node))));
    }
    if(is_false(first))
      continue;
    exprt one =
      mk_if(first, from_integer(1, int_type()), from_integer(0, int_type()));
    sum = sum.is_constant() &&
              numeric_cast_v<mp_integer>(to_constant_expr(sum)) == 0
            ? one
            : exprt{plus_exprt{sum, one}};
  }
  return make_int(sum, 0, elements.size());
}

tla_value_ptrt tla_loweringt::set_union(
  const tla_value_ptrt &a,
  const tla_value_ptrt &b,
  const tla_nodet &node)
{
  expect_set(a, node, "\\cup");
  expect_set(b, node, "\\cup");
  auto x = enumerate(a, node), y = enumerate(b, node);
  // the elements of each set were checked when the set was built
  if(!x->elements.empty() && !y->elements.empty())
  {
    add_error(
      incomparable_elements(x->elements, y->elements),
      node,
      "set of values that cannot be compared");
  }
  auto elements = x->elements;
  for(const auto &e : y->elements)
    elements.push_back(e);
  return make_set(std::move(elements));
}

tla_value_ptrt tla_loweringt::set_intersection(
  const tla_value_ptrt &a,
  const tla_value_ptrt &b,
  const tla_nodet &node)
{
  expect_set(a, node, "\\cap");
  expect_set(b, node, "\\cap");
  // enumerate the smaller one if one of them is lazy
  auto x = a, y = b;
  if(
    x->kind == tla_valuet::kindt::LAZY_SET && y->kind == tla_valuet::kindt::SET)
    std::swap(x, y);
  x = enumerate(x, node);
  std::vector<std::pair<exprt, tla_value_ptrt>> elements;
  for(const auto &e : x->elements)
    elements.emplace_back(mk_and(e.first, member(e.second, y, node)), e.second);
  return make_set(std::move(elements));
}

tla_value_ptrt tla_loweringt::set_difference(
  const tla_value_ptrt &a,
  const tla_value_ptrt &b,
  const tla_nodet &node)
{
  expect_set(a, node, "\\");
  expect_set(b, node, "\\");
  if(a->kind == tla_valuet::kindt::LAZY_SET)
  {
    using lazyt = tla_valuet::lazyt;
    if(
      a->lazy == lazyt::NAT || a->lazy == lazyt::INT ||
      a->lazy == lazyt::STRING || a->lazy == lazyt::DIFF ||
      a->lazy == lazyt::FILTER)
    {
      return make_lazy(lazyt::DIFF, {a, b});
    }
  }
  auto x = enumerate(a, node);
  std::vector<std::pair<exprt, tla_value_ptrt>> elements;
  for(const auto &e : x->elements)
    elements.emplace_back(
      mk_and(e.first, mk_not(member(e.second, b, node))), e.second);
  return make_set(std::move(elements));
}

// ---------------------------------------------------------------------
// integer arithmetic

tla_value_ptrt tla_loweringt::arith(
  const std::string &op,
  const tla_value_ptrt &a_ptr,
  const tla_value_ptrt &b_ptr,
  const tla_nodet &node)
{
  const auto &a = expect_int(a_ptr, node, op.c_str());
  const auto &b = expect_int(b_ptr, node, op.c_str());

  auto ca = int_constant(a), cb = int_constant(b);

  if(op == "<" || op == ">" || op == "<=" || op == ">=")
  {
    if(ca && cb)
    {
      bool r = op == "<"    ? *ca < *cb
               : op == ">"  ? *ca > *cb
               : op == "<=" ? *ca <= *cb
                            : *ca >= *cb;
      return make_bool(r);
    }
    // decide by the intervals where possible
    if(op == "<" && a.hi < b.lo)
      return make_bool(true);
    if(op == "<" && a.lo >= b.hi)
      return make_bool(false);
    if(op == "<=" && a.hi <= b.lo)
      return make_bool(true);
    if(op == "<=" && a.lo > b.hi)
      return make_bool(false);
    if(op == ">" && a.lo > b.hi)
      return make_bool(true);
    if(op == ">" && a.hi <= b.lo)
      return make_bool(false);
    if(op == ">=" && a.lo >= b.hi)
      return make_bool(true);
    if(op == ">=" && a.hi < b.lo)
      return make_bool(false);
    irep_idt id = op == "<"    ? ID_lt
                  : op == ">"  ? ID_gt
                  : op == "<=" ? ID_le
                               : ID_ge;
    return make_bool(binary_relation_exprt{a.expr, id, b.expr});
  }

  if(ca && cb)
  {
    mp_integer r;
    if(op == "+")
      r = *ca + *cb;
    else if(op == "-")
      r = *ca - *cb;
    else if(op == "*")
      r = *ca * *cb;
    else if(op == "\\div" || op == "%")
    {
      if(*cb == 0 || (op == "%" && *cb < 0))
      {
        add_error(
          true_exprt{},
          node,
          op == "%" ? "the second argument of % must be positive"
                    : "division by zero");
        return make_int(0, node);
      }
      mp_integer q = *ca / *cb, m = *ca % *cb; // truncating
      if(m != 0 && ((m < 0) != (*cb < 0)))
      {
        q -= 1;
        m += *cb;
      }
      r = op == "%" ? m : q;
    }
    else if(op == "^")
    {
      if(*cb < 0)
      {
        add_error(true_exprt{}, node, "negative exponent");
        return make_int(0, node);
      }
      if(*ca == 0 && *cb == 0)
      {
        // as TLC
        add_error(true_exprt{}, node, "0^0 is undefined");
        return make_int(0, node);
      }
      r = 1;
      for(mp_integer i = 0; i < *cb; i += 1)
      {
        r *= *ca;
        if(r > int_max() || r < int_min())
          break;
      }
    }
    else
      unsupported(node, "operator " + op);
    return make_int(r, node);
  }

  if(op == "^")
  {
    if(!cb.has_value())
      unsupported(node, "exponent that depends on the state");
    if(*cb < 0)
    {
      add_error(true_exprt{}, node, "negative exponent");
      return make_int(0, node);
    }
    if(*cb > 64)
      unsupported(node, "large exponent");
    if(*cb == 0)
    {
      // as TLC
      add_error(
        mk_equal(a.expr, from_integer(0, a.expr.type())),
        node,
        "0^0 is undefined");
    }
    tla_value_ptrt r = make_int(1, node);
    for(mp_integer i = 0; i < *cb; i += 1)
      r = arith("*", r, a_ptr, node);
    return r;
  }

  // Compute at the integer width when the intervals show that the
  // result fits, and otherwise wide enough for products, with an
  // overflow check.
  bool fits = false;
  {
    mp_integer l, h;
    if(op == "+")
      l = a.lo + b.lo, h = a.hi + b.hi;
    else if(op == "-")
      l = a.lo - b.hi, h = a.hi - b.lo;
    else if(op == "*")
    {
      mp_integer p[] = {a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi};
      l = *std::min_element(p, p + 4);
      h = *std::max_element(p, p + 4);
    }
    else
    {
      // \div and %: the operands are within range; only MIN \div -1
      // overflows
      l = -std::max(a.lo < 0 ? -a.lo : a.lo, a.hi < 0 ? -a.hi : a.hi);
      h = -l;
    }
    fits = l >= int_min() && h <= int_max();
  }

  // the constant divisor of % and \div, if positive
  if(
    (op == "%" || op == "\\div") && cb.has_value() && *cb > 0 &&
    a.hi - a.lo < 64)
  {
    // a small range: a case split, which avoids division in the
    // formula (the netlist engines mishandle mod, see
    // regression/tla/engines/netlist_mod_property1.smv)
    auto value = [&](const mp_integer &x)
    {
      mp_integer q = x / *cb, m = x % *cb;
      if(m < 0)
      {
        q -= 1;
        m += *cb;
      }
      return op == "%" ? m : q;
    };
    exprt r = from_integer(value(a.hi), int_type());
    mp_integer lo = value(a.hi), hi = value(a.hi);
    for(mp_integer x = a.hi - 1; x >= a.lo; x -= 1)
    {
      auto v = value(x);
      lo = std::min(lo, v);
      hi = std::max(hi, v);
      r = mk_if(
        equal_exprt{a.expr, from_integer(x, int_type())},
        from_integer(v, int_type()),
        r);
    }
    return make_int(r, lo, hi);
  }

  if((op == "%" || op == "\\div") && cb.has_value() && *cb > 0)
  {
    exprt d = from_integer(*cb, int_type());
    exprt zero = from_integer(0, int_type());
    exprt m = mod_exprt{a.expr, d};
    exprt q = div_exprt{a.expr, d};
    if(op == "%")
    {
      // truncating remainder; negative only for negative dividends
      exprt r =
        a.lo >= 0
          ? m
          : exprt{if_exprt{
              binary_relation_exprt{m, ID_lt, zero}, plus_exprt{m, d}, m}};
      return make_int(r, 0, *cb - 1);
    }
    exprt r =
      a.lo >= 0
        ? q
        : exprt{if_exprt{
            and_exprt{
              notequal_exprt{m, zero}, binary_relation_exprt{m, ID_lt, zero}},
            minus_exprt{q, from_integer(1, int_type())},
            q}};
    mp_integer lo_q = a.lo / *cb - 1, hi_q = a.hi / *cb + 1;
    return make_int(r, lo_q, hi_q);
  }

  const std::size_t wide_width =
    fits ? options.int_width : 2 * options.int_width + 2;
  const signedbv_typet wide{wide_width};
  exprt wa = typecast_exprt::conditional_cast(a.expr, wide);
  exprt wb = typecast_exprt::conditional_cast(b.expr, wide);

  mp_integer lo, hi;
  exprt result;

  if(op == "+" || op == "-")
  {
    if(op == "+")
    {
      lo = a.lo + b.lo;
      hi = a.hi + b.hi;
      result = plus_exprt{wa, wb};
    }
    else
    {
      lo = a.lo - b.hi;
      hi = a.hi - b.lo;
      result = minus_exprt{wa, wb};
    }
  }
  else if(op == "*")
  {
    mp_integer p[] = {a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi};
    lo = *std::min_element(p, p + 4);
    hi = *std::max_element(p, p + 4);
    result = mult_exprt{wa, wb};
  }
  else if(op == "\\div" || op == "%")
  {
    exprt zero = from_integer(0, wide);
    if(op == "%")
    {
      if(b.hi <= 0)
      {
        add_error(
          true_exprt{}, node, "the second argument of % must be positive");
        return make_int(0, node);
      }
      if(b.lo <= 0)
        add_error(
          binary_relation_exprt{b.expr, ID_le, from_integer(0, int_type())},
          node,
          "the second argument of % must be positive");
    }
    else
    {
      if(b.lo == 0 && b.hi == 0)
      {
        add_error(true_exprt{}, node, "division by zero");
        return make_int(0, node);
      }
      if(b.lo <= 0 && b.hi >= 0)
        add_error(
          equal_exprt{b.expr, from_integer(0, int_type())},
          node,
          "division by zero");
    }
    // avoid division by zero in the formula
    exprt safe_b = if_exprt{equal_exprt{wb, zero}, from_integer(1, wide), wb};
    exprt q = div_exprt{wa, safe_b};
    exprt m = mod_exprt{wa, safe_b};
    exprt adjust = and_exprt{
      notequal_exprt{m, zero},
      notequal_exprt{
        binary_relation_exprt{m, ID_lt, zero},
        binary_relation_exprt{safe_b, ID_lt, zero}}};
    if(op == "%")
    {
      result = if_exprt{adjust, plus_exprt{m, safe_b}, m};
      lo = 0;
      hi = std::max(b.hi - 1, mp_integer(0));
    }
    else
    {
      result = if_exprt{adjust, minus_exprt{q, from_integer(1, wide)}, q};
      mp_integer m1 =
        std::max(a.lo < 0 ? -a.lo : a.lo, a.hi < 0 ? -a.hi : a.hi);
      lo = -m1 - 1;
      hi = m1 + 1;
    }
  }
  else
    unsupported(node, "operator " + op);

  if(lo < int_min() || hi > int_max())
  {
    // TLC's integers have 32 bits; those of TLA+ are not bounded
    add_condition(
      not_exprt{and_exprt{
        binary_relation_exprt{result, ID_ge, from_integer(int_min(), wide)},
        binary_relation_exprt{result, ID_le, from_integer(int_max(), wide)}}},
      node,
      "integer overflow (see --tla-int-width)",
      options.strict || options.int_width != 32);
  }

  return make_int(typecast_exprt::conditional_cast(result, int_type()), lo, hi);
}
