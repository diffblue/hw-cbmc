/*******************************************************************\

Module: Interpolant AIG

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "itp_aig.h"

#include <util/invariant.h>

#include <solvers/sat/cnf.h>

#include <algorithm>

itp_aigt::litt itp_aigt::leaf(unsigned id)
{
  PRECONDITION(id != leaf_none);
  auto entry = leaf_cache.find(id);
  if(entry != leaf_cache.end())
    return entry->second;
  auto l = new_node({0, 0, id});
  leaf_cache.emplace(id, l);
  return l;
}

// Lean model, in lean/interpolation/Interpolation:
//   Impl/Aig.lean: Formula.not, Formula.land, Formula.lor
// Lean theorems:
//   Proof/Aig.lean: eval_land, eval_lor, leaves_land, leaves_lor
itp_aigt::litt itp_aigt::land(litt a, litt b)
{
  // constant propagation and trivial cases
  if(a == const_false || b == const_false)
    return const_false;
  if(a == const_true)
    return b;
  if(b == const_true)
    return a;
  if(a == b)
    return a;
  if(a == neg(b))
    return const_false;

  if(a > b)
    std::swap(a, b);

  // structural hashing
  const std::uint64_t key = (std::uint64_t(a) << 32) | b;
  auto entry = and_cache.find(key);
  if(entry != and_cache.end())
    return entry->second;

  auto l = new_node({a, b, leaf_none});
  and_cache.emplace(key, l);
  return l;
}

std::vector<std::size_t> itp_aigt::cone(litt l) const
{
  // Nodes are created after their operands, so increasing node
  // numbers are a topological order.
  std::vector<bool> in_cone(nodes.size(), false);
  std::vector<std::size_t> stack{node_of(l)};
  std::vector<std::size_t> result;

  while(!stack.empty())
  {
    auto n = stack.back();
    stack.pop_back();
    if(n == 0 || in_cone[n])
      continue;
    in_cone[n] = true;
    result.push_back(n);
    if(!is_leaf(n))
    {
      stack.push_back(node_of(nodes[n].a));
      stack.push_back(node_of(nodes[n].b));
    }
  }

  std::sort(result.begin(), result.end());
  return result;
}

std::size_t itp_aigt::cone_size(litt l) const
{
  std::size_t count = 0;
  for(auto n : cone(l))
    if(!is_leaf(n))
      count++;
  return count;
}

bool itp_aigt::evaluate(litt l, const std::function<bool(unsigned)> &leaf_value)
  const
{
  std::vector<bool> value(nodes.size(), false);

  for(auto n : cone(l))
  {
    if(is_leaf(n))
      value[n] = leaf_value(nodes[n].leaf);
    else
    {
      auto a = nodes[n].a, b = nodes[n].b;
      value[n] =
        (value[node_of(a)] != sign_of(a)) && (value[node_of(b)] != sign_of(b));
    }
  }

  return value[node_of(l)] != sign_of(l);
}

literalt itp_aigt::encode(
  litt l,
  cnft &dest,
  const std::function<literalt(unsigned)> &leaf_literal) const
{
  std::unordered_map<std::size_t, literalt> map;
  map[0] = const_literal(false);

  auto translate = [&map](litt x) { return map.at(node_of(x)) ^ sign_of(x); };

  for(auto n : cone(l))
  {
    if(is_leaf(n))
      map[n] = leaf_literal(nodes[n].leaf);
    else
      map[n] = dest.land(translate(nodes[n].a), translate(nodes[n].b));
  }

  return translate(l);
}

itp_aigt::litt itp_aigt::copy(
  const itp_aigt &src,
  litt l,
  const std::function<litt(unsigned)> &leaf_map)
{
  std::unordered_map<std::size_t, litt> map;
  map[0] = const_false;

  auto translate = [&map](litt x) { return map.at(node_of(x)) ^ sign_of(x); };

  for(auto n : src.cone(l))
  {
    if(src.is_leaf(n))
      map[n] = leaf_map(src.nodes[n].leaf);
    else
      map[n] = land(translate(src.nodes[n].a), translate(src.nodes[n].b));
  }

  return translate(l);
}
