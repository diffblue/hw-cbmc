/*******************************************************************\

Module: A BDD package for the BDD engine

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// A BDD package for the BDD engine

#include "hw_bdd.h"

#include <util/invariant.h>

#include <algorithm>
#include <chrono>
#include <ostream>

// The terminal node is node 0. Its 'var' is a marker that is neither
// a variable index nor the marker of a free node.
static constexpr std::uint32_t terminal_var = 0xfffffffeu;

hw_bdd_mgrt::hw_bdd_mgrt()
{
  nodes.push_back(nodet{terminal_var, 0, 0, nil, 0});
  resize_cache(1u << 18);
}

hw_bdd_mgrt::~hw_bdd_mgrt() = default;

void hw_bdd_mgrt::resize_cache(std::size_t entries)
{
  cache.assign(entries, cache_entryt{OP_NONE, 0, 0, 0, 0});
  cache_mask = entries - 1;
}

void hw_bdd_mgrt::clear_cache()
{
  std::fill(cache.begin(), cache.end(), cache_entryt{OP_NONE, 0, 0, 0, 0});
}

hw_bddt hw_bdd_mgrt::Var(const std::string &label)
{
  std::uint32_t var = labels.size();
  labels.push_back(label);
  var_level.push_back(var);
  level_var.push_back(var);
  group_first.push_back(var);
  group_size.push_back(1);
  subtables.emplace_back();
  subtables.back().buckets.assign(16, nil);
  return var_bdd(var);
}

hw_bddt hw_bdd_mgrt::var_bdd(unsigned var)
{
  PRECONDITION(var < labels.size());
  return hw_bddt(this, mk(var, 1, 0));
}

void hw_bdd_mgrt::make_group(unsigned first, unsigned size)
{
  PRECONDITION(first + size <= labels.size());
  for(unsigned i = 0; i < size; i++)
  {
    PRECONDITION(var_level[first + i] == var_level[first] + i);
    group_first[first + i] = first;
  }
  group_size[first] = size;
}

void hw_bdd_mgrt::enable_reordering(bool enable, std::size_t first_threshold)
{
  reordering_enabled = enable;
  reorder_threshold = first_threshold;
}

std::uint32_t hw_bdd_mgrt::new_node()
{
  std::uint32_t index;
  if(free_list != nil)
  {
    index = free_list;
    free_list = nodes[index].next;
    free_count--;
  }
  else
  {
    index = nodes.size();
    nodes.push_back(nodet{});
  }
  std::size_t in_use = number_of_nodes();
  if(in_use > peak)
    peak = in_use;
  return index;
}

void hw_bdd_mgrt::free_node(std::uint32_t index)
{
  nodes[index].var = nil;
  nodes[index].next = free_list;
  free_list = index;
  free_count++;
}

void hw_bdd_mgrt::subtable_grow(std::uint32_t var)
{
  subtablet &st = subtables[var];
  std::size_t new_size = st.buckets.size() * 2;
  std::vector<std::uint32_t> new_buckets(new_size, nil);
  std::size_t mask = new_size - 1;
  for(auto head : st.buckets)
  {
    for(std::uint32_t i = head; i != nil;)
    {
      std::uint32_t next = nodes[i].next;
      std::size_t h = hash_node(nodes[i].low, nodes[i].high, mask);
      nodes[i].next = new_buckets[h];
      new_buckets[h] = i;
      i = next;
    }
  }
  st.buckets.swap(new_buckets);
}

void hw_bdd_mgrt::subtable_insert(std::uint32_t var, std::uint32_t index)
{
  subtablet &st = subtables[var];
  if(st.count >= 2 * st.buckets.size())
    subtable_grow(var);
  std::size_t h =
    hash_node(nodes[index].low, nodes[index].high, st.buckets.size() - 1);
  nodes[index].next = st.buckets[h];
  st.buckets[h] = index;
  st.count++;
}

void hw_bdd_mgrt::subtable_remove(std::uint32_t var, std::uint32_t index)
{
  subtablet &st = subtables[var];
  std::size_t h =
    hash_node(nodes[index].low, nodes[index].high, st.buckets.size() - 1);
  std::uint32_t *p = &st.buckets[h];
  while(*p != index)
  {
    INVARIANT(*p != nil, "node must be in its subtable");
    p = &nodes[*p].next;
  }
  *p = nodes[index].next;
  st.count--;
}

// Lean model, in lean/hw_bdd/HwBdd:
//   Impl/Mgr.lean: mk
// Lean theorems:
//   Proof/Mk.lean: mk_eval, mk_wf
std::uint32_t
hw_bdd_mgrt::mk(std::uint32_t var, std::uint32_t low, std::uint32_t high)
{
  if(low == high)
    return low;

  // canonical form: the high edge is regular
  std::uint32_t complement = high & 1;
  low ^= complement;
  high ^= complement;

  subtablet &st = subtables[var];
  std::size_t h = hash_node(low, high, st.buckets.size() - 1);

  for(std::uint32_t i = st.buckets[h]; i != nil; i = nodes[i].next)
  {
    const nodet &n = nodes[i];
    if(n.low == low && n.high == high)
      return (i << 1) | complement;
  }

  std::uint32_t index = new_node();
  nodet &n = nodes[index];
  n.var = var;
  n.low = low;
  n.high = high;
  n.ref = 0;
  ref(low);
  ref(high);
  subtable_insert(var, index);

  return (index << 1) | complement;
}

// cofactors of edge f with respect to the variable at level l
#define COFACTORS(f, l, f0, f1)                                                \
  do                                                                           \
  {                                                                            \
    if(top_level(f) == (l))                                                    \
    {                                                                          \
      const nodet &n_ = nodes[(f) >> 1];                                       \
      f0 = n_.low ^ ((f)&1);                                                   \
      f1 = n_.high ^ ((f)&1);                                                  \
    }                                                                          \
    else                                                                       \
    {                                                                          \
      f0 = f;                                                                  \
      f1 = f;                                                                  \
    }                                                                          \
  } while(false)

// Lean model, in lean/hw_bdd/HwBdd:
//   Impl/Apply.lean: andRec, bddAnd
// Lean theorems:
//   Proof/Apply.lean: andRec_correct, bddAnd_correct, bddOr_correct
std::uint32_t hw_bdd_mgrt::and_rec(std::uint32_t f, std::uint32_t g)
{
  if(f == g)
    return f;
  if(f == (g ^ 1))
    return 1;
  if(f == 0)
    return g;
  if(g == 0)
    return f;
  if(f == 1 || g == 1)
    return 1;

  if(f > g)
    std::swap(f, g);

  std::uint32_t result;
  if(cache_lookup(OP_AND, f, g, 0, result))
    return result;

  std::uint32_t lf = top_level(f), lg = top_level(g);
  std::uint32_t l = std::min(lf, lg);
  std::uint32_t var = level_var[l];
  std::uint32_t f0, f1, g0, g1;
  COFACTORS(f, l, f0, f1);
  COFACTORS(g, l, g0, g1);

  std::uint32_t r1 = and_rec(f1, g1);
  std::uint32_t r0 = and_rec(f0, g0);
  result = mk(var, r0, r1);

  cache_insert(OP_AND, f, g, 0, result);
  return result;
}

// Lean model, in lean/hw_bdd/HwBdd:
//   Impl/Apply.lean: xorRec, bddXor, bddEquiv
// Lean theorems:
//   Proof/Apply.lean: xorRec_correct, bddXor_correct, bddEquiv_correct
std::uint32_t hw_bdd_mgrt::xor_rec(std::uint32_t f, std::uint32_t g)
{
  if(f == g)
    return 1;
  if(f == (g ^ 1))
    return 0;
  if(f == 1)
    return g;
  if(g == 1)
    return f;
  if(f == 0)
    return g ^ 1;
  if(g == 0)
    return f ^ 1;

  std::uint32_t complement = (f ^ g) & 1;
  f &= ~1u;
  g &= ~1u;
  if(f > g)
    std::swap(f, g);

  std::uint32_t result;
  if(cache_lookup(OP_XOR, f, g, 0, result))
    return result ^ complement;

  std::uint32_t lf = top_level(f), lg = top_level(g);
  std::uint32_t l = std::min(lf, lg);
  std::uint32_t var = level_var[l];
  std::uint32_t f0, f1, g0, g1;
  COFACTORS(f, l, f0, f1);
  COFACTORS(g, l, g0, g1);

  std::uint32_t r1 = xor_rec(f1, g1);
  std::uint32_t r0 = xor_rec(f0, g0);
  result = mk(var, r0, r1);

  cache_insert(OP_XOR, f, g, 0, result);
  return result ^ complement;
}

// Lean model, in lean/hw_bdd/HwBdd:
//   Impl/Apply.lean: iteRec, bddIte
// Lean theorems:
//   Proof/Apply.lean: iteRec_correct, bddIte_correct
std::uint32_t
hw_bdd_mgrt::ite_rec(std::uint32_t f, std::uint32_t g, std::uint32_t h)
{
  // terminal cases
  if(f == 0)
    return g;
  if(f == 1)
    return h;
  if(g == f)
    g = 0;
  else if(g == (f ^ 1))
    g = 1;
  if(h == f)
    h = 1;
  else if(h == (f ^ 1))
    h = 0;
  if(g == h)
    return g;
  if(g == 0 && h == 1)
    return f;
  if(g == 1 && h == 0)
    return f ^ 1;
  if(g == 0)
    return and_rec(f ^ 1, h ^ 1) ^ 1; // f | h
  if(g == 1)
    return and_rec(f ^ 1, h); // !f & h
  if(h == 1)
    return and_rec(f, g);
  if(h == 0)
    return and_rec(f, g ^ 1) ^ 1; // !f | g
  if(g == (h ^ 1))
    return xor_rec(f, h);

  // normalise: f regular, g regular
  if(f & 1)
  {
    f ^= 1;
    std::swap(g, h);
  }
  std::uint32_t complement = 0;
  if(g & 1)
  {
    g ^= 1;
    h ^= 1;
    complement = 1;
  }

  std::uint32_t result;
  if(cache_lookup(OP_ITE, f, g, h, result))
    return result ^ complement;

  std::uint32_t l =
    std::min(top_level(f), std::min(top_level(g), top_level(h)));
  std::uint32_t var = level_var[l];
  std::uint32_t f0, f1, g0, g1, h0, h1;
  COFACTORS(f, l, f0, f1);
  COFACTORS(g, l, g0, g1);
  COFACTORS(h, l, h0, h1);

  std::uint32_t r1 = ite_rec(f1, g1, h1);
  std::uint32_t r0 = ite_rec(f0, g0, h0);
  result = mk(var, r0, r1);

  cache_insert(OP_ITE, f, g, h, result);
  return result ^ complement;
}

// Lean model, in lean/hw_bdd/HwBdd:
//   Impl/Quant.lean: existsRec, bddExists, bddForall
// Lean theorems:
//   Proof/Quant.lean: existsRec_correct, bddExists_correct, bddForall_correct
std::uint32_t hw_bdd_mgrt::exists_rec(std::uint32_t f, std::uint32_t cube)
{
  if((f >> 1) == 0 || cube == 0)
    return f;

  std::uint32_t lf = top_level(f);

  // skip the quantified variables above the top of f
  while(cube != 0 && top_level(cube) < lf)
    cube = nodes[cube >> 1].high;

  if(cube == 0)
    return f;

  std::uint32_t result;
  if(cache_lookup(OP_EXISTS, f, cube, 0, result))
    return result;

  std::uint32_t var = level_var[lf];
  std::uint32_t f0, f1;
  COFACTORS(f, lf, f0, f1);

  if(top_level(cube) == lf)
  {
    std::uint32_t rest = nodes[cube >> 1].high;
    std::uint32_t r0 = exists_rec(f0, rest);
    if(r0 == 0)
      result = 0;
    else
    {
      std::uint32_t r1 = exists_rec(f1, rest);
      result = and_rec(r0 ^ 1, r1 ^ 1) ^ 1;
    }
  }
  else
  {
    std::uint32_t r1 = exists_rec(f1, cube);
    std::uint32_t r0 = exists_rec(f0, cube);
    result = mk(var, r0, r1);
  }

  cache_insert(OP_EXISTS, f, cube, 0, result);
  return result;
}

// Lean model, in lean/hw_bdd/HwBdd:
//   Impl/Quant.lean: andExistsRec, bddAndExists
// Lean theorems:
//   Proof/Quant.lean: andExistsRec_correct, bddAndExists_correct
std::uint32_t hw_bdd_mgrt::and_exists_rec(
  std::uint32_t f,
  std::uint32_t g,
  std::uint32_t cube)
{
  if(f == 1 || g == 1 || f == (g ^ 1))
    return 1;
  if(f == 0 && g == 0)
    return 0;
  if(cube == 0)
    return and_rec(f, g);
  if(f == 0)
    return exists_rec(g, cube);
  if(g == 0 || f == g)
    return exists_rec(f, cube);

  std::uint32_t l = std::min(top_level(f), top_level(g));

  while(cube != 0 && top_level(cube) < l)
    cube = nodes[cube >> 1].high;

  if(cube == 0)
    return and_rec(f, g);

  if(f > g)
    std::swap(f, g);

  std::uint32_t result;
  if(cache_lookup(OP_AND_EXISTS, f, g, cube, result))
    return result;

  std::uint32_t var = level_var[l];
  std::uint32_t f0, f1, g0, g1;
  COFACTORS(f, l, f0, f1);
  COFACTORS(g, l, g0, g1);

  if(top_level(cube) == l)
  {
    std::uint32_t rest = nodes[cube >> 1].high;
    std::uint32_t r0 = and_exists_rec(f0, g0, rest);
    if(r0 == 0)
      result = 0;
    else
    {
      std::uint32_t r1 = and_exists_rec(f1, g1, rest);
      result = and_rec(r0 ^ 1, r1 ^ 1) ^ 1;
    }
  }
  else
  {
    std::uint32_t r1 = and_exists_rec(f1, g1, cube);
    std::uint32_t r0 = and_exists_rec(f0, g0, cube);
    result = mk(var, r0, r1);
  }

  cache_insert(OP_AND_EXISTS, f, g, cube, result);
  return result;
}

// Lean model, in lean/hw_bdd/HwBdd:
//   Impl/Rename.lean: renameRec, bddRename
// Lean theorems:
//   Proof/Rename.lean: renameRec_correct, bddRename_correct
std::uint32_t hw_bdd_mgrt::rename_rec(std::uint32_t f, unsigned map_id)
{
  if((f >> 1) == 0)
    return f;

  std::uint32_t complement = f & 1;
  f ^= complement;

  std::uint32_t op = OP_RENAME_BASE + map_id;
  std::uint32_t result;
  if(cache_lookup(op, f, 0, 0, result))
    return result ^ complement;

  const nodet &n = nodes[f >> 1];
  std::uint32_t var = n.var, low = n.low, high = n.high;
  std::uint32_t new_var = rename_maps[map_id][var];

  std::uint32_t r1 = rename_rec(high, map_id);
  std::uint32_t r0 = rename_rec(low, map_id);

  std::uint32_t new_level = var_level[new_var];
  if(new_level < top_level(r0) && new_level < top_level(r1))
    result = mk(new_var, r0, r1);
  else
    result = ite_rec(mk(new_var, 1, 0), r1, r0);

  cache_insert(op, f, 0, 0, result);
  return result ^ complement;
}

// Lean model, in lean/hw_bdd/HwBdd:
//   Impl/Restrict.lean: restrictRec, bddRestrict
// Lean theorems:
//   Proof/Restrict.lean: restrictRec_correct, bddRestrict_correct
std::uint32_t hw_bdd_mgrt::restrict_rec(std::uint32_t f, std::uint32_t c)
{
  if(c == 0 || (f >> 1) == 0)
    return f;
  if(c == 1)
    return f; // no care states; any result is fine
  if(f == c)
    return 0;
  if(f == (c ^ 1))
    return 1;

  std::uint32_t lf = top_level(f), lc = top_level(c);

  if(lc < lf)
  {
    // c's top variable does not occur in f: quantify it from c
    std::uint32_t c0, c1;
    COFACTORS(c, lc, c0, c1);
    std::uint32_t c_or = and_rec(c0 ^ 1, c1 ^ 1) ^ 1;
    return restrict_rec(f, c_or);
  }

  std::uint32_t result;
  if(cache_lookup(OP_RESTRICT, f, c, 0, result))
    return result;

  std::uint32_t var = level_var[lf];
  std::uint32_t f0, f1, c0, c1;
  COFACTORS(f, lf, f0, f1);
  COFACTORS(c, lf, c0, c1);

  if(c0 == 1)
    result = restrict_rec(f1, c1);
  else if(c1 == 1)
    result = restrict_rec(f0, c0);
  else
  {
    std::uint32_t r1 = restrict_rec(f1, c1);
    std::uint32_t r0 = restrict_rec(f0, c0);
    result = mk(var, r0, r1);
  }

  cache_insert(OP_RESTRICT, f, c, 0, result);
  return result;
}

// Public operations

void hw_bdd_mgrt::maintenance()
{
  if(number_of_nodes() > gc_threshold)
  {
    gc();
    std::size_t live = number_of_nodes();
    if(live * 2 > gc_threshold)
      gc_threshold = live * 2;

    // keep the cache in proportion to the number of nodes
    std::size_t want = cache.size();
    while(want < live && want < (1u << 22))
      want *= 2;
    if(want != cache.size())
      resize_cache(want);

    // Reorder when the live nodes have grown beyond the threshold; the
    // next reordering happens when they have doubled again.
    if(reordering_enabled && live > reorder_threshold)
    {
      reorder();
      reorder_threshold = 2 * number_of_nodes();
    }
  }
}

hw_bddt hw_bddt::operator&(const hw_bddt &other) const
{
  mgr->maintenance();
  return hw_bddt(mgr, mgr->and_rec(e, other.e));
}

hw_bddt hw_bddt::operator|(const hw_bddt &other) const
{
  mgr->maintenance();
  return hw_bddt(mgr, mgr->and_rec(e ^ 1, other.e ^ 1) ^ 1);
}

hw_bddt hw_bddt::operator^(const hw_bddt &other) const
{
  mgr->maintenance();
  return hw_bddt(mgr, mgr->xor_rec(e, other.e));
}

hw_bddt hw_bddt::operator==(const hw_bddt &other) const
{
  mgr->maintenance();
  return hw_bddt(mgr, mgr->xor_rec(e, other.e) ^ 1);
}

hw_bddt hw_bdd_mgrt::ite(const hw_bddt &f, const hw_bddt &g, const hw_bddt &h)
{
  maintenance();
  return hw_bddt(this, ite_rec(f.e, g.e, h.e));
}

// Lean model, in lean/hw_bdd/HwBdd:
//   Impl/Quant.lean: cubeOf
// Lean theorems:
//   Proof/Quant.lean: cubeOf_isCube
hw_bddt hw_bdd_mgrt::cube(const std::vector<unsigned> &vars)
{
  maintenance();
  // build bottom-up, in the order of the levels
  std::vector<unsigned> sorted = vars;
  std::sort(
    sorted.begin(),
    sorted.end(),
    [this](unsigned a, unsigned b) { return var_level[a] > var_level[b]; });
  sorted.erase(std::unique(sorted.begin(), sorted.end()), sorted.end());
  std::uint32_t result = 0;
  for(auto v : sorted)
    result = mk(v, 1, result);
  return hw_bddt(this, result);
}

hw_bddt hw_bdd_mgrt::exists(const hw_bddt &f, const hw_bddt &cube)
{
  maintenance();
  return hw_bddt(this, exists_rec(f.e, cube.e));
}

hw_bddt hw_bdd_mgrt::forall(const hw_bddt &f, const hw_bddt &cube)
{
  maintenance();
  return hw_bddt(this, exists_rec(f.e ^ 1, cube.e) ^ 1);
}

hw_bddt
hw_bdd_mgrt::and_exists(const hw_bddt &f, const hw_bddt &g, const hw_bddt &cube)
{
  maintenance();
  return hw_bddt(this, and_exists_rec(f.e, g.e, cube.e));
}

unsigned hw_bdd_mgrt::register_rename(const std::vector<unsigned> &map)
{
  PRECONDITION(map.size() == labels.size());
  rename_maps.push_back(map);
  return rename_maps.size() - 1;
}

hw_bddt hw_bdd_mgrt::rename(const hw_bddt &f, unsigned map_id)
{
  PRECONDITION(map_id < rename_maps.size());
  maintenance();
  return hw_bddt(this, rename_rec(f.e, map_id));
}

hw_bddt hw_bdd_mgrt::restrict_care(const hw_bddt &f, const hw_bddt &c)
{
  maintenance();
  return hw_bddt(this, restrict_rec(f.e, c.e));
}

// Lean model, in lean/hw_bdd/HwBdd:
//   Impl/Support.lean: support
// Lean theorems:
//   Proof/Support.lean: support_correct; Proof/Canon.lean: support_exact
std::vector<unsigned> hw_bdd_mgrt::support(const hw_bddt &f)
{
  std::vector<char> visited(nodes.size(), 0);
  std::vector<char> in_support(labels.size(), 0);
  std::vector<std::uint32_t> stack;
  stack.push_back(f.e >> 1);
  while(!stack.empty())
  {
    std::uint32_t i = stack.back();
    stack.pop_back();
    if(i == 0 || visited[i])
      continue;
    visited[i] = 1;
    in_support[nodes[i].var] = 1;
    stack.push_back(nodes[i].low >> 1);
    stack.push_back(nodes[i].high >> 1);
  }
  std::vector<unsigned> result;
  for(unsigned v = 0; v < labels.size(); v++)
    if(in_support[v])
      result.push_back(v);
  return result;
}

std::size_t hw_bddt::size() const
{
  std::vector<char> visited(mgr->nodes.size(), 0);
  std::vector<std::uint32_t> stack;
  std::size_t count = 0;
  stack.push_back(e >> 1);
  while(!stack.empty())
  {
    std::uint32_t i = stack.back();
    stack.pop_back();
    if(i == 0 || visited[i])
      continue;
    visited[i] = 1;
    count++;
    stack.push_back(mgr->nodes[i].low >> 1);
    stack.push_back(mgr->nodes[i].high >> 1);
  }
  return count;
}

bool hw_bdd_mgrt::one_sat(
  const hw_bddt &f,
  std::map<unsigned, bool> &assignment)
{
  if(f.is_false())
    return false;
  std::uint32_t e = f.e;
  while((e >> 1) != 0)
  {
    const nodet &n = nodes[e >> 1];
    std::uint32_t low = n.low ^ (e & 1), high = n.high ^ (e & 1);
    if(high != 1)
    {
      assignment[n.var] = true;
      e = high;
    }
    else
    {
      assignment[n.var] = false;
      e = low;
    }
  }
  return e == 0;
}

static void cubes_rec(
  hw_bdd_mgrt &mgr,
  const hw_bddt &u,
  const std::string &path,
  std::string &result)
{
  if(u.is_false())
    return;
  else if(u.is_true())
  {
    result += path;
    result += '\n';
    return;
  }

  std::string path_low = path;
  std::string path_high = path;
  if(!path.empty())
  {
    path_low += " & ";
    path_high += " & ";
  }
  path_low += '!' + mgr.label(u.var());
  path_high += mgr.label(u.var());
  cubes_rec(mgr, u.low(), path_low, result);
  cubes_rec(mgr, u.high(), path_high, result);
}

std::string hw_bdd_mgrt::cubes(const hw_bddt &f)
{
  if(f.is_false())
    return "false\n";
  else if(f.is_true())
    return "true\n";
  std::string result;
  cubes_rec(*this, f, "", result);
  return result;
}

std::string cubes(const hw_bddt &u)
{
  return u.mgr->cubes(u);
}

hw_bddt exists(const hw_bddt &u, unsigned var)
{
  hw_bddt c = u.mgr->cube({var});
  return u.mgr->exists(u, c);
}

// Garbage collection

void hw_bdd_mgrt::gc()
{
  gcs++;

  std::vector<std::uint32_t> worklist;
  for(std::uint32_t i = 1; i < nodes.size(); i++)
    if(nodes[i].var != nil && nodes[i].ref == 0)
      worklist.push_back(i);

  while(!worklist.empty())
  {
    std::uint32_t i = worklist.back();
    worklist.pop_back();
    nodet &n = nodes[i];
    subtable_remove(n.var, i);
    std::uint32_t low = n.low >> 1, high = n.high >> 1;
    free_node(i);
    if(low != 0 && --nodes[low].ref == 0)
      worklist.push_back(low);
    if(high != 0 && --nodes[high].ref == 0)
      worklist.push_back(high);
  }

  // Keep the computed-table entries whose nodes all survive; the nodes
  // that survive are unchanged, and hence so is the meaning of the entry.
  auto freed = [this](std::uint32_t e)
  {
    std::uint32_t i = e >> 1;
    return i != 0 && nodes[i].var == nil;
  };

  for(auto &entry : cache)
  {
    if(
      entry.op != OP_NONE && (freed(entry.f) || freed(entry.g) ||
                              freed(entry.h) || freed(entry.result)))
    {
      entry = cache_entryt{OP_NONE, 0, 0, 0, 0};
    }
  }
}

void hw_bdd_mgrt::deref_rec(std::uint32_t e)
{
  std::uint32_t i = e >> 1;
  if(i == 0)
    return;
  PRECONDITION(nodes[i].ref > 0);
  if(--nodes[i].ref != 0)
    return;
  std::vector<std::uint32_t> worklist{i};
  while(!worklist.empty())
  {
    std::uint32_t j = worklist.back();
    worklist.pop_back();
    nodet &n = nodes[j];
    subtable_remove(n.var, j);
    std::uint32_t low = n.low >> 1, high = n.high >> 1;
    free_node(j);
    if(low != 0 && --nodes[low].ref == 0)
      worklist.push_back(low);
    if(high != 0 && --nodes[high].ref == 0)
      worklist.push_back(high);
  }
}

// Reordering

// Lean model, in lean/hw_bdd/HwBdd:
//   Impl/Reorder.lean: swapNode, swapLevel, Order.swap
// Lean theorems:
//   Proof/Reorder.lean: swapNode_eval, swapLevel_eval, swapLevel_wf
void hw_bdd_mgrt::swap_levels(std::uint32_t l)
{
  std::uint32_t x = level_var[l], y = level_var[l + 1];

  // the x-nodes that have a y-child need to be rewritten
  std::vector<std::uint32_t> rewrite;
  {
    subtablet &st = subtables[x];
    if(count_reorder_steps)
      steps += st.buckets.size() + st.count;
    for(auto &head : st.buckets)
    {
      std::uint32_t *p = &head;
      while(*p != nil)
      {
        std::uint32_t i = *p;
        nodet &n = nodes[i];
        bool low_y = (n.low >> 1) != 0 && nodes[n.low >> 1].var == y;
        bool high_y = (n.high >> 1) != 0 && nodes[n.high >> 1].var == y;
        if(low_y || high_y)
        {
          *p = n.next; // unlink
          st.count--;
          rewrite.push_back(i);
        }
        else
          p = &n.next;
      }
    }
  }

  // swap the levels
  var_level[x] = l + 1;
  var_level[y] = l;
  level_var[l] = y;
  level_var[l + 1] = x;

  if(count_reorder_steps)
    steps += rewrite.size();

  for(auto i : rewrite)
  {
    std::uint32_t F0 = nodes[i].low, F1 = nodes[i].high;
    std::uint32_t f00, f01, f10, f11;

    auto cof = [this, y](std::uint32_t f, std::uint32_t &c0, std::uint32_t &c1)
    {
      if((f >> 1) != 0 && nodes[f >> 1].var == y)
      {
        c0 = nodes[f >> 1].low ^ (f & 1);
        c1 = nodes[f >> 1].high ^ (f & 1);
      }
      else
        c0 = c1 = f;
    };

    cof(F0, f00, f01);
    cof(F1, f10, f11);

    std::uint32_t A = mk(x, f00, f10);
    ref(A);
    std::uint32_t B = mk(x, f01, f11);
    ref(B);
    INVARIANT((B & 1) == 0, "high edge stays regular in a swap");

    nodet &n = nodes[i];
    n.var = y;
    n.low = A;
    n.high = B;
    subtable_insert(y, i);

    deref_rec(F0);
    deref_rec(F1);
  }
}

// Lean model, in lean/hw_bdd/HwBdd:
//   Impl/Reorder.lean: swapGroupsSeq, swapSeq
// Lean theorems:
//   Proof/Reorder.lean: swapGroupsSeq_lv, swapGroups_contig, swapSeq_correct
void hw_bdd_mgrt::swap_groups(std::uint32_t l)
{
  // the group starting at level l, and the group after it
  std::uint32_t g1 = group_first[level_var[l]];
  std::uint32_t size1 = group_size[g1];
  std::uint32_t g2 = group_first[level_var[l + size1]];
  std::uint32_t size2 = group_size[g2];

  // move each variable of the second group up through the first
  for(std::uint32_t k = 0; k < size2; k++)
    for(std::uint32_t j = 0; j < size1; j++)
      swap_levels(l + size1 + k - j - 1);
}

void hw_bdd_mgrt::sift_group(std::uint32_t g)
{
  const std::size_t n_levels = labels.size();
  std::uint32_t size = group_size[g];

  auto group_level = [&]() { return var_level[g]; };

  std::size_t best_size = number_of_nodes();
  std::uint32_t best_level = group_level();
  const std::size_t limit_base = best_size;

  // down
  while(group_level() + size < n_levels)
  {
    swap_groups(group_level());
    std::size_t s = number_of_nodes();
    if(s < best_size)
    {
      best_size = s;
      best_level = group_level();
    }
    if(s * 10 > limit_base * sift_max_growth_numerator)
      break;
  }

  // up
  while(group_level() > 0)
  {
    std::uint32_t prev_first = group_first[level_var[group_level() - 1]];
    swap_groups(var_level[prev_first]);
    std::size_t s = number_of_nodes();
    if(s < best_size)
    {
      best_size = s;
      best_level = group_level();
    }
    if(s * 10 > limit_base * sift_max_growth_numerator)
      break;
  }

  // back to the best position
  while(group_level() < best_level)
    swap_groups(group_level());
  while(group_level() > best_level)
  {
    std::uint32_t prev_first = group_first[level_var[group_level() - 1]];
    swap_groups(var_level[prev_first]);
  }
}

void hw_bdd_mgrt::reorder()
{
  auto start = std::chrono::steady_clock::now();
  gc();
  reorderings++;

  // sift the groups in order of decreasing size
  std::vector<std::pair<std::size_t, std::uint32_t>> groups;
  for(std::uint32_t v = 0; v < labels.size(); v++)
    if(group_first[v] == v)
    {
      std::size_t count = 0;
      for(std::uint32_t k = 0; k < group_size[v]; k++)
        count += subtables[v + k].count;
      groups.emplace_back(count, v);
    }

  std::sort(groups.begin(), groups.end(), std::greater<>());

  const std::size_t max_groups = 1000;
  std::size_t sifted = 0;
  for(const auto &g : groups)
  {
    if(sifted++ >= max_groups)
      break;
    // When the work of reordering counts, stop once the step limit is
    // reached; the next operation is then abandoned.
    if(count_reorder_steps && steps > step_limit)
      break;
    sift_group(g.second);
  }

  clear_cache();

  reorder_seconds +=
    std::chrono::duration<double>(std::chrono::steady_clock::now() - start)
      .count();
}
