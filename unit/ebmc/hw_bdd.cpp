/*******************************************************************\

Module: Unit tests for the BDD package of the BDD engine

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <ebmc/hw_bdd.h>
#include <testing-utils/use_catch.h>

#include <algorithm>
#include <cstdint>
#include <random>

// Truth tables over up to 6 variables, as 64-bit masks: bit a is the
// value under the assignment a, where bit v of a is variable v.
static const unsigned N = 6;
using tablet = std::uint64_t;

static tablet var_table(unsigned v)
{
  tablet t = 0;
  for(unsigned a = 0; a < 64; a++)
    if((a >> v) & 1)
      t |= tablet(1) << a;
  return t;
}

static tablet table_of(const hw_bddt &f)
{
  hw_bdd_mgrt &mgr = *f.mgr;
  tablet t = 0;
  for(unsigned a = 0; a < 64; a++)
  {
    // evaluate by walking the BDD
    hw_bddt g = f;
    while(!g.is_constant())
      g = ((a >> g.var()) & 1) ? g.high() : g.low();
    if(g.is_true())
      t |= tablet(1) << a;
  }
  (void)mgr;
  return t;
}

static tablet exists_table(tablet t, unsigned v)
{
  tablet r = 0;
  for(unsigned a = 0; a < 64; a++)
  {
    unsigned a0 = a & ~(1u << v), a1 = a | (1u << v);
    if(((t >> a0) & 1) || ((t >> a1) & 1))
      r |= tablet(1) << a;
  }
  return r;
}

static tablet rename_table(tablet t, const std::vector<unsigned> &map)
{
  // (f[v := map v])(a) = f(a') where a'_v = a_{map v}
  tablet r = 0;
  for(unsigned a = 0; a < 64; a++)
  {
    unsigned b = 0;
    for(unsigned v = 0; v < N; v++)
      if((a >> map[v]) & 1)
        b |= 1u << v;
    if((t >> b) & 1)
      r |= tablet(1) << a;
  }
  return r;
}

SCENARIO("hw_bdd agrees with truth tables")
{
  hw_bdd_mgrt mgr;
  std::vector<hw_bddt> vars;
  for(unsigned v = 0; v < N; v++)
    vars.push_back(mgr.Var("v" + std::to_string(v)));
  // groups of two, as in the engine
  for(unsigned v = 0; v < N; v += 2)
    mgr.make_group(v, 2);

  std::mt19937 rng(1);

  // a pool of random functions
  std::vector<std::pair<hw_bddt, tablet>> pool;
  pool.emplace_back(mgr.True(), ~tablet(0));
  pool.emplace_back(mgr.False(), tablet(0));
  for(unsigned v = 0; v < N; v++)
    pool.emplace_back(vars[v], var_table(v));

  auto pick = [&]() -> std::pair<hw_bddt, tablet> &
  { return pool[rng() % pool.size()]; };

  for(unsigned round = 0; round < 3000; round++)
  {
    auto a = pick(), b = pick(), c = pick();
    unsigned op = rng() % 9;
    hw_bddt r;
    tablet t;
    switch(op)
    {
    case 0:
      r = a.first & b.first;
      t = a.second & b.second;
      break;
    case 1:
      r = a.first | b.first;
      t = a.second | b.second;
      break;
    case 2:
      r = a.first ^ b.first;
      t = a.second ^ b.second;
      break;
    case 3:
      r = !a.first;
      t = ~a.second;
      break;
    case 4:
      r = mgr.ite(a.first, b.first, c.first);
      t = (a.second & b.second) | (~a.second & c.second);
      break;
    case 5:
    {
      std::vector<unsigned> q;
      t = a.second;
      for(unsigned v = 0; v < N; v++)
        if(rng() % 3 == 0)
        {
          q.push_back(v);
          t = exists_table(t, v);
        }
      r = mgr.exists(a.first, mgr.cube(q));
      break;
    }
    case 6:
    {
      std::vector<unsigned> q;
      t = a.second & b.second;
      for(unsigned v = 0; v < N; v++)
        if(rng() % 3 == 0)
        {
          q.push_back(v);
          t = exists_table(t, v);
        }
      r = mgr.and_exists(a.first, b.first, mgr.cube(q));
      break;
    }
    case 7:
    {
      // a random permutation
      std::vector<unsigned> map(N);
      for(unsigned v = 0; v < N; v++)
        map[v] = v;
      std::shuffle(map.begin(), map.end(), rng);
      r = mgr.rename(a.first, mgr.register_rename(map));
      t = rename_table(a.second, map);
      break;
    }
    case 8:
    default:
    {
      // restrict: agrees with a on the care set b
      if(b.first.is_false())
        continue;
      r = mgr.restrict_care(a.first, b.first);
      REQUIRE(((table_of(r) ^ a.second) & b.second) == 0);
      continue;
    }
    }

    REQUIRE(table_of(r) == t);
    // canonicity
    for(const auto &p : pool)
      if(p.second == t)
        REQUIRE(p.first.e == r.e);

    pool.emplace_back(r, t);
    if(pool.size() > 200)
      pool.erase(pool.begin() + 2 + N + rng() % (pool.size() - 2 - N));

    if(round % 500 == 499)
    {
      mgr.reorder();
      for(const auto &p : pool)
        REQUIRE(table_of(p.first) == p.second);
      // groups stay adjacent
      for(unsigned v = 0; v < N; v += 2)
        REQUIRE(mgr.level(v + 1) == mgr.level(v) + 1);
    }

    if(round % 300 == 299)
      mgr.gc();
  }
}
