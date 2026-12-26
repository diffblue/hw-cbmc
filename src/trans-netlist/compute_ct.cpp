/*******************************************************************\

Module: Approximation of CT

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Completeness thresholds from the number of reachable states.
/// Every reachable state is reachable via a path on which all states
/// are different, and hence, with fewer transitions than there are
/// reachable states. The number of reachable states is bounded by the
/// product of the numbers of states that are reachable in each SCC of
/// the latch dependency graph, where the latches that an SCC reads
/// from other SCCs are restricted to the values that are reachable in
/// those SCCs. See lean/completeness_threshold for the proofs.

#include "compute_ct.h"

#include <util/arith_tools.h>
#include <util/invariant.h>

#include "aig_terminals.h"

#include <algorithm>
#include <cstdint>
#include <map>

unsigned compute_ct(const ldgt &ldg)
{
  // 2^10 - 1 > MAX_CT
  if(ldg.latches.size() >= 10)
    return MAX_CT;

  return (1u << ldg.latches.size()) - 1;
}

namespace
{
/// Split netlist literals into the conjuncts given by their
/// (non-negated) AND nodes.
bvt flatten_conjunction(const netlistt &netlist, const bvt &literals)
{
  bvt conjuncts;
  std::vector<literalt> stack(literals.rbegin(), literals.rend());
  std::set<literalt::var_not> visited;

  while(!stack.empty())
  {
    literalt l = stack.back();
    stack.pop_back();

    if(l.is_true())
      continue;

    if(!l.is_constant() && !l.sign() && netlist.nodes[l.var_no()].is_and())
    {
      if(!visited.insert(l.var_no()).second)
        continue; // already flattened
      const auto &node = netlist.nodes[l.var_no()];
      stack.push_back(node.b);
      stack.push_back(node.a);
    }
    else
      conjuncts.push_back(l);
  }

  return conjuncts;
}

/// the states of an SCC that are reachable, as a bitmap indexed by the
/// values of the latches of the SCC; empty if not computed
struct scc_infot
{
  std::vector<literalt::var_not> latches;
  std::vector<bool> reachable;
  bool computed = false;
};

class reachable_states_boundt
{
public:
  reachable_states_boundt(
    const netlistt &_netlist,
    const ldgt &_ldg,
    std::size_t _max_bits)
    : netlist(_netlist),
      ldg(_ldg),
      max_bits(_max_bits),
      terminals(::terminals(_netlist)),
      values(_netlist.number_of_nodes(), 0),
      initial(flatten_conjunction(_netlist, _netlist.initial))
  {
  }

  mp_integer operator()();

protected:
  const netlistt &netlist;
  const ldgt &ldg;
  const std::size_t max_bits;
  const aig_terminalst terminals;

  // scratch space for the simulation, indexed by node
  std::vector<std::uint64_t> values;

  // the conjuncts of the initial-state constraint
  const bvt initial;

  std::vector<scc_infot> sccs;
  std::map<literalt::var_not, std::size_t> scc_of;

  const aig_terminal_sett &support(literalt l) const
  {
    static const aig_terminal_sett empty;
    if(l.is_constant())
      return empty;
    return terminals.at(l.var_no());
  }

  /// SCCs in topological order of the latch dependency graph
  void compute_sccs();

  /// number of reachable states of the given SCC
  mp_integer reachable_states(scc_infot &);

  /// simulate the AIG for 64 assignments to the given variables
  void simulate(
    const std::vector<literalt::var_not> &variables,
    const std::vector<literalt::var_not> &cone,
    std::size_t chunk);

  std::uint64_t value(literalt l) const
  {
    if(l.is_true())
      return ~std::uint64_t(0);
    if(l.is_false())
      return 0;
    auto v = values[l.var_no()];
    return l.sign() ? ~v : v;
  }
};

void reachable_states_boundt::compute_sccs()
{
  std::vector<grapht<ldg_nodet>::node_indext> scc_nr;
  ldg.SCCs(scc_nr);

  // group the latches by SCC
  std::map<std::size_t, std::size_t> scc_index;
  std::vector<scc_infot> unordered;

  for(auto v : ldg.latches)
  {
    auto inserted = scc_index.emplace(scc_nr[v], unordered.size());
    if(inserted.second)
      unordered.emplace_back();
    unordered[inserted.first->second].latches.push_back(v);
  }

  // topological sort of the SCC graph, using Kahn's algorithm
  std::vector<std::set<std::size_t>> successors(unordered.size());
  std::vector<std::size_t> in_degree(unordered.size(), 0);

  for(auto v : ldg.latches)
  {
    auto to = scc_index.at(scc_nr[v]);
    for(auto &edge : ldg[v].in)
    {
      auto from = scc_index.at(scc_nr[edge.first]);
      if(from != to && successors[from].insert(to).second)
        in_degree[to]++;
    }
  }

  std::vector<std::size_t> todo;
  for(std::size_t i = 0; i < unordered.size(); i++)
    if(in_degree[i] == 0)
      todo.push_back(i);

  while(!todo.empty())
  {
    auto i = todo.back();
    todo.pop_back();
    for(auto &v : unordered[i].latches)
      scc_of[v] = sccs.size();
    sccs.push_back(std::move(unordered[i]));
    for(auto j : successors[i])
      if(--in_degree[j] == 0)
        todo.push_back(j);
  }

  INVARIANT(sccs.size() == unordered.size(), "SCC graph is acyclic");
}

void reachable_states_boundt::simulate(
  const std::vector<literalt::var_not> &variables,
  const std::vector<literalt::var_not> &cone,
  std::size_t chunk)
{
  // assignment number 64*chunk+k assigns bit i of that number
  // to variable i
  static const std::uint64_t patterns[6] = {
    0xAAAAAAAAAAAAAAAAull,
    0xCCCCCCCCCCCCCCCCull,
    0xF0F0F0F0F0F0F0F0ull,
    0xFF00FF00FF00FF00ull,
    0xFFFF0000FFFF0000ull,
    0xFFFFFFFF00000000ull};

  for(std::size_t i = 0; i < variables.size(); i++)
  {
    if(i < 6)
      values[variables[i]] = patterns[i];
    else
      values[variables[i]] = ((chunk >> (i - 6)) & 1) ? ~std::uint64_t(0) : 0;
  }

  for(auto n : cone)
  {
    auto &node = netlist.nodes[n];
    values[n] = value(node.a) & value(node.b);
  }
}

mp_integer reachable_states_boundt::reachable_states(scc_infot &scc)
{
  const std::size_t width = scc.latches.size();
  const std::set<literalt::var_not> own(scc.latches.begin(), scc.latches.end());

  // the next-state functions, and the variables they read from
  // outside of the SCC
  std::vector<literalt> next;
  std::set<literalt::var_not> fan_in;

  for(auto v : scc.latches)
  {
    next.push_back(ldg[v].next_state);
    for(auto t : support(ldg[v].next_state))
      if(own.find(t) == own.end())
        fan_in.insert(t);
  }

  // the initial-state constraints that only mention the latches of
  // the SCC; dropping the others yields a superset of the initial states
  std::vector<literalt> scc_initial;
  for(auto l : initial)
  {
    auto &s = support(l);
    if(std::all_of(
         s.begin(),
         s.end(),
         [&own](literalt::var_not v) { return own.find(v) != own.end(); }))
    {
      scc_initial.push_back(l);
    }
  }

  const std::size_t bits = width + fan_in.size();

  if(bits > max_bits || bits >= 64)
    return power(2, width); // all states of the SCC

  std::vector<literalt::var_not> variables = scc.latches;
  variables.insert(variables.end(), fan_in.begin(), fan_in.end());

  // the AND nodes in the cone, in dependency order
  std::vector<literalt::var_not> cone;
  {
    std::set<literalt::var_not> seen(variables.begin(), variables.end());
    std::vector<literalt::var_not> stack;
    auto push = [&](literalt l)
    {
      if(!l.is_constant() && seen.insert(l.var_no()).second)
        stack.push_back(l.var_no());
    };
    for(auto l : next)
      push(l);
    for(auto l : scc_initial)
      push(l);
    while(!stack.empty())
    {
      auto n = stack.back();
      stack.pop_back();
      auto &node = netlist.nodes[n];
      if(node.is_and())
      {
        cone.push_back(n);
        push(node.a);
        push(node.b);
      }
    }
    std::sort(cone.begin(), cone.end());
  }

  // The fan-in latches of the SCCs that are computed are restricted
  // to the values that are reachable in those SCCs. The other fan-in
  // variables are free.
  struct restrictiont
  {
    std::vector<std::size_t> positions; // in 'variables'
    std::vector<bool> allowed;          // indexed by the projection
  };

  std::vector<restrictiont> restrictions;
  {
    std::map<std::size_t, std::vector<std::size_t>> by_scc;
    for(std::size_t i = width; i < variables.size(); i++)
    {
      auto it = scc_of.find(variables[i]);
      if(it != scc_of.end() && sccs[it->second].computed)
        by_scc[it->second].push_back(i);
    }

    for(auto &[s, positions] : by_scc)
    {
      auto &upstream = sccs[s];
      // the bit of each position in the states of the upstream SCC
      std::vector<std::size_t> upstream_bit;
      for(auto p : positions)
      {
        auto it = std::find(
          upstream.latches.begin(), upstream.latches.end(), variables[p]);
        upstream_bit.push_back(it - upstream.latches.begin());
      }

      restrictiont r;
      r.positions = positions;
      r.allowed.resize(std::size_t(1) << positions.size(), false);
      for(std::size_t u = 0; u < upstream.reachable.size(); u++)
      {
        if(!upstream.reachable[u])
          continue;
        std::size_t projection = 0;
        for(std::size_t k = 0; k < upstream_bit.size(); k++)
          projection |= ((u >> upstream_bit[k]) & 1) << k;
        r.allowed[projection] = true;
      }
      restrictions.push_back(std::move(r));
    }
  }

  // the successor state for each assignment, and whether the
  // assignment to the fan-in is allowed
  const std::size_t assignments = std::size_t(1) << bits;
  std::vector<std::uint32_t> successor(assignments);
  std::vector<bool> allowed(assignments, true);
  std::vector<bool> initial_state(std::size_t(1) << width, true);

  for(std::size_t chunk = 0; chunk * 64 < assignments; chunk++)
  {
    simulate(variables, cone, chunk);

    for(std::size_t k = 0; k < 64 && chunk * 64 + k < assignments; k++)
    {
      std::size_t index = chunk * 64 + k;

      std::uint32_t s = 0;
      for(std::size_t i = 0; i < width; i++)
        s |= std::uint32_t((value(next[i]) >> k) & 1) << i;
      successor[index] = s;

      for(auto &r : restrictions)
      {
        std::size_t projection = 0;
        for(std::size_t j = 0; j < r.positions.size(); j++)
          projection |= ((index >> r.positions[j]) & 1) << j;
        if(!r.allowed[projection])
          allowed[index] = false;
      }

      // the initial-state constraints do not depend on the fan-in
      if(index < initial_state.size())
      {
        for(auto l : scc_initial)
          if(!((value(l) >> k) & 1))
            initial_state[index] = false;
      }
    }
  }

  // breadth-first search
  scc.reachable = initial_state;
  std::vector<std::size_t> queue;
  for(std::size_t s = 0; s < initial_state.size(); s++)
    if(initial_state[s])
      queue.push_back(s);

  for(std::size_t q = 0; q < queue.size(); q++)
  {
    for(std::size_t f = 0; f < (std::size_t(1) << fan_in.size()); f++)
    {
      std::size_t index = queue[q] | (f << width);
      if(allowed[index] && !scc.reachable[successor[index]])
      {
        scc.reachable[successor[index]] = true;
        queue.push_back(successor[index]);
      }
    }
  }

  scc.computed = true;
  return queue.size();
}

mp_integer reachable_states_boundt::operator()()
{
  compute_sccs();

  mp_integer product = 1;

  for(auto &scc : sccs)
  {
    product *= reachable_states(scc);
    if(product == 0)
      break; // there is no initial state
  }

  return product;
}
} // namespace

mp_integer reachable_states_bound(
  const netlistt &netlist,
  const ldgt &ldg,
  std::size_t max_bits)
{
  return reachable_states_boundt{netlist, ldg, max_bits}();
}

unsigned compute_ct(const netlistt &netlist, const ldgt &ldg)
{
  auto states = reachable_states_bound(netlist, ldg, 20);

  if(states == 0)
    return 0; // no reachable state

  auto ct = states - 1;

  if(ct >= MAX_CT)
    return MAX_CT;

  return numeric_cast_v<unsigned>(ct);
}
