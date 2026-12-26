/*******************************************************************\

Module: Cone of Influence of Netlist Literals

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "netlist_coi.h"

#include <util/message.h>

#include <solvers/sat/satcheck.h>

#include "bmc_map.h"
#include "unwind_netlist.h"

#include <algorithm>
#include <map>
#include <set>

std::size_t netlist_coit::number_of_nodes() const
{
  return std::count(nodes.begin(), nodes.end(), true);
}

/// Split netlist literals into the conjuncts given by their (non-negated)
/// AND nodes.
static bvt flatten_conjunction(const netlistt &netlist, const bvt &literals)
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

namespace
{
class conet
{
public:
  explicit conet(const netlistt &_netlist)
    : netlist(_netlist), nodes(_netlist.number_of_nodes(), false)
  {
    for(auto &[_, var] : netlist.var_map.map)
      if(var.is_latch())
        for(auto &bit : var.bits)
          if(!bit.current.is_constant())
            next_state.emplace(bit.current.var_no(), bit.next);
  }

  void add(literalt l)
  {
    if(!l.is_constant() && !nodes[l.var_no()])
    {
      nodes[l.var_no()] = true;
      stack.push_back(l.var_no());
    }
  }

  // close under the operands of AND nodes and the next-state functions
  void close()
  {
    while(!stack.empty())
    {
      auto n = stack.back();
      stack.pop_back();
      auto &node = netlist.nodes[n];
      if(node.is_and())
      {
        add(node.a);
        add(node.b);
      }
      else
      {
        auto next_it = next_state.find(n);
        if(next_it != next_state.end())
          add(next_it->second);
      }
    }
  }

  // the variables (non-AND nodes) that \p l depends on
  void variables(literalt l, std::set<literalt::var_not> &dest) const
  {
    if(l.is_constant())
      return;
    std::vector<literalt::var_not> todo{l.var_no()};
    std::set<literalt::var_not> seen;
    while(!todo.empty())
    {
      auto n = todo.back();
      todo.pop_back();
      if(!seen.insert(n).second)
        continue;
      auto &node = netlist.nodes[n];
      if(node.is_and())
      {
        if(!node.a.is_constant())
          todo.push_back(node.a.var_no());
        if(!node.b.is_constant())
          todo.push_back(node.b.var_no());
      }
      else
        dest.insert(n);
    }
  }

  const netlistt &netlist;
  std::vector<bool> nodes;

protected:
  std::vector<literalt::var_not> stack;
  std::map<literalt::var_not, literalt> next_state;
};
} // namespace

/// Is the conjunction of \p literals satisfiable?
static bool satisfiable(const netlistt &netlist, const bvt &literals)
{
  null_message_handlert message_handler;
  messaget message{message_handler};
  satcheckt solver{message_handler};
  const bmc_mapt bmc_map{netlist, 1, solver};

  // the AND gates only
  unwind_optionst options;
  options.add_initial_state = false;
  options.add_constraints = false;
  options.add_transition_constraints = false;
  ::unwind(netlist, bmc_map, message, solver, options, 0);

  for(auto l : literals)
    solver.l_set_to_true(bmc_map.translate(0, l));

  return solver.prop_solve() == propt::resultt::P_SATISFIABLE;
}

// Lean model, in lean/netlist_coi/NetlistCoi:
//   Impl/Netlist.lean: Cone, Cone.system
// Lean theorems:
//   Proof/Soundness.lean: coi_sound
netlist_coit netlist_coi(const netlistt &netlist, const bvt &roots)
{
  conet cone{netlist};

  for(auto l : roots)
    cone.add(l);
  for(auto l : netlist.constraints)
    cone.add(l);
  for(auto l : netlist.transition)
    cone.add(l);

  cone.close();

  // The conjuncts of the initial-state constraint that share a variable
  // with the cone join the cone, which may add variables, until saturation.
  auto conjuncts = flatten_conjunction(netlist, netlist.initial);

  std::vector<std::set<literalt::var_not>> conjunct_variables;
  for(auto c : conjuncts)
  {
    conjunct_variables.emplace_back();
    cone.variables(c, conjunct_variables.back());
  }

  std::vector<bool> kept(conjuncts.size(), false);

  for(bool changed = true; changed;)
  {
    changed = false;
    for(std::size_t i = 0; i < conjuncts.size(); i++)
    {
      if(kept[i])
        continue;
      auto &vars = conjunct_variables[i];
      if(std::any_of(
           vars.begin(),
           vars.end(),
           [&cone](literalt::var_not v) { return cone.nodes[v]; }))
      {
        kept[i] = true;
        changed = true;
        cone.add(conjuncts[i]);
        cone.close();
      }
    }
  }

  netlist_coit result;
  bvt dropped;

  for(std::size_t i = 0; i < conjuncts.size(); i++)
  {
    if(kept[i])
      result.initial.push_back(conjuncts[i]);
    else
      dropped.push_back(conjuncts[i]);
  }

  if(!dropped.empty() && !satisfiable(netlist, dropped))
  {
    // There is no initial state. Keep everything.
    result.nodes.assign(netlist.number_of_nodes(), true);
    result.initial = netlist.initial;
    return result;
  }

  // Keep the original structure of the initial-state constraint when no
  // conjunct is dropped; the engines may prefer it.
  if(dropped.empty())
  {
    result.initial = netlist.initial;
    for(auto l : netlist.initial)
      cone.add(l);
    cone.close();
  }

  result.nodes = std::move(cone.nodes);
  return result;
}
