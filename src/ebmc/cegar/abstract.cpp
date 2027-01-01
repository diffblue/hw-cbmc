/*******************************************************************\

Module: CEGAR for BMC: Abstraction and Refinement

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "bmc_cegar.h"

#include <vector>

void bmc_cegart::support(literalt l, latch_sett &dest) const
{
  if(l.is_constant())
    return;

  std::vector<bool> seen(netlist.number_of_nodes(), false);
  std::vector<literalt::var_not> stack{l.var_no()};

  while(!stack.empty())
  {
    auto n = stack.back();
    stack.pop_back();

    if(seen[n])
      continue;

    seen[n] = true;

    const auto &node = netlist.get_node(literalt{n, false});

    if(node.is_and())
    {
      if(!node.a.is_constant())
        stack.push_back(node.a.var_no());
      if(!node.b.is_constant())
        stack.push_back(node.b.var_no());
    }
    else if(latch_bits.find(n) != latch_bits.end())
      dest.insert(n);
  }
}

void bmc_cegart::initial_abstraction(literalt p)
{
  // The latches that the property, the assumptions and the
  // constraints depend on directly. The initial-state constraints
  // are not included, as they usually mention all latches.
  visible.clear();

  support(p, visible);

  for(auto a : assumptions)
    support(a, visible);

  for(auto c : netlist.constraints)
    support(c, visible);

  for(auto c : netlist.transition)
    support(c, visible);
}

bool bmc_cegart::refine()
{
  // Add the latches that the next-state functions of the visible
  // latches depend on. Once there are none, the visible latches are
  // closed under dependency, and the abstraction is precise
  // with respect to the property.
  latch_sett new_visible = visible;

  for(auto v : visible)
    support(latch_bits.at(v).next, new_visible);

  if(new_visible.size() == visible.size())
    return false;

  visible = std::move(new_visible);
  return true;
}
