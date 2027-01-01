/*******************************************************************\

Module: Transition Systems represented by an AIG

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "transition_aig.h"

#include <unordered_set>

bvt transition_aigt::initial_state() const
{
  bvt result = initial;

  for(const auto &reg : registers)
    if(reg.init.is_constant())
      result.emplace_back(reg.node, reg.init.is_false());

  return result;
}

bvt flatten_conjunction(const aigt &aig, const bvt &literals)
{
  // This uses an explicit stack, as the conjunction may be deep, and
  // visits shared AND nodes once.
  bvt conjuncts;
  std::vector<literalt> stack(literals.rbegin(), literals.rend());
  std::unordered_set<literalt::var_not> visited;

  while(!stack.empty())
  {
    literalt l = stack.back();
    stack.pop_back();

    if(l.is_true())
      continue;

    if(!l.is_constant() && !l.sign() && aig.get_node(l).is_and())
    {
      if(!visited.insert(l.var_no()).second)
        continue; // already flattened
      const auto &node = aig.get_node(l);
      stack.push_back(node.b);
      stack.push_back(node.a);
    }
    else
      conjuncts.push_back(l);
  }

  return conjuncts;
}
