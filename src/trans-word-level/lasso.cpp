/*******************************************************************\

Module: Lasso Constraints

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "lasso.h"

#include <util/expr_iterator.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include "instantiate_word_level.h"

#include <algorithm>

/*******************************************************************\

Function: states_equal

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt states_equal(
  const mp_integer &k,
  const mp_integer &i,
  const std::vector<symbol_exprt> &variables_to_compare)
{
  // We require k<i to avoid the symmetric constraints.
  PRECONDITION(k < i);

  exprt::operandst conjuncts;
  conjuncts.reserve(variables_to_compare.size());

  for(auto &var : variables_to_compare)
  {
    auto i_var = timeframe_symbol(i, var);
    auto k_var = timeframe_symbol(k, var);
    conjuncts.push_back(equal_exprt(i_var, k_var));
  }

  return conjunction(std::move(conjuncts));
}

/*******************************************************************\

Function: lasso_symbol

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

#define LASSO_PREFIX "lasso::"

symbol_exprt lasso_symbol(const mp_integer &k, const mp_integer &i)
{
  // Selects the loop from state i back to state k; see
  // lasso_constraints.
  // We require k<i to avoid the symmetric constraints.
  PRECONDITION(k < i);
  irep_idt lasso_identifier =
    LASSO_PREFIX + integer2string(i) + "-back-to-" + integer2string(k);
  return symbol_exprt(lasso_identifier, bool_typet());
}

/*******************************************************************\

Function: lasso_constraints

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void lasso_constraints(
  decision_proceduret &solver,
  const mp_integer &no_timeframes,
  const namespacet &ns,
  const irep_idt &module_identifier,
  bool loop_choice)
{
  lasso_constraints(
    solver,
    0,
    no_timeframes,
    no_timeframes,
    ns,
    module_identifier,
    loop_choice);
}

/*******************************************************************\

Function: lasso_constraints

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void lasso_constraints(
  decision_proceduret &solver,
  const mp_integer &from_timeframe,
  const mp_integer &to_timeframe,
  const mp_integer &no_timeframes,
  const namespacet &ns,
  const irep_idt &module_identifier,
  bool loop_choice)
{
  PRECONDITION(from_timeframe >= 0);
  PRECONDITION(from_timeframe <= to_timeframe);
  PRECONDITION(to_timeframe <= no_timeframes);

  // The definition of a lasso to state s_i is that there
  // is an identical state s_k = s_i with k<i.
  // "Identical" is defined as "state variables and top-level inputs match".

  std::vector<symbol_exprt> variables_to_compare;

  // Gather the state variables, and the inputs.
  const symbol_tablet &symbol_table = ns.get_symbol_table();
  auto lower = symbol_table.symbol_module_map.lower_bound(module_identifier);
  auto upper = symbol_table.symbol_module_map.upper_bound(module_identifier);

  for(auto it = lower; it != upper; it++)
  {
    const symbolt &symbol = ns.lookup(it->second);

    if(symbol.is_state_var || symbol.is_input)
      variables_to_compare.push_back(symbol.symbol_expr());
  }

  // We sort the set of variables to compare,
  // to get a deterministic formula
  auto ordering = [](const symbol_exprt &a, const symbol_exprt &b)
  { return id2string(a.identifier()) < id2string(b.identifier()); };

  std::sort(variables_to_compare.begin(), variables_to_compare.end(), ordering);

  // Create the constraint
  for(mp_integer i = std::max(from_timeframe, mp_integer{1}); i < to_timeframe;
      ++i)
  {
    for(mp_integer k = 0; k < i; ++k)
    {
      // Is there a loop back from time frame i back to time frame k?
      auto lasso_symbol = ::lasso_symbol(k, i);
      auto equal = states_equal(k, i, variables_to_compare);

      // With loop choice, the lasso symbol selects the loop, and
      // implies that the states match, but matching states do not
      // imply the lasso symbol.  Assumptions on the lasso, e.g., G F p,
      // must only constrain the loop of the counterexample.  When the
      // transition relation is not a function of the state and the
      // inputs, a trace can return to a state and then leave it on a
      // different transition, and the shorter loop between the two
      // visits need not satisfy the assumption.
      // Without loop choice, the equivalence makes the solver report
      // the earliest loop, i.e., a short counterexample.
      if(loop_choice)
        solver.set_to_true(implies_exprt(lasso_symbol, equal));
      else
        solver.set_to_true(equal_exprt(lasso_symbol, equal));
    }
  }
}

/*******************************************************************\

Function: uses_lasso_symbol

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool uses_lasso_symbol(const exprt &expr)
{
  for(auto subexpr_it = expr.depth_cbegin(), subexpr_end = expr.depth_cend();
      subexpr_it != subexpr_end;
      subexpr_it++)
  {
    if(subexpr_it->id() == ID_symbol)
      if(to_symbol_expr(*subexpr_it).identifier().starts_with(LASSO_PREFIX))
      {
        return true;
      }
  }

  return false;
}

/*******************************************************************\

Function: uses_lasso_symbol

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool uses_lasso_symbol(const exprt::operandst &exprs)
{
  for(auto &expr : exprs)
    if(::uses_lasso_symbol(expr))
      return true;
  return false;
}
