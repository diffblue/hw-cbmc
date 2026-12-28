/*******************************************************************\

Module: Transition Systems for EBMC

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_EBMC_TRANSITION_SYSTEM_H
#define CPROVER_EBMC_TRANSITION_SYSTEM_H

#include <util/mathematical_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

class transition_systemt
{
public:
  transition_systemt()
    : trans_expr{ID_trans, true_exprt(), true_exprt(), true_exprt(), typet()}
  {
  }

  symbol_tablet symbol_table;
  const symbolt *main_symbol;
  transt trans_expr; // transition system expression

  void output(std::ostream &) const;

  std::vector<symbol_exprt> state_variables() const;
  std::vector<symbol_exprt> inputs() const;

  /// Throws ebmc_errort when the transition system or one of the given
  /// properties depends on a variable of type string, which has no
  /// encoding for the solvers.
  void reject_string_variables(const exprt::operandst &properties) const;
};

#endif // CPROVER_EBMC_TRANSITION_SYSTEM_H
