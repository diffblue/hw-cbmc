/*******************************************************************\

Module: Verilog Simulator State

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_VLSIM_VL_SIMULATOR_STATE_H
#define CPROVER_VLSIM_VL_SIMULATOR_STATE_H

#include <util/irep.h>
#include <util/mp_arith.h>

#include <functional>
#include <map>
#include <optional>

class exprt;
class verilog_declaratort;

class vl_simulator_statet
{
public:
  // Runtime variable state: identifier -> value
  std::map<irep_idt, mp_integer> state;

  // Simulation time
  mp_integer current_time = 0;

  // Set when $finish or $fatal is called
  std::optional<int> finish_code;

  // Set when an assertion fails
  bool assertion_failure = false;

  // Evaluates a call of a user-defined function
  std::function<mp_integer(const exprt &)> function_call_handler;

  // The most recently declared variable for each base name.  The
  // identifiers in the arguments of system tasks are not resolved by the
  // type checker, and this is used to look them up.
  std::map<irep_idt, irep_idt> visible;

  /// The state key of a declared variable.
  irep_idt declarator_identifier(const verilog_declaratort &) const;

  /// The state key of a variable reference.
  irep_idt lookup_key(const exprt &) const;

  /// Assign to a variable.
  void assign(const exprt &lhs, const mp_integer &value);

  /// Evaluate an expression to an integer value.
  mp_integer eval_expr(const exprt &);
};

#endif // CPROVER_VLSIM_VL_SIMULATOR_STATE_H
