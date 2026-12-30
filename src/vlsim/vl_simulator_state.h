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
class typet;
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

  /// A variable, or a range of its bits, as the target of an assignment.
  struct lvaluet
  {
    irep_idt identifier;
    /// set for a bit-select or a part-select
    bool is_select = false;
    /// The internal bit position of the least significant selected bit,
    /// which may be outside of the variable, and the number of bits.
    mp_integer bottom = 0;
    mp_integer width = 0;
    /// the type of the variable
    const typet *type = nullptr;
  };

  /// The target of an assignment to \p lhs.  The indices of selects are
  /// evaluated now.  Returns an empty optional when the target is not
  /// supported.
  std::optional<lvaluet> lvalue(const exprt &lhs);

  /// The bits selected by a bit-select or part-select of a vector.
  bool select_bits(const exprt &select, mp_integer &bottom, mp_integer &width);

  /// Assign to a variable, or to a range of its bits.  Bits outside of
  /// the variable are not written (1800-2017 11.5.1).
  void assign(const lvaluet &, const mp_integer &value);
  void assign(const exprt &lhs, const mp_integer &value);

  /// Assign to the variable \p identifier, which has the given type.
  void assign(
    const irep_idt &identifier,
    const typet &type,
    const mp_integer &value);

  /// The value that a variable of the given type has after \p value is
  /// assigned to it, i.e., without the most significant bits that do not
  /// fit (1800-2017 10.7).
  static mp_integer truncate(const mp_integer &value, const typet &type);

  /// Evaluate an expression to an integer value.
  mp_integer eval_expr(const exprt &);
};

#endif // CPROVER_VLSIM_VL_SIMULATOR_STATE_H
