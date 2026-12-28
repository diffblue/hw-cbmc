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
#include <string>
#include <variant>

class exprt;
class typet;
class verilog_declaratort;

class vl_simulator_statet
{
public:
  /// The value of a variable or an expression: a string for the type
  /// 'string', and an integer otherwise.
  using valuet = std::variant<mp_integer, std::string>;

  // Runtime variable state: identifier -> value
  std::map<irep_idt, valuet> state;

  // Simulation time
  mp_integer current_time = 0;

  // Set when $finish or $fatal is called
  std::optional<int> finish_code;

  // Set when an assertion fails
  bool assertion_failure = false;

  // Evaluates a call of a user-defined function
  std::function<valuet(const exprt &)> function_call_handler;

  // Evaluates a call of $sformatf
  std::function<std::string(const exprt &)> sformatf_handler;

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
    /// Set for the character of a string with index 'bottom'.
    bool is_string_character = false;
  };

  /// The target of an assignment to \p lhs.  The indices of selects are
  /// evaluated now.  Returns an empty optional when the target is not
  /// supported.
  std::optional<lvaluet> lvalue(const exprt &lhs);

  /// The bits selected by a bit-select or part-select of a vector.
  bool select_bits(const exprt &select, mp_integer &bottom, mp_integer &width);

  /// Assign to a variable, or to a range of its bits.  Bits outside of
  /// the variable are not written (1800-2017 11.5.1).
  void assign(const lvaluet &, const valuet &value);
  void assign(const exprt &lhs, const valuet &value);

  /// Evaluate an expression.  The value is a string if and only if
  /// is_string holds for the expression.
  valuet eval(const exprt &);

  /// Evaluate an expression to an integer value.  The value of a string is
  /// that of the string literal with the same characters.
  mp_integer eval_expr(const exprt &);

  /// Evaluate an expression for which is_string holds.
  std::string eval_string(const exprt &);

  /// Has the expression the type 'string'?  This does not hold for string
  /// literals, which are integral.
  static bool is_string(const exprt &);

protected:
  std::string integral_to_string(const exprt &);
};

/// The value of a string literal, with or without the type cast added by
/// the type checker, and nothing for other expressions.
std::optional<std::string> string_literal_value(const exprt &);

/// Is this a call of $sformatf?
bool is_sformatf_call(const exprt &);

#endif // CPROVER_VLSIM_VL_SIMULATOR_STATE_H
