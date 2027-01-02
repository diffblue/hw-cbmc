/*******************************************************************\

Module: Verilog Simulator State

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_VLSIM_VL_SIMULATOR_STATE_H
#define CPROVER_VLSIM_VL_SIMULATOR_STATE_H

#include <util/irep.h>
#include <util/mp_arith.h>

#include "vl_value.h"

#include <functional>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

class exprt;
class typet;
class verilog_declaratort;

class vl_simulator_statet
{
public:
  // Runtime variable state: identifier -> value
  std::map<irep_idt, vl_valuet> state;

  // Called when the value of a variable or net has changed
  std::function<void(const irep_idt &)> change_handler;

  // Simulation time
  mp_integer current_time = 0;

  // Set when $finish or $fatal is called
  std::optional<int> finish_code;

  // Set when an assertion fails
  bool assertion_failure = false;

  // Evaluates a call of a user-defined function
  std::function<vl_valuet(const exprt &)> function_call_handler;

  // The most recently declared variable for each base name.  The
  // identifiers in the arguments of system tasks are not resolved by the
  // type checker, and this is used to look them up.
  std::map<irep_idt, irep_idt> visible;

  /// The scopes of the identifiers in the arguments of system tasks are
  /// those of the source text: they start with the name of the module, and
  /// have the names of generate blocks without index.  This maps these
  /// scopes to those of the instance that is executed, e.g., 'm.gen.' to
  /// 'top.m1.gen[0].'.  The last entry with the longest match is used.
  using scope_mapt = std::vector<std::pair<std::string, std::string>>;
  const scope_mapt *scope_map = nullptr;
  std::string instance_scope(const std::string &source_scope) const;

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
  /// supported, or when an index has x or z bits.
  std::optional<lvaluet> lvalue(const exprt &lhs);

  /// A part of the left-hand side of an assignment: the \p width bits of
  /// the right-hand side starting with bit \p offset go to \p lvalue.
  struct lvalue_partt
  {
    lvaluet lvalue;
    std::size_t offset, width;
  };

  /// The targets of an assignment to \p lhs, which may be a concatenation.
  /// Parts that are not supported are omitted.
  std::vector<lvalue_partt> lvalue_parts(const exprt &lhs);

  /// The bits selected by a bit-select or part-select of a vector.
  bool select_bits(const exprt &select, mp_integer &bottom, mp_integer &width);

  /// Assign to a variable, or to a range of its bits.  Bits outside of
  /// the variable are not written (1800-2017 11.5.1).
  void assign(const lvaluet &, const vl_valuet &value);
  void assign(const exprt &lhs, const vl_valuet &value);

  /// Sets the value of a variable or net.
  void set(const irep_idt &identifier, const vl_valuet &value);

  /// The value of an expression
  vl_valuet eval(const exprt &);

  /// The value of an expression as an integer, where x and z bits are
  /// replaced by 0.  In particular, the value of a condition with x or z
  /// bits is nonzero iff the condition is true (1800-2017 12.4).
  mp_integer eval_expr(const exprt &expr)
  {
    return eval(expr).number();
  }

protected:
  /// The value of an operator whose operands have no x or z bits.
  std::optional<mp_integer>
  eval_known(const exprt &, const std::vector<mp_integer> &operands);
};

/// The number of bits of a value of the given type
std::size_t vl_type_width(const typet &);

/// The value as stored in a variable of the given type: x and z become 0
/// if the type is two-valued (1800-2017 6.3.1).
vl_valuet vl_convert_to_variable(const vl_valuet &, const typet &);

/// The value of a bit pattern of the given type: negative if the type is
/// signed, and the sign bit is set.
vl_valuet vl_normalize(const vl_valuet &, const typet &);

/// The value \p value, whose type is \p type, extended or truncated to the
/// given number of bits, as a bit pattern (1800-2017 10.7, 11.8.4).
vl_valuet
vl_resize(const vl_valuet &value, const typet &type, std::size_t width);

#endif // CPROVER_VLSIM_VL_SIMULATOR_STATE_H
