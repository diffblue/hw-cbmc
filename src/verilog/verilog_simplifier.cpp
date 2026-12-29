/*******************************************************************\

Module: Verilog Expression Simplifier

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "verilog_simplifier.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/expr_util.h>
#include <util/mathematical_types.h>
#include <util/simplify_expr.h>

#include <ebmc/ebmc_error.h>

#include "aval_bval_encoding.h"
#include "convert_literals.h"
#include "verilog_expr.h"
#include "verilog_types.h"

#include <algorithm>
#include <optional>

static constant_exprt
countones(const constant_exprt &expr, const namespacet &ns)
{
  // Count the number of 1 bits. For four-valued operands, x/z bits
  // do not count as ones (IEEE 1800-2017 20.9).
  exprt operand = expr;

  if(is_four_valued(operand.type()))
  {
    // encode into aval/bval, then count known 1 bits (aval & ~bval).
    // popcount needs an unsigned bit-vector (not a plain bv) to fold.
    auto encoded = lower_to_aval_bval(to_constant_expr(operand));
    auto width = aval_bval_width(encoded.type());
    operand = typecast_exprt{
      bitand_exprt{aval(encoded), bitnot_exprt{bval(encoded)}},
      unsignedbv_typet{width}};
  }

  // lower to popcount and try simplifier
  auto simplified =
    simplify_expr(popcount_exprt{operand, verilog_int_typet{}.lower()}, ns);

  if(!simplified.is_constant())
  {
    throw ebmc_errort() << "failed to simplify constant $countones";
  }
  else
    return to_constant_expr(simplified);
}

static constant_exprt onehot(const constant_exprt &expr, const namespacet &ns)
{
  if(numeric_cast_v<mp_integer>(countones(expr, ns)) == 1)
    return true_exprt();
  else
    return false_exprt();
}

static constant_exprt onehot0(const constant_exprt &expr, const namespacet &ns)
{
  // at most one bit is set
  if(numeric_cast_v<mp_integer>(countones(expr, ns)) <= 1)
    return true_exprt();
  else
    return false_exprt();
}

/// Constant folding for the operators on strings, 1800-2017 6.16.
/// \pre All operands are constants.
/// \return nothing when \p expr is not one of these operators
static std::optional<exprt> simplify_string_operator(const exprt &expr)
{
  auto &operands = expr.operands();

  auto string_operand = [&operands](std::size_t i) -> std::string
  { return id2string(to_constant_expr(operands[i]).get_value()); };

  if(expr.type().id() == ID_verilog_string)
  {
    std::string result;

    if(expr.id() == ID_typecast)
    {
      auto value = numeric_cast<mp_integer>(to_constant_expr(operands[0]));
      if(!value.has_value())
        return {};
      if(*value < 0)
        *value += power(2, to_bitvector_type(operands[0].type()).get_width());
      result = integer_to_verilog_string(*value);
    }
    else if(expr.id() == ID_concatenation)
    {
      for(std::size_t i = 0; i < operands.size(); i++)
        result += string_operand(i);
    }
    else if(expr.id() == ID_replication)
    {
      auto times = numeric_cast<mp_integer>(to_constant_expr(operands[0]));
      if(!times.has_value())
        return {};
      for(mp_integer i = 0; i < *times; ++i)
        result += string_operand(1);
    }
    else
      return {};

    return constant_exprt{result, expr.type()};
  }

  if(
    expr.id() == ID_typecast && operands[0].type().id() == ID_verilog_string &&
    (expr.type().id() == ID_unsignedbv || expr.type().id() == ID_signedbv))
  {
    const auto width = to_bitvector_type(expr.type()).get_width();
    return constant_exprt{
      integer2bvrep(verilog_string_to_integer(string_operand(0)), width),
      expr.type()};
  }

  if(
    operands.size() == 2 && operands[0].type().id() == ID_verilog_string &&
    operands[1].type().id() == ID_verilog_string)
  {
    const int comparison = string_operand(0).compare(string_operand(1));

    if(expr.id() == ID_equal || expr.id() == ID_verilog_case_equality)
      return make_boolean_expr(comparison == 0);
    else if(expr.id() == ID_notequal || expr.id() == ID_verilog_case_inequality)
      return make_boolean_expr(comparison != 0);
    else if(expr.id() == ID_lt)
      return make_boolean_expr(comparison < 0);
    else if(expr.id() == ID_le)
      return make_boolean_expr(comparison <= 0);
    else if(expr.id() == ID_gt)
      return make_boolean_expr(comparison > 0);
    else if(expr.id() == ID_ge)
      return make_boolean_expr(comparison >= 0);
  }

  return {};
}

static exprt verilog_simplifier_rec(exprt expr, const namespacet &ns)
{
  // Remember the Verilog type.
  auto expr_verilog_type = expr.type().get(ID_C_verilog_type);
  auto expr_identifier = expr.type().get(ID_C_identifier);

  // Remember the source location.
  auto location = expr.source_location();

  // Restores the annotations above on the given expression.
  auto restore_annotations =
    [&expr_verilog_type, &expr_identifier, &location](exprt result) -> exprt
  {
    if(expr_verilog_type != irep_idt())
      result.type().set(ID_C_verilog_type, expr_verilog_type);

    if(expr_identifier != irep_idt())
      result.type().set(ID_C_identifier, expr_identifier);

    if(location.is_not_nil())
      result.add_source_location() = location;

    return result;
  };

  // The conditional operator is short-circuited: 1800-2017 11.4.11 says
  // that the second operand is evaluated when the condition is true, and
  // the third operand is evaluated when the condition is false. Both
  // operands are evaluated only when the condition is ambiguous, in which
  // case the type checker has rewritten the expression already.
  if(expr.id() == ID_if)
  {
    auto &if_expr = to_if_expr(expr);
    if_expr.cond() = verilog_simplifier_rec(if_expr.cond(), ns);

    if(if_expr.cond() == true)
      return restore_annotations(
        verilog_simplifier_rec(if_expr.true_case(), ns));
    else if(if_expr.cond() == false)
      return restore_annotations(
        verilog_simplifier_rec(if_expr.false_case(), ns));
  }

  // Operands of a concatenation that have zero width do not contribute
  // anything to the result (1800-2017 11.4.12.1). Remove them, to enable
  // the simplification of the remaining operands.
  if(expr.id() == ID_concatenation)
  {
    auto is_zero_width = [](const exprt &op)
    {
      auto bitvector_type = type_try_dynamic_cast<bitvector_typet>(op.type());
      return bitvector_type != nullptr && bitvector_type->get_width() == 0;
    };

    auto &operands = expr.operands();

    // Do not create an empty concatenation.
    if(!std::all_of(operands.begin(), operands.end(), is_zero_width))
    {
      operands.erase(
        std::remove_if(operands.begin(), operands.end(), is_zero_width),
        operands.end());
    }
  }

  // Do any operands first.
  bool operands_are_constant = true;

  for(auto &op : expr.operands())
  {
    // recursive call
    op = verilog_simplifier_rec(op, ns);
    if(!op.is_constant())
      operands_are_constant = false;
  }

  // Are all operands constants now?
  if(!operands_are_constant)
    return expr; // give up

  if(auto string_result = simplify_string_operator(expr))
    return restore_annotations(std::move(*string_result));

  auto make_all_ones = [](const typet &type) -> exprt
  {
    if(type.id() == ID_unsignedbv)
    {
      return from_integer(
        power(2, to_unsignedbv_type(type).get_width()) - 1, type);
    }
    else if(type.id() == ID_signedbv)
    {
      return from_integer(-1, type);
    }
    else if(type.id() == ID_bool)
      return true_exprt{};
    else
      PRECONDITION(false);
  };

  if(expr.id() == ID_reduction_or)
  {
    // The simplifier doesn't know how to simplify reduction_or
    auto &reduction_or = to_reduction_or_expr(expr);
    expr = notequal_exprt(
      reduction_or.op(), from_integer(0, reduction_or.op().type()));
  }
  else if(expr.id() == ID_reduction_nor)
  {
    // The simplifier doesn't know how to simplify reduction_nor
    auto &reduction_nor = to_reduction_nor_expr(expr);
    expr = equal_exprt(
      reduction_nor.op(), from_integer(0, reduction_nor.op().type()));
  }
  else if(expr.id() == ID_reduction_and)
  {
    // The simplifier doesn't know how to simplify reduction_and
    auto &reduction_and = to_reduction_and_expr(expr);
    expr =
      equal_exprt{reduction_and.op(), make_all_ones(reduction_and.op().type())};
  }
  else if(expr.id() == ID_reduction_nand)
  {
    // The simplifier doesn't know how to simplify reduction_nand
    auto &reduction_nand = to_reduction_nand_expr(expr);
    expr = notequal_exprt{
      reduction_nand.op(), make_all_ones(reduction_nand.op().type())};
  }
  else if(expr.id() == ID_reduction_xor)
  {
    // The simplifier doesn't know how to simplify reduction_xor
    // Lower to countones.
    auto &reduction_xor = to_reduction_xor_expr(expr);
    auto ones = countones(to_constant_expr(reduction_xor.op()), ns);
    expr = extractbit_exprt{ones, from_integer(0, natural_typet{})};
  }
  else if(expr.id() == ID_reduction_xnor)
  {
    // The simplifier doesn't know how to simplify reduction_xnor
    // Lower to countones.
    auto &reduction_xnor = to_reduction_xnor_expr(expr);
    auto ones = countones(to_constant_expr(reduction_xnor.op()), ns);
    expr = not_exprt{extractbit_exprt{ones, from_integer(0, natural_typet{})}};
  }
  else if(expr.id() == ID_replication)
  {
    auto &replication = to_replication_expr(expr);
    auto times = numeric_cast_v<std::size_t>(replication.times());

    if(times == 0)
    {
      // A zero replication constant yields a zero-width result
      // (1800-2017 11.4.12.1). Avoid an empty concatenation.
      expr = from_integer(0, expr.type());
    }
    else
    {
      // lower to a concatenation
      exprt::operandst ops{times, replication.op()};
      expr = concatenation_exprt{std::move(ops), expr.type()};
    }
  }
  else if(expr.id() == ID_onehot)
  {
    auto &op = to_onehot_expr(expr).op();
    if(op.is_constant())
      expr = onehot(to_constant_expr(op), ns);
  }
  else if(expr.id() == ID_onehot0)
  {
    auto &op = to_onehot0_expr(expr).op();
    if(op.is_constant())
      expr = onehot0(to_constant_expr(op), ns);
  }

  // We fall back to the simplifier to approximate
  // the standard's definition of 'constant expression'.
  auto simplified_expr = simplify_expr(expr, ns);

  // Restore the Verilog type and the source location, if any.
  return restore_annotations(std::move(simplified_expr));
}

exprt verilog_simplifier(exprt expr, const namespacet &ns)
{
  return verilog_simplifier_rec(expr, ns);
}
