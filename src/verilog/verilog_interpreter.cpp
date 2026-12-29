/*******************************************************************\

Module: Verilog Synthesis

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/ebmc_util.h>
#include <util/expr_util.h>

#include "aval_bval_encoding.h"
#include "verilog_bits.h"
#include "verilog_expr.h"
#include "verilog_layout.h"
#include "verilog_typecheck.h"
#include "verilog_types.h"

#include <algorithm>

/// The digits 0/1/x/z of the given constant, the most significant one first,
/// or an empty optional if the expression is not a constant vector.
static std::optional<std::string> vector_digits(const exprt &expr)
{
  if(!expr.is_constant() || !is_vector_or_bool(expr.type()))
    return {};

  auto &type = vector_type(expr.type());
  auto &value = to_constant_expr(expr).get_value();

  if(type.id() == ID_bool)
    return std::string{expr == true ? "1" : "0"};
  else if(is_four_valued(type))
  {
    auto digits = id2string(value);
    std::replace(digits.begin(), digits.end(), '?', 'z');
    return digits;
  }
  else
  {
    auto width = to_bitvector_type(type).get_width();
    return integer2binary(bvrep2integer(value, width, false), width);
  }
}

static bool has_xz(const std::string &digits)
{
  return digits.find_first_of("xz") != std::string::npos;
}

/// The inverse of \ref vector_digits. As for the values given by
/// verilog_constant_folding, a value without x/z is two-valued.
static constant_exprt vector_constant(std::string digits, const typet &type)
{
  if(vector_type(type).id() == ID_bool)
    return make_boolean_expr(digits == "1");

  if(!is_four_valued(vector_type(type)))
  {
    // 1800-2017 6.11.2: x and z are converted to 0
    std::replace(digits.begin(), digits.end(), 'x', '0');
    std::replace(digits.begin(), digits.end(), 'z', '0');
  }
  else if(has_xz(digits))
    return constant_exprt{digits, type};

  bool is_signed = vector_type(type).id() == ID_signedbv ||
                   vector_type(type).id() == ID_verilog_signedbv;

  return verilog_from_integer(
    binary2integer(digits, is_signed), two_valued_vector_type(type));
}

/// True iff the given left-hand side is an array, struct or union, or a part
/// of one. The interpreter has no values for these, and hence reading them is
/// an error. There is nothing to do when assigning them.
static bool is_compound_lhs(const exprt &lhs)
{
  if(!is_vector_or_bool(lhs.type()))
    return true;

  if(
    lhs.id() == ID_verilog_bit_select || lhs.id() == ID_member ||
    lhs.id() == ID_verilog_non_indexed_part_select ||
    lhs.id() == ID_verilog_indexed_part_select_plus ||
    lhs.id() == ID_verilog_indexed_part_select_minus || lhs.id() == ID_typecast)
  {
    return is_compound_lhs(lhs.operands().front());
  }

  return false;
}

/// The operands of a right-hand side have been converted to the type of the
/// left-hand side, which is two-valued for a select. Undo that conversion for
/// the four-valued operands, as it drops x and z.
static void keep_four_valued(exprt &expr)
{
  auto &type = expr.type();

  if(type.id() != ID_unsignedbv && type.id() != ID_signedbv)
    return;

  auto four_valued = [](typet type)
  {
    type.id(
      type.id() == ID_signedbv ? ID_verilog_signedbv : ID_verilog_unsignedbv);
    return type;
  };

  std::size_t first, last;

  if(expr.id() == ID_typecast || expr.id() == ID_zero_extend)
  {
    if(is_four_valued(expr.operands()[0].type()))
      type = four_valued(type);
    return;
  }
  else if(
    expr.id() == ID_plus || expr.id() == ID_minus || expr.id() == ID_mult ||
    expr.id() == ID_div || expr.id() == ID_mod || expr.id() == ID_bitand ||
    expr.id() == ID_bitor || expr.id() == ID_bitxor ||
    expr.id() == ID_bitxnor || expr.id() == ID_unary_plus ||
    expr.id() == ID_unary_minus || expr.id() == ID_bitnot)
  {
    first = 0, last = expr.operands().size();
  }
  else if(
    verilog_shift_exprt::is_verilog_shift_id(expr.id()) ||
    expr.id() == ID_power)
  {
    first = 0, last = 1;
  }
  else if(expr.id() == ID_if)
    first = 1, last = 3;
  else
    return;

  bool any = false;

  for(auto i = first; i < last; i++)
  {
    keep_four_valued(expr.operands()[i]);
    any = any || is_four_valued(expr.operands()[i].type());
  }

  if(any)
  {
    type = four_valued(type);
    for(auto i = first; i < last; i++)
    {
      expr.operands()[i] =
        typecast_exprt::conditional_cast(expr.operands()[i], type);
    }
  }
}

/*******************************************************************\

Function: verilog_typecheckt::interpreter_rhs_digits

  Inputs:

 Outputs:

 Purpose: evaluate the right-hand side of an assignment to a left-hand
          side that is not a variable

\*******************************************************************/

std::string verilog_typecheckt::interpreter_rhs_digits(const exprt &rhs)
{
  auto width = numeric_cast_v<std::size_t>(verilog_bits(rhs.type()));

  // The type of a select is two-valued, even if the variable is four-valued,
  // and the right-hand side has been converted to that type. Skip that
  // conversion, which drops x and z.
  const exprt *op = &rhs;

  if(rhs.id() == ID_typecast)
    op = &to_typecast_expr(rhs).op();
  else if(
    rhs.id() == ID_extractbit &&
    to_extractbit_expr(rhs).index() == from_integer(0, integer_typet{}))
  {
    op = &to_extractbit_expr(rhs).src();
  }

  if(!is_four_valued(op->type()))
    op = &rhs;

  exprt value = *op;
  keep_four_valued(value);

  auto digits_opt = vector_digits(elaborate_constant_expression(value));

  if(!digits_opt.has_value())
  {
    throw errort().with_location(rhs.source_location())
      << "right-hand side of assignment is not constant";
  }

  auto &digits = *digits_opt;

  // truncate or extend, 1800-2017 10.7
  if(digits.size() >= width)
    return digits.substr(digits.size() - width);

  char padding = op->type().id() == ID_verilog_signedbv ? digits.front() : '0';
  return std::string(width - digits.size(), padding) + digits;
}

/*******************************************************************\

Function: verilog_typecheckt::interpreter_assign

  Inputs:

 Outputs:

 Purpose: assign the given digits to a left-hand side

\*******************************************************************/

void verilog_typecheckt::interpreter_assign(
  const exprt &lhs,
  const std::string &digits)
{
  auto unsupported = [this, &lhs]()
  {
    return errort().with_location(lhs.source_location())
           << "assignment to `" << to_string(lhs)
           << "' is not supported in constant functions";
  };

  if(is_compound_lhs(lhs))
    return;

  PRECONDITION(digits.size() == verilog_bits(lhs.type()));

  if(lhs.id() == ID_symbol)
  {
    vars[to_symbol_expr(lhs).identifier()] =
      vector_constant(digits, lhs.type());
    return;
  }
  else if(lhs.id() == ID_typecast)
  {
    // a change of the signedness, e.g., in a concatenation
    auto &op = to_typecast_expr(lhs).op();

    if(!is_vector_or_bool(op.type()) || verilog_bits(op) != digits.size())
      throw unsupported();

    interpreter_assign(op, digits);
    return;
  }
  else if(lhs.id() == ID_concatenation)
  {
    // from right to left, as in verilog_rtl_buildert::assign_to
    auto end = digits.size();

    for(auto it = lhs.operands().rbegin(); it != lhs.operands().rend(); it++)
    {
      auto width = numeric_cast_v<std::size_t>(verilog_bits(*it));
      end -= width;
      interpreter_assign(*it, digits.substr(end, width));
    }

    return;
  }

  // The declared indices of the selected bits. An index that contains x or z
  // is invalid, which yields an empty optional.
  auto index_value = [this](const exprt &index) -> std::optional<mp_integer>
  {
    auto value = elaborate_constant_expression(index);
    auto index_digits = vector_digits(value);

    if(index_digits.has_value() && has_xz(*index_digits))
      return {};

    mp_integer value_int;
    if(to_integer_non_constant(value, value_int))
    {
      throw errort().with_location(index.source_location())
        << "index is not constant";
    }

    return value_int;
  };

  std::optional<mp_integer> lo, hi;

  if(lhs.id() == ID_verilog_bit_select)
  {
    lo = hi = index_value(to_verilog_bit_select_expr(lhs).index());
  }
  else if(lhs.id() == ID_verilog_non_indexed_part_select)
  {
    // constants, with msb >= lsb
    auto &part_select = to_verilog_non_indexed_part_select_expr(lhs);
    lo = numeric_cast_v<mp_integer>(to_constant_expr(part_select.lsb()));
    hi = numeric_cast_v<mp_integer>(to_constant_expr(part_select.msb()));
  }
  else if(lhs.id() == ID_verilog_indexed_part_select_plus)
  {
    auto &part_select = to_verilog_indexed_part_select_plus_or_minus_expr(lhs);
    lo = index_value(part_select.index());
    if(lo.has_value())
      hi = *lo + digits.size() - 1;
  }
  else if(lhs.id() == ID_verilog_indexed_part_select_minus)
  {
    auto &part_select = to_verilog_indexed_part_select_plus_or_minus_expr(lhs);
    hi = index_value(part_select.index());
    if(hi.has_value())
      lo = *hi - digits.size() + 1;
  }
  else
    throw unsupported();

  // Vectors only. The interpreter has no values for arrays and structs.
  // The type checker converts an enum to its base type.
  const exprt *src_ptr = &to_multi_ary_expr(lhs).op0();

  if(
    src_ptr->id() == ID_typecast &&
    to_typecast_expr(*src_ptr).op().type().id() == ID_verilog_enum)
  {
    src_ptr = &to_typecast_expr(*src_ptr).op();
  }

  auto &src = *src_ptr;

  if(src.id() != ID_symbol || !is_vector_or_bool(src.type()))
    throw unsupported();

  // 1800-2017 11.5.1: a write with an invalid index has no effect
  if(!lo.has_value())
    return;

  auto &type = vector_type(src.type());
  auto identifier = to_symbol_expr(src).identifier();
  auto var_it = vars.find(identifier);
  auto width = numeric_cast_v<std::size_t>(verilog_bits(type));
  std::string new_digits;

  if(var_it == vars.end()) // no value yet, 1800-2017 Table 6-7
    new_digits = std::string(width, is_four_valued(type) ? 'x' : '0');
  else if(auto old_digits = vector_digits(var_it->second))
    new_digits = *old_digits;

  // bit positions, with 0 for the least significant bit
  auto range = verilog_vector_bit_range(
    width,
    to_verilog_vector_type(type).offset(),
    to_verilog_vector_type(type).increasing(),
    *lo,
    *hi);

  // The value is unknown if the initial value is not supported. It remains
  // unknown unless all bits are assigned.
  if(new_digits.empty())
  {
    if(range.lower > 0 || range.lower + digits.size() < width)
      return;

    new_digits = std::string(width, 'x');
  }

  for(std::size_t i = 0; i < digits.size(); i++)
  {
    auto position = range.lower + i;

    // Bits outside of the variable are not affected (1800-2017 11.5.1).
    if(position >= 0 && position < width)
    {
      new_digits[width - 1 - numeric_cast_v<std::size_t>(position)] =
        digits[digits.size() - 1 - i];
    }
  }

  vars[identifier] = vector_constant(new_digits, src.type());
}

/*******************************************************************\

Function: verilog_typecheckt::verilog_interpreter

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::verilog_interpreter(
  const verilog_statementt &statement)
{
  if(statement.id() == ID_verilog_blocking_assign)
  {
    const verilog_blocking_assignt &assign=
      to_verilog_blocking_assign(statement);

    if(assign.lhs().id() == ID_symbol)
    {
      exprt rhs = elaborate_constant_expression(assign.rhs());
      if(!rhs.is_constant())
      {
        throw errort().with_location(assign.rhs().source_location())
          << "right-hand side of assignment is not constant";
      }

      const irep_idt &identifier = to_symbol_expr(assign.lhs()).identifier();
      vars[identifier]=rhs;

#if 0
      status() << "ASSIGN " << identifier << " <- " << to_string(rhs) << eom;
#endif
    }
    else if(!is_compound_lhs(assign.lhs()))
      interpreter_assign(assign.lhs(), interpreter_rhs_digits(assign.rhs()));
  }
  else if(statement.id()==ID_block)
  {
    for(const auto & s : statement.operands())
      verilog_interpreter(to_verilog_statement(s));
  }
  else if(statement.id()==ID_for)
  {
    const verilog_fort &verilog_for=to_verilog_for(statement);

    for(auto &init : verilog_for.initialization())
      verilog_interpreter(init);

    while(true)
    {
      exprt cond = elaborate_constant_expression(verilog_for.condition());

      if(cond == false)
        break;
      else if(cond == true)
      {
      }
      else
      {
        mp_integer cond_i;

        if(to_integer_non_constant(cond, cond_i))
        {
          throw errort().with_location(verilog_for.source_location())
            << "for condition is not constant: " << cond.pretty();
        }

        if(cond_i==0) break;
      }

      verilog_interpreter(verilog_for.body());
      verilog_interpreter(verilog_for.inc_statement());
    }
  }
  else if(statement.id() == ID_if)
  {
    const verilog_ift &verilog_if = to_verilog_if(statement);

    exprt cond = elaborate_constant_expression(verilog_if.cond());

    bool taken;

    if(cond == true)
      taken = true;
    else if(cond == false)
      taken = false;
    else
    {
      mp_integer cond_i;

      if(to_integer_non_constant(cond, cond_i))
      {
        throw errort().with_location(verilog_if.source_location())
          << "if condition is not constant: " << cond.pretty();
      }

      taken = (cond_i != 0);
    }

    if(taken)
      verilog_interpreter(verilog_if.then_case());
    else if(verilog_if.has_else_case())
      verilog_interpreter(verilog_if.else_case());
  }
  else if(statement.id() == ID_skip)
  {
    // null statement
  }
  else if(statement.id() == ID_verilog_case)
  {
    // 1800-2017 12.5: the first matching case item is executed,
    // otherwise the default item, if any.
    const auto &verilog_case = to_verilog_case(statement);

    auto to_int = [this](const exprt &expr, const source_locationt &location)
    {
      exprt value = elaborate_constant_expression(expr);
      mp_integer value_i;

      if(to_integer_non_constant(value, value_i))
      {
        throw errort().with_location(location)
          << "case expression is not constant: " << value.pretty();
      }

      return value_i;
    };

    const auto &case_operand = verilog_case.case_operand();
    const mp_integer operand =
      to_int(case_operand, case_operand.source_location());

    const verilog_case_itemt *default_item = nullptr;
    const verilog_case_itemt *match = nullptr;

    for(auto op_it = std::next(verilog_case.operands().begin());
        op_it != verilog_case.operands().end() && !match;
        ++op_it)
    {
      const auto &item = to_verilog_case_item(*op_it);

      if(item.is_default())
      {
        default_item = &item;
        continue;
      }

      for(auto &value : item.case_value().operands())
      {
        if(to_int(value, value.source_location()) == operand)
        {
          match = &item;
          break;
        }
      }
    }

    if(!match)
      match = default_item;

    if(match)
      verilog_interpreter(match->case_statement());
  }
  else
  {
    throw errort().with_location(statement.source_location())
      << "Don't know how to interpret statement `" << statement.id() << '\'';
  }
}
