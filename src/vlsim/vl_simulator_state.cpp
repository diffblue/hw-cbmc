/*******************************************************************\

Module: Verilog Simulator State

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "vl_simulator_state.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/mp_arith.h>
#include <util/std_expr.h>

#include <verilog/verilog_expr.h>

#include <cctype>
#include <climits>

static std::size_t type_width(const typet &type)
{
  if(type.id() == ID_bool)
    return 1;
  if(can_cast_type<bitvector_typet>(type))
    return to_bitvector_type(type).get_width();
  return 64;
}

/// Division and remainder with truncation towards zero (1800-2023 11.4.3).
/// BigInt::div divides by zero when the most significant digit of a
/// divisor with more than one digit has all bits set, e.g., for 2^64-1.
/// Both operands are then doubled, which does not change the quotient.
static void divide(
  const mp_integer &a,
  const mp_integer &b,
  mp_integer &quotient,
  mp_integer &remainder)
{
  const mp_integer abs_a = a < 0 ? -a : a;
  const mp_integer abs_b = b < 0 ? -b : b;

  const std::size_t digit_bits = sizeof(mp_integer::onedig_t) * CHAR_BIT;
  const std::size_t msb = abs_b.floorPow2();
  const bool scale = msb >= digit_bits && msb % digit_bits == digit_bits - 1;

  const mp_integer abs_quotient =
    scale ? (abs_a * 2) / (abs_b * 2) : abs_a / abs_b;
  const mp_integer abs_remainder = abs_a - abs_quotient * abs_b;

  quotient = (a < 0) != (b < 0) ? -abs_quotient : abs_quotient;
  remainder = a < 0 ? -abs_remainder : abs_remainder;
}

irep_idt
vl_simulator_statet::declarator_identifier(const verilog_declaratort &d) const
{
  if(!d.identifier().empty())
    return d.identifier();
  return irep_idt{
    "Verilog::$root." + id2string(d.get(ID_scope)) + id2string(d.base_name())};
}

irep_idt vl_simulator_statet::lookup_key(const exprt &expr) const
{
  if(expr.id() == ID_symbol)
    return to_symbol_expr(expr).identifier();

  const auto &vid = to_verilog_identifier_expr(expr);
  const std::string base = id2string(vid.base_name());

  // try the enclosing scopes, innermost first
  std::string scope = id2string(vid.scope());
  while(!scope.empty())
  {
    irep_idt key{"Verilog::$root." + scope + base};
    if(state.find(key) != state.end())
      return key;
    // drop the innermost scope component; the scope ends in '.'
    scope.pop_back();
    auto dot = scope.rfind('.');
    scope = dot == std::string::npos ? std::string{} : scope.substr(0, dot + 1);
  }

  auto it = visible.find(vid.base_name());
  if(it != visible.end())
    return it->second;

  return irep_idt{"Verilog::$root." + id2string(vid.scope()) + base};
}

void vl_simulator_statet::assign(const exprt &lhs, const mp_integer &value)
{
  if(lhs.id() == ID_symbol || lhs.id() == ID_verilog_identifier)
    state[lookup_key(lhs)] = value;
}

mp_integer vl_simulator_statet::eval_expr(const exprt &expr)
{
  const irep_idt &id = expr.id();

  if(id == ID_constant)
  {
    const auto &c = to_constant_expr(expr);
    if(c.type().id() == ID_string)
      return 0;
    if(c.type().id() == ID_bool)
    {
      if(c.get_value() == ID_true)
        return 1;
      return 0;
    }
    if(
      c.type().id() == ID_verilog_unsignedbv ||
      c.type().id() == ID_verilog_signedbv)
    {
      const auto &bits = id2string(c.get_value());
      mp_integer result = 0;
      for(char b : bits)
      {
        result *= 2;
        if(b == '1')
          result += 1;
      }
      return result;
    }
    mp_integer val;
    if(!to_integer(c, val))
      return val;
    const auto &value_str = id2string(c.get_value());
    if(!value_str.empty())
    {
      bool all_digits = true;
      for(char ch : value_str)
        if(ch < '0' || ch > '9')
        {
          all_digits = false;
          break;
        }
      if(all_digits)
        return string2integer(value_str);
    }
    return 0;
  }
  else if(id == ID_symbol)
  {
    auto it = state.find(to_symbol_expr(expr).identifier());
    if(it != state.end())
      return it->second;
    return 0;
  }
  else if(id == ID_verilog_identifier)
  {
    auto it = state.find(lookup_key(expr));
    if(it != state.end())
      return it->second;
    return 0;
  }
  else if(id == ID_plus)
  {
    mp_integer result = 0;
    for(const auto &op : expr.operands())
      result += eval_expr(op);
    return result;
  }
  else if(id == ID_minus)
  {
    if(expr.operands().size() == 1)
      return -eval_expr(expr.operands()[0]);
    return eval_expr(expr.operands()[0]) - eval_expr(expr.operands()[1]);
  }
  else if(id == ID_mult)
  {
    mp_integer result = 1;
    for(const auto &op : expr.operands())
      result *= eval_expr(op);
    return result;
  }
  else if(id == ID_div)
  {
    mp_integer lhs = eval_expr(expr.operands()[0]);
    mp_integer rhs = eval_expr(expr.operands()[1]);
    if(rhs == 0)
      return 0;
    mp_integer quotient, remainder;
    divide(lhs, rhs, quotient, remainder);
    return quotient;
  }
  else if(id == ID_mod)
  {
    mp_integer lhs = eval_expr(expr.operands()[0]);
    mp_integer rhs = eval_expr(expr.operands()[1]);
    if(rhs == 0)
      return 0;
    mp_integer quotient, remainder;
    divide(lhs, rhs, quotient, remainder);
    return remainder;
  }
  else if(id == ID_equal)
    return mp_integer{
      eval_expr(expr.operands()[0]) == eval_expr(expr.operands()[1]) ? 1 : 0};
  else if(id == ID_notequal)
    return mp_integer{
      eval_expr(expr.operands()[0]) != eval_expr(expr.operands()[1]) ? 1 : 0};
  else if(id == ID_le)
    return mp_integer{
      eval_expr(expr.operands()[0]) <= eval_expr(expr.operands()[1]) ? 1 : 0};
  else if(id == ID_lt)
    return mp_integer{
      eval_expr(expr.operands()[0]) < eval_expr(expr.operands()[1]) ? 1 : 0};
  else if(id == ID_ge)
    return mp_integer{
      eval_expr(expr.operands()[0]) >= eval_expr(expr.operands()[1]) ? 1 : 0};
  else if(id == ID_gt)
    return mp_integer{
      eval_expr(expr.operands()[0]) > eval_expr(expr.operands()[1]) ? 1 : 0};
  else if(id == ID_not)
    return mp_integer{eval_expr(expr.operands()[0]) == 0 ? 1 : 0};
  else if(id == ID_and)
  {
    for(const auto &op : expr.operands())
      if(eval_expr(op) == 0)
        return 0;
    return 1;
  }
  else if(id == ID_or)
  {
    for(const auto &op : expr.operands())
      if(eval_expr(op) != 0)
        return 1;
    return 0;
  }
  else if(id == ID_bitand)
  {
    mp_integer result = eval_expr(expr.operands()[0]);
    for(std::size_t i = 1; i < expr.operands().size(); ++i)
      result = bitwise_and(result, eval_expr(expr.operands()[i]));
    return result;
  }
  else if(id == ID_bitor)
  {
    mp_integer result = eval_expr(expr.operands()[0]);
    for(std::size_t i = 1; i < expr.operands().size(); ++i)
      result = bitwise_or(result, eval_expr(expr.operands()[i]));
    return result;
  }
  else if(id == ID_bitxor)
  {
    mp_integer result = eval_expr(expr.operands()[0]);
    for(std::size_t i = 1; i < expr.operands().size(); ++i)
      result = bitwise_xor(result, eval_expr(expr.operands()[i]));
    return result;
  }
  else if(id == ID_bitnot)
  {
    mp_integer v = eval_expr(expr.operands()[0]);
    std::size_t width = type_width(expr.type());
    mp_integer mask = power(2, mp_integer{width}) - 1;
    return bitwise_xor(v, mask);
  }
  else if(id == ID_lshr)
  {
    std::size_t width = type_width(expr.type());
    return logic_right_shift(
      eval_expr(expr.operands()[0]), eval_expr(expr.operands()[1]), width);
  }
  else if(id == ID_shr)
  {
    std::size_t width = type_width(expr.type());
    return logic_right_shift(
      eval_expr(expr.operands()[0]), eval_expr(expr.operands()[1]), width);
  }
  else if(id == ID_shl)
  {
    std::size_t width = type_width(expr.type());
    return logic_left_shift(
      eval_expr(expr.operands()[0]), eval_expr(expr.operands()[1]), width);
  }
  else if(id == ID_ashr)
  {
    std::size_t width = type_width(expr.type());
    return arith_right_shift(
      eval_expr(expr.operands()[0]), eval_expr(expr.operands()[1]), width);
  }
  else if(id == ID_typecast)
    return eval_expr(expr.operands()[0]);
  else if(id == ID_extractbits)
  {
    mp_integer val = eval_expr(expr.operands()[0]);
    mp_integer upper = eval_expr(expr.operands()[1]);
    mp_integer lower = eval_expr(expr.operands()[2]);
    mp_integer slice_width = upper - lower + 1;
    std::size_t sw = numeric_cast_v<std::size_t>(slice_width);
    mp_integer mask = power(2, mp_integer{sw}) - 1;
    mp_integer shifted =
      logic_right_shift(val, lower, type_width(expr.operands()[0].type()));
    return bitwise_and(shifted, mask);
  }
  else if(id == ID_index)
  {
    mp_integer val = eval_expr(expr.operands()[0]);
    mp_integer idx = eval_expr(expr.operands()[1]);
    mp_integer shifted =
      logic_right_shift(val, idx, type_width(expr.operands()[0].type()));
    return bitwise_and(shifted, mp_integer{1});
  }
  else if(id == ID_concatenation)
  {
    mp_integer result = 0;
    for(const auto &op : expr.operands())
    {
      std::size_t width = type_width(op.type());
      result = logic_left_shift(result, mp_integer{width}, 128);
      result = bitwise_or(result, eval_expr(op));
    }
    return result;
  }
  else if(id == ID_verilog_logical_equality)
    return mp_integer{
      eval_expr(expr.operands()[0]) == eval_expr(expr.operands()[1]) ? 1 : 0};
  else if(id == ID_verilog_logical_inequality)
    return mp_integer{
      eval_expr(expr.operands()[0]) != eval_expr(expr.operands()[1]) ? 1 : 0};
  else if(id == ID_verilog_case_equality)
    return mp_integer{
      eval_expr(expr.operands()[0]) == eval_expr(expr.operands()[1]) ? 1 : 0};
  else if(id == ID_verilog_case_inequality)
    return mp_integer{
      eval_expr(expr.operands()[0]) != eval_expr(expr.operands()[1]) ? 1 : 0};
  else if(
    id == ID_postincrement || id == ID_postdecrement || id == ID_preincrement ||
    id == ID_predecrement)
  {
    const exprt &lhs = expr.operands()[0];
    mp_integer old_value = eval_expr(lhs);
    mp_integer new_value = (id == ID_postincrement || id == ID_preincrement)
                             ? old_value + 1
                             : old_value - 1;
    assign(lhs, new_value);
    return (id == ID_postincrement || id == ID_postdecrement) ? old_value
                                                              : new_value;
  }
  else if(id == ID_function_call)
  {
    if(
      function_call_handler &&
      !to_verilog_function_call(expr).is_system_function_call())
      return function_call_handler(expr);
    return 0;
  }
  else if(id == ID_if)
  {
    mp_integer cond = eval_expr(expr.operands()[0]);
    return cond != 0 ? eval_expr(expr.operands()[1])
                     : eval_expr(expr.operands()[2]);
  }

  else if(expr.operands().empty() && !id.empty() && isdigit(id2string(id)[0]))
  {
    // The parser represents a plain delay value, e.g., the 5 in '#5',
    // by an irep whose id is the number.  Time units are ignored.
    const std::string &text = id2string(id);
    std::string digits;
    for(char ch : text)
    {
      if(isdigit(ch))
        digits += ch;
      else if(ch != '_')
        break;
    }
    return string2integer(digits);
  }

  return 0;
}
