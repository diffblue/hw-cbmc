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

static std::size_t type_width(const typet &type)
{
  if(type.id() == ID_bool)
    return 1;
  if(can_cast_type<bitvector_typet>(type))
    return to_bitvector_type(type).get_width();
  return 64;
}

/// The value of \p value at the width and the signedness of \p type,
/// i.e., modulo 2^width, and in two's complement for signed types.
/// The value is returned unchanged when \p type is not a bit-vector type,
/// e.g., for the untyped arguments of system tasks.
static mp_integer normalize(const mp_integer &value, const typet &type)
{
  const irep_idt &id = type.id();
  const bool is_signed = id == ID_signedbv || id == ID_verilog_signedbv;
  if(
    !is_signed && id != ID_unsignedbv && id != ID_verilog_unsignedbv &&
    id != ID_bool)
  {
    return value;
  }

  const mp_integer modulus = power(2, type_width(type));
  mp_integer result = value % modulus;
  if(result < 0)
    result += modulus;
  if(is_signed && result * 2 >= modulus)
    result -= modulus;
  return result;
}

/// Whether \p type is a bit-vector type that gives a width and a
/// signedness.
static bool is_integral_type(const typet &type)
{
  const irep_idt &id = type.id();
  return id == ID_signedbv || id == ID_unsignedbv ||
         id == ID_verilog_signedbv || id == ID_verilog_unsignedbv ||
         id == ID_bool;
}

/// Division by 2^distance, rounding towards minus infinity.
static mp_integer
floor_div_power2(const mp_integer &value, std::size_t distance)
{
  const mp_integer divisor = power(2, distance);
  mp_integer result = value / divisor;
  if(value < 0 && result * divisor != value)
    result -= 1;
  return result;
}

/// Evaluate a shift (1800-2023 11.4.10). The result has the type of the
/// shift expression. The distance is always treated as unsigned.
static mp_integer shift(
  const irep_idt &id,
  const mp_integer &value,
  const typet &type,
  mp_integer distance,
  const typet &distance_type)
{
  const bool left =
    id == ID_shl || id == ID_verilog_lshl || id == ID_verilog_ashl;

  // The arithmetic right shift fills with the sign bit when the result
  // type is signed; ashr always fills with the most significant bit.
  const bool arithmetic =
    id == ID_ashr ||
    (id == ID_verilog_ashr &&
     (type.id() == ID_signedbv || type.id() == ID_verilog_signedbv));

  if(distance < 0)
  {
    if(is_integral_type(distance_type))
      distance += power(2, type_width(distance_type));
    else
      distance = 0;
  }

  if(!is_integral_type(type))
  {
    // An untyped operand, e.g., in the arguments of a system task, has no
    // width, and is shifted as an unbounded integer.
    if(left)
      return value * power(2, numeric_cast_v<std::size_t>(distance));
    else
      return floor_div_power2(value, numeric_cast_v<std::size_t>(distance));
  }

  const std::size_t width = type_width(type);
  const mp_integer modulus = power(2, width);

  // the bit pattern of the operand
  mp_integer bits = value % modulus;
  if(bits < 0)
    bits += modulus;

  if(left)
  {
    if(distance >= width)
      return 0;
    return normalize(
      bits * power(2, numeric_cast_v<std::size_t>(distance)), type);
  }
  else if(arithmetic)
  {
    // the operand in two's complement
    mp_integer signed_value = bits * 2 >= modulus ? bits - modulus : bits;
    if(distance >= width)
      return normalize(signed_value < 0 ? -1 : 0, type);
    return normalize(
      floor_div_power2(signed_value, numeric_cast_v<std::size_t>(distance)),
      type);
  }
  else
  {
    if(distance >= width)
      return 0;
    return normalize(
      floor_div_power2(bits, numeric_cast_v<std::size_t>(distance)), type);
  }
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
    return lhs / rhs;
  }
  else if(id == ID_mod)
  {
    mp_integer lhs = eval_expr(expr.operands()[0]);
    mp_integer rhs = eval_expr(expr.operands()[1]);
    if(rhs == 0)
      return 0;
    return lhs % rhs;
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
  else if(
    id == ID_shl || id == ID_lshr || id == ID_ashr || id == ID_shr ||
    id == ID_verilog_lshl || id == ID_verilog_lshr || id == ID_verilog_ashl ||
    id == ID_verilog_ashr)
  {
    const auto &shift_expr = to_binary_expr(expr);
    return shift(
      id,
      eval_expr(shift_expr.lhs()),
      expr.type(),
      eval_expr(shift_expr.rhs()),
      shift_expr.rhs().type());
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
