/*******************************************************************\

Module: Verilog Simulator State

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "vl_simulator_state.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/mp_arith.h>
#include <util/prefix.h>
#include <util/std_expr.h>

#include <verilog/verilog_expr.h>

#include <algorithm>
#include <cctype>

std::size_t vl_type_width(const typet &type)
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

  const mp_integer modulus = power(2, vl_type_width(type));
  mp_integer result = value % modulus;
  if(result < 0)
    result += modulus;
  if(is_signed && result * 2 >= modulus)
    result -= modulus;
  return result;
}

/// A bitwise operation on the two's complement representations of
/// integers of any sign, e.g., -2 & 7 is 6. The mp_arith functions only
/// accept non-negative operands.
static mp_integer bitwise_twos_complement(
  const mp_integer &a,
  const mp_integer &b,
  mp_integer (*f)(const mp_integer &, const mp_integer &))
{
  // a width at which both operands are representable
  const mp_integer magnitude = std::max(a < 0 ? -a : a, b < 0 ? -b : b);
  const std::size_t width = address_bits(magnitude + 1) + 1;
  const mp_integer modulus = power(2, width);
  auto bits = [&modulus](const mp_integer &x)
  { return x < 0 ? x + modulus : x; };
  const mp_integer result = f(bits(a), bits(b));
  return result * 2 >= modulus ? result - modulus : result;
}

irep_idt
vl_simulator_statet::declarator_identifier(const verilog_declaratort &d) const
{
  if(!d.identifier().empty())
    return d.identifier();
  return irep_idt{
    "Verilog::$root." + instance_scope(id2string(d.get(ID_scope))) +
    id2string(d.base_name())};
}

std::string
vl_simulator_statet::instance_scope(const std::string &source_scope) const
{
  if(scope_map == nullptr)
    return source_scope;

  const scope_mapt::value_type *best = nullptr;
  for(const auto &entry : *scope_map)
  {
    if(
      has_prefix(source_scope, entry.first) &&
      (best == nullptr || entry.first.size() >= best->first.size()))
    {
      best = &entry;
    }
  }

  return best == nullptr
           ? source_scope
           : best->second + source_scope.substr(best->first.size());
}

irep_idt vl_simulator_statet::lookup_key(const exprt &expr) const
{
  if(expr.id() == ID_symbol)
    return to_symbol_expr(expr).identifier();

  const auto &vid = to_verilog_identifier_expr(expr);
  const std::string base = id2string(vid.base_name());

  // try the enclosing scopes, innermost first
  std::string scope = instance_scope(id2string(vid.scope()));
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

/// Computes the bits selected by a bit-select or a part-select of a
/// vector, as the internal bit position \p bottom of the least significant
/// bit and the number of bits \p width.  The internal bit position follows
/// the declared offset and direction of the range (1800-2017 7.4.1 and
/// 11.5.1), as in verilog_lowering.  Returns false when \p select is not
/// a select of a vector.
bool vl_simulator_statet::select_bits(
  const exprt &select,
  mp_integer &bottom,
  mp_integer &width)
{
  const irep_idt &id = select.id();
  if(
    id != ID_verilog_bit_select && id != ID_verilog_non_indexed_part_select &&
    id != ID_verilog_indexed_part_select_plus &&
    id != ID_verilog_indexed_part_select_minus)
  {
    return false;
  }

  const typet &src_type = to_multi_ary_expr(select).op0().type();
  if(src_type.id() != ID_bool && !can_cast_type<bitvector_typet>(src_type))
    return false;

  const mp_integer src_width = vl_type_width(src_type);
  const std::string &offset_string = src_type.get_string(ID_C_offset);
  const mp_integer offset =
    offset_string.empty() ? mp_integer{0} : string2integer(offset_string);
  const bool increasing = src_type.get_bool(ID_C_increasing);

  // the internal bit position of declared index i
  auto internal = [&](const mp_integer &i)
  { return increasing ? (src_width - 1) - (i - offset) : i - offset; };

  // an index with x or z bits selects nothing (11.5.1)
  const auto &operands = select.operands();
  for(std::size_t i = 1; i < operands.size(); i++)
    if(!eval(operands[i]).is_known())
      return false;

  if(id == ID_verilog_bit_select)
  {
    bottom = internal(eval_expr(to_verilog_bit_select_expr(select).index()));
    width = 1;
  }
  else if(id == ID_verilog_non_indexed_part_select)
  {
    // the declared indices, normalised such that msb >= lsb
    const auto &part_select = to_verilog_non_indexed_part_select_expr(select);
    const mp_integer msb = eval_expr(part_select.msb());
    const mp_integer lsb = eval_expr(part_select.lsb());
    bottom = increasing ? internal(msb) : internal(lsb);
    width = msb - lsb + 1;
  }
  else
  {
    // index +: width covers index..index+width-1,
    // index -: width covers index-width+1..index
    const auto &part_select =
      to_verilog_indexed_part_select_plus_or_minus_expr(select);
    const mp_integer index = eval_expr(part_select.index());
    width = eval_expr(part_select.width());
    const mp_integer lsb =
      id == ID_verilog_indexed_part_select_plus ? index : index - width + 1;
    const mp_integer msb = lsb + width - 1;
    bottom = increasing ? internal(msb) : internal(lsb);
  }

  return width >= 1;
}

/// The bits \p bottom to \p bottom + \p width - 1 of the two's complement
/// representation of \p value, which has \p value_width bits.  Bits outside
/// of the value are zero.
static mp_integer extract_bits(
  const mp_integer &value,
  std::size_t value_width,
  const mp_integer &bottom,
  const mp_integer &width)
{
  mp_integer bits = value % power(2, value_width);
  if(bits < 0)
    bits += power(2, value_width);

  if(bottom >= 0)
    bits /= power(2, bottom);
  else
    bits *= power(2, -bottom);

  return bits % power(2, width);
}

static vl_valuet extract_bits(
  const vl_valuet &value,
  std::size_t value_width,
  const mp_integer &bottom,
  const mp_integer &width)
{
  return {
    extract_bits(value.aval, value_width, bottom, width),
    extract_bits(value.bval, value_width, bottom, width)};
}

/// normalize() for a value that may have x or z bits
static vl_valuet normalize(const vl_valuet &value, const typet &type)
{
  if(value.is_known())
    return normalize(value.aval, type);
  else
    return value.pattern(vl_type_width(type));
}

vl_valuet vl_normalize(const vl_valuet &value, const typet &type)
{
  return normalize(value, type);
}

static bool is_signed_type(const typet &type)
{
  return type.id() == ID_signedbv || type.id() == ID_verilog_signedbv;
}

vl_valuet vl_convert_to_variable(const vl_valuet &value, const typet &type)
{
  if(
    type.id() == ID_signedbv || type.id() == ID_unsignedbv ||
    type.id() == ID_bool || type.id() == ID_c_enum)
  {
    return value.is_known() ? value : normalize(value.number(), type);
  }
  else
    return value;
}

vl_valuet
vl_resize(const vl_valuet &value, const typet &type, std::size_t width)
{
  const std::size_t src_width = vl_type_width(type);

  if(value.is_known() || width <= src_width)
    return value.pattern(width);

  // The x and z bits are extended like the other bits, i.e., a signed
  // value is extended with its leading bit.
  auto bits = value.bits(src_width);
  bits.resize(
    width,
    is_signed_type(type) && !bits.empty() ? bits.back() : vl_logict::ZERO);
  return vl_valuet::from_bits(bits);
}

std::optional<vl_simulator_statet::lvaluet>
vl_simulator_statet::lvalue(const exprt &lhs)
{
  if(lhs.id() == ID_symbol || lhs.id() == ID_verilog_identifier)
  {
    lvaluet result;
    result.identifier = lookup_key(lhs);
    result.type = &lhs.type();
    return result;
  }

  lvaluet result;
  if(!select_bits(lhs, result.bottom, result.width))
    return {};

  // the source must be a variable
  const exprt &src = to_multi_ary_expr(lhs).op0();
  if(src.id() != ID_symbol && src.id() != ID_verilog_identifier)
    return {};

  result.identifier = lookup_key(src);
  result.is_select = true;
  result.type = &src.type();
  return result;
}

std::vector<vl_simulator_statet::lvalue_partt>
vl_simulator_statet::lvalue_parts(const exprt &lhs)
{
  std::vector<lvalue_partt> result;

  if(lhs.id() == ID_concatenation)
  {
    // the last operand has the least significant bits
    std::size_t offset = 0;
    for(auto it = lhs.operands().rbegin(); it != lhs.operands().rend(); ++it)
    {
      for(auto &part : lvalue_parts(*it))
      {
        part.offset += offset;
        result.push_back(std::move(part));
      }
      offset += vl_type_width(it->type());
    }
  }
  else if(auto target = lvalue(lhs))
    result.push_back({std::move(*target), 0, vl_type_width(lhs.type())});

  return result;
}

void vl_simulator_statet::set(
  const irep_idt &identifier,
  const vl_valuet &value)
{
  auto [it, inserted] = state.emplace(identifier, value);

  if(!inserted)
  {
    if(it->second == value)
      return;
    it->second = value;
  }

  if(change_handler)
    change_handler(identifier);
}

void vl_simulator_statet::assign(const lvaluet &lvalue, const vl_valuet &value)
{
  if(!lvalue.is_select)
  {
    set(
      lvalue.identifier,
      lvalue.type == nullptr ? value
                             : vl_convert_to_variable(value, *lvalue.type));
    return;
  }

  const std::size_t variable_width = vl_type_width(*lvalue.type);

  // the selected bits that are within the variable
  const mp_integer lo = std::max(lvalue.bottom, mp_integer{0});
  const mp_integer hi =
    std::min(lvalue.bottom + lvalue.width, mp_integer{variable_width});
  if(lo >= hi)
    return;

  vl_valuet bits;
  auto it = state.find(lvalue.identifier);
  if(it != state.end())
    bits = it->second.pattern(variable_width);

  const vl_valuet old_field = extract_bits(bits, variable_width, lo, hi - lo);
  const vl_valuet new_field = extract_bits(
    vl_convert_to_variable(value, *lvalue.type),
    numeric_cast_v<std::size_t>(lvalue.width),
    lo - lvalue.bottom,
    hi - lo);

  bits.aval += (new_field.aval - old_field.aval) * power(2, lo);
  bits.bval += (new_field.bval - old_field.bval) * power(2, lo);
  set(lvalue.identifier, normalize(bits, *lvalue.type));
}

void vl_simulator_statet::assign(const exprt &lhs, const vl_valuet &value)
{
  if(lhs.id() == ID_concatenation)
  {
    for(const auto &part : lvalue_parts(lhs))
    {
      assign(
        part.lvalue,
        extract_bits(
          value, vl_type_width(lhs.type()), part.offset, part.width));
    }
  }
  else if(auto target = lvalue(lhs))
    assign(*target, value);
}

/// The value of a constant of a four-valued type, given by its digits
static vl_valuet digits_value(const std::string &digits)
{
  std::vector<vl_logict> bits;
  bits.reserve(digits.size());
  for(auto it = digits.rbegin(); it != digits.rend(); ++it)
  {
    switch(*it)
    {
    case '1':
      bits.push_back(vl_logict::ONE);
      break;
    case 'x':
      bits.push_back(vl_logict::X);
      break;
    case 'z':
    case '?':
      bits.push_back(vl_logict::Z);
      break;
    default:
      bits.push_back(vl_logict::ZERO);
    }
  }
  return vl_valuet::from_bits(bits);
}

/// Applies an operator to each bit of its operands.
static vl_valuet bitwise(
  const std::vector<vl_valuet> &operands,
  std::size_t width,
  vl_logict (*f)(vl_logict, vl_logict))
{
  PRECONDITION(!operands.empty());
  auto result = operands.front().bits(width);
  for(std::size_t i = 1; i < operands.size(); i++)
  {
    const auto op = operands[i].bits(width);
    for(std::size_t j = 0; j < width; j++)
      result[j] = f(result[j], op[j]);
  }
  return vl_valuet::from_bits(result);
}

/// 1800-2017 Table 11-9
static vl_logict logic_and(vl_logict a, vl_logict b)
{
  if(a == vl_logict::ZERO || b == vl_logict::ZERO)
    return vl_logict::ZERO;
  return a == vl_logict::ONE && b == vl_logict::ONE ? vl_logict::ONE
                                                    : vl_logict::X;
}

/// 1800-2017 Table 11-10
static vl_logict logic_or(vl_logict a, vl_logict b)
{
  if(a == vl_logict::ONE || b == vl_logict::ONE)
    return vl_logict::ONE;
  return a == vl_logict::ZERO && b == vl_logict::ZERO ? vl_logict::ZERO
                                                      : vl_logict::X;
}

static bool is_01(vl_logict a)
{
  return a == vl_logict::ZERO || a == vl_logict::ONE;
}

/// 1800-2017 Table 11-11
static vl_logict logic_xor(vl_logict a, vl_logict b)
{
  if(!is_01(a) || !is_01(b))
    return vl_logict::X;
  return a == b ? vl_logict::ZERO : vl_logict::ONE;
}

/// 1800-2017 Table 11-13
static vl_logict logic_not(vl_logict a)
{
  return logic_xor(a, vl_logict::ONE);
}

/// 1800-2017 Table 11-20, for a condition that is x or z
static vl_logict logic_merge(vl_logict a, vl_logict b)
{
  return a == b && is_01(a) ? a : vl_logict::X;
}

/// The logical value of an operand of a logical operator (11.4.7)
static vl_logict truth_value(const vl_valuet &value)
{
  if(value.number() != 0)
    return vl_logict::ONE;
  return value.is_known() ? vl_logict::ZERO : vl_logict::X;
}

static vl_valuet logic_value(vl_logict value)
{
  return vl_valuet::from_bits({value});
}

vl_valuet vl_simulator_statet::eval(const exprt &expr)
{
  const irep_idt &id = expr.id();

  if(id == ID_constant || id == ID_verilog_unbased_unsized_literal)
  {
    const typet &type = expr.type();
    const std::string &digits = expr.get_string(ID_value);

    if(type.id() == ID_string)
      return mp_integer{0};
    if(type.id() == ID_bool)
      return mp_integer{digits == "true" || digits == "1" ? 1 : 0};
    if(type.id() == ID_verilog_unsignedbv || type.id() == ID_verilog_signedbv)
    {
      // an unbased unsized literal sets all bits (5.7.1)
      if(id == ID_verilog_unbased_unsized_literal && !digits.empty())
      {
        return normalize(
          digits_value(std::string(vl_type_width(type), digits.back())), type);
      }
      return normalize(digits_value(digits), type);
    }
    mp_integer val;
    if(id == ID_constant && !to_integer(to_constant_expr(expr), val))
      return val;
    // plain numbers, e.g., the untyped arguments of system tasks
    if(
      !digits.empty() &&
      digits.find_first_not_of("0123456789") == std::string::npos)
    {
      return string2integer(digits);
    }
    return mp_integer{0};
  }
  else if(id == ID_symbol)
  {
    auto it = state.find(to_symbol_expr(expr).identifier());
    return it != state.end() ? it->second : vl_valuet{};
  }
  else if(id == ID_verilog_identifier)
  {
    auto it = state.find(lookup_key(expr));
    return it != state.end() ? it->second : vl_valuet{};
  }
  else if(id == ID_and || id == ID_or)
  {
    // 1800-2017 11.3.5, 11.4.7
    const vl_logict dominating =
      id == ID_and ? vl_logict::ZERO : vl_logict::ONE;
    vl_logict result = id == ID_and ? vl_logict::ONE : vl_logict::ZERO;
    for(const auto &op : expr.operands())
    {
      const vl_logict value = truth_value(eval(op));
      if(value == dominating)
        return logic_value(dominating);
      if(value == vl_logict::X)
        result = vl_logict::X;
    }
    return logic_value(result);
  }
  else if(id == ID_if)
  {
    const auto &if_expr = to_if_expr(expr);
    switch(truth_value(eval(if_expr.cond())))
    {
    case vl_logict::ONE:
      return eval(if_expr.true_case());
    case vl_logict::ZERO:
      return eval(if_expr.false_case());
    case vl_logict::X:
    case vl_logict::Z:
      // 1800-2017 11.4.11: both are evaluated, and combined bit by bit
      return normalize(
        bitwise(
          {eval(if_expr.true_case()), eval(if_expr.false_case())},
          vl_type_width(expr.type()),
          logic_merge),
        expr.type());
    }
    UNREACHABLE;
  }
  else if(
    id == ID_verilog_bit_select || id == ID_verilog_non_indexed_part_select ||
    id == ID_verilog_indexed_part_select_plus ||
    id == ID_verilog_indexed_part_select_minus)
  {
    const exprt &src = to_multi_ary_expr(expr).op0();
    mp_integer bottom, width;
    if(!select_bits(expr, bottom, width))
    {
      // 1800-2017 11.5.1: x if an index has x or z bits
      for(std::size_t i = 1; i < expr.operands().size(); i++)
        if(!eval(expr.operands()[i]).is_known())
          return vl_valuet::all_x(vl_type_width(expr.type()));
      return mp_integer{0};
    }
    return normalize(
      extract_bits(eval(src), vl_type_width(src.type()), bottom, width),
      expr.type());
  }
  else if(
    id == ID_postincrement || id == ID_postdecrement || id == ID_preincrement ||
    id == ID_predecrement)
  {
    const exprt &lhs = expr.operands()[0];
    const vl_valuet old_value = eval(lhs);
    const vl_valuet new_value =
      !old_value.is_known() ? vl_valuet::all_x(vl_type_width(lhs.type()))
      : (id == ID_postincrement || id == ID_preincrement)
        ? vl_valuet{old_value.aval + 1}
        : vl_valuet{old_value.aval - 1};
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
    return mp_integer{0};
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

  // All other operators evaluate all of their operands.
  std::vector<vl_valuet> operands;
  operands.reserve(expr.operands().size());
  for(const auto &op : expr.operands())
    operands.push_back(eval(op));

  if(id == ID_concatenation)
  {
    vl_valuet result;
    for(std::size_t i = 0; i < operands.size(); i++)
    {
      const std::size_t width = vl_type_width(expr.operands()[i].type());
      const vl_valuet op = operands[i].pattern(width);
      result.aval = result.aval * power(2, width) + op.aval;
      result.bval = result.bval * power(2, width) + op.bval;
    }
    return result;
  }
  else if(id == ID_replication)
  {
    const auto &replication = to_replication_expr(expr);
    const std::size_t width = vl_type_width(replication.op().type());
    const vl_valuet op = operands[1].pattern(width);
    vl_valuet result;
    for(mp_integer i = 0; i < operands[0].number(); ++i)
    {
      result.aval = result.aval * power(2, width) + op.aval;
      result.bval = result.bval * power(2, width) + op.bval;
    }
    return result;
  }
  else if(
    id == ID_reduction_and || id == ID_reduction_nand ||
    id == ID_reduction_or || id == ID_reduction_nor || id == ID_reduction_xor ||
    id == ID_reduction_xnor)
  {
    // 1800-2017 11.4.9
    const auto bits =
      operands[0].bits(vl_type_width(expr.operands()[0].type()));
    const auto f = id == ID_reduction_and || id == ID_reduction_nand ? logic_and
                   : id == ID_reduction_or || id == ID_reduction_nor
                     ? logic_or
                     : logic_xor;
    vl_logict result = bits.front();
    if(!is_01(result))
      result = vl_logict::X;
    for(std::size_t i = 1; i < bits.size(); i++)
      result = f(result, bits[i]);
    const bool negated = id == ID_reduction_nand || id == ID_reduction_nor ||
                         id == ID_reduction_xnor;
    return logic_value(negated ? logic_not(result) : result);
  }
  else if(id == ID_verilog_case_equality || id == ID_verilog_case_inequality)
  {
    // the x and z bits are compared as well, 1800-2017 11.4.5
    const bool equal = operands[0] == operands[1];
    return mp_integer{equal == (id == ID_verilog_case_equality) ? 1 : 0};
  }

  bool known = true;
  for(const auto &op : operands)
    known = known && op.is_known();

  if(known)
  {
    std::vector<mp_integer> numbers;
    numbers.reserve(operands.size());
    for(const auto &op : operands)
      numbers.push_back(op.aval);
    // expressions that are not supported are zero
    return eval_known(expr, numbers).value_or(0);
  }

  const std::size_t width = vl_type_width(expr.type());

  if(id == ID_bitand)
    return normalize(bitwise(operands, width, logic_and), expr.type());
  else if(id == ID_bitor)
    return normalize(bitwise(operands, width, logic_or), expr.type());
  else if(id == ID_bitxor)
    return normalize(bitwise(operands, width, logic_xor), expr.type());
  else if(id == ID_bitnot)
  {
    return normalize(
      bitwise({operands[0], vl_valuet{power(2, width) - 1}}, width, logic_xor),
      expr.type());
  }
  else if(id == ID_not)
    return logic_value(logic_not(truth_value(operands[0])));
  else if(id == ID_typecast)
  {
    const typet &src_type = to_typecast_expr(expr).op().type();
    if(expr.type().id() == ID_bool && vl_type_width(src_type) != 1)
      return logic_value(truth_value(operands[0]));
    return normalize(vl_resize(operands[0], src_type, width), expr.type());
  }
  else if(id == ID_extractbits && operands[1].is_known())
  {
    return normalize(
      extract_bits(
        operands[0],
        vl_type_width(to_extractbits_expr(expr).src().type()),
        operands[1].aval,
        width),
      expr.type());
  }
  else if((id == ID_extractbit || id == ID_index) && operands[1].is_known())
  {
    return extract_bits(
      operands[0],
      vl_type_width(expr.operands()[0].type()),
      operands[1].aval,
      1);
  }
  else if(
    (id == ID_shl || id == ID_shr || id == ID_lshr || id == ID_ashr) &&
    operands[1].is_known() && operands[1].aval >= 0)
  {
    // the vacated bits are 0, or the sign bit (1800-2017 11.4.10)
    const auto src = operands[0].bits(width);
    std::vector<vl_logict> bits(
      width, id == ID_ashr ? src.back() : vl_logict::ZERO);
    if(operands[1].aval < width)
    {
      const auto distance = numeric_cast_v<std::size_t>(operands[1].aval);
      for(std::size_t i = distance; i < width; i++)
      {
        if(id == ID_shl)
          bits[i] = src[i - distance];
        else
          bits[i - distance] = src[i];
      }
    }
    return normalize(vl_valuet::from_bits(bits), expr.type());
  }
  else if(
    id == ID_equal || id == ID_notequal || id == ID_verilog_logical_equality ||
    id == ID_verilog_logical_inequality)
  {
    // The result is x only if it depends on the x and z bits, i.e., if the
    // other bits are equal (1800-2017 11.4.5).
    const std::size_t op_width = vl_type_width(expr.operands()[0].type());
    const auto a = operands[0].bits(op_width), b = operands[1].bits(op_width);
    for(std::size_t i = 0; i < op_width; i++)
      if(is_01(a[i]) && is_01(b[i]) && a[i] != b[i])
      {
        return mp_integer{
          id == ID_notequal || id == ID_verilog_logical_inequality ? 1 : 0};
      }
    return logic_value(vl_logict::X);
  }
  else if(id == ID_lt || id == ID_le || id == ID_gt || id == ID_ge)
  {
    return logic_value(vl_logict::X);
  }

  // 1800-2017 11.4.3: the result of the arithmetic operators is x
  return vl_valuet::all_x(width);
}

std::optional<mp_integer> vl_simulator_statet::eval_known(
  const exprt &expr,
  const std::vector<mp_integer> &operands)
{
  const irep_idt &id = expr.id();

  if(id == ID_plus)
  {
    mp_integer result = 0;
    for(const auto &op : operands)
      result += op;
    return result;
  }
  else if(id == ID_unary_plus)
    return normalize(operands[0], expr.type());
  else if(id == ID_unary_minus)
    return normalize(-operands[0], expr.type());
  else if(id == ID_minus)
    return operands.size() == 1 ? -operands[0] : operands[0] - operands[1];
  else if(id == ID_mult)
  {
    mp_integer result = 1;
    for(const auto &op : operands)
      result *= op;
    return result;
  }
  else if(id == ID_div)
    return operands[1] == 0 ? mp_integer{0} : operands[0] / operands[1];
  else if(id == ID_mod)
    return operands[1] == 0 ? mp_integer{0} : operands[0] % operands[1];
  else if(id == ID_equal || id == ID_verilog_logical_equality)
    return mp_integer{operands[0] == operands[1] ? 1 : 0};
  else if(id == ID_notequal || id == ID_verilog_logical_inequality)
    return mp_integer{operands[0] != operands[1] ? 1 : 0};
  else if(id == ID_le)
    return mp_integer{operands[0] <= operands[1] ? 1 : 0};
  else if(id == ID_lt)
    return mp_integer{operands[0] < operands[1] ? 1 : 0};
  else if(id == ID_ge)
    return mp_integer{operands[0] >= operands[1] ? 1 : 0};
  else if(id == ID_gt)
    return mp_integer{operands[0] > operands[1] ? 1 : 0};
  else if(id == ID_not)
    return mp_integer{operands[0] == 0 ? 1 : 0};
  else if(id == ID_bitand || id == ID_bitor || id == ID_bitxor)
  {
    const auto f = id == ID_bitand  ? bitwise_and
                   : id == ID_bitor ? bitwise_or
                                    : bitwise_xor;
    mp_integer result = operands[0];
    for(std::size_t i = 1; i < operands.size(); ++i)
      result = bitwise_twos_complement(result, operands[i], f);
    return normalize(result, expr.type());
  }
  else if(id == ID_bitnot)
  {
    // ~v is -v-1 in two's complement
    return normalize(-operands[0] - 1, expr.type());
  }
  else if(id == ID_lshr || id == ID_shr)
  {
    return logic_right_shift(
      operands[0], operands[1], vl_type_width(expr.type()));
  }
  else if(id == ID_shl)
  {
    return logic_left_shift(
      operands[0], operands[1], vl_type_width(expr.type()));
  }
  else if(id == ID_ashr)
  {
    return arith_right_shift(
      operands[0], operands[1], vl_type_width(expr.type()));
  }
  else if(id == ID_typecast)
    return operands[0];
  else if(id == ID_extractbits)
  {
    // the type checker uses these to narrow values
    return normalize(
      extract_bits(
        operands[0],
        vl_type_width(to_extractbits_expr(expr).src().type()),
        operands[1],
        vl_type_width(expr.type())),
      expr.type());
  }
  else if(id == ID_extractbit)
  {
    return extract_bits(
      operands[0],
      vl_type_width(to_extractbit_expr(expr).src().type()),
      operands[1],
      1);
  }
  else if(id == ID_index)
  {
    const mp_integer shifted = logic_right_shift(
      operands[0], operands[1], vl_type_width(expr.operands()[0].type()));
    return bitwise_and(shifted, mp_integer{1});
  }

  return {};
}
