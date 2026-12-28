/*******************************************************************\

Module: Verilog Simulator State

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "vl_simulator_state.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/mp_arith.h>
#include <util/std_expr.h>

#include <verilog/convert_literals.h>
#include <verilog/verilog_expr.h>

#include <algorithm>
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

std::optional<std::string> string_literal_value(const exprt &expr)
{
  const exprt &literal =
    expr.id() == ID_typecast ? to_typecast_expr(expr).op() : expr;

  if(
    expr.type().id() != ID_verilog_string && literal.id() == ID_constant &&
    literal.type().id() == ID_string)
  {
    return id2string(to_constant_expr(literal).get_value());
  }

  return {};
}

bool is_sformatf_call(const exprt &expr)
{
  if(expr.id() != ID_function_call)
    return false;

  const auto &call = to_verilog_function_call(expr);
  return call.is_system_function_call() &&
         to_verilog_identifier_expr(call.function()).base_name() == "$sformatf";
}

bool vl_simulator_statet::is_string(const exprt &expr)
{
  // The arguments of system tasks may be without type.
  return expr.type().id() == ID_verilog_string || is_sformatf_call(expr);
}

vl_simulator_statet::valuet vl_simulator_statet::eval(const exprt &expr)
{
  if(is_string(expr))
    return eval_string(expr);
  else
    return eval_expr(expr);
}

/// Converts the value of an integral expression to a string.  The
/// concatenations, replications and conditionals are converted by operand
/// where this is possible, as they may be string literals of any length.
std::string vl_simulator_statet::integral_to_string(const exprt &expr)
{
  if(auto literal = string_literal_value(expr))
  {
    // a string has no null characters (1800-2017 6.16)
    literal->erase(
      std::remove(literal->begin(), literal->end(), '\0'), literal->end());
    return std::move(*literal);
  }

  if(expr.id() == ID_concatenation)
  {
    const bool has_characters = std::all_of(
      expr.operands().begin(),
      expr.operands().end(),
      [](const exprt &op) { return type_width(op.type()) % 8 == 0; });

    if(has_characters)
    {
      std::string result;
      for(auto &op : expr.operands())
        result += integral_to_string(op);
      return result;
    }
  }
  else if(expr.id() == ID_replication)
  {
    const auto &replication = to_replication_expr(expr);
    if(type_width(replication.op().type()) % 8 == 0)
    {
      const std::string op = integral_to_string(replication.op());
      std::string result;
      for(mp_integer i = eval_expr(replication.times()); i > 0; --i)
        result += op;
      return result;
    }
  }
  else if(expr.id() == ID_if)
  {
    const auto &if_expr = to_if_expr(expr);
    return integral_to_string(
      eval_expr(if_expr.cond()) != 0 ? if_expr.true_case()
                                     : if_expr.false_case());
  }

  mp_integer value = eval_expr(expr);
  const mp_integer modulus = power(2, type_width(expr.type()));
  value %= modulus;
  if(value < 0)
    value += modulus;
  return integer_to_verilog_string(value);
}

std::string vl_simulator_statet::eval_string(const exprt &expr)
{
  PRECONDITION(is_string(expr));

  const irep_idt &id = expr.id();

  if(id == ID_constant)
    return id2string(to_constant_expr(expr).get_value());
  else if(id == ID_symbol)
  {
    auto it = state.find(to_symbol_expr(expr).identifier());
    if(it != state.end())
    {
      if(auto string = std::get_if<std::string>(&it->second))
        return *string;
    }
  }
  else if(id == ID_typecast || id == ID_verilog_explicit_type_cast)
  {
    const auto &op = to_unary_expr(expr).op();
    return is_string(op) ? eval_string(op) : integral_to_string(op);
  }
  else if(id == ID_concatenation)
  {
    std::string result;
    for(auto &op : expr.operands())
      result += eval_string(op);
    return result;
  }
  else if(id == ID_replication)
  {
    const auto &replication = to_replication_expr(expr);
    const std::string op = eval_string(replication.op());
    std::string result;
    for(mp_integer i = eval_expr(replication.times()); i > 0; --i)
      result += op;
    return result;
  }
  else if(id == ID_if)
  {
    const auto &if_expr = to_if_expr(expr);
    return eval_string(
      eval_expr(if_expr.cond()) != 0 ? if_expr.true_case()
                                     : if_expr.false_case());
  }
  else if(is_sformatf_call(expr))
  {
    if(sformatf_handler)
      return sformatf_handler(expr);
  }
  else if(id == ID_function_call)
  {
    if(function_call_handler)
    {
      const valuet value = function_call_handler(expr);
      if(auto string = std::get_if<std::string>(&value))
        return *string;
    }
  }

  return {};
}

static mp_integer to_integer_value(const vl_simulator_statet::valuet &value)
{
  if(auto string = std::get_if<std::string>(&value))
    return verilog_string_to_integer(*string);
  else
    return std::get<mp_integer>(value);
}

/// Evaluates a comparison of strings, 1800-2017 6.16.
static std::optional<bool> compare_strings(
  const irep_idt &id,
  const std::string &lhs,
  const std::string &rhs)
{
  if(
    id == ID_equal || id == ID_verilog_logical_equality ||
    id == ID_verilog_case_equality)
    return lhs == rhs;
  else if(
    id == ID_notequal || id == ID_verilog_logical_inequality ||
    id == ID_verilog_case_inequality)
    return lhs != rhs;
  else if(id == ID_lt)
    return lhs < rhs;
  else if(id == ID_le)
    return lhs <= rhs;
  else if(id == ID_gt)
    return lhs > rhs;
  else if(id == ID_ge)
    return lhs >= rhs;
  else
    return {};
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

  const mp_integer src_width = type_width(src_type);
  const std::string &offset_string = src_type.get_string(ID_C_offset);
  const mp_integer offset =
    offset_string.empty() ? mp_integer{0} : string2integer(offset_string);
  const bool increasing = src_type.get_bool(ID_C_increasing);

  // the internal bit position of declared index i
  auto internal = [&](const mp_integer &i)
  { return increasing ? (src_width - 1) - (i - offset) : i - offset; };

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

std::optional<vl_simulator_statet::lvaluet>
vl_simulator_statet::lvalue(const exprt &lhs)
{
  if(lhs.id() == ID_symbol || lhs.id() == ID_verilog_identifier)
  {
    lvaluet result;
    result.identifier = lookup_key(lhs);
    return result;
  }

  lvaluet result;

  if(
    lhs.id() == ID_verilog_bit_select &&
    is_string(to_verilog_bit_select_expr(lhs).src()))
  {
    const auto &bit_select = to_verilog_bit_select_expr(lhs);
    if(bit_select.src().id() != ID_symbol)
      return {};
    result.identifier = lookup_key(bit_select.src());
    result.is_string_character = true;
    result.bottom = eval_expr(bit_select.index());
    return result;
  }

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

void vl_simulator_statet::assign(const lvaluet &lvalue, const valuet &new_value)
{
  if(lvalue.is_string_character)
  {
    // An index that is out of range and the null character leave the
    // string unchanged (1800-2017 6.16, Table 6-9).
    mp_integer character = to_integer_value(new_value) % 256;
    if(character < 0)
      character += 256;
    auto string = std::get_if<std::string>(&state[lvalue.identifier]);
    if(
      string != nullptr && character != 0 && lvalue.bottom >= 0 &&
      lvalue.bottom < string->size())
    {
      (*string)[numeric_cast_v<std::size_t>(lvalue.bottom)] =
        static_cast<char>(numeric_cast_v<int>(character));
    }
    return;
  }

  if(!lvalue.is_select)
  {
    state[lvalue.identifier] = new_value;
    return;
  }

  const mp_integer value = to_integer_value(new_value);

  const std::size_t variable_width = type_width(*lvalue.type);

  // the selected bits that are within the variable
  const mp_integer lo = std::max(lvalue.bottom, mp_integer{0});
  const mp_integer hi =
    std::min(lvalue.bottom + lvalue.width, mp_integer{variable_width});
  if(lo >= hi)
    return;

  mp_integer old_value = 0;
  auto it = state.find(lvalue.identifier);
  if(it != state.end())
    old_value = to_integer_value(it->second);

  mp_integer bits = old_value % power(2, variable_width);
  if(bits < 0)
    bits += power(2, variable_width);

  const mp_integer old_field = extract_bits(bits, variable_width, lo, hi - lo);
  const mp_integer new_field = extract_bits(
    value,
    numeric_cast_v<std::size_t>(lvalue.width),
    lo - lvalue.bottom,
    hi - lo);

  bits += (new_field - old_field) * power(2, lo);
  state[lvalue.identifier] = normalize(bits, *lvalue.type);
}

void vl_simulator_statet::assign(const exprt &lhs, const valuet &value)
{
  if(auto target = lvalue(lhs))
    assign(*target, value);
}

mp_integer vl_simulator_statet::eval_expr(const exprt &expr)
{
  const irep_idt &id = expr.id();

  if(is_string(expr))
    return verilog_string_to_integer(eval_string(expr));

  if(
    expr.operands().size() == 2 && is_string(expr.operands()[0]) &&
    is_string(expr.operands()[1]))
  {
    const auto result = compare_strings(
      id, eval_string(expr.operands()[0]), eval_string(expr.operands()[1]));
    if(result.has_value())
      return *result ? 1 : 0;
  }

  if(id == ID_constant)
  {
    const auto &c = to_constant_expr(expr);
    if(c.type().id() == ID_string)
      return verilog_string_to_integer(id2string(c.get_value()));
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
      return to_integer_value(it->second);
    return 0;
  }
  else if(id == ID_verilog_identifier)
  {
    auto it = state.find(lookup_key(expr));
    if(it != state.end())
      return to_integer_value(it->second);
    return 0;
  }
  else if(id == ID_plus)
  {
    mp_integer result = 0;
    for(const auto &op : expr.operands())
      result += eval_expr(op);
    return result;
  }
  else if(id == ID_unary_plus)
    return normalize(eval_expr(to_unary_expr(expr).op()), expr.type());
  else if(id == ID_unary_minus)
    return normalize(-eval_expr(to_unary_expr(expr).op()), expr.type());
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
      result = bitwise_twos_complement(
        result, eval_expr(expr.operands()[i]), bitwise_and);
    return normalize(result, expr.type());
  }
  else if(id == ID_bitor)
  {
    mp_integer result = eval_expr(expr.operands()[0]);
    for(std::size_t i = 1; i < expr.operands().size(); ++i)
      result = bitwise_twos_complement(
        result, eval_expr(expr.operands()[i]), bitwise_or);
    return normalize(result, expr.type());
  }
  else if(id == ID_bitxor)
  {
    mp_integer result = eval_expr(expr.operands()[0]);
    for(std::size_t i = 1; i < expr.operands().size(); ++i)
      result = bitwise_twos_complement(
        result, eval_expr(expr.operands()[i]), bitwise_xor);
    return normalize(result, expr.type());
  }
  else if(id == ID_bitnot)
  {
    // ~v is -v-1 in two's complement
    return normalize(-eval_expr(expr.operands()[0]) - 1, expr.type());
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
  {
    const auto &op = to_typecast_expr(expr).op();
    return is_string(op) ? normalize(eval_expr(op), expr.type())
                         : eval_expr(op);
  }
  else if(id == ID_verilog_explicit_type_cast)
  {
    // the type checker has converted the operand to the target type
    return normalize(
      eval_expr(to_verilog_explicit_type_cast_expr(expr).op()), expr.type());
  }
  else if(id == ID_verilog_explicit_size_cast)
  {
    return normalize(
      eval_expr(to_verilog_explicit_size_cast_expr(expr).op()), expr.type());
  }
  else if(id == ID_extractbits)
  {
    // the type checker uses these to narrow values
    const auto &extractbits = to_extractbits_expr(expr);
    return normalize(
      extract_bits(
        eval_expr(extractbits.src()),
        type_width(extractbits.src().type()),
        eval_expr(extractbits.index()),
        type_width(expr.type())),
      expr.type());
  }
  else if(id == ID_extractbit)
  {
    const auto &extractbit = to_extractbit_expr(expr);
    return extract_bits(
      eval_expr(extractbit.src()),
      type_width(extractbit.src().type()),
      eval_expr(extractbit.index()),
      1);
  }
  else if(id == ID_index)
  {
    mp_integer val = eval_expr(expr.operands()[0]);
    mp_integer idx = eval_expr(expr.operands()[1]);
    mp_integer shifted =
      logic_right_shift(val, idx, type_width(expr.operands()[0].type()));
    return bitwise_and(shifted, mp_integer{1});
  }
  else if(
    id == ID_verilog_bit_select &&
    is_string(to_verilog_bit_select_expr(expr).src()))
  {
    // a character of a string, or 0 when the index is out of range
    // (1800-2017 6.16, Table 6-9)
    const auto &bit_select = to_verilog_bit_select_expr(expr);
    const std::string string = eval_string(bit_select.src());
    const mp_integer index = eval_expr(bit_select.index());
    if(index < 0 || index >= string.size())
      return 0;
    return static_cast<signed char>(string[numeric_cast_v<std::size_t>(index)]);
  }
  else if(
    id == ID_verilog_bit_select || id == ID_verilog_non_indexed_part_select ||
    id == ID_verilog_indexed_part_select_plus ||
    id == ID_verilog_indexed_part_select_minus)
  {
    mp_integer bottom, width;
    if(!select_bits(expr, bottom, width))
      return 0;
    const exprt &src = to_multi_ary_expr(expr).op0();
    return normalize(
      extract_bits(eval_expr(src), type_width(src.type()), bottom, width),
      expr.type());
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
      return to_integer_value(function_call_handler(expr));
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
