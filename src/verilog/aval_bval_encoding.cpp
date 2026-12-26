/*******************************************************************\

Module: aval/bval encoding

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "aval_bval_encoding.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/mathematical_types.h>
#include <util/std_expr.h>

#include "verilog_types.h"

bool is_four_valued(const typet &type)
{
  return type.id() == ID_verilog_unsignedbv || type.id() == ID_verilog_signedbv;
}

bool is_four_valued(const exprt &expr)
{
  return is_four_valued(expr.type());
}

bv_typet aval_bval_type(std::size_t width, irep_idt source_type)
{
  PRECONDITION(!source_type.empty());
  auto result = bv_typet{width * 2};
  result.set(ID_C_verilog_aval_bval, source_type);
  return result;
}

bv_typet lower_to_aval_bval(const typet &src)
{
  PRECONDITION(is_four_valued(src));
  return aval_bval_type(to_bitvector_type(src).get_width(), src.id());
}

bool is_aval_bval(const typet &type)
{
  return type.id() == ID_bv && !type.get(ID_C_verilog_aval_bval).empty();
}

bool is_aval_bval(const exprt &expr)
{
  return is_aval_bval(expr.type());
}

std::size_t aval_bval_width(const typet &type)
{
  PRECONDITION(is_aval_bval(type));
  return to_bv_type(type).get_width() / 2;
}

std::size_t aval_bval_width(const exprt &expr)
{
  return aval_bval_width(expr.type());
}

typet aval_bval_underlying(const typet &src)
{
  auto id = src.get(ID_C_verilog_aval_bval);
  if(id == ID_verilog_unsignedbv)
    return unsignedbv_typet{aval_bval_width(src)};
  else if(id == ID_verilog_signedbv)
    return signedbv_typet{aval_bval_width(src)};
  else
    PRECONDITION(false);
}

constant_exprt lower_to_aval_bval(const constant_exprt &src)
{
  PRECONDITION(is_four_valued(src.type()));

  auto new_type = lower_to_aval_bval(src.type());
  auto width = aval_bval_width(new_type);
  auto &value = id2string(src.get_value());

  auto bv_f = [width, value](const std::size_t dest_index) {
    bool bval = dest_index >= width;
    std::size_t src_bit_nr = bval ? dest_index - width : dest_index;

    // bval aval | 4-state Verilog value
    // ----------|----------------------
    //   0    0  |   0
    //   0    1  |   1
    //   1    0  |   X
    //   1    1  |   Z

    switch(value[value.size() - 1 - src_bit_nr])
    {
    case '0':
      return bval ? 0 : 0;
    case '1':
      return bval ? 0 : 1;
    case 'x':
      return bval ? 1 : 0;
    case '?':
    case 'z':
      return bval ? 1 : 1;
    default:
      INVARIANT(false, "unexpected Verilog vector bit");
    }
  };

  return constant_exprt{make_bvrep(width * 2, bv_f), new_type};
}

bool aval_bval_has_xz(const constant_exprt &src)
{
  PRECONDITION(is_aval_bval(src.type()));
  auto width = aval_bval_width(src.type());
  // The bval occupies the upper 'width' bits; a non-zero bval bit marks
  // an x or z. See the encoding table above.
  auto value = bvrep2integer(src.get_value(), width * 2, false);
  auto bval = value >> width;
  return bval != 0;
}

constant_exprt
raise_from_aval_bval(const constant_exprt &src, const typet &four_valued_type)
{
  PRECONDITION(is_aval_bval(src.type()));
  PRECONDITION(is_four_valued(four_valued_type));

  auto width = aval_bval_width(src.type());
  DATA_INVARIANT(
    width == to_bitvector_type(four_valued_type).get_width(),
    "aval/bval constant and four-valued type must have the same width");

  auto value = bvrep2integer(src.get_value(), width * 2, false);

  // The string is most-significant bit first; see lower_to_aval_bval
  // for the encoding table.
  std::string digits;
  digits.reserve(width);

  for(std::size_t i = width; i-- > 0;)
  {
    bool aval_bit = (value >> i) % 2 != 0;
    bool bval_bit = (value >> (i + width)) % 2 != 0;
    digits += bval_bit ? (aval_bit ? 'z' : 'x') : (aval_bit ? '1' : '0');
  }

  return constant_exprt{digits, four_valued_type};
}

exprt aval(const exprt &src)
{
  if(is_aval_bval(src.type()))
  {
    auto width = aval_bval_width(src.type());
    return extractbits_exprt{src, 0, bv_typet{width}};
  }
  else
  {
    auto width = to_bitvector_type(src.type()).get_width();
    return typecast_exprt::conditional_cast(src, bv_typet{width});
  }
}

exprt aval_underlying(const exprt &src)
{
  if(is_aval_bval(src.type()))
  {
    auto type = aval_bval_underlying(src.type());
    if(type.id() == ID_bool)
      return extractbit_exprt{src, 0};
    else
      return extractbits_exprt{src, 0, type};
  }
  else
  {
    // It's two-valued.
    return src;
  }
}

exprt bval(const exprt &src)
{
  if(is_aval_bval(src.type()))
  {
    auto width = aval_bval_width(src.type());
    return extractbits_exprt{src, width, bv_typet{width}};
  }
  else
  {
    // zeros, signaling 0/1
    auto width = to_bitvector_type(src.type()).get_width();
    return bv_typet{width}.all_zeros_expr();
  }
}

static exprt adjust_size(const exprt &src, std::size_t dest_width)
{
  auto src_width = to_bv_type(src.type()).get_width();
  if(dest_width > src_width)
  {
    auto zeros = bv_typet{dest_width - src_width}.all_zeros_expr();
    return concatenation_exprt{{zeros, src}, bv_typet{dest_width}};
  }
  else if(dest_width < src_width)
  {
    return extractbits_exprt{src, 0, bv_typet{dest_width}};
  }
  else
    return src;
}

static exprt
combine_aval_bval(const exprt &aval, const exprt &bval, const typet &dest)
{
  PRECONDITION(aval.type().id() == ID_bv);
  PRECONDITION(bval.type().id() == ID_bv);
  PRECONDITION(dest.id() == ID_bv);
  return concatenation_exprt{{bval, aval}, dest};
}

exprt aval_bval_conversion(const exprt &src, const typet &dest)
{
  PRECONDITION(is_aval_bval(dest));
  auto dest_width = aval_bval_width(dest);

  if(is_aval_bval(src.type()))
  {
    // four-valued to four-valued
    auto src_width = aval_bval_width(src.type());

    if(src_width == dest_width)
    {
      // same size
      return typecast_exprt{src, dest};
    }
    else if(src_width > dest_width)
    {
      // shrink
      auto new_aval = adjust_size(aval(src), dest_width);
      auto new_bval = adjust_size(bval(src), dest_width);
      return combine_aval_bval(new_aval, new_bval, dest);
    }
    else
    {
      // extend
      auto underlying_src = aval_bval_underlying(src.type());
      auto underlying_dest = aval_bval_underlying(dest);

      if(underlying_src.id() == ID_signedbv)
      {
        // sign extend both aval and bval
        auto new_aval = typecast_exprt{
          typecast_exprt{
            typecast_exprt{aval(src), underlying_src}, underlying_dest},
          bv_typet{dest_width}};
        auto new_bval = typecast_exprt{
          typecast_exprt{
            typecast_exprt{bval(src), underlying_src}, underlying_dest},
          bv_typet{dest_width}};
        return combine_aval_bval(new_aval, new_bval, dest);
      }
      else
      {
        auto new_aval = adjust_size(aval(src), dest_width);
        auto new_bval = adjust_size(bval(src), dest_width);
        return combine_aval_bval(new_aval, new_bval, dest);
      }
    }
  }
  else
  {
    // two-valued to four-valued
    const bv_typet bv_type{dest_width};
    auto aval =
      typecast_exprt{typecast_exprt{src, aval_bval_underlying(dest)}, bv_type};
    auto bval = bv_type.all_zeros_expr();
    return combine_aval_bval(aval, bval, dest);
  }
}

static exprt concatenate(const exprt::operandst &operands)
{
  std::size_t width = 0;
  for(auto &op : operands)
    width += to_bv_type(op.type()).get_width();

  return concatenation_exprt{operands, bv_typet{width}};
}

exprt aval_bval_concatenation(
  const exprt::operandst &operands,
  const typet &type)
{
  exprt::operandst new_aval, new_bval;

  for(auto &op : operands)
  {
    new_aval.push_back(aval(op));
    new_bval.push_back(bval(op));
  }

  return combine_aval_bval(concatenate(new_aval), concatenate(new_bval), type);
}

/// return true iff 'expr' contains either x or z
exprt has_xz(const exprt &expr)
{
  if(is_aval_bval(expr))
  {
    auto width = aval_bval_width(expr);
    return notequal_exprt{bval(expr), bv_typet{width}.all_zeros_expr()};
  }
  else if(is_four_valued(expr))
  {
    // You forgot the encoding.
    PRECONDITION(false);
  }
  else
    return false_exprt{}; // it's two-valued
}

/// return 'x'
exprt make_x(const typet &type)
{
  PRECONDITION(is_four_valued(type));
  auto width = to_bitvector_type(type).get_width();
  return lower_to_aval_bval(constant_exprt{std::string(width, 'x'), type});
}

exprt aval_bval_countbits(
  const exprt &value,
  const exprt::operandst &controls,
  const typet &result_type)
{
  // 1800-2017 20.9: $countbits counts the number of bits of 'value'
  // that match any of the control bits. Each control bit denotes a
  // single four-valued value (0, 1, x or z); if a control expression is
  // wider than one bit, only its least significant bit is used.
  //
  // Encoding (see top of file): a four-valued bit is (bval, aval).
  // A value bit matches a control bit iff their aval bits are equal and
  // their bval bits are equal. We compute, for each control, a bit mask
  // over all bit positions of 'value', then take the bit-wise OR of all
  // such masks and count the set bits with popcount.
  PRECONDITION(!controls.empty());

  // aval/bval bit vectors of 'value', both of width n.
  auto value_aval = aval(value);
  auto value_bval = bval(value);
  auto width = to_bv_type(value_aval.type()).get_width();
  const bv_typet vector_type{width};

  // Broadcast a single bit to the full width of 'value':
  //   bit ? all-ones : all-zeros
  auto replicate = [&vector_type](const exprt &bit) -> exprt
  {
    auto bit_boolean = typecast_exprt::conditional_cast(bit, bool_typet{});
    return if_exprt{
      bit_boolean, vector_type.all_ones_expr(), vector_type.all_zeros_expr()};
  };

  exprt::operandst match_masks;

  for(const auto &control : controls)
  {
    // least significant aval/bval bit of the control
    auto control_aval = aval(control);
    auto control_bval = bval(control);
    auto control_aval_lsb =
      extractbit_exprt{control_aval, natural_typet{}.zero_expr()};
    auto control_bval_lsb =
      extractbit_exprt{control_bval, natural_typet{}.zero_expr()};

    auto control_aval_vector = replicate(control_aval_lsb);
    auto control_bval_vector = replicate(control_bval_lsb);

    // Bits where the aval agrees, and bits where the bval agrees.
    auto aval_match =
      bitnot_exprt{bitxor_exprt{value_aval, control_aval_vector}};
    auto bval_match =
      bitnot_exprt{bitxor_exprt{value_bval, control_bval_vector}};

    match_masks.push_back(bitand_exprt{aval_match, bval_match});
  }

  exprt any_match = match_masks.front();
  for(std::size_t i = 1; i < match_masks.size(); i++)
    any_match = bitor_exprt{any_match, match_masks[i]};

  // popcount requires a signed/unsigned bit-vector operand (not a plain
  // bv) for constant folding; cast accordingly.
  auto any_match_unsigned = typecast_exprt{any_match, unsignedbv_typet{width}};

  return popcount_exprt{any_match_unsigned, result_type};
}

exprt aval_bval(const verilog_logical_equality_exprt &expr)
{
  auto &type = expr.type();
  PRECONDITION(type.id() == ID_verilog_unsignedbv);
  // returns 'x' if either operand contains x or z
  auto has_xz = or_exprt{::has_xz(expr.lhs()), ::has_xz(expr.rhs())};
  auto equality = equal_exprt{expr.lhs(), expr.rhs()};
  return if_exprt{
    has_xz,
    make_x(type),
    aval_bval_conversion(equality, lower_to_aval_bval(type))};
}

exprt aval_bval(const verilog_logical_inequality_exprt &expr)
{
  auto &type = expr.type();
  PRECONDITION(type.id() == ID_verilog_unsignedbv);
  // returns 'x' if either operand contains x or z
  auto has_xz = or_exprt{::has_xz(expr.lhs()), ::has_xz(expr.rhs())};
  auto equality = notequal_exprt{expr.lhs(), expr.rhs()};
  return if_exprt{
    has_xz,
    make_x(type),
    aval_bval_conversion(equality, lower_to_aval_bval(type))};
}

exprt aval_bval(const verilog_wildcard_equality_exprt &expr)
{
  auto &type = expr.type();
  PRECONDITION(type.id() == ID_verilog_unsignedbv);

  // We are using masking based on the pattern given as rhs.
  // The aval is the comparison value, and the
  // negation of bval is the mask.
  const auto &pattern_aval = ::aval(expr.rhs());
  const auto &pattern_bval = ::bval(expr.rhs());
  auto mask_expr = bitnot_exprt{pattern_bval};

  return equal_exprt{
    bitand_exprt{aval(expr.lhs()), mask_expr},
    bitand_exprt{pattern_aval, mask_expr}};
}

exprt aval_bval(const verilog_wildcard_inequality_exprt &expr)
{
  auto &type = expr.type();
  PRECONDITION(type.id() == ID_verilog_unsignedbv);

  // We are using masking based on the pattern given as rhs.
  // The aval is the comparison value, and the
  // negation of bval is the mask.
  const auto &pattern_aval = ::aval(expr.rhs());
  const auto &pattern_bval = ::bval(expr.rhs());
  auto mask_expr = bitnot_exprt{pattern_bval};

  return notequal_exprt{
    bitand_exprt{aval(expr.lhs()), mask_expr},
    bitand_exprt{pattern_aval, mask_expr}};
}

exprt aval_bval(const not_exprt &expr)
{
  auto &type = expr.type();
  PRECONDITION(is_four_valued(type));
  PRECONDITION(is_aval_bval(expr.op()));

  auto has_xz = ::has_xz(expr.op());
  auto not_expr =
    not_exprt{extractbit_exprt{expr.op(), natural_typet{}.zero_expr()}};
  auto x = make_x(type);
  return if_exprt{has_xz, x, aval_bval_conversion(not_expr, x.type())};
}

// Reduce a (possibly four-valued) operand to its logical truth value.
//   is_true:  the operand has at least one known 1 bit
//   is_false: the operand has no 1 bit and no x/z bit
// A four-valued operand that is neither is 'x'.
// See IEEE 1800-2017 11.4.7 and Table 11-18/11-19.
static exprt logical_has_one(const exprt &op)
{
  if(is_aval_bval(op))
  {
    auto width = aval_bval_width(op);
    auto known_ones = bitand_exprt{aval(op), bitnot_exprt{bval(op)}};
    return notequal_exprt{known_ones, bv_typet{width}.all_zeros_expr()};
  }
  else if(op.type().id() == ID_bool)
  {
    return op;
  }
  else
  {
    auto width = to_bitvector_type(op.type()).get_width();
    return notequal_exprt{
      typecast_exprt::conditional_cast(op, bv_typet{width}),
      bv_typet{width}.all_zeros_expr()};
  }
}

static exprt logical_has_xz(const exprt &op)
{
  if(is_aval_bval(op))
    return ::has_xz(op);
  else
    return false_exprt{};
}

exprt aval_bval_logical_and(const and_exprt &expr)
{
  auto &type = expr.type();
  PRECONDITION(is_four_valued(type));
  PRECONDITION(expr.operands().size() == 2);

  // 1800-2017 11.4.7, Table 11-18:
  //   0 if either operand is logically false
  //   1 if both operands are logically true
  //   x otherwise
  auto lhs_one = logical_has_one(expr.op0());
  auto rhs_one = logical_has_one(expr.op1());

  auto one = aval_bval_conversion(true_exprt{}, lower_to_aval_bval(type));
  auto zero = aval_bval_conversion(false_exprt{}, lower_to_aval_bval(type));
  auto x = make_x(type);

  // false if either operand is a known false, i.e. no 1 bit and no x/z
  auto lhs_false =
    and_exprt{not_exprt{lhs_one}, not_exprt{logical_has_xz(expr.op0())}};
  auto rhs_false =
    and_exprt{not_exprt{rhs_one}, not_exprt{logical_has_xz(expr.op1())}};
  auto either_false = or_exprt{lhs_false, rhs_false};

  return if_exprt{
    either_false, zero, if_exprt{and_exprt{lhs_one, rhs_one}, one, x}};
}

exprt aval_bval_logical_or(const or_exprt &expr)
{
  auto &type = expr.type();
  PRECONDITION(is_four_valued(type));
  PRECONDITION(expr.operands().size() == 2);

  // 1800-2017 11.4.7, Table 11-19:
  //   1 if either operand is logically true
  //   0 if both operands are logically false
  //   x otherwise
  auto lhs_one = logical_has_one(expr.op0());
  auto rhs_one = logical_has_one(expr.op1());

  auto one = aval_bval_conversion(true_exprt{}, lower_to_aval_bval(type));
  auto zero = aval_bval_conversion(false_exprt{}, lower_to_aval_bval(type));
  auto x = make_x(type);

  // false if operand has no 1 bit and no x/z
  auto lhs_false =
    and_exprt{not_exprt{lhs_one}, not_exprt{logical_has_xz(expr.op0())}};
  auto rhs_false =
    and_exprt{not_exprt{rhs_one}, not_exprt{logical_has_xz(expr.op1())}};
  auto both_false = and_exprt{lhs_false, rhs_false};

  return if_exprt{
    or_exprt{lhs_one, rhs_one}, one, if_exprt{both_false, zero, x}};
}

exprt aval_bval_reduction(const unary_exprt &expr)
{
  auto &type = expr.type();
  auto type_aval_bval = lower_to_aval_bval(type);
  PRECONDITION(is_four_valued(type));
  PRECONDITION(is_aval_bval(expr.op()));

  auto has_xz = ::has_xz(expr.op());
  auto x = make_x(type);
  auto op_aval = aval(expr.op());
  auto op_bval = bval(expr.op());

  if(expr.id() == ID_reduction_xor || expr.id() == ID_reduction_xnor)
  {
    auto reduction_expr = unary_exprt{expr.id(), op_aval, bool_typet{}};
    return if_exprt{has_xz, x, aval_bval_conversion(reduction_expr, x.type())};
  }
  else if(expr.id() == ID_reduction_and || expr.id() == ID_reduction_nand)
  {
    auto has_zero = notequal_exprt{
      bitor_exprt{op_aval, op_bval},
      to_bv_type(op_aval.type()).all_ones_expr()};

    auto one = combine_aval_bval(
      bv_typet{1}.all_ones_expr(),
      bv_typet{1}.all_zeros_expr(),
      type_aval_bval);
    auto zero = combine_aval_bval(
      bv_typet{1}.all_zeros_expr(),
      bv_typet{1}.all_zeros_expr(),
      type_aval_bval);

    if(expr.id() == ID_reduction_and)
    {
      return if_exprt{has_zero, zero, if_exprt{has_xz, x, one}};
    }
    else // nand
    {
      return if_exprt{has_zero, one, if_exprt{has_xz, x, zero}};
    }
  }
  else if(expr.id() == ID_reduction_or || expr.id() == ID_reduction_nor)
  {
    auto has_one = notequal_exprt{
      bitand_exprt{op_aval, bitnot_exprt{op_bval}},
      to_bv_type(op_aval.type()).all_zeros_expr()};

    auto one = combine_aval_bval(
      bv_typet{1}.all_ones_expr(),
      bv_typet{1}.all_zeros_expr(),
      type_aval_bval);
    auto zero = combine_aval_bval(
      bv_typet{1}.all_zeros_expr(),
      bv_typet{1}.all_zeros_expr(),
      type_aval_bval);

    if(expr.id() == ID_reduction_or)
    {
      return if_exprt{has_one, one, if_exprt{has_xz, x, zero}};
    }
    else // nor
    {
      return if_exprt{has_one, zero, if_exprt{has_xz, x, one}};
    }
  }
  else
    PRECONDITION(false);
}

exprt aval_bval(const bitnot_exprt &expr)
{
  auto &type = expr.type();
  PRECONDITION(is_four_valued(type));
  PRECONDITION(is_aval_bval(expr.op()));

  // x/z is done bit-wise.
  // ~z is x.
  auto op_aval = aval(expr.op());
  auto op_bval = bval(expr.op());

  exprt aval = bitor_exprt{
    bitand_exprt{bitnot_exprt{op_bval}, op_bval},                // x/z case
    bitand_exprt{bitnot_exprt{op_aval}, bitnot_exprt{op_bval}}}; // 0/1 case

  return combine_aval_bval(aval, op_bval, lower_to_aval_bval(expr.type()));
}

exprt aval_bval_bitand(const bitand_exprt &expr)
{
  auto &type = expr.type();
  PRECONDITION(is_four_valued(type));
  PRECONDITION(!expr.operands().empty());

  for(auto &op : expr.operands())
    PRECONDITION(is_aval_bval(op));

  // All result bits are computed bit-wise.
  // 0 is the dominating value.
  // Otherwise, any bit involving x/z is x.

  // A bit is zero of both aval and bval bits are zero.
  exprt::operandst bit_is_zero_disjuncts;

  for(auto &op : expr.operands())
    bit_is_zero_disjuncts.push_back(
      bitand_exprt{bitnot_exprt{aval(op)}, bitnot_exprt{bval(op)}});

  auto bit_is_zero =
    bitor_exprt{bit_is_zero_disjuncts, bit_is_zero_disjuncts.front().type()};

  // bval: one if not bit_is_zero, and any bval bit is one
  exprt::operandst bval_disjuncts;

  for(auto &op : expr.operands())
    bval_disjuncts.push_back(bval(op));

  auto bval = bitand_exprt{
    bitor_exprt{bval_disjuncts, bval_disjuncts.front().type()},
    bitnot_exprt{bit_is_zero}};

  // aval: one if not bit_is_zero and bval is zero
  auto aval = bitand_exprt{bitnot_exprt{bit_is_zero}, bitnot_exprt{bval}};

  return combine_aval_bval(aval, bval, lower_to_aval_bval(expr.type()));
}

exprt aval_bval_bitor(const bitor_exprt &expr)
{
  auto &type = expr.type();
  PRECONDITION(is_four_valued(type));
  PRECONDITION(!expr.operands().empty());

  for(auto &op : expr.operands())
    PRECONDITION(is_aval_bval(op));

  // All result bits are computed bit-wise.
  // 1 is the dominating value.
  // Otherwise, any bit involving x/z is x.

  // A bit is one if the aval bit is one and the bval bit is zero.
  exprt::operandst bit_is_one_disjuncts;

  for(auto &op : expr.operands())
    bit_is_one_disjuncts.push_back(
      bitand_exprt{aval(op), bitnot_exprt{bval(op)}});

  auto bit_is_one =
    bitor_exprt{bit_is_one_disjuncts, bit_is_one_disjuncts.front().type()};

  // bval: one if not bit_is_one, and any bval bit is one
  exprt::operandst bval_disjuncts;

  for(auto &op : expr.operands())
    bval_disjuncts.push_back(bval(op));

  auto bval = bitand_exprt{
    bitor_exprt{bval_disjuncts, bval_disjuncts.front().type()},
    bitnot_exprt{bit_is_one}};

  // aval: one if bit_is_one
  auto aval = bit_is_one;

  return combine_aval_bval(aval, bval, lower_to_aval_bval(expr.type()));
}

exprt aval_bval_xor_xnor(const multi_ary_exprt &expr)
{
  auto &type = expr.type();
  PRECONDITION(is_four_valued(type));
  PRECONDITION(!expr.operands().empty());

  for(auto &op : expr.operands())
    PRECONDITION(is_aval_bval(op));

  // x/z is done bit-wise.
  // Any bit involving x/z is x.

  // bval
  exprt::operandst bval_disjuncts;

  for(auto &op : expr.operands())
    bval_disjuncts.push_back(bval(op));

  auto bval = bitor_exprt{bval_disjuncts, bval_disjuncts.front().type()};

  // aval
  exprt::operandst aval_conjuncts;

  for(auto &op : expr.operands())
    aval_conjuncts.push_back(aval(op));

  exprt aval = bitand_exprt{
    multi_ary_exprt{expr.id(), aval_conjuncts, aval_conjuncts.front().type()},
    bitnot_exprt{bval}}; // 0/1 case

  return combine_aval_bval(aval, bval, lower_to_aval_bval(expr.type()));
}

exprt aval_bval_replication(const replication_exprt &expr)
{
  auto &type = expr.type();
  PRECONDITION(is_four_valued(type));
  PRECONDITION(!is_four_valued(expr.times()));

  auto times_int = numeric_cast_v<mp_integer>(expr.times());

  // separately replicate aval and bval
  auto op_aval = aval(expr.op());
  auto op_bval = bval(expr.op());

  auto replication_type = bv_typet{numeric_cast_v<std::size_t>(
    to_bitvector_type(op_aval.type()).width() * times_int)};

  auto aval_replicated =
    replication_exprt{expr.times(), op_aval, replication_type};
  auto bval_replicated =
    replication_exprt{expr.times(), op_bval, replication_type};

  return combine_aval_bval(
    aval_replicated, bval_replicated, lower_to_aval_bval(type));
}

exprt aval_bval(const power_exprt &expr)
{
  PRECONDITION(is_four_valued(expr.type()));
  PRECONDITION(is_aval_bval(expr.base()));
  PRECONDITION(is_aval_bval(expr.exponent()));

  auto has_xz = or_exprt{::has_xz(expr.base()), ::has_xz(expr.exponent())};
  auto power_expr =
    power_exprt{aval_underlying(expr.base()), aval_underlying(expr.exponent())};
  auto x = make_x(expr.type());
  return if_exprt{has_xz, x, aval_bval_conversion(power_expr, x.type())};
}

/// <->, not SVA iff
exprt aval_bval(const verilog_iff_exprt &expr)
{
  PRECONDITION(is_four_valued(expr.type()));
  PRECONDITION(is_aval_bval(expr.lhs()) || is_aval_bval(expr.rhs()));

  auto has_xz = or_exprt{::has_xz(expr.lhs()), ::has_xz(expr.rhs())};
  auto lhs_boolean =
    typecast_exprt::conditional_cast(aval_underlying(expr.lhs()), bool_typet{});
  auto rhs_boolean =
    typecast_exprt::conditional_cast(aval_underlying(expr.rhs()), bool_typet{});
  auto equal_expr = equal_exprt{lhs_boolean, rhs_boolean};
  auto x = make_x(expr.type());
  return if_exprt{has_xz, x, aval_bval_conversion(equal_expr, x.type())};
}

/// ->, not SVA implies
exprt aval_bval(const verilog_implies_exprt &expr)
{
  PRECONDITION(is_four_valued(expr.type()));
  PRECONDITION(is_aval_bval(expr.lhs()) || is_aval_bval(expr.rhs()));

  auto has_xz = or_exprt{::has_xz(expr.lhs()), ::has_xz(expr.rhs())};
  auto lhs_boolean =
    typecast_exprt::conditional_cast(aval_underlying(expr.lhs()), bool_typet{});
  auto rhs_boolean =
    typecast_exprt::conditional_cast(aval_underlying(expr.rhs()), bool_typet{});
  auto implies_expr = implies_exprt{lhs_boolean, rhs_boolean};
  auto x = make_x(expr.type());
  return if_exprt{has_xz, x, aval_bval_conversion(implies_expr, x.type())};
}

exprt aval_bval(const typecast_exprt &expr)
{
  auto &dest_type = expr.type();

  PRECONDITION(is_aval_bval(expr.op()));

  if(dest_type.id() == ID_bool)
  {
    // 'true' is defined as a "nonzero known value" (1800-2017 12.4).
    auto op_has_xz = ::has_xz(expr.op());
    auto op_aval = aval(expr.op());
    auto op_aval_zero = to_bv_type(op_aval.type()).all_zeros_expr();
    return and_exprt{
      not_exprt{op_has_xz}, notequal_exprt{op_aval, op_aval_zero}};
  }
  else if(
    dest_type.id() == ID_verilog_unsignedbv ||
    dest_type.id() == ID_verilog_signedbv)
  {
    // four-valued to four-valued
    auto aval_bval_type = lower_to_aval_bval(dest_type);
    return aval_bval_conversion(expr.op(), aval_bval_type);
  }
  else if(dest_type.id() == ID_unsignedbv || dest_type.id() == ID_signedbv)
  {
    // Four-valued to two-valued.
    // We use aval_underlying (not aval) so that the operand carries the
    // signedness of the source type. This ensures that a subsequent
    // widening is a proper zero/sign extension (1800-2017 11.8.3) rather
    // than an extension of a plain bv, which the flattening back-end
    // refuses ("cannot extend bv-typed bitvector").
    return typecast_exprt::conditional_cast(
      aval_underlying(expr.op()), dest_type);
  }
  else
    PRECONDITION(false);
}

exprt aval_bval(const shift_exprt &expr)
{
  PRECONDITION(is_four_valued(expr.type()));

  auto distance_has_xz = has_xz(expr.distance());
  auto distance_aval = aval(expr.distance());

  // the shift distance must have a numerical interpretation
  auto distance_aval_casted = typecast_exprt{
    distance_aval,
    unsignedbv_typet{to_bitvector_type(distance_aval.type()).get_width()}};

  // shift aval and bval separately
  auto op_aval = aval(expr.op());
  auto op_bval = bval(expr.op());

  auto aval_shifted = shift_exprt{op_aval, expr.id(), distance_aval_casted};
  auto bval_shifted = shift_exprt{op_bval, expr.id(), distance_aval_casted};

  auto combined = combine_aval_bval(
    aval_shifted, bval_shifted, lower_to_aval_bval(expr.type()));

  auto x = make_x(expr.type());
  return if_exprt{distance_has_xz, x, combined};
}

/// The bits of the aval/bval-encoded vector \p src that have the declared
/// indices \p index - \p below up to \p index - \p below + width - 1, where
/// width is the width of the four-valued type \p type of the result, and
/// \p src_type gives the declared range of the vector. The bits that are
/// outside of the vector are x, and the result is x if the index has x or
/// z (1800-2017 11.5.1).
static exprt aval_bval_part_select(
  const exprt &src,
  const verilog_vector_typet &src_type,
  const exprt &index,
  const mp_integer &below,
  const typet &type)
{
  PRECONDITION(is_aval_bval(src));
  PRECONDITION(is_four_valued(type));

  const std::size_t src_width = aval_bval_width(src);
  const std::size_t width = to_bitvector_type(type).get_width();
  const auto x = make_x(type);

  // Pad the vector with 'width' x bits on either side. A selection that
  // has a bit of the vector is then within the padded vector.
  const bv_typet padding_type{width};
  const bv_typet padded_type{src_width + 2 * width};

  const concatenation_exprt padded_aval{
    {padding_type.all_zeros_expr(), aval(src), padding_type.all_zeros_expr()},
    padded_type};

  const concatenation_exprt padded_bval{
    {padding_type.all_ones_expr(), bval(src), padding_type.all_ones_expr()},
    padded_type};

  // The least significant bit of the selection is the bit 'bottom' of the
  // padded vector. The declared index i is the bit i-offset of a vector
  // with a decreasing range, and the bit (src_width-1)-(i-offset) of a
  // vector with an increasing range (1800-2017 7.4.1). Hence,
  //   bottom = index - base, with base = offset + below - width
  // for a decreasing range, and
  //   bottom = base - index, with base = src_width + offset + below
  // for an increasing range. The selection has a bit of the vector iff
  // 0 < bottom < src_width + width.
  const bool increasing = src_type.increasing();
  const mp_integer base = increasing ? src_width + src_type.offset() + below
                                     : src_type.offset() + below - width;
  const mp_integer bottom_limit = src_width + width;

  if(index.is_constant() && !is_aval_bval(index))
  {
    const auto index_int = numeric_cast_v<mp_integer>(to_constant_expr(index));
    const mp_integer bottom = increasing ? base - index_int : index_int - base;

    if(bottom <= 0 || bottom >= bottom_limit)
      return x;

    const auto bottom_expr = from_integer(bottom, integer_typet{});

    return combine_aval_bval(
      extractbits_exprt{padded_aval, bottom_expr, padding_type},
      extractbits_exprt{padded_bval, bottom_expr, padding_type},
      lower_to_aval_bval(type));
  }

  // The index is not constant. Compute 'bottom' in a signed type that is
  // wide enough for the index, the base and their difference, and shift.
  const auto index_value = aval_underlying(index);
  const std::size_t index_width =
    index_value.type().id() == ID_bool
      ? 1
      : to_bitvector_type(index_value.type()).get_width();
  const mp_integer magnitude = (base < 0 ? -base : base) + bottom_limit;
  const signedbv_typet bottom_type{
    std::max(index_width, address_bits(magnitude + 1)) + 2};

  const typecast_exprt index_cast{index_value, bottom_type};
  const auto base_expr = from_integer(base, bottom_type);
  const minus_exprt bottom = increasing ? minus_exprt{base_expr, index_cast}
                                        : minus_exprt{index_cast, base_expr};

  const or_exprt out_of_range{
    binary_relation_exprt{bottom, ID_le, from_integer(0, bottom_type)},
    binary_relation_exprt{
      bottom, ID_ge, from_integer(bottom_limit, bottom_type)}};

  // the shift distance must have a numerical interpretation
  const typecast_exprt distance{
    bottom, unsignedbv_typet{bottom_type.get_width()}};

  // shift aval and bval separately
  auto selected = combine_aval_bval(
    extractbits_exprt{lshr_exprt{padded_aval, distance}, 0, padding_type},
    extractbits_exprt{lshr_exprt{padded_bval, distance}, 0, padding_type},
    lower_to_aval_bval(type));

  return if_exprt{or_exprt{has_xz(index), out_of_range}, x, selected};
}

exprt aval_bval(
  const verilog_non_indexed_part_select_exprt &expr,
  const verilog_vector_typet &src_type)
{
  // The indices are constants, and msb >= lsb.
  return aval_bval_part_select(
    expr.src(), src_type, expr.lsb(), 0, expr.type());
}

exprt aval_bval(
  const verilog_indexed_part_select_plus_or_minus_exprt &expr,
  const verilog_vector_typet &src_type)
{
  // [index +: width] selects the indices index up to index+width-1, and
  // [index -: width] selects the indices index-width+1 up to index.
  const mp_integer width = to_bitvector_type(expr.type()).get_width();
  const mp_integer below =
    expr.id() == ID_verilog_indexed_part_select_minus ? width - 1 : 0;

  return aval_bval_part_select(
    expr.src(), src_type, expr.index(), below, expr.type());
}

exprt aval_bval(const binary_relation_exprt &expr)
{
  auto &type = expr.type();

  PRECONDITION(type.id() == ID_verilog_unsignedbv);

  auto has_xz = or_exprt{::has_xz(expr.lhs()), ::has_xz(expr.rhs())};

  exprt two_valued_expr = binary_predicate_exprt{
    aval_underlying(expr.lhs()), expr.id(), aval_underlying(expr.rhs())};

  return if_exprt{
    has_xz,
    make_x(type),
    aval_bval_conversion(two_valued_expr, lower_to_aval_bval(type))};
}

exprt aval_bval(const zero_extend_exprt &expr)
{
  PRECONDITION(is_four_valued(expr.type()));

  // extend aval and bval separately
  auto op_aval = aval(expr.op());
  auto op_bval = bval(expr.op());

  auto result_type = lower_to_aval_bval(expr.type());
  auto extended_type = bv_typet{aval_bval_width(result_type)};

  auto aval_extended = zero_extend_exprt{op_aval, extended_type};
  auto bval_extended = zero_extend_exprt{op_bval, extended_type};

  return combine_aval_bval(aval_extended, bval_extended, result_type);
}

exprt default_aval_bval_lowering(const exprt &expr)
{
  auto &type = expr.type();

  PRECONDITION(is_four_valued(type));

  exprt::operandst disjuncts;
  for(auto &op : expr.operands())
    disjuncts.push_back(has_xz(op));

  auto has_xz = disjunction(disjuncts);

  exprt two_valued_expr = expr; // copy

  for(auto &op : two_valued_expr.operands())
    op = aval_underlying(op); // replace by aval

  if(type.id() == ID_verilog_unsignedbv)
    two_valued_expr.type() = unsignedbv_typet{to_bitvector_type(type).width()};
  else if(type.id() == ID_verilog_signedbv)
    two_valued_expr.type() = signedbv_typet{to_bitvector_type(type).width()};
  else
    PRECONDITION(false);

  return if_exprt{
    has_xz,
    make_x(type),
    aval_bval_conversion(two_valued_expr, lower_to_aval_bval(type))};
}

exprt aval_bval_div_mod(const binary_exprt &expr)
{
  auto &type = expr.type();

  PRECONDITION(is_four_valued(type));
  PRECONDITION(expr.id() == ID_div || expr.id() == ID_mod);

  auto rhs_aval = aval_underlying(expr.rhs());
  auto zero = from_integer(0, rhs_aval.type());

  // The result is 'x' when any operand has x/z or the divisor is zero.
  auto is_x = disjunction(
    {has_xz(expr.lhs()), has_xz(expr.rhs()), equal_exprt{rhs_aval, zero}});

  binary_exprt two_valued_expr = expr; // copy

  two_valued_expr.lhs() = aval_underlying(two_valued_expr.lhs());
  two_valued_expr.rhs() = aval_underlying(two_valued_expr.rhs());

  if(type.id() == ID_verilog_unsignedbv)
    two_valued_expr.type() = unsignedbv_typet{to_bitvector_type(type).width()};
  else if(type.id() == ID_verilog_signedbv)
    two_valued_expr.type() = signedbv_typet{to_bitvector_type(type).width()};
  else
    PRECONDITION(false);

  return if_exprt{
    is_x,
    make_x(type),
    aval_bval_conversion(two_valued_expr, lower_to_aval_bval(type))};
}

exprt aval_bval(const if_exprt &expr)
{
  auto &type = expr.type();
  PRECONDITION(is_four_valued(type));

  // Is the condition four-valued?
  if(is_aval_bval(expr.cond().type()))
  {
    // 1800-2017 11.4.11: the condition is true if it has a known 1 bit,
    // and false if all of its bits are 0. Otherwise, it is ambiguous,
    // and the operands are combined bit-wise (Table 11-20): a bit that
    // is 0 in both operands or 1 in both is that value, and x otherwise.
    auto &true_case = expr.true_case();
    auto &false_case = expr.false_case();
    auto aval_bval_type = lower_to_aval_bval(type);

    auto true_aval = aval(true_case), true_bval = bval(true_case);
    auto false_aval = aval(false_case), false_bval = bval(false_case);

    // the bits that are x in the combination
    auto combined_bval = bitor_exprt{
      bitor_exprt{true_bval, false_bval}, bitxor_exprt{true_aval, false_aval}};

    // x is aval 0, bval 1
    auto combined_aval = bitand_exprt{true_aval, bitnot_exprt{combined_bval}};

    auto combined =
      combine_aval_bval(combined_aval, combined_bval, aval_bval_type);

    return if_exprt{
      logical_has_one(expr.cond()),
      aval_bval_conversion(true_case, aval_bval_type),
      if_exprt{
        has_xz(expr.cond()),
        std::move(combined),
        aval_bval_conversion(false_case, aval_bval_type)}};
  }
  else
  {
    DATA_INVARIANT(
      expr.cond().type().id() == ID_bool,
      "two-valued if condition must be boolean");

    // adjust type of the expression
    auto result = expr;
    result.type() = expr.true_case().type();
    return result;
  }
}
