/*******************************************************************\

Module: boolbvt for Netlists

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "netlist_boolbv.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/cprover_prefix.h>
#include <util/prefix.h>

#include <ebmc/ebmc_error.h>
#include <verilog/sva_expr.h>

#include <algorithm>

/*******************************************************************\

Function: netlist_rearranged_bits

  Inputs:

 Outputs:

 Purpose: The slices of the operands that hold the bits [from, to] of
          an expression that rearranges the bits of its operands.

\*******************************************************************/

std::optional<std::vector<netlist_bit_slicet>> netlist_rearranged_bits(
  const exprt &expr,
  std::size_t from,
  std::size_t to,
  const boolbv_widtht &boolbv_width)
{
  PRECONDITION(from <= to);

  std::vector<netlist_bit_slicet> slices;

  if(expr.id() == ID_extractbit)
  {
    // a single bit of the source
    auto &extractbit = to_extractbit_expr(expr);
    const auto index = numeric_cast<mp_integer>(extractbit.index());
    const std::size_t src_width = boolbv_width(extractbit.src().type());

    if(index.has_value() && *index >= 0 && *index < src_width)
    {
      const auto i = numeric_cast_v<std::size_t>(*index);
      slices.push_back({&extractbit.src(), i, i});
      return slices;
    }
  }
  else if(expr.id() == ID_extractbits)
  {
    // bits [i + from, i + to] of the source
    auto &extractbits = to_extractbits_expr(expr);
    const auto index = numeric_cast<mp_integer>(extractbits.index());
    const std::size_t src_width = boolbv_width(extractbits.src().type());

    if(index.has_value() && *index >= 0 && *index + to < src_width)
    {
      const auto i = numeric_cast_v<std::size_t>(*index);
      slices.push_back({&extractbits.src(), i + from, i + to});
      return slices;
    }
  }
  else if(expr.id() == ID_index)
  {
    // The element with constant index i of an array of bit vectors or
    // Booleans holds the bits [i*w, (i+1)*w) of the array, where w is the
    // element width. The bit layout of nested arrays and of arrays of
    // structs is left to the conversion of the index expression.
    auto &index_expr = to_index_expr(expr);
    const auto index = numeric_cast<mp_integer>(index_expr.index());

    if(
      index.has_value() && *index >= 0 &&
      index_expr.array().type().id() == ID_array &&
      (can_cast_type<bitvector_typet>(expr.type()) ||
       expr.type().id() == ID_bool))
    {
      const std::size_t element_width = boolbv_width(expr.type());
      const std::size_t array_width = boolbv_width(index_expr.array().type());

      if(element_width != 0 && *index * element_width + to < array_width)
      {
        const auto offset = numeric_cast_v<std::size_t>(*index * element_width);
        slices.push_back({&index_expr.array(), offset + from, offset + to});
        return slices;
      }
    }
  }
  else if(
    (expr.id() == ID_concatenation || expr.id() == ID_array) &&
    std::all_of(
      expr.operands().begin(),
      expr.operands().end(),
      [](const exprt &op)
      {
        return can_cast_type<bitvector_typet>(op.type()) ||
               op.type().id() == ID_bool;
      }))
  {
    // The operands must make up the expression exactly; otherwise leave
    // the expression to the conversion as a whole, which checks this.
    std::size_t operands_width = 0;
    for(auto &op : expr.operands())
      operands_width += boolbv_width(op.type());
    if(operands_width != boolbv_width(expr.type()))
      return {};

    // The operands of a concatenation are most significant first; the
    // elements of an array constructor are element 0 first.
    const bool is_concat = expr.id() == ID_concatenation;

    auto add_operand =
      [&slices, &boolbv_width, from, to](const exprt &op, std::size_t &offset)
    {
      const std::size_t op_width = boolbv_width(op.type());
      if(op_width == 0)
        return;

      const std::size_t lo = std::max(from, offset);
      const std::size_t hi = std::min(to, offset + op_width - 1);

      if(lo <= hi)
        slices.push_back({&op, lo - offset, hi - offset});

      offset += op_width;
    };

    std::size_t offset = 0;

    if(is_concat)
    {
      for(auto it = expr.operands().rbegin(); it != expr.operands().rend();
          it++)
      {
        add_operand(*it, offset);
      }
    }
    else
    {
      for(auto &op : expr.operands())
        add_operand(op, offset);
    }

    return slices;
  }
  else if(expr.id() == ID_lshr)
  {
    // Bits [from, to] of a logical right shift by a constant d are the
    // bits [from + d, to + d] of the shifted operand, as far as these
    // exist; the remaining bits are zero.
    auto &shift = to_shift_expr(expr);
    const auto distance = numeric_cast<mp_integer>(shift.distance());
    const auto &type_id = shift.op().type().id();
    const std::size_t op_width = boolbv_width(shift.op().type());

    if(
      distance.has_value() && *distance >= 0 && op_width != 0 &&
      (type_id == ID_unsignedbv || type_id == ID_signedbv || type_id == ID_bv))
    {
      // the bits of the result that are bits of the operand
      const std::size_t operand_bits =
        *distance < op_width ? op_width - numeric_cast_v<std::size_t>(*distance)
                             : 0;

      if(from < operand_bits)
      {
        const auto d = numeric_cast_v<std::size_t>(*distance);
        slices.push_back(
          {&shift.op(), from + d, std::min(to, operand_bits - 1) + d});
      }

      if(to >= operand_bits)
        slices.push_back({nullptr, std::max(from, operand_bits), to});

      return slices;
    }
  }

  return {};
}

/*******************************************************************\

Function: netlist_boolbvt::convert_bool

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

literalt netlist_boolbvt::convert_bool(const exprt &expr)
{
  if(expr.id() == ID_symbol || expr.id() == ID_next_symbol)
  {
    bvt result = convert_bitvector(expr);

    if(result.size() != 1)
      throw "expected one-bit result";

    return result[0];
  }
  else if(expr.id() == ID_sva_overlapped_implication)
  {
    // same as regular implication
    auto &sva_overlapped_implication = to_sva_overlapped_implication_expr(expr);
    return prop.limplies(
      convert_bool(sva_overlapped_implication.lhs()),
      convert_bool(sva_overlapped_implication.rhs()));
  }
  else if(expr.id() == ID_verilog_past)
  {
    throw ebmc_errort().with_location(expr.source_location())
      << "no support for $past when using AIG backends";
  }

  return SUB::convert_bool(expr);
}

literalt netlist_boolbvt::symbol_literal(
  const irep_idt &identifier,
  std::size_t bit_nr,
  bool next) const
{
  auto it = symbols.find(identifier);

  if(it == symbols.end())
  {
    throw ebmc_errort{} << "failed to find identifier " << identifier
                        << " in the netlist";
  }

  const auto &symbol = it->second;

  if(bit_nr >= symbol.bits.size())
  {
    throw ebmc_errort{} << "index out of range for " << identifier << '['
                        << bit_nr << "], which has " << symbol.bits.size()
                        << " bits";
  }

  if(!next)
    return symbol.bits[bit_nr];

  if(!symbol.is_register())
  {
    throw ebmc_errort{} << "no support for the next-state value of "
                        << identifier << ", which is not a state variable";
  }

  const auto &next_literal = aig.get_register(symbol.bits[bit_nr]).next;

  DATA_INVARIANT(
    next_literal.has_value(), "next-state function must have been converted");

  return *next_literal;
}

/*******************************************************************\

Function: netlist_boolbvt::convert_bitvector

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bvt netlist_boolbvt::convert_bitvector(const exprt &expr)
{
  if(expr.id() == ID_symbol || expr.id() == ID_next_symbol)
  {
    bool next = (expr.id() == ID_next_symbol);
    const irep_idt &identifier = expr.get(ID_identifier);

    std::size_t width = boolbv_width(expr.type());

    // Symbols that the flattening introduces itself, e.g., for a read
    // with a non-constant index from an array constructor
    // (__CPROVER_internal_actual_array_...), are not state variables of the
    // netlist; they are given fresh literals.
    if(
      expr.id() == ID_symbol &&
      has_prefix(id2string(identifier), CPROVER_PREFIX "internal_") &&
      symbols.find(identifier) == symbols.end())
    {
      return SUB::convert_bitvector(expr);
    }

    if(width != 0)
    {
      bvt bv;
      bv.resize(width);

      for(std::size_t i = 0; i < width; i++)
        bv[i] = symbol_literal(identifier, i, next);

      return bv;
    }
  }
  else if(expr.id() == ID_verilog_past)
  {
    throw ebmc_errort().with_location(expr.source_location())
      << "no support for $past when using AIG backends";
  }

  return SUB::convert_bitvector(expr);
}

/*******************************************************************\

Function: netlist_boolbvt::convert_bv

  Inputs:

 Outputs:

 Purpose: Like boolbvt::convert_bv, but the bits of symbols are
          looked up anew, rather than taken from the cache.

\*******************************************************************/

const bvt &netlist_boolbvt::convert_bv(
  const exprt &expr,
  const std::optional<std::size_t> expected_width)
{
  if(
    (expr.id() == ID_symbol || expr.id() == ID_next_symbol) &&
    symbols.find(expr.get(ID_identifier)) != symbols.end())
  {
    // Redo the conversion, to pick up bits that may have been set since an
    // earlier read of this symbol.
    //
    // The cache entry must not be erased: callers such as
    // boolbvt::convert_equality hold a reference to a cache entry while
    // converting further operands, relying on the guarantee that references
    // into the cache stay valid. Erasing the entry destroys the bvt and
    // leaves those references dangling. We hence overwrite the entry in
    // place, which both keeps the references valid and updates the bits
    // they see.
    auto bv = convert_bitvector(expr);

    INVARIANT_WITH_DIAGNOSTICS(
      !expected_width || bv.size() == *expected_width,
      "bitvector width shall match the indicated expected width",
      expr.find_source_location(),
      irep_pretty_diagnosticst{expr});

    for(const auto &literal : bv)
    {
      if(freeze_all && !literal.is_constant())
        prop.set_frozen(literal);

      INVARIANT_WITH_DIAGNOSTICS(
        literal.var_no() != literalt::unused_var_no(),
        "variable number must be different from the unused variable number",
        expr.find_source_location(),
        irep_pretty_diagnosticst{expr});
    }

    auto &cache_entry =
      bv_cache.insert(std::make_pair(expr, bvt{})).first->second;

    cache_entry = std::move(bv);

    return cache_entry;
  }

  return SUB::convert_bv(expr, expected_width);
}

/*******************************************************************\

Function: netlist_boolbvt::convert_bits

  Inputs:

 Outputs:

 Purpose: Appends the literals of the bits [from, to] of the given
          expression. Of an expression that rearranges the bits of its
          operands, only the operand slices that hold these bits are
          converted.

\*******************************************************************/

void netlist_boolbvt::convert_bits(
  const exprt &expr,
  std::size_t from,
  std::size_t to,
  bvt &dest)
{
  PRECONDITION(from <= to);

  if(from != 0 || to + 1 != boolbv_width(expr.type()))
  {
    auto slices = netlist_rearranged_bits(expr, from, to, bv_width);

    if(slices.has_value())
    {
      for(auto &slice : *slices)
      {
        if(slice.expr == nullptr)
        {
          dest.insert(
            dest.end(), slice.to - slice.from + 1, const_literal(false));
        }
        else
          convert_bits(*slice.expr, slice.from, slice.to, dest);
      }

      return;
    }
  }

  const bvt &bv = convert_bv(expr);

  DATA_INVARIANT(to < bv.size(), "bits must be within the expression");

  dest.insert(dest.end(), bv.begin() + from, bv.begin() + to + 1);
}

/*******************************************************************\

Function: netlist_boolbvt::convert_rearranged_bits

  Inputs:

 Outputs:

 Purpose: The literals of an expression that rearranges the bits of
          its operands, converted from the operand slices that it
          takes; nothing for an expression of another kind.

\*******************************************************************/

std::optional<bvt> netlist_boolbvt::convert_rearranged_bits(const exprt &expr)
{
  const std::size_t width = boolbv_width(expr.type());

  if(width == 0)
    return {};

  auto slices = netlist_rearranged_bits(expr, 0, width - 1, bv_width);

  if(!slices.has_value())
    return {};

  bvt bv;
  bv.reserve(width);

  for(auto &slice : *slices)
  {
    if(slice.expr == nullptr)
      bv.insert(bv.end(), slice.to - slice.from + 1, const_literal(false));
    else
      convert_bits(*slice.expr, slice.from, slice.to, bv);
  }

  DATA_INVARIANT(bv.size() == width, "bit-width match");

  return bv;
}

/*******************************************************************\

Function: netlist_boolbvt::convert_index

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bvt netlist_boolbvt::convert_index(const index_exprt &expr)
{
  auto bv_opt = convert_rearranged_bits(expr);

  if(bv_opt.has_value())
    return std::move(*bv_opt);
  else
    return SUB::convert_index(expr);
}

/*******************************************************************\

Function: netlist_boolbvt::convert_extractbits

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bvt netlist_boolbvt::convert_extractbits(const extractbits_exprt &expr)
{
  auto bv_opt = convert_rearranged_bits(expr);

  if(bv_opt.has_value())
    return std::move(*bv_opt);
  else
    return SUB::convert_extractbits(expr);
}

/*******************************************************************\

Function: netlist_boolbvt::convert_extractbit

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

literalt netlist_boolbvt::convert_extractbit(const extractbit_exprt &expr)
{
  auto bv_opt = convert_rearranged_bits(expr);

  if(bv_opt.has_value())
    return (*bv_opt)[0];
  else
    return SUB::convert_extractbit(expr);
}

/*******************************************************************\

Function: netlist_boolbvt::convert_shift

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bvt netlist_boolbvt::convert_shift(const binary_exprt &expr)
{
  auto bv_opt = convert_rearranged_bits(expr);

  if(bv_opt.has_value())
    return std::move(*bv_opt);
  else
    return SUB::convert_shift(expr);
}

/*******************************************************************\

Function: netlist_boolbvt::get_literal

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

literalt
netlist_boolbvt::get_literal(const std::string &symbol, const unsigned bit)
{
  return symbol_literal(symbol, bit, false);
}
