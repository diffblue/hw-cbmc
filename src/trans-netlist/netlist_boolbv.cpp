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
      var_map.map.find(identifier) == var_map.map.end())
    {
      return SUB::convert_bitvector(expr);
    }

    if(width != 0)
    {
      bvt bv;
      bv.resize(width);

      for(std::size_t i = 0; i < width; i++)
        bv[i] = next ? var_map.get_next(identifier, i)
                     : var_map.get_current(identifier, i);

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

Function: netlist_boolbvt::is_wiring

  Inputs:

 Outputs:

 Purpose: Whether the bits of the expression are those of its
          operands, rearranged: the selects with constant indices,
          concatenations, array constructors and right shifts by
          constants. These are the expressions through which the
          conversion to a netlist tracks the dependencies on the bits
          of wires individually (collect_lhs_rec).

\*******************************************************************/

bool netlist_boolbvt::is_wiring(const exprt &expr)
{
  if(expr.id() == ID_index)
    return to_index_expr(expr).index().is_constant();
  else if(expr.id() == ID_extractbit)
    return to_extractbit_expr(expr).index().is_constant();
  else if(expr.id() == ID_extractbits)
    return to_extractbits_expr(expr).index().is_constant();
  else if(expr.id() == ID_lshr)
    return to_shift_expr(expr).distance().is_constant();
  else
    return expr.id() == ID_concatenation || expr.id() == ID_array;
}

/*******************************************************************\

Function: netlist_boolbvt::convert_bv

  Inputs:

 Outputs:

 Purpose: Like boolbvt::convert_bv, but the bits of symbols, and of
          expressions that rearrange the bits of their operands, are
          looked up anew, rather than taken from the cache.

\*******************************************************************/

const bvt &netlist_boolbvt::convert_bv(
  const exprt &expr,
  const std::optional<std::size_t> expected_width)
{
  const bool is_symbol =
    (expr.id() == ID_symbol || expr.id() == ID_next_symbol) &&
    var_map.map.find(expr.get(ID_identifier)) != var_map.map.end();

  // The bits of a wire are set when its definition is converted. The
  // definitions are converted after the bits of the wires they read,
  // which are tracked bit by bit through selects with constant indices,
  // concatenations, array constructors and right shifts by constants:
  // for w[0][7], only bit 7 of w[0] needs to be set. The conversion of
  // w[0] then reads the other bits of w[0] before they are set, and a
  // later read of w[0] must not take its bits from the cache. Such an
  // expression is converted anew every time, which only rearranges the
  // bits of its operands. Its operands are taken from the cache unless
  // they are of this kind as well, and an expression of another kind is
  // only converted once all the bits of the wires it reads are set.
  if(is_symbol || is_wiring(expr))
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
    //
    // A Boolean expression other than a symbol is converted by
    // convert_bool, as convert would take it from the cache of literals.
    auto bv = is_symbol || expr.type().id() != ID_bool
                ? convert_bitvector(expr)
                : bvt{convert_bool(expr)};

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

Function: netlist_boolbvt::convert_index

  Inputs:

 Outputs:

 Purpose: An element of an array symbol with a constant index: its bits
          are looked up in the var_map, rather than those of the whole
          array, as reads of elements are not taken from the cache.

\*******************************************************************/

bvt netlist_boolbvt::convert_index(const exprt &array, const mp_integer &index)
{
  if(
    (array.id() == ID_symbol || array.id() == ID_next_symbol) &&
    array.type().id() == ID_array)
  {
    const irep_idt &identifier = array.get(ID_identifier);
    auto it = var_map.map.find(identifier);
    const std::size_t width =
      boolbv_width(to_array_type(array.type()).element_type());
    if(
      it != var_map.map.end() && width != 0 && index >= 0 &&
      (index + 1) * width <= it->second.bits.size())
    {
      const bool next = array.id() == ID_next_symbol;
      const std::size_t offset = numeric_cast_v<std::size_t>(index) * width;
      bvt bv;
      bv.reserve(width);
      for(std::size_t i = 0; i < width; i++)
        bv.push_back(
          next ? var_map.get_next(identifier, offset + i)
               : var_map.get_current(identifier, offset + i));
      return bv;
    }
  }

  return SUB::convert_index(array, index);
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
  return var_map.get_current(symbol, bit);
}
