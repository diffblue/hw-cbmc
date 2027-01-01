/*******************************************************************\

Module: boolbvt for Netlists

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_TRANS_NETLIST_NETLIST_BOOLBV_H
#define CPROVER_TRANS_NETLIST_NETLIST_BOOLBV_H

#include <solvers/flattening/boolbv.h>

#include "aig.h"
#include "netlist_symbols.h"

#include <optional>
#include <vector>

/// The bits [from, to] of an expression, or, if expr is null, to - from + 1
/// bits that are zero.
struct netlist_bit_slicet
{
  const exprt *expr;
  std::size_t from, to;
};

/// The bits [from, to] of an expression that rearranges the bits of its
/// operands, i.e., a select with a constant index, a concatenation, an
/// array constructor, or a logical right shift by a constant, are bits of
/// its operands. Returns the slices of the operands that hold these bits,
/// least significant first, or nothing for an expression of another kind.
///
/// The conversion to a netlist orders the definitions of the bits of
/// wires by the bits that they read, which it tracks through these
/// expressions (convert_trans_to_netlistt::collect_lhs_rec), and
/// netlist_boolbvt converts only the operand slices of these expressions.
/// Both use this function, and hence, the conversion only reads bits of
/// wires that are set.
std::optional<std::vector<netlist_bit_slicet>> netlist_rearranged_bits(
  const exprt &,
  std::size_t from,
  std::size_t to,
  const boolbv_widtht &);

/*******************************************************************\

   Class: netlist_boolbvt

 Purpose:

\*******************************************************************/

class netlist_boolbvt : public boolbvt
{
public:
  netlist_boolbvt(
    const namespacet &_ns,
    propt &solver,
    message_handlert &message_handler,
    const aigt &_aig,
    const netlist_symbolst &_symbols)
    : boolbvt(_ns, solver, message_handler), aig(_aig), symbols(_symbols)
  {
  }

  typedef boolbvt SUB;

  // overloading
  literalt convert_bool(const exprt &) override;
  bvt convert_bitvector(const exprt &expr) override;

  // The literals of a symbol are looked up in the symbols, and may change
  // while the netlist is built: the bits of a wire are set when the wire's
  // definition is converted, which may be after an earlier read of other
  // bits of the same wire. Symbols are hence not served from the cache.
  const bvt &convert_bv(
    const exprt &expr,
    const std::optional<std::size_t> expected_width = {}) override;

  using boolbvt::get_literal;
  literalt get_literal(const std::string &symbol, const unsigned bit);

protected:
  // disable smart variable allocation,
  // we already have literals for all variables
  bool boolbv_set_equality_to_true(const equal_exprt &) override
  {
    return true;
  }
  bool set_equality_to_true(const equal_exprt &expr) override
  {
    return true;
  }

  // Expressions that rearrange the bits of their operands are converted
  // from the slices of their operands, see netlist_rearranged_bits.
  using boolbvt::convert_index;
  bvt convert_index(const index_exprt &) override;
  bvt convert_extractbits(const extractbits_exprt &) override;
  literalt convert_extractbit(const extractbit_exprt &) override;
  bvt convert_shift(const binary_exprt &) override;

  std::optional<bvt> convert_rearranged_bits(const exprt &);
  void convert_bits(const exprt &, std::size_t from, std::size_t to, bvt &);

  /// The literal of a bit of a symbol in the current state, or, if \p next
  /// is set, in the next state, which must be a register
  literalt symbol_literal(
    const irep_idt &identifier,
    std::size_t bit_nr,
    bool next) const;

  const aigt &aig;
  const netlist_symbolst &symbols;
};

#endif // CPROVER_TRANS_NETLIST_NETLIST_BOOLBV_H
