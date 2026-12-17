/*******************************************************************\

Module: aval/bval encoding

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_VERILOG_AVAL_BVAL_H
#define CPROVER_VERILOG_AVAL_BVAL_H

#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/mathematical_expr.h>

#include "verilog_expr.h"

class verilog_vector_typet;

// bit-concoding for four-valued types
//
// bval aval | 4-state Verilog value
// ----------|----------------------
//   0    0  |   0
//   0    1  |   1
//   1    0  |   X
//   1    1  |   Z

bool is_four_valued(const typet &);
bool is_four_valued(const exprt &);
bool is_aval_bval(const typet &);
bool is_aval_bval(const exprt &);
std::size_t aval_bval_width(const typet &);
typet aval_bval_underlying(const typet &);

bv_typet lower_to_aval_bval(const typet &);
constant_exprt lower_to_aval_bval(const constant_exprt &);

/// The inverse of lower_to_aval_bval(const constant_exprt &): turn a
/// lowered aval/bval constant back into a constant of the given four-valued
/// Verilog type, whose value is the usual string of 0/1/x/z digits.
constant_exprt
raise_from_aval_bval(const constant_exprt &, const typet &four_valued_type);

/// true iff the lowered aval/bval constant contains an x or z bit
bool aval_bval_has_xz(const constant_exprt &);

// extract a/b vectors
exprt aval(const exprt &);
exprt bval(const exprt &);

/// the aval, as a value of the two-valued type corresponding to the
/// four-valued type of the given aval/bval-encoded expression;
/// two-valued expressions are returned as is
exprt aval_underlying(const exprt &);

/// Return true iff 'expr' contains an x or z bit, i.e. a nonzero bval.
/// For a two-valued operand the result is 'false'.
exprt has_xz(const exprt &);

exprt aval_bval_conversion(const exprt &, const typet &);

exprt aval_bval_concatenation(const exprt::operandst &, const typet &);

exprt aval_bval(const verilog_logical_equality_exprt &);
exprt aval_bval(const verilog_logical_inequality_exprt &);

/// lowering for !
exprt aval_bval(const not_exprt &);
/// lowering for && (logical and)
exprt aval_bval_logical_and(const and_exprt &);
/// lowering for || (logical or)
exprt aval_bval_logical_or(const or_exprt &);
/// lowering for ~
exprt aval_bval(const bitnot_exprt &);
/// lowering for &
exprt aval_bval_bitand(const bitand_exprt &);
/// lowering for |
exprt aval_bval_bitor(const bitor_exprt &);
/// lowering for ^, ^~
exprt aval_bval_xor_xnor(const multi_ary_exprt &);
/// lowering for reduction operators
exprt aval_bval_reduction(const unary_exprt &);
/// lowering for replication
exprt aval_bval_replication(const replication_exprt &);
/// lowering for ==?
exprt aval_bval(const verilog_wildcard_equality_exprt &);
/// lowering for !=?
exprt aval_bval(const verilog_wildcard_inequality_exprt &);
/// lowering for **
exprt aval_bval(const power_exprt &);
/// lowering for <->
exprt aval_bval(const verilog_iff_exprt &);
/// lowering for ->
exprt aval_bval(const verilog_implies_exprt &);
/// lowering for typecasts
exprt aval_bval(const typecast_exprt &);
/// lowering for shifts
exprt aval_bval(const shift_exprt &);
/// lowering for part-selects [msb:lsb] of a vector, whose declared range
/// is given by the Verilog type of the source
exprt aval_bval(
  const verilog_non_indexed_part_select_exprt &,
  const verilog_vector_typet &src_type);
/// lowering for indexed part-selects [index +: width] and [index -: width]
/// of a vector, whose declared range is given by the Verilog type of the
/// source
exprt aval_bval(
  const verilog_indexed_part_select_plus_or_minus_exprt &,
  const verilog_vector_typet &src_type);
/// lowering for <=, <, etc.
exprt aval_bval(const binary_relation_exprt &);
/// lowering for zero extension
exprt aval_bval(const zero_extend_exprt &);
/// lowering for ?:
exprt aval_bval(const if_exprt &);

/// If any operand has x/z, then the result is 'x'.
/// Otherwise, the result is the expression applied to the aval
/// of the operands.
exprt default_aval_bval_lowering(const exprt &);

/// lowering for / and %
/// If any operand has x/z, or the divisor is zero, the result is 'x'.
exprt aval_bval_div_mod(const binary_exprt &);

/// lowering for $countbits: count bits of 'value' matching any control
/// bit. Only the LSB of each control is used. See IEEE 1800-2017 20.9.
exprt aval_bval_countbits(
  const exprt &value,
  const exprt::operandst &controls,
  const typet &result_type);

#endif
