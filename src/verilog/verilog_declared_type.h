/*******************************************************************\

Module: Declared Types of Bit-Vector Symbols

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// The Lean front end gives every variable and net a bit-vector type (or
/// bool), whatever its declared type. The declared type, e.g., an enum or a
/// packed struct, is an annotation of the type of the symbol. It is ignored
/// by the solvers, and is only used to show values, e.g., in traces.

#ifndef CPROVER_VERILOG_DECLARED_TYPE_H
#define CPROVER_VERILOG_DECLARED_TYPE_H

class exprt;
class namespacet;
class symbolt;
class typet;

/// Annotates the given bit-vector type (or bool) with the given lowered
/// type, which must have the same number of bits.
void set_verilog_declared_type(typet &, const typet &declared_type);

/// The type of the symbol to be shown to the user: the declared type if
/// the type of the symbol is annotated with one, and the type of the symbol
/// otherwise.
const typet &verilog_declared_type(const symbolt &);

/// The given value of the symbol as a value of its declared type. Returns
/// the value as is if the symbol has no such annotation, or if the value is
/// not a constant.
exprt verilog_declared_value(
  const symbolt &,
  const exprt &value,
  const namespacet &);

#endif // CPROVER_VERILOG_DECLARED_TYPE_H
