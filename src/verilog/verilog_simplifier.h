/*******************************************************************\

Module: Verilog Expression Simplifier

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_VERILOG_SIMPLIFIER_H
#define CPROVER_VERILOG_SIMPLIFIER_H

class exprt;
class namespacet;

exprt verilog_simplifier(exprt, const namespacet &);

/// True for a constant, and for an array, struct or union constructor
/// whose operands are all such values. The simplifier yields the latter
/// for a constant expression of an aggregate type, e.g., a packed array
/// with two or more dimensions.
bool is_constant_value(const exprt &);

#endif
