/*******************************************************************\

Module: Conversion for Verilog Literals

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_VERILOG_CONVERT_LITERALS_H
#define CPROVER_VERILOG_CONVERT_LITERALS_H

#include <util/mp_arith.h>
#include <util/std_expr.h>

constant_exprt convert_string_literal(const irep_idt &);

/// The conversion of the bits of an integral value to a value of type
/// 'string': 8 bits per character, with the first character in the most
/// significant bits, and without null characters (1800-2017 6.16).
/// \pre The value is not negative.
std::string integer_to_verilog_string(mp_integer);

/// The value of the bits of a string, with 8 bits per character, and the
/// first character in the most significant bits.
mp_integer verilog_string_to_integer(const std::string &);

constant_exprt convert_real_literal(const irep_idt &);
exprt convert_integral_literal(const irep_idt &);

#endif
