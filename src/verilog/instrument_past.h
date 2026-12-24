/*******************************************************************\

Module: $past Instrumentation

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// $past Instrumentation

#ifndef CPROVER_VERILOG_INSTRUMENT_PAST_H
#define CPROVER_VERILOG_INSTRUMENT_PAST_H

#include <util/irep.h>

#include <vector>

class symbol_table_baset;
class transt;

/// Replaces $past in the given transition relation and in the values of
/// the given property symbols by auxiliary state variables, which are
/// added to the symbol table as state variables of the given module.
/// The back-ends then need no notion of $past. In particular, a query
/// that does not start in an initial state, e.g., the step case of an
/// inductive proof, cannot tell how many ticks precede its first
/// timeframe.
void instrument_past(
  transt &,
  const std::vector<irep_idt> &property_identifiers,
  const irep_idt &module_identifier,
  symbol_table_baset &);

#endif // CPROVER_VERILOG_INSTRUMENT_PAST_H
