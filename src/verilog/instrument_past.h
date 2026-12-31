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

class exprt;
class function_call_exprt;
class symbol_table_baset;
class transt;

/// Returns true iff the given call is a call to one of the sampled value
/// functions $past, $stable, $rose, $fell or $changed, 1800-2017 16.9.3.
bool is_sampled_value_function(const function_call_exprt &);

/// The given call to one of the sampled value functions $past, $stable,
/// $rose, $fell or $changed, in terms of verilog_past_exprt.
/// The arguments of the call are lowered already.
/// \pre is_sampled_value_function holds for the call
exprt lower_sampled_value_function(const function_call_exprt &);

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

/// The same for an expression that is not part of the design, e.g., one
/// that is given on the command line. The expression is the result of
/// verilog_languaget::to_expr, where the sampled value functions are
/// still function calls. The auxiliary state variables are added to the
/// given transition relation and to the symbol table.
void instrument_past(
  transt &,
  exprt &,
  const irep_idt &module_identifier,
  symbol_table_baset &);

#endif // CPROVER_VERILOG_INSTRUMENT_PAST_H
