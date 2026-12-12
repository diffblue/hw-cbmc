/*******************************************************************\

Module: Unwinding the Properties

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_TRANS_WORD_LEVEL_PROPERTY_WORD_LEVEL_H
#define CPROVER_TRANS_WORD_LEVEL_PROPERTY_WORD_LEVEL_H

#include <util/expr.h>
#include <util/message.h>
#include <util/mp_arith.h>

/// returns a vector of obligation expressions, one per timeframe
exprt::operandst property(
  const exprt &property_expr,
  bool allow_pending_matches,
  message_handlert &,
  std::size_t no_timeframes);

/// Is the given property supported by word-level unwinding?
bool bmc_supports_property(const exprt &);

/// Does the given property have counterexamples that are infinite paths,
/// which the word-level unwinding encodes as lassos?
bool property_uses_lasso(const exprt &);

#endif
