/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_TRANS_UNWIND_H
#define CPROVER_TRANS_UNWIND_H

#include <util/mathematical_expr.h>
#include <util/message.h>
#include <util/mp_arith.h>
#include <util/std_expr.h>

// word-level

struct word_level_unwind_optionst
{
  /// assert the initial-state constraint (transt::init()) at timeframe 0
  bool add_initial_state = true;
  /// assert the in-state constraints (transt::invar())
  bool add_constraints = true;
};

void unwind(
  const transt &,
  message_handlert &,
  class decision_proceduret &,
  const mp_integer &no_timeframes,
  const class namespacet &,
  word_level_unwind_optionst options = {});

/// Adds the constraints for the timeframes
/// from_timeframe, ..., to_timeframe-1 of an unwinding with
/// no_timeframes timeframes: the in-state constraints of these
/// timeframes and the transitions into them. The transition into
/// timeframe t + 1 is the one from timeframe t to t + 1; timeframe 0
/// has none.
/// There is no transition out of the last timeframe: the last state
/// need not have a successor. Requires
/// 0 <= from_timeframe <= to_timeframe <= no_timeframes. The
/// initial-state constraint is added if from_timeframe is zero.
/// Calling this with 0..a and then a..b yields the same constraints as
/// a single call with 0..b, which enables incremental unwinding.
void unwind(
  const transt &,
  message_handlert &,
  class decision_proceduret &,
  const mp_integer &from_timeframe,
  const mp_integer &to_timeframe,
  const mp_integer &no_timeframes,
  const class namespacet &,
  word_level_unwind_optionst options = {});

#endif
