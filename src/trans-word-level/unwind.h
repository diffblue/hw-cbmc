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
/// from_timeframe, ..., to_timeframe-1, i.e., the in-state constraints
/// for these timeframes and the transitions from each of them to its
/// successor, for an unwinding with no_timeframes timeframes. The last
/// timeframe, no_timeframes-1, has no successor, and hence there is no
/// transition out of it. Requires
/// 0 <= from_timeframe <= to_timeframe <= no_timeframes. The
/// initial-state constraint is added if from_timeframe is zero.
/// Calling this with 0..a and then a..b yields the same constraints as
/// a single call with 0..b and the same no_timeframes. When timeframes
/// are added to an unwinding, the transition out of its previous last
/// timeframe is added with unwind_transition.
void unwind(
  const transt &,
  message_handlert &,
  class decision_proceduret &,
  const mp_integer &from_timeframe,
  const mp_integer &to_timeframe,
  const mp_integer &no_timeframes,
  const class namespacet &,
  word_level_unwind_optionst options = {});

/// Adds the transition from timeframe t to t + 1, for an unwinding
/// with no_timeframes timeframes. Requires 0 <= t and t + 1 < no_timeframes.
void unwind_transition(
  const transt &,
  message_handlert &,
  class decision_proceduret &,
  const mp_integer &t,
  const mp_integer &no_timeframes);

#endif
