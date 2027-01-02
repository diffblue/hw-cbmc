/*******************************************************************\

Module: Unwinding Transition Systems

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "unwind.h"

#include <util/expr_util.h>
#include <util/find_symbols.h>
#include <util/namespace.h>

#include <solvers/decision_procedure.h>

#include "instantiate_word_level.h"

/*******************************************************************\

Function: unwind

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void unwind(
  const transt &trans,
  message_handlert &message_handler,
  decision_proceduret &decision_procedure,
  const mp_integer &from_timeframe,
  const mp_integer &to_timeframe,
  const mp_integer &no_timeframes,
  const namespacet &ns,
  word_level_unwind_optionst options)
{
  PRECONDITION(from_timeframe >= 0);
  PRECONDITION(from_timeframe <= to_timeframe);
  PRECONDITION(to_timeframe <= no_timeframes);

  messaget message{message_handler};
  const exprt &op_invar=trans.invar();
  const exprt &op_init = trans.init();

  // in-state constraints

  if(options.add_constraints)
  {
    message.progress() << "In-state constraints" << messaget::eom;

    if(op_invar != true)
      for(mp_integer c = from_timeframe; c < to_timeframe; ++c)
        decision_procedure.set_to_true(instantiate(op_invar, c, no_timeframes));
  }

  // initial state

  if(options.add_initial_state && from_timeframe == 0)
  {
    message.progress() << "Initial state" << messaget::eom;

    if(op_init != true)
      decision_procedure.set_to_true(instantiate(op_init, 0, no_timeframes));
  }

  // transition relation

  message.progress() << "Transition relation" << messaget::eom;

  // The transition from t to t + 1, for each of the timeframes but the
  // last one of the unwinding, which has no successor: safety is decided
  // by finite reachability, and the last state of a path need not have
  // one.
  for(mp_integer t = from_timeframe; t < to_timeframe; ++t)
    if(t != no_timeframes - 1)
      unwind_transition(
        trans, message_handler, decision_procedure, t, no_timeframes);
}

/*******************************************************************\

Function: unwind_transition

  Inputs:

 Outputs:

 Purpose: Adds the transition from timeframe t to t+1

\*******************************************************************/

void unwind_transition(
  const transt &trans,
  message_handlert &message_handler,
  decision_proceduret &decision_procedure,
  const mp_integer &t,
  const mp_integer &no_timeframes)
{
  PRECONDITION(t >= 0);
  PRECONDITION(t + 1 < no_timeframes);

  const exprt &op_trans = trans.trans();

  if(op_trans == true)
    return;

  messaget message{message_handler};
  message.progress() << "Transition " << t << "->" << t + 1 << messaget::eom;

  decision_procedure.set_to_true(instantiate(op_trans, t, no_timeframes));
}

/*******************************************************************\

Function: unwind

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void unwind(
  const transt &trans,
  message_handlert &message_handler,
  decision_proceduret &decision_procedure,
  const mp_integer &no_timeframes,
  const namespacet &ns,
  word_level_unwind_optionst options)
{
  unwind(
    trans,
    message_handler,
    decision_procedure,
    0,
    no_timeframes,
    no_timeframes,
    ns,
    options);
}
