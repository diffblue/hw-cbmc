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
  const exprt &op_init=trans.init();
  const exprt &op_trans=trans.trans();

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

  // The transitions into the timeframes from_timeframe, ...,
  // to_timeframe-1. The transition into timeframe t + 1 is the one from
  // t to t + 1; timeframe 0 has none.
  // There is no transition out of the last timeframe, no_timeframes-1:
  // safety is decided by finite reachability, and the last state of a
  // path need not have a successor.
  if(op_trans != true)
  {
    const mp_integer first_transition =
      from_timeframe == 0 ? mp_integer{0} : from_timeframe - 1;

    for(mp_integer t = first_transition; t + 1 < to_timeframe; ++t)
    {
      message.progress() << "Transition " << t << "->" << t + 1
                         << messaget::eom;

      decision_procedure.set_to_true(instantiate(op_trans, t, no_timeframes));
    }
  }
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
