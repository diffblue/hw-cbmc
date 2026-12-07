/*******************************************************************\

Module: Dead-End Detection for Word-Level BMC

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Dead-end detection for word-level BMC.
///
/// A counterexample is a finite prefix of the unwinding. It is a real
/// counterexample only if it extends to an infinite path of the design
/// that satisfies the assumptions. A dead end, a state with no successor
/// that satisfies the constraints, can make that impossible: INVAR and
/// TRANS in SMV, and assumptions of the form 'always p', can create one.

#ifndef EBMC_DEAD_END_CHECK_H
#define EBMC_DEAD_END_CHECK_H

#include <util/namespace.h>

#include <trans-netlist/trans_trace.h>

#include "ebmc_properties.h"
#include "ebmc_solver_factory.h"

class transition_systemt;

/// The operand p of an assumption 'always p' with a state predicate p,
/// or nullptr otherwise.
const exprt *always_state_predicate(const exprt &);

/// Can the transition system, together with the assumptions, have a
/// state without successor? Returns false only if every transition
/// constraint defines the next value of a distinct state variable,
/// every in-state constraint defines a distinct variable that is neither
/// a state variable nor an input, the definitions are acyclic, and no
/// property of the form 'always p' is assumed. In that case every state
/// has a successor and no check is needed.
bool may_have_dead_ends(
  const transt &,
  const transition_systemt &,
  const ebmc_propertiest &);

/// Checks whether the last state of a trace has a path of \p depth
/// transitions that satisfies the in-state constraints, the transition
/// constraints and the assumptions of the form 'always p', with p a
/// state predicate. Other assumptions are ignored, which can only make
/// the extension easier. Hence a 'false' answer means that every
/// continuation of the trace ends in a dead end within \p depth
/// transitions. The unwinding is built once; each trace is then checked
/// with an incremental solver call.
class dead_end_checkert
{
public:
  dead_end_checkert(
    std::size_t depth,
    const transt &,
    const transition_systemt &,
    const ebmc_propertiest &,
    const ebmc_solver_factoryt &,
    message_handlert &);

  bool trace_extends(const trans_tracet &);

protected:
  const std::size_t no_timeframes;
  const namespacet ns;
  ebmc_solvert solver_wrapper;
};

#endif // EBMC_DEAD_END_CHECK_H
