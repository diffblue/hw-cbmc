/*******************************************************************\

Module: Transition Systems represented by an AIG

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_TRANS_NETLIST_TRANSITION_AIG_H
#define CPROVER_TRANS_NETLIST_TRANSITION_AIG_H

#include "aig.h"

/// A transition system: the next-state functions of the registers and the
/// constraints, each a list of literals that is read as a conjunction. The
/// inherited member `constraints` holds in every state, including one
/// without successor.
class transition_aigt : public aig_plus_constraintst
{
public:
  /// Holds in the initial state, in addition to the initial values of the
  /// registers. Use initial_state() to get both.
  bvt initial;

  /// Holds on every transition, and hence need not hold in the last state
  /// of a finite trace
  bvt transition;

  /// The conjuncts of the initial-state constraint: `initial`, and a literal
  /// for each register with a fixed initial value
  bvt initial_state() const;
};

/// Splits the given literals into the conjuncts given by their non-negated
/// AND nodes. The constant true yields no conjunct.
bvt flatten_conjunction(const aigt &, const bvt &literals);

#endif // CPROVER_TRANS_NETLIST_TRANSITION_AIG_H
