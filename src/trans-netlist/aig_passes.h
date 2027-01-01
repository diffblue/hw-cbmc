/*******************************************************************\

Module: Simplification Passes for AIG Transition Systems

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_TRANS_NETLIST_AIG_PASSES_H
#define CPROVER_TRANS_NETLIST_AIG_PASSES_H

#include "sat_sweeping.h"

struct aig_simplify_optionst
{
  sat_sweeping_optionst sat_sweeping;
};

/// Applies the passes given in README.md. Every trace of the result
/// corresponds to a trace of \p source of the same length with the same
/// values of \p roots, and vice versa.
simplified_aigt simplify(
  transition_aigt source,
  const bvt &roots,
  const aig_simplify_optionst &,
  message_handlert &);

#endif // CPROVER_TRANS_NETLIST_AIG_PASSES_H
