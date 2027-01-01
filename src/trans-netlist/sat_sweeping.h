/*******************************************************************\

Module: SAT Sweeping

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_TRANS_NETLIST_SAT_SWEEPING_H
#define CPROVER_TRANS_NETLIST_SAT_SWEEPING_H

#include "aig_simplify.h"

#include <cstdint>

class message_handlert;

struct sat_sweeping_optionst
{
  /// The number of initial random patterns is 64 times this, which must
  /// not be zero.
  std::size_t simulation_rounds = 16;

  /// for one SAT query
  std::int64_t conflict_limit = 100;

  /// for all SAT queries
  std::uint64_t propagation_limit = 50000000;

  /// For all simulation runs: the number of nodes that are evaluated
  std::uint64_t simulation_limit = 1000000000;
};

/// Merges nodes that are equivalent, or the negation of each other, for all
/// values of the registers and inputs. The constraints are not used, as an
/// equivalence that follows from a constraint must not be used to simplify
/// that constraint.
///
/// The limits bound the effort, and leave nodes that may be equivalent
/// separate. The result is deterministic.
simplified_aigt sat_sweep(
  const transition_aigt &source,
  const bvt &roots,
  const sat_sweeping_optionst &,
  message_handlert &);

#endif // CPROVER_TRANS_NETLIST_SAT_SWEEPING_H
