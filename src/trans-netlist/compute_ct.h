/*******************************************************************\

Module: Completeness Thresholds from LDGs

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_TRANS_COMPUTE_CT_H
#define CPROVER_TRANS_COMPUTE_CT_H

#include <util/mp_arith.h>

#include "ldg.h"

#define MAX_CT 1000

/// Returns a completeness threshold, i.e., a bound on the number of
/// transitions needed to reach any reachable state, given the number
/// of latches in the LDG only.
/// Returns MAX_CT when the threshold is MAX_CT or larger.
unsigned compute_ct(const ldgt &ldg);

/// Returns a completeness threshold, i.e., a bound on the number of
/// transitions needed to reach any reachable state of the netlist,
/// using the bound on the number of reachable states below.
/// Returns MAX_CT when the threshold is MAX_CT or larger.
unsigned compute_ct(const netlistt &, const ldgt &);

/// An upper bound on the number of reachable states of the netlist:
/// the product over the SCCs of the LDG of the number of states of the
/// SCC that are reachable when the latches it reads from other SCCs
/// take values that are reachable in those SCCs, and the inputs are
/// free. SCCs whose latches and fan-in have more than \p max_bits bits
/// count with all their states.
mp_integer
reachable_states_bound(const netlistt &, const ldgt &, std::size_t max_bits);

#endif
