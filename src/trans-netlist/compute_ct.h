/*******************************************************************\

Module: Completeness Thresholds from LDGs

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_TRANS_COMPUTE_CT_H
#define CPROVER_TRANS_COMPUTE_CT_H

#include "ldg.h"

#define MAX_CT 1000

/// Returns a completeness threshold, i.e., a bound on the number of
/// transitions needed to reach any reachable state, for a given LDG.
/// Returns MAX_CT when the threshold is MAX_CT or larger.
unsigned compute_ct(const ldgt &ldg);

#endif
