/*******************************************************************\

Module: Rewrite SVA Sequences

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_TEMPORAL_LOGICS_REWRITE_SVA_SEQUENCE_H
#define CPROVER_TEMPORAL_LOGICS_REWRITE_SVA_SEQUENCE_H

#include <util/expr.h>

/// 1800-2017 F.4.3
/// Returns true iff the given SVA sequence admits an empty match.
bool admits_empty(const exprt &);

/// Implements the rewriting rules in 1800-2017 16.9.2.1.
/// The resulting sequence expression has the same matches as the given one,
/// and only admits the empty match if it is 1[*0], or if it is a disjunction
/// with 1[*0] as first operand.  No other subexpression admits an empty match.
exprt rewrite_sva_sequence(exprt);

#endif // CPROVER_TEMPORAL_LOGICS_REWRITE_SVA_SEQUENCE_H
