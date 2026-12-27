/*******************************************************************\

Module: Elimination of the SVA Abort Operators

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_TEMPORAL_LOGIC_REWRITE_ABORT_H
#define CPROVER_TEMPORAL_LOGIC_REWRITE_ABORT_H

#include <util/expr.h>

class rewrite_abort_unsupportedt
{
public:
  explicit rewrite_abort_unsupportedt(exprt __expr) : expr(std::move(__expr))
  {
  }

  exprt expr;
};

/// Eliminates the SVA abort operators accept_on, reject_on, sync_accept_on
/// and sync_reject_on -- and hence "disable iff", which is normalized to
/// accept_on -- from a property.  The operand of an abort is replaced by an
/// equivalent LTL formula, so that back-ends that have no abort operator can
/// be used.  Properties without an abort operator are returned unchanged.
///
/// The rewrite is the reset of the truncated semantics (1800-2017 F.5.3): an
/// attempt that is aborted while it is still undecided evaluates to true for
/// accept_on, and to false for reject_on.  Writing A(φ) for the rewrite of
/// the operand φ of accept_on(b), the rules are
///
///   A(p)      -->  b ∨ p         for a state predicate p
///   A(X φ)    -->  b ∨ X A(φ)
///   A(φ ∧ ψ)  -->  A(φ) ∧ A(ψ)   and likewise for ∨
///   A(F φ)    -->  F A(φ)
///   A(G φ)    -->  A(φ) W b
///   A(φ U ψ)  -->  A(φ) U A(ψ)   and likewise for W, R and M
///
/// Only the rule for X needs to introduce b explicitly.  For every other
/// operator, "b holds now" already implies that the rewritten operand holds
/// now, by induction over the rules above.  The bounded operators
/// always [m:n] and s_eventually [m:n] are unfolded into X, which puts the
/// abort condition in front of every cycle of the window.
///
/// reject_on(b) φ is ¬accept_on(b) ¬φ (1800-2017 16.12.14), and is obtained
/// by rewriting the negated operand in negation normal form and negating the
/// result.
///
/// Throws rewrite_abort_unsupportedt when the operand of an abort uses an
/// operator outside the fragment given above.  Sequences in particular are
/// not supported.
exprt rewrite_abort(exprt);

#endif // CPROVER_TEMPORAL_LOGIC_REWRITE_ABORT_H
