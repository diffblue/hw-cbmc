/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline results
are listed here and their axiom dependencies printed.  Every line of output
must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `RewriteAbort` library; run it with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean

`.github/workflows/lean-proof.yaml` does that and fails if any other axiom
appears.
-/

import RewriteAbort

-- The headline results: the rewrite of the operand of `accept_on` is the
-- `accept_on` attempt, and `reject_on` is the rewrite of the negated operand,
-- negated.
#print axioms RewriteAbort.sat_A_iff_acceptOn
#print axioms RewriteAbort.not_sat_A_neg_iff_rejectOn

-- The two facts the rules rest on: the abort condition discharges the
-- rewritten property, and a window excuses an obligation as soon as the
-- condition held at some earlier cycle of the window.
#print axioms RewriteAbort.guard_sat
#print axioms RewriteAbort.ranged_char

-- The step that makes the induction work: with a known first abort, the
-- truncated path is the path cut there.
#print axioms RewriteAbort.trunc_eq_padAt
#print axioms RewriteAbort.cut
#print axioms RewriteAbort.until_transfer

-- An attempt that is never aborted is the bare property, in either view.
#print axioms RewriteAbort.A_collapse
#print axioms RewriteAbort.ranged_collapse
#print axioms RewriteAbort.acceptOn_of_no_abort

-- The weak and the strong view are dual through negation normal form, and the
-- ordinary negation fact that follows from it.
#print axioms RewriteAbort.satT_false_iff
#print axioms RewriteAbort.sat_neg

-- The truncated semantics agrees with the ordinary one on a total path, and
-- the weak view discharges a fully truncated tail.
#print axioms RewriteAbort.satT_of_total
#print axioms RewriteAbort.satT_true_of_none

-- Anti-vacuity: the abort rescues an attempt, an abort that arrives too late
-- does not, `reject_on` differs from `accept_on`, and the window unfolding is
-- weaker than pushing the condition into the operand.
#print axioms RewriteAbort.acceptOn_but_not_sat
#print axioms RewriteAbort.not_acceptOn_too_late
#print axioms RewriteAbort.not_rejectOn_counter
#print axioms RewriteAbort.ranged_unfolding_is_weaker
