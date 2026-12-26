/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline
results are listed here and their axiom dependencies printed.  Every line of
output must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `Interpolation` library; run it
with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean

`.github/workflows/lean-proof.yaml` does that and fails if any other axiom
appears.
-/

import Interpolation

-- The interpolant that cadical_itpt::interpolant computes.
#print axioms Interpolation.interpolant_sound
#print axioms Interpolation.Inv.resolve
#print axioms Interpolation.Inv.mono
#print axioms Interpolation.replay_inv
#print axioms Interpolation.forward_falsified
#print axioms Interpolation.inv_originalA
#print axioms Interpolation.inv_originalB
#print axioms Interpolation.forward_sound
#print axioms Interpolation.entails_of_forward
#print axioms Interpolation.inv_coloredA
#print axioms Interpolation.inv_coloredB
#print axioms Interpolation.stepItp_ok
#print axioms Interpolation.run_ok
#print axioms Interpolation.IsInterpolant.unsat

-- The interpolant AIG.
#print axioms Interpolation.Formula.eval_land
#print axioms Interpolation.Formula.eval_lor
#print axioms Interpolation.Formula.eval_congr

-- The verdicts of the interpolation loop.
#print axioms Interpolation.safe_of_proved
#print axioms Interpolation.badLoop_snd
#print axioms Interpolation.counterexample_of_initial_bad
#print axioms Interpolation.counterexample_of_querySat
#print axioms Interpolation.traceQuery_iff
#print axioms Interpolation.trace_of_querySat

-- Anti-vacuity.
#print axioms Interpolation.Sanity.interpolant_example
#print axioms Interpolation.Sanity.interpolant_example_sound
#print axioms Interpolation.Sanity.interpolant_colored
#print axioms Interpolation.Sanity.interpolant_bad_chain
#print axioms Interpolation.Sanity.stuck_safe
#print axioms Interpolation.Sanity.flip_refuted
#print axioms Interpolation.Sanity.flip_unsafe
#print axioms Interpolation.Sanity.excl_is_needed
