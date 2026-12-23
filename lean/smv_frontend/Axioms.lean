/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the theorems are
listed here and their axiom dependencies printed.  Every line of output
must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `SmvFrontend` library; run it
with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
-/

import SmvFrontend

#print axioms Smv.Range.add_sound
#print axioms Smv.Range.sub_sound
#print axioms Smv.Range.cppSub_unsound
#print axioms Smv.Range.neg_sound
#print axioms Smv.Range.mul_sound
#print axioms Smv.Range.abs_sound
#print axioms Smv.Range.cppAbs_unsound
#print axioms Smv.add_typed_sound
#print axioms Smv.sub_typed_sound
#print axioms Smv.mul_typed_sound
#print axioms Smv.abs_typed_sound
#print axioms Smv.Explicit.nnf_sat
#print axioms Smv.Explicit.weakAt_sound
#print axioms Smv.Explicit.lassoAt_sound
#print axioms Smv.Explicit.counterexample_sound
#print axioms Smv.Value.eqb_iff
#print axioms Smv.check_iff
#print axioms Smv.graphOf_ok
#print axioms Smv.gsat_iff
#print axioms Smv.universal_sound
#print axioms Smv.verdict_proved_sound
#print axioms Smv.verdict_refuted_sound
#print axioms Smv.counterexample_refutes
#print axioms Smv.fair_complete
#print axioms Smv.lasso_path
#print axioms Smv.toSpot_sat
#print axioms Smv.ltl_product_proved
#print axioms Smv.ltl_product_refuted
#print axioms Smv.verdictOf_proved_sound
#print axioms Smv.verdictOf_refuted_sound
