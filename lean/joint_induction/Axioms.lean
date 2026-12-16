/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline
results are listed here and their axiom dependencies printed.  Every line of
output must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `JointInduction` library; run it
with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
-/

import JointInduction

#print axioms JointInduction.inductionStep_unsat
#print axioms JointInduction.inductionStep_partition
#print axioms JointInduction.dropped_ne_nil
#print axioms JointInduction.joint_induction_sound
#print axioms JointInduction.induction_step_sound
#print axioms JointInduction.incCex_iff
#print axioms JointInduction.inductionStep_congr
#print axioms JointInduction.inductionStep_ofInc_eq
#print axioms JointInduction.incremental_step_sound
