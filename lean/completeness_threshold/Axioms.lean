/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline
results are listed here and their axiom dependencies printed.  Every line of
output must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `CompletenessThreshold` library;
run it with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
-/

import CompletenessThreshold

#print axioms CompletenessThreshold.compute_ct_sound
#print axioms CompletenessThreshold.sccReach_sound
#print axioms CompletenessThreshold.IsCT.invariant
#print axioms CompletenessThreshold.shortcut
#print axioms CompletenessThreshold.pigeonhole
