/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline
results are listed here and their axiom dependencies printed.  Every line of
output must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `NetlistCoi` library; run it
with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
-/

import NetlistCoi

#print axioms NetlistCoi.sat_iff
#print axioms NetlistCoi.holds_iff
#print axioms NetlistCoi.bisim
#print axioms NetlistCoi.coi_sound
