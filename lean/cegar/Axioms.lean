/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline
results are listed here and their axiom dependencies printed.  Every line of
output must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `Cegar` library; run it with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
-/

import Cegar

#print axioms Cegar.abstraction_sound
#print axioms Cegar.shortcut
#print axioms Cegar.shortest_simple
#print axioms Cegar.simple_path_sound
#print axioms Cegar.k_induction_sound
#print axioms Cegar.bounded_sound
#print axioms Cegar.precise_of_closed
#print axioms Cegar.refine_none_closed
#print axioms Cegar.refine_decreases
#print axioms Cegar.verdict_proved_simple_path
#print axioms Cegar.verdict_proved_induction
#print axioms Cegar.verdict_bounded
#print axioms Cegar.verdict_refuted
#print axioms Cegar.verdict_precise
