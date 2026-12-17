/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline
results are listed here and their axiom dependencies printed.  Every line of
output must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `SystemVerilog` library; run it
with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean

`.github/workflows/lean-proof.yaml` does that and fails if any other axiom
appears.
-/

import elaboration.Spec
import elaboration.NoTrunc

-- propagation of context-determined types (11.8.2), `elaboration/Spec.lean`
#print axioms SV.propagate_self
#print axioms SV.erase_propagate
#print axioms SV.propagate_sound
-- no truncation of interim results (11.6, 11.8.3), `elaboration/NoTrunc.lean`
#print axioms SV.no_truncation
#print axioms SV.no_truncation_self_determined
#print axioms SV.no_truncation_assignment
