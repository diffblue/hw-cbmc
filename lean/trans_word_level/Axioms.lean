/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline
results are listed here and their axiom dependencies printed.  Every line of
output must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `TransWordLevel` library; run it
with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean

`.github/workflows/lean-proof.yaml` does that and fails if any other axiom
appears.
-/

import TransWordLevel

-- What a bounded run can and cannot answer.
#print axioms TransWordLevel.determines_of_sound
#print axioms TransWordLevel.no_sound_two_valued_encoding

-- A window inside the unwinding is encoded exactly.
#print axioms TransWordLevel.encAlways_exact
#print axioms TransWordLevel.encEventually_exact

-- Both shortcuts are sound for REFUTED.
#print axioms TransWordLevel.encAlways_refutation_sound
#print axioms TransWordLevel.encEventually_refutation_sound

-- A window that overruns is not determined, so no obligation supports both
-- verdicts; and the shortcuts are in fact unsound for PROVED.
#print axioms TransWordLevel.rangedAlways_not_determined
#print axioms TransWordLevel.no_obligation_works
#print axioms TransWordLevel.encAlways_not_proof_sound
#print axioms TransWordLevel.encEventually_not_proof_sound

-- The observed symptom: a property and its negation, both reported proved.
#print axioms TransWordLevel.both_verdicts_unsound
#print axioms TransWordLevel.rangedEventually_not_iff_not_rangedAlways

-- The shape of a fix: one obligation per verdict.
#print axioms TransWordLevel.encAlwaysFits_proof_sound
#print axioms TransWordLevel.encAlwaysFits_not_refutation_sound
#print axioms TransWordLevel.encAlwaysFits_eq_encAlways

-- The obligations look only at the unwinding.
#print axioms TransWordLevel.encAlways_respects
#print axioms TransWordLevel.encEventually_respects
#print axioms TransWordLevel.encAlwaysFits_respects
