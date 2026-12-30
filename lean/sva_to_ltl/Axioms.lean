/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline
results are listed here and their axiom dependencies printed.  Every line of
output must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `SvaToLtl` library; run it with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
-/

import SvaToLtl

#print axioms SvaToLtl.svaToLtl_sound
#print axioms SvaToLtl.sequenceMatches_exact
#print axioms SvaToLtl.denotes_matchesRec
#print axioms SvaToLtl.tight_rewrite
#print axioms SvaToLtl.tight_nonEmptyMatches
#print axioms SvaToLtl.admitsEmpty_iff
#print axioms SvaToLtl.weak_iff_strong
#print axioms SvaToLtl.Examples.implication_empty_match
#print axioms SvaToLtl.Examples.followedBy_empty_match
#print axioms SvaToLtl.Examples.overlapped_empty_match
#print axioms SvaToLtl.Examples.repetition_of_empty_match
#print axioms SvaToLtl.Examples.and_with_empty_match
#print axioms SvaToLtl.Examples.delay_of_empty_matches
#print axioms SvaToLtl.Examples.delay_of_empty_repetition
#print axioms SvaToLtl.Examples.repetition_of_different_matches
#print axioms SvaToLtl.Examples.implies_operands
#print axioms SvaToLtl.Examples.unbounded_unsupported
#print axioms SvaToLtl.Examples.limit_exceeded
