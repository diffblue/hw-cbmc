/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline
results are listed here and their axiom dependencies printed.  Every line of
output must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `BddEngine` library; run it with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean

`.github/workflows/lean-proof.yaml` does that and fails if any other axiom
appears.
-/

import BddEngine

#print axioms BddEngine.lfpFrom_isFixed
#print axioms BddEngine.lfpFrom_least
#print axioms BddEngine.gfpFrom_isFixed
#print axioms BddEngine.gfpFrom_greatest
#print axioms BddEngine.EGsym_eq_satEG
#print axioms BddEngine.EFsym_eq_reach
#print axioms BddEngine.EUsym_eq_euntil
#print axioms BddEngine.AUsym_eq_auntil
#print axioms BddEngine.reach_eq_satEF
#print axioms BddEngine.euntil_eq_satEU
#print axioms BddEngine.auntil_eq_satAU
#print axioms BddEngine.eval_eq_sat
#print axioms BddEngine.checkCTL_proved_iff
#print axioms BddEngine.checkAGp_proved_iff
#print axioms BddEngine.checkAGp_cover_proved_iff
#print axioms BddEngine.agpLoop_saturated_sound
#print axioms BddEngine.agpLoop_refuted_sound
#print axioms BddEngine.agpLoop_saturated_iff
#print axioms BddEngine.EXcode_eq_pre
#print axioms BddEngine.leftTotal_netlistR_iff
#print axioms BddEngine.EarlyQuant.run_eq
#print axioms BddEngine.EarlyQuant.conjoinAndQuantify_eq
#print axioms BddEngine.Deadends.engine_disagrees_with_maximal_paths
#print axioms BddEngine.Deadends.AFmax_eq_satAF
