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

-- fixed points
#print axioms BddEngine.lfpFrom_isFixed
#print axioms BddEngine.lfpFrom_least
#print axioms BddEngine.gfpFrom_isFixed
#print axioms BddEngine.gfpFrom_greatest
#print axioms BddEngine.EGsym_eq_satEG
#print axioms BddEngine.EFsym_eq_reach
#print axioms BddEngine.EUsym_eq_euntil
#print axioms BddEngine.AUsym_eq_auntil
-- path semantics, on a forward-closed set without dead ends
#print axioms BddEngine.reach_iff_satEF_on
#print axioms BddEngine.euntil_iff_satEU_on
#print axioms BddEngine.auntil_iff_satAU_on
-- bdd_enginet::CTL
#print axioms BddEngine.eval_iff_sat_on
#print axioms BddEngine.eval_andN
#print axioms BddEngine.eval_orN
#print axioms BddEngine.eval_eq_sat
#print axioms BddEngine.eval_eq_sat_of_needsRec
-- check_CTL and check_AGp
#print axioms BddEngine.checkCTL_proved_iff_of_agree
#print axioms BddEngine.checkAGp_proved_iff
#print axioms BddEngine.checkAGp_cover_proved_iff
#print axioms BddEngine.agpLoop_saturated_sound
#print axioms BddEngine.agpLoop_refuted_sound
#print axioms BddEngine.agpLoop_saturated_iff
-- reject_dead_ends and the whole engine
#print axioms BddEngine.deadEndReachableCode_iff
#print axioms BddEngine.leftTotalOn_reachable
#print axioms BddEngine.engine_failure_iff
#print axioms BddEngine.engine_proved_iff
#print axioms BddEngine.engine_refuted_iff
#print axioms BddEngine.engine_AGp_proved_iff
#print axioms BddEngine.engine_AGp_cover_proved_iff
-- the netlist
#print axioms BddEngine.EXcode_eq_pre
#print axioms BddEngine.deadEnds_netlist
#print axioms BddEngine.netlistR_iff_designR
#print axioms BddEngine.designR_ne_netlistR
-- EX over BDD variables
#print axioms BddEngine.BddEX.EXmonolithic_eq_EXcode
#print axioms BddEngine.BddEX.EXmonolithic_eq_pre
#print axioms BddEngine.BddEX.EX_eq_EXmonolithic
#print axioms BddEngine.BddEX.EX_eq_pre
#print axioms BddEngine.netlist_engine_proved_iff
#print axioms BddEngine.netlist_engine_refuted_iff
#print axioms BddEngine.EarlyQuant.run_eq
#print axioms BddEngine.EarlyQuant.conjoinAndQuantify_eq
-- dead ends
#print axioms BddEngine.Deadends.engine_rejects_EF_true
#print axioms BddEngine.Deadends.engine_disagrees_with_maximal_paths
#print axioms BddEngine.Deadends.AFmax_eq_satAF
