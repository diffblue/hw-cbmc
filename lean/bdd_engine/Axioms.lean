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
#print axioms BddEngine.gfpPost_isFixed
#print axioms BddEngine.gfpPost_greatest
#print axioms BddEngine.EGsym_eq_satEG
#print axioms BddEngine.EFsym_eq_reach
#print axioms BddEngine.EUsym_eq_euntil
#print axioms BddEngine.AUsym_eq_auntil
-- the frontier fixed point backward_lfp (EF, EU)
#print axioms BddEngine.backwardLfp_eq_EUsym
#print axioms BddEngine.EFcode_eq_EFsym
#print axioms BddEngine.EUcode_eq_EUsym
-- fair EG and F G p
#print axioms BddEngine.exists_fair_path
#print axioms BddEngine.EGfairsym_eq_satEGfair
#print axioms BddEngine.FGsym_eq_satAFG
-- path semantics, on a forward-closed set without dead ends
#print axioms BddEngine.reach_iff_satEF_on
#print axioms BddEngine.euntil_iff_satEU_on
#print axioms BddEngine.auntil_iff_satAU_on
-- bdd_enginet::CTL
#print axioms BddEngine.eval_iff_sat_on
#print axioms BddEngine.eval_andN
#print axioms BddEngine.eval_orN
#print axioms BddEngine.eval_neqF
#print axioms BddEngine.eval_xorN
#print axioms BddEngine.eval_xnorN
#print axioms BddEngine.eval_nandN
#print axioms BddEngine.eval_norN
#print axioms BddEngine.eval_iteF
#print axioms BddEngine.eval_condN
#print axioms BddEngine.eval_eq_sat
#print axioms BddEngine.eval_eq_sat_of_needsRec
-- check_CTL and check_AGp
#print axioms BddEngine.checkCTL_proved_iff_of_agree
#print axioms BddEngine.checkAGp_proved_iff
#print axioms BddEngine.checkAGp_cover_proved_iff
#print axioms BddEngine.agpLoop_spec
#print axioms BddEngine.agpLoop_abandon
#print axioms BddEngine.agpStart_saturated_iff
#print axioms BddEngine.agpStart_found
#print axioms BddEngine.checkAGp_saturated_iff
#print axioms BddEngine.checkAGp_found_shortest
-- compute_counterexample
#print axioms BddEngine.agpStart_found_min
#print axioms BddEngine.agpStart_found_path
#print axioms BddEngine.unwinds_of_netlistR_path
#print axioms BddEngine.cex_of_unwinding_sound
#print axioms BddEngine.unwinding_sat_of_refuted
#print axioms BddEngine.computeCex_sound
#print axioms BddEngine.computeCex_trace_of_refuted
#print axioms BddEngine.check_AGp_counterexample
#print axioms BddEngine.transition_counterexample1_unsat
-- lasso counterexamples to F G p
#print axioms BddEngine.exists_repeat
#print axioms BddEngine.lassoPath_isPath
#print axioms BddEngine.lassoPath_infinitely_often
#print axioms BddEngine.not_satAFG_of_lasso
#print axioms BddEngine.lasso_of_not_satAFG
#print axioms BddEngine.engineFG_refuted_lasso
#print axioms BddEngine.netlist_engineFG_refuted_lasso
-- reject_dead_ends and the whole engine
#print axioms BddEngine.deadEndReachableCode_iff
#print axioms BddEngine.leftTotalOn_reachable
#print axioms BddEngine.engine_failure_iff
#print axioms BddEngine.engine_proved_iff
#print axioms BddEngine.engine_refuted_iff
#print axioms BddEngine.engine_AGp_proved_iff
#print axioms BddEngine.engine_AGp_cover_proved_iff
-- check_FGp_conjunction
#print axioms BddEngine.checkStates_proved_iff
#print axioms BddEngine.engineFG_failure_iff
#print axioms BddEngine.engineFG_proved_iff
#print axioms BddEngine.engineFG_refuted_iff
#print axioms BddEngine.engineFG_ne_failure_of_fg
#print axioms BddEngine.netlist_engineFG_proved_iff
#print axioms BddEngine.netlist_engineFG_refuted_iff
-- the netlist
#print axioms BddEngine.EXcode_eq_pre
#print axioms BddEngine.postCode_eq_post
#print axioms BddEngine.deadEnds_netlist
#print axioms BddEngine.netlistR_iff_designR
#print axioms BddEngine.designR_ne_netlistR
-- EX over BDD variables
#print axioms BddEngine.BddEX.EXmonolithic_eq_EXcode
#print axioms BddEngine.BddEX.EXmonolithic_eq_pre
#print axioms BddEngine.BddEX.EX_eq_EXmonolithic
#print axioms BddEngine.BddEX.EX_eq_pre
#print axioms BddEngine.BddEX.postImg_eq_postCode
#print axioms BddEngine.BddEX.postImg_eq_post
#print axioms BddEngine.BddEX.imageNext_indep_cur
#print axioms BddEngine.BddEX.currentToNext_iff
#print axioms BddEngine.netlist_engine_proved_iff
#print axioms BddEngine.netlist_engine_refuted_iff
#print axioms BddEngine.EarlyQuant.run_eq
#print axioms BddEngine.EarlyQuant.conjoinAndQuantify_eq
#print axioms BddEngine.EarlyQuant.scheduleOK_lastUse
#print axioms BddEngine.EarlyQuant.applySchedule_eq
-- cone of influence
#print axioms BddEngine.eval_comap
#print axioms BddEngine.evalItems_comap
#print axioms BddEngine.coi_deadEndReachable_iff
#print axioms BddEngine.coi_checkCTL_eq
#print axioms BddEngine.coi_pathOfLength_iff
#print axioms BddEngine.coi_checkAGp_eq
#print axioms BddEngine.coi_engine_eq
#print axioms BddEngine.coi_engineFG_eq
#print axioms BddEngine.coiRel_netlist
#print axioms BddEngine.coiSystem_netlist
#print axioms BddEngine.coi_netlist_engine_eq
#print axioms BddEngine.coi_netlist_engineFG_eq
#print axioms BddEngine.coi_netlist_checkAGp_eq
#print axioms BddEngine.coi_netlist_deadEndReachable_iff
-- dead ends
#print axioms BddEngine.Deadends.engine_rejects_EF_true
#print axioms BddEngine.Deadends.engine_disagrees_with_maximal_paths
#print axioms BddEngine.Deadends.AFmax_eq_satAF
-- liveness: EG_fair over designR, check_fair_cycle_free, FGp
#print axioms BddEngine.EXinputsCode_eq_pre
#print axioms BddEngine.BddEX.EXwithInputs_eq_pre
#print axioms BddEngine.dependsOnInputs_eq_false_iff
#print axioms BddEngine.egLoop_spec
#print axioms BddEngine.egStart_agree
#print axioms BddEngine.egHyps_state
#print axioms BddEngine.egHyps_trans
#print axioms BddEngine.satEGfair_netlistR_eq
#print axioms BddEngine.EGfairCode_withInputs
#print axioms BddEngine.tauELtrans_fix_subset
#print axioms BddEngine.EGfairCode_exists_iff
#print axioms BddEngine.reachNext_complete
#print axioms BddEngine.checkFairCycleFree_proved_iff
#print axioms BddEngine.checkFairCycleFree_refuted_iff
#print axioms BddEngine.FGcode_eq_satAFG
#print axioms BddEngine.FGcode_holds_iff
#print axioms BddEngine.FGcode_eq_FGsym
#print axioms BddEngine.checkStates_conjunction_proved_iff
#print axioms BddEngine.BddEX.toNetlist_nextInputFree
#print axioms BddEngine.BddEX.toNetlist_iClosed
#print axioms BddEngine.reachNext_inv
#print axioms BddEngine.semTrans_subset_tauELtrans
#print axioms BddEngine.iClosed_reachable
#print axioms BddEngine.satEGfair_inter_domain
#print axioms BddEngine.EarlyQuant.allOf_cluster
