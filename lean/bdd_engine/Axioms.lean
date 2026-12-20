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
#print axioms BddEngine.agpLoop_saturated_sound
#print axioms BddEngine.agpLoop_refuted_sound
#print axioms BddEngine.agpLoop_saturated_iff
-- compute_counterexample
#print axioms BddEngine.agpLoop_refuted_min
#print axioms BddEngine.agpLoop_refuted_path
#print axioms BddEngine.unwinds_of_netlistR_path
#print axioms BddEngine.cex_of_unwinding_sound
#print axioms BddEngine.unwinding_sat_of_refuted
#print axioms BddEngine.computeCex_sound
#print axioms BddEngine.computeCex_trace_of_refuted
#print axioms BddEngine.check_AGp_counterexample
#print axioms BddEngine.transition_counterexample1_sat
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
#print axioms BddEngine.deadEndReachable_iff_of
#print axioms BddEngine.deadComplete_deadEndsCode
#print axioms BddEngine.deadSound_deadEndsCode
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
#print axioms BddEngine.deadEnds_netlist
#print axioms BddEngine.netlistR_iff_designR
#print axioms BddEngine.designR_ne_netlistR
#print axioms BddEngine.netlistR_eq_designR
#print axioms BddEngine.axInputState_AX
#print axioms BddEngine.deadSound_deadEndsNetCode
#print axioms BddEngine.deadComplete_deadEndsNetCode
#print axioms BddEngine.netlist_engine_failure_iff
#print axioms BddEngine.netlist_engine_proved_iff_designR
-- EX over BDD variables
#print axioms BddEngine.BddEX.EXmonolithic_eq_EXcode
#print axioms BddEngine.BddEX.EXmonolithic_eq_pre
#print axioms BddEngine.BddEX.EX_eq_EXmonolithic
#print axioms BddEngine.BddEX.existsVars_conjunction_iff
#print axioms BddEngine.BddEX.EX_eq_EXcode
#print axioms BddEngine.BddEX.EX_eq_pre
#print axioms BddEngine.netlist_engine_proved_iff
#print axioms BddEngine.netlist_engine_refuted_iff
#print axioms BddEngine.EarlyQuant.run_eq
#print axioms BddEngine.EarlyQuant.conjoinAndQuantify_eq
-- fairness conditions on inputs: EX with on_transition, EG_fair, FGp
#print axioms BddEngine.gfpPost_inv
#print axioms BddEngine.EXonCode_nil
#print axioms BddEngine.fairInto_eq_EXonCode
#print axioms BddEngine.BddEX.EXon_eq_projChoices
#print axioms BddEngine.dependsOnChoices_eq_false_iff
#print axioms BddEngine.satEGfair_netlistR_eq
#print axioms BddEngine.semTrans_subset_tauEGfairTrans
#print axioms BddEngine.tauEGfairTrans_fix_subset
#print axioms BddEngine.gfpPost_tauEGfairTrans
#print axioms BddEngine.EGfairCode_choiceFree
#print axioms BddEngine.EGfairCode_trans
#print axioms BddEngine.EGfairCode_eq_projChoices
#print axioms BddEngine.FGcode_eq_FGsym
#print axioms BddEngine.FGcode_eq
#print axioms BddEngine.FGcode_holds_iff
#print axioms BddEngine.checkStates_conjunction_proved_iff
#print axioms BddEngine.netlist_engineFGnet_proved_iff
#print axioms BddEngine.netlist_engineFGnet_refuted_iff
#print axioms BddEngine.BddEX.toNetlist_choiceInv_iff
#print axioms BddEngine.BddEX.toNetlist_choiceEquiv
#print axioms BddEngine.BddEX.toNetlist_nextChoiceFree
#print axioms BddEngine.BddEX.toNetlist_choiceClosed
-- dead ends
#print axioms BddEngine.Deadends.engine_rejects_EF_true
#print axioms BddEngine.Deadends.engine_disagrees_with_maximal_paths
#print axioms BddEngine.Deadends.AFmax_eq_satAF
-- compute_counterexample / unwind
#print axioms BddEngine.unwindSat_true_imp_false
#print axioms BddEngine.unwindSat_false_sound
#print axioms BddEngine.unwindSat_iff_of_leftTotal
#print axioms BddEngine.Unwind.fix_matters
#print axioms BddEngine.unwindPath_iff_unwinds
#print axioms BddEngine.unwindPath_moveToTrans_iff
#print axioms BddEngine.unwindSat_moveToTrans_true_last
#print axioms BddEngine.Misplaced.in_state_matters
#print axioms BddEngine.Misplaced.spurious_last
#print axioms BddEngine.Misplaced.old_unsat
#print axioms BddEngine.Deadends.stateInput_deadEnd
