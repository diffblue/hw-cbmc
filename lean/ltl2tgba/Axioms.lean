/-
Module: Axiom audit

The headline results are listed here so CI can reject `sorryAx` or any
non-standard trust assumption.  This file is deliberately outside the
`Ltl2tgba` library.
-/

import Ltl2tgba

-- The headline theorem: every output fulfils the Spot contract.
#print axioms Ltl2tgba.translate_correct
-- The same for every tuning (`--redirect-sinks`), which Main uses.
#print axioms Ltl2tgba.translateWith_correct

-- Its main steps.
#print axioms Ltl2tgba.toNnf_correct
#print axioms Ltl2tgba.tableau_correct
#print axioms Ltl2tgba.pd_complete
#print axioms Ltl2tgba.pd_sound
#print axioms Ltl2tgba.NFIter_first
#print axioms Ltl2tgba.isLive_some
#print axioms Ltl2tgba.closure_index
#print axioms Ltl2tgba.byLabel_sound
#print axioms Ltl2tgba.byLabel_complete
#print axioms Ltl2tgba.econcat_sound
#print axioms Ltl2tgba.nclosure_sound
#print axioms Ltl2tgba.explore_correct
#print axioms Ltl2tgba.mergeParallel_accepts
#print axioms Ltl2tgba.degen_accepts
#print axioms Ltl2tgba.degenBest_spec
#print axioms Ltl2tgba.toBuchi_spec
#print axioms Ltl2tgba.toStateBased_spec
#print axioms Ltl2tgba.rejecting_spec
#print axioms Ltl2tgba.complete_spec
#print axioms Ltl2tgba.toAut_accepts
#print axioms Ltl2tgba.prune_spec
#print axioms Ltl2tgba.bisim_spec
#print axioms Ltl2tgba.simReduce_spec
#print axioms Ltl2tgba.simPrune_spec
#print axioms Ltl2tgba.cleanAcc_spec
#print axioms Ltl2tgba.mergeChoices_sound
#print axioms Ltl2tgba.subsume_sound
#print axioms Ltl2tgba.subsume_complete
#print axioms Ltl2tgba.fexpand_sound
#print axioms Ltl2tgba.fexpand_complete
#print axioms Ltl2tgba.succs_sound
#print axioms Ltl2tgba.succs_complete
#print axioms Ltl2tgba.succs_congr

-- Certified language inclusion and equivalence.
#print axioms Ltl2tgba.checkIncl_sound
#print axioms Ltl2tgba.checkEquiv_sound

-- Certified language inclusion with bounded delay.
#print axioms Ltl2tgba.checkDelay_sound
#print axioms Ltl2tgba.checkProof_sound
#print axioms Ltl2tgba.checkEquivProof_sound
-- Moving X outwards.
#print axioms Ltl2tgba.xpush_sat
#print axioms Ltl2tgba.simplify_sat
#print axioms Ltl2tgba.Nnf.impl_sound
#print axioms Ltl2tgba.noMark_simplify
#print axioms Ltl2tgba.noMark_xpush

-- Translation-validated state merging.
#print axioms Ltl2tgba.valRed_spec
#print axioms Ltl2tgba.checkBwd_sound
#print axioms Ltl2tgba.revRed_spec
#print axioms Ltl2tgba.revIter_spec
#print axioms Ltl2tgba.checkBwdF_sound
#print axioms Ltl2tgba.RevSim.acceptWith_spec
#print axioms Ltl2tgba.revRedWith_spec
#print axioms Ltl2tgba.RevSim.eventually_const
#print axioms Ltl2tgba.checkBwdW_sound
#print axioms Ltl2tgba.revWeak_spec
#print axioms Ltl2tgba.RevPrune.shapeOk_wf
#print axioms Ltl2tgba.RevPrune.accept_spec
#print axioms Ltl2tgba.RevPrune.step_spec
#print axioms Ltl2tgba.mergeStep_spec
#print axioms Ltl2tgba.revHalf_spec
#print axioms Ltl2tgba.simRound_spec
#print axioms Ltl2tgba.simIter_spec
#print axioms Ltl2tgba.Cert.outL_eq_fast
#print axioms Ltl2tgba.Cert.marksL_eq_fast
#print axioms Ltl2tgba.mergeChoices_complete
#print axioms Ltl2tgba.mem_expand_or_sound
#print axioms Ltl2tgba.mem_expand_or_complete

-- Hash-consed labels and the successor computation that uses them.
#print axioms Ltl2tgba.Arena.and_spec
#print axioms Ltl2tgba.Arena.or_spec
#print axioms Ltl2tgba.Arena.andNot_spec
#print axioms Ltl2tgba.Arena.toBdd_inj
#print axioms Ltl2tgba.hsuccsRaw_eq
#print axioms Ltl2tgba.succsFast_eq
#print axioms Ltl2tgba.sat_shift
#print axioms Ltl2tgba.Split.prod_accepts
#print axioms Ltl2tgba.Split.product_spec
#print axioms Ltl2tgba.Split.gf_sound
#print axioms Ltl2tgba.Split.gf_complete
#print axioms Ltl2tgba.Split.plan_spec
#print axioms Ltl2tgba.tgbaOf_spec
#print axioms Ltl2tgba.gfCand_spec

-- Emptiness of products and the validation of WDBA candidates.
#print axioms Ltl2tgba.Empty.isEmpty_sound
#print axioms Ltl2tgba.Empty.isEmpty_sound_hoa
#print axioms Ltl2tgba.flipAcc_accepts
#print axioms Ltl2tgba.inclIn_sound
#print axioms Ltl2tgba.wdbaStage_spec
#print axioms Ltl2tgba.Merge.quotSAut_accepts
#print axioms Ltl2tgba.Merge.quotient_spec
#print axioms Ltl2tgba.negAut_spec
#print axioms Ltl2tgba.mergeWith_spec
#print axioms Ltl2tgba.greedyWith_spec
#print axioms Ltl2tgba.greedyOpt_spec
#print axioms Ltl2tgba.withGF_index
-- Inclusion by Ramsey-based certificates, and accepting sinks removed by
-- redirection.
#print axioms Ltl2tgba.ramsey
#print axioms Ltl2tgba.Ramsey.glue
#print axioms Ltl2tgba.Ramsey.check_sound
#print axioms Ltl2tgba.inclRamsey_sound
#print axioms Ltl2tgba.checkKernel_sound
#print axioms Ltl2tgba.RamseyExample.incl
#print axioms Ltl2tgba.redirectWith_spec
#print axioms Ltl2tgba.redirectOpt_spec
-- Deterministic candidates (`-D`): inclusion in a candidate through its
-- complement, the validation, and the HOA `deterministic` property.
#print axioms Ltl2tgba.DetCompl.complD_rejected
#print axioms Ltl2tgba.DetCompl.incl_of_empty
#print axioms Ltl2tgba.Det.valid_sound
#print axioms Ltl2tgba.Det.best_valid
#print axioms Ltl2tgba.Aut.isDetB_spec
#print axioms Ltl2tgba.keepDet_spec
#print axioms Ltl2tgba.detStage_spec
-- Emerson-Lei acceptance, duals and products of automata with conditions (`-G`).
#print axioms Ltl2tgba.Aut.acceptingRun_genBuchi
#print axioms Ltl2tgba.toAut_acc_accepts
#print axioms Ltl2tgba.GAut.isDet_run_unique
#print axioms Ltl2tgba.GAut.complete_run_exists
#print axioms Ltl2tgba.dual_accepts
#print axioms Ltl2tgba.neg_accepts
#print axioms Ltl2tgba.explore_runs
#print axioms Ltl2tgba.Generic.prod_runs
#print axioms Ltl2tgba.Generic.product_lang
#print axioms Ltl2tgba.tgbaAps_spec
#print axioms Ltl2tgba.wholeAut_spec
#print axioms Ltl2tgba.genAut_spec
-- Parity acceptance (`-P`, `-p`): the meaning of parity conditions, the
-- renamings of colours, the validation of determinized automata, and the
-- stage.
#print axioms Ltl2tgba.AccCond.holds_parity_min
#print axioms Ltl2tgba.AccCond.holds_parity_max
#print axioms Ltl2tgba.AccCond.holds_parity_min_flip
#print axioms Ltl2tgba.Parity.recolor_lang
#print axioms Ltl2tgba.Parity.color_min
#print axioms Ltl2tgba.Parity.shift_max
#print axioms Ltl2tgba.Parity.sameOn_sound
#print axioms Ltl2tgba.Parity.toKind_keeps
#print axioms Ltl2tgba.Parity.colorize_keeps
#print axioms Ltl2tgba.Parity.dropAll_keeps
#print axioms Ltl2tgba.Parity.chain_complete
#print axioms Ltl2tgba.Parity.valid_sound
#print axioms Ltl2tgba.Aut.coloredB_spec
#print axioms Ltl2tgba.parityAut_spec
#print axioms Ltl2tgba.parityWith_correct
-- Monitors (`-M`): the safety closure, König's lemma and the powerset.
#print axioms Ltl2tgba.Monitor.run_of_paths
#print axioms Ltl2tgba.Monitor.live_run
#print axioms Ltl2tgba.Monitor.restrict_closure
#print axioms Ltl2tgba.Monitor.pow_accepts
#print axioms Ltl2tgba.Monitor.monitorOf_spec
#print axioms Ltl2tgba.Monitor.detMonitor_spec
#print axioms Ltl2tgba.monitorG_spec
#print axioms Ltl2tgba.monitorWith_correct
-- Termination bounds: finitely many derivatives, the liveness search
-- answers, the tableau has a bounded number of states, exploration and the
-- reductions do not fail below `stateLimit`, and the translation of the
-- generalized Büchi automaton returns an automaton within `totalFits`.
#print axioms Ltl2tgba.length_dc
#print axioms Ltl2tgba.dc_closed
#print axioms Ltl2tgba.isLive_isSome
#print axioms Ltl2tgba.isLive_isSome_of_dc
#print axioms Ltl2tgba.tabCl_next
#print axioms Ltl2tgba.tabCl_queries
#print axioms Ltl2tgba.cmp_lt_trans
#print axioms Ltl2tgba.tableau_closed
#print axioms Ltl2tgba.tableau_closed_sorted
#print axioms Ltl2tgba.explore_ok
#print axioms Ltl2tgba.reduce_ok
#print axioms Ltl2tgba.product_ok
#print axioms Ltl2tgba.coreN_ok
#print axioms Ltl2tgba.tgbaOf_ok
#print axioms Ltl2tgba.translate_total
#print axioms Ltl2tgba.translate_total_correct
#print axioms Ltl2tgba.Sanity.gfa_total
