/-
Module: Axiom audit

The headline results are listed here so CI can reject `sorryAx` or any
non-standard trust assumption.  This file is deliberately outside the
`Ltl2tgba` library.
-/

import Ltl2tgba

-- The headline theorem: every output fulfils the Spot contract.
#print axioms Ltl2tgba.translate_correct

-- Its main steps.
#print axioms Ltl2tgba.toNnf_correct
#print axioms Ltl2tgba.tableau_correct
#print axioms Ltl2tgba.pd_complete
#print axioms Ltl2tgba.pd_sound
#print axioms Ltl2tgba.isLive_some
#print axioms Ltl2tgba.closure_index
#print axioms Ltl2tgba.econcat_sound
#print axioms Ltl2tgba.nclosure_sound
#print axioms Ltl2tgba.explore_correct
#print axioms Ltl2tgba.mergeParallel_accepts
#print axioms Ltl2tgba.degen_accepts
#print axioms Ltl2tgba.toBuchi_spec
#print axioms Ltl2tgba.toStateBased_spec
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
#print axioms Ltl2tgba.noMark_xpush

-- Translation-validated state merging.
#print axioms Ltl2tgba.valRed_spec
#print axioms Ltl2tgba.mergeChoices_complete
#print axioms Ltl2tgba.mem_expand_or_sound
#print axioms Ltl2tgba.mem_expand_or_complete
