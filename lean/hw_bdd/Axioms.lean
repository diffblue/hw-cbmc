/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline
results are listed here and their axiom dependencies printed.  Every line of
output must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `HwBdd` library; run it with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean

`.github/workflows/lean-proof.yaml` does that and fails if any other axiom
appears.
-/

import HwBdd

-- canonicity, and what it gives
#print axioms HwBdd.canonicity
#print axioms HwBdd.eq_tt_iff
#print axioms HwBdd.eq_ff_iff
#print axioms HwBdd.top_essential
#print axioms HwBdd.lt_top_of_indep
#print axioms HwBdd.occurs_essential
#print axioms HwBdd.support_exact
#print axioms HwBdd.exQ_iff
-- mk and COFACTORS
#print axioms HwBdd.mk_eval
#print axioms HwBdd.mk_wf
#print axioms HwBdd.cof_spec
#print axioms HwBdd.CacheInv.insert
#print axioms HwBdd.CacheInv.empty
-- and_rec, xor_rec, ite_rec and the operators
#print axioms HwBdd.andRec_correct
#print axioms HwBdd.xorRec_correct
#print axioms HwBdd.iteRec_correct
#print axioms HwBdd.bddNot_correct
#print axioms HwBdd.bddAnd_correct
#print axioms HwBdd.bddOr_correct
#print axioms HwBdd.bddXor_correct
#print axioms HwBdd.bddEquiv_correct
#print axioms HwBdd.bddIte_correct
#print axioms HwBdd.varBdd_correct
-- quantification
#print axioms HwBdd.existsRec_correct
#print axioms HwBdd.bddExists_correct
#print axioms HwBdd.bddForall_correct
#print axioms HwBdd.andExistsRec_correct
#print axioms HwBdd.bddAndExists_correct
#print axioms HwBdd.cubeOf_isCube
-- rename, restrict
#print axioms HwBdd.renameRec_correct
#print axioms HwBdd.bddRename_correct
#print axioms HwBdd.restrictRec_correct
#print axioms HwBdd.bddRestrict_correct
-- support, one_sat
#print axioms HwBdd.support_correct
#print axioms HwBdd.oneSat_correct
-- reordering
#print axioms HwBdd.swapNode_eval
#print axioms HwBdd.swapLevel_wf
#print axioms HwBdd.swapLevel_eval
#print axioms HwBdd.swapSeq_correct
#print axioms HwBdd.swapGroupsSeq_lv
#print axioms HwBdd.swapGroups_contig
