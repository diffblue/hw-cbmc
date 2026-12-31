/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline
results are listed here and their axiom dependencies printed.  Every line of
output must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `TemporalLogic` library; run it with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean

`.github/workflows/lean-proof.yaml` does that and fails if any other axiom
appears.
-/

import TemporalLogic

-- The headline results: `property_nnf` preserves the meaning, and its result
-- is in negation normal form.
#print axioms TemporalLogic.propertyNnf_sound
#print axioms TemporalLogic.propertyNnf_isNNF
#print axioms TemporalLogic.isPropertyNnf_iff
#print axioms TemporalLogic.propertyNnf_postcondition
#print axioms TemporalLogic.propertyNnf_of_isNNF
#print axioms TemporalLogic.propertyNnf_idem

-- Every rewrite `negate_property_node` performs is a semantic equivalence.
#print axioms TemporalLogic.negateNode_sound
#print axioms TemporalLogic.negateNode_eq_none

-- The four SVA until dualities, where the operands are swapped.
#print axioms TemporalLogic.not_W
#print axioms TemporalLogic.not_sUntil
#print axioms TemporalLogic.not_untilWith
#print axioms TemporalLogic.not_sUntilWith

-- The LTL dualities.
#print axioms TemporalLogic.not_U_R
#print axioms TemporalLogic.not_R_U
#print axioms TemporalLogic.not_G
#print axioms TemporalLogic.not_F
#print axioms TemporalLogic.not_X
#print axioms TemporalLogic.not_rangedG
#print axioms TemporalLogic.not_rangedF

-- The propositional dualities.
#print axioms TemporalLogic.not_not
#print axioms TemporalLogic.not_and
#print axioms TemporalLogic.not_or
#print axioms TemporalLogic.not_implies
#print axioms TemporalLogic.not_iff
#print axioms TemporalLogic.not_ite

-- The identities the C++ comments reason with.
#print axioms TemporalLogic.untilWith_eq
#print axioms TemporalLogic.sUntilWith_eq
#print axioms TemporalLogic.sUntil_eq
#print axioms TemporalLogic.W_eq
#print axioms TemporalLogic.exists_least_ge

-- Anti-vacuity: weak and strong differ, the operand swap is necessary, the
-- conjunct matters, and the driver computes what the unit tests require.
#print axioms TemporalLogic.Sanity.W_not_equiv_U
#print axioms TemporalLogic.Sanity.untilWith_not_equiv_sUntilWith
#print axioms TemporalLogic.Sanity.unswapped_rewrite_is_wrong
#print axioms TemporalLogic.Sanity.swapped_rewrite_is_right
#print axioms TemporalLogic.Sanity.conjunct_matters
#print axioms TemporalLogic.Sanity.nnf_not_G
#print axioms TemporalLogic.Sanity.nnf_triple_negation
#print axioms TemporalLogic.Sanity.nnf_double_negated_implication
#print axioms TemporalLogic.Sanity.not_isNNF
