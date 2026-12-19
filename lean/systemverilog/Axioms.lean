/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline
results are listed here and their axiom dependencies printed.  Every line of
output must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `SystemVerilog` library; run it
with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean

`.github/workflows/lean-proof.yaml` does that and fails if any other axiom
appears.
-/

import elaboration.Spec
import elaboration.NoTrunc
import elaboration.Check
import synthesis.Rtl
import synthesis.WidthProofs

-- the self-determined types of the implementation follow the independent
-- specification `SelfRule` (Table 11-21, 11.8.1, ...), `elaboration/SelfSpec.lean`
#print axioms SV.lit_spec
#print axioms SV.simpleType_spec
#print axioms SV.unaryTy_spec
#print axioms SV.unaryTy_complete
#print axioms SV.binaryTy_spec
#print axioms SV.binaryTy_complete
#print axioms SV.condTyC_spec
#print axioms SV.condTyC_complete
#print axioms SV.cmpCtx_spec
#print axioms SV.cmpCtx_complete
#print axioms SV.concatTy_spec
#print axioms SV.concatTy_complete
#print axioms SV.replTy_spec
#print axioms SV.selectTy_spec
#print axioms SV.sliceTy_spec
#print axioms SV.IsInt.unique

-- propagation of context-determined types (11.8.2), `elaboration/Spec.lean`
#print axioms SV.propagate_self
#print axioms SV.erase_propagate
#print axioms SV.propagate_sound
-- no truncation of interim results (11.6, 11.8.3), `elaboration/NoTrunc.lean`
#print axioms SV.no_truncation
#print axioms SV.no_truncation_self_determined
#print axioms SV.no_truncation_assignment
-- the run-time check, `elaboration/Check.lean`
#print axioms SV.exprCheck_sound
#print axioms SV.propagate_checked
#print axioms SV.propRule_local
-- the RTL netlist of `svsynth`, `synthesis/Rtl.lean`: operator results fit
-- their width, and the well-formedness checker is sound
#print axioms SV.Rtl.evalOp_lt
#print axioms SV.Rtl.opOk_sound
#print axioms SV.Rtl.checkNodes_sound

-- the layout of packed types (7.2.1, 7.3.1, 7.4.1) and of the values of
-- assignment patterns (10.9.2), `elaboration/Layout.lean`
#print axioms SV.memberField_inside
#print axioms SV.structField_contig
#print axioms SV.structField_last
#print axioms SV.structField_first
#print axioms SV.structField_disjoint
#print axioms SV.unionField_le
#print axioms SV.hardUnion_width
#print axioms SV.Ty.width_struct
#print axioms SV.memberLayout_inside
#print axioms SV.leadDim_tile
#print axioms SV.selLayout_inside
#print axioms SV.selLayout_disjoint
#print axioms SV.rangeLayout_inside
#print axioms SV.Rng.pos_add_offIn
#print axioms SV.unionRuns_src
#print axioms SV.patternPieces_width
#print axioms SV.patternPieces_pos
#print axioms SV.patternPieces_src
#print axioms SV.structPieces_layout
#print axioms SV.unionPieces_aligned
#print axioms SV.unionPattern_readback
-- the values of assignment patterns of `svsim` and constant evaluation have
-- the width of the type, `simulation/Value.lean`
#print axioms SV.Sim.packedStructVal_width
-- the nodes of `svsynth` have the requested widths and the width checks of
-- `mk` pass for the constructors with widths known by construction,
-- `synthesis/NodeWidth.lean`, `synthesis/WidthProofs.lean`
#print axioms SV.Synth.Net.node_width
#print axioms SV.Synth.Net.node_ext
#print axioms SV.Synth.concatN_builds
#print axioms SV.Synth.buildSegs_ok
#print axioms SV.Synth.resize_builds
#print axioms SV.Synth.padRuns_sum
#print axioms SV.Synth.extractPad_builds
#print axioms SV.Synth.sliceRuns_sum
#print axioms SV.Synth.streamValue_builds
#print axioms SV.Synth.packConcat_builds
#print axioms SV.Synth.packPieces_builds
