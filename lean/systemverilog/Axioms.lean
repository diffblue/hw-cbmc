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
import simulation.CircuitProof
import simulation.SolveProof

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
-- the constraint solver of `randomize`, `simulation/SolveProof.lean`: the
-- values are a solution, and `unsat` means that there is none
#print axioms SV.Sim.Rand.solve_sat
#print axioms SV.Sim.Rand.solve_unsat
#print axioms SV.Sim.Rand.solve_agree
-- the circuits of the operators in constraints, `simulation/CircuitProof.lean`
#print axioms SV.Sim.Rand.mkAnd_ok
#print axioms SV.Sim.Rand.mkOr_ok
#print axioms SV.Sim.Rand.mkXor_ok
#print axioms SV.Sim.Rand.mkIte_ok
#print axioms SV.Sim.Rand.mkImp_ok
#print axioms SV.Sim.Rand.andAll_ok
#print axioms SV.Sim.Rand.orAll_ok
#print axioms SV.Sim.Rand.ofNat_rep
#print axioms SV.Sim.Rand.const_rep
#print axioms SV.Sim.Rand.resize_rep
#print axioms SV.Sim.Rand.not_rep
#print axioms SV.Sim.Rand.and_ok
#print axioms SV.Sim.Rand.or_ok
#print axioms SV.Sim.Rand.xor_ok
#print axioms SV.Sim.Rand.ite_ok
#print axioms SV.Sim.Rand.add_ok
#print axioms SV.Sim.Rand.sub_ok
#print axioms SV.Sim.Rand.neg_ok
#print axioms SV.Sim.Rand.mul_ok
#print axioms SV.Sim.Rand.divmod_ok
#print axioms SV.Sim.Rand.eq_ok
#print axioms SV.Sim.Rand.lt_ok
#print axioms SV.Sim.Rand.shl_ok
#print axioms SV.Sim.Rand.shr_ok
#print axioms SV.Sim.Rand.ashr_ok
#print axioms SV.Sim.Rand.count_ok
