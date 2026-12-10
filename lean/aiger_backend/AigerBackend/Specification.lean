/-
Module: AIGER exporter correctness specification

Author: generated for diffblue/hw-cbmc

This module states trace, output, and bad-state preservation independently of
the concrete encoding used by `output_aiger.cpp`.
-/

import AigerBackend.Netlist

namespace AigerBackend

/-- Project one target valuation onto the original netlist variables. -/
def projectTrace (project : Aiger.Valuation TargetVar → Aiger.Valuation Nat)
    (trace : Aiger.Trace TargetVar) : Trace :=
  fun n => project (trace n)

/-- Data needed to relate source and target traces. -/
structure Encoding (TargetVar : Type) where
  project : Aiger.Valuation TargetVar → Aiger.Valuation Nat
  lift : Trace → Aiger.Trace TargetVar

/-- Correctness contract for an AIGER export. -/
def CorrectExport (netlist : Netlist) (model : Aiger.Model TargetVar)
    (encoding : Encoding TargetVar) : Prop :=
  NotLegacyOutputOnly netlist ∧
  (∀ trace n, encoding.project (encoding.lift trace n) = trace n) ∧
  (∀ trace, IsExportedTrace netlist trace →
    Aiger.IsTrace model (encoding.lift trace)) ∧
  (∀ trace, Aiger.IsTrace model trace →
    IsExportedTrace netlist (projectTrace encoding.project trace)) ∧
  (∀ trace n,
    Aiger.OutputValues model trace n =
      netlist.outputs.map
        (fun output => output (encoding.project (trace n)))) ∧
  (∀ trace n,
    Aiger.BadAt model trace n ↔
      PropertyViolationAt netlist
        (projectTrace encoding.project trace) n)

/-- Under a correct export, full netlist traces lift when the omitted invariant
constraint is trivial. -/
theorem full_trace_lifts
    (netlist : Netlist) (model : Aiger.Model TargetVar)
    (encoding : Encoding TargetVar)
    (hCorrect : CorrectExport netlist model encoding)
    (hTrivial : InvarConstraintTrivial netlist)
    (trace : Trace) (hTrace : IsTrace netlist trace) :
    Aiger.IsTrace model (encoding.lift trace) := by
  apply hCorrect.2.2.1
  exact (isTrace_iff_isExportedTrace_of_invar_trivial
    netlist hTrivial trace).1 hTrace

/-- Under the same condition, projected AIGER traces satisfy the full source
semantics. -/
theorem target_trace_projects_to_full_trace
    (netlist : Netlist) (model : Aiger.Model TargetVar)
    (encoding : Encoding TargetVar)
    (hCorrect : CorrectExport netlist model encoding)
    (hTrivial : InvarConstraintTrivial netlist)
    (trace : Aiger.Trace TargetVar) (hTrace : Aiger.IsTrace model trace) :
    IsTrace netlist (projectTrace encoding.project trace) := by
  apply (isTrace_iff_isExportedTrace_of_invar_trivial
    netlist hTrivial (projectTrace encoding.project trace)).2
  exact hCorrect.2.2.2.1 trace hTrace

end AigerBackend
