/-
Module: AIGER exporter correctness specification

Author: generated for diffblue/hw-cbmc

This module states trace, output, and bad-state preservation independently of
the concrete encoding used by `output_aiger.cpp`.

Safety is stated on finite prefixes, as in AIGER 1.9 and in EBMC's bounded
model checking: constraints may create dead ends, and a counterexample need
not extend to an infinite trace.  The infinite-trace clauses are kept for
fairness and justice.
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
  (∀ trace n, encoding.project (encoding.lift trace n) = trace n) ∧
  (∀ trace k, IsPrefix netlist trace k →
    Aiger.IsPrefix model (encoding.lift trace) k) ∧
  (∀ trace k, Aiger.IsPrefix model trace k →
    IsPrefix netlist (projectTrace encoding.project trace) k) ∧
  (∀ trace, IsTrace netlist trace →
    Aiger.IsTrace model (encoding.lift trace)) ∧
  (∀ trace, Aiger.IsTrace model trace →
    IsTrace netlist (projectTrace encoding.project trace)) ∧
  (∀ trace n,
    Aiger.OutputValues model trace n =
      netlist.outputs.map
        (fun output => output (encoding.project (trace n)))) ∧
  (∀ trace n,
    Aiger.BadAt model trace n ↔
      PropertyViolationAt netlist
        (projectTrace encoding.project trace) n)

/-- Projecting a lifted trace gives back the source trace. -/
theorem CorrectExport.projectTrace_lift
    {netlist : Netlist} {model : Aiger.Model TargetVar}
    {encoding : Encoding TargetVar}
    (hCorrect : CorrectExport netlist model encoding) (trace : Trace) :
    projectTrace encoding.project (encoding.lift trace) = trace :=
  funext (hCorrect.1 trace)

/-- **Safety preservation.** A correct export reaches a bad state in some
finite execution exactly when the source netlist reaches a violation of one
of its invariant properties in some finite execution. -/
theorem CorrectExport.badReachable_iff
    {netlist : Netlist} {model : Aiger.Model TargetVar}
    {encoding : Encoding TargetVar}
    (hCorrect : CorrectExport netlist model encoding) :
    Aiger.BadReachable model ↔ PropertyViolationReachable netlist := by
  have hRoundTrip := hCorrect.projectTrace_lift
  obtain ⟨_, hLift, hProject, _, _, _, hBad⟩ := hCorrect
  constructor
  · rintro ⟨trace, k, hPrefix, hBadAt⟩
    exact ⟨projectTrace encoding.project trace, k,
      hProject trace k hPrefix, (hBad trace k).1 hBadAt⟩
  · rintro ⟨trace, k, hPrefix, hViolation⟩
    refine ⟨encoding.lift trace, k, hLift trace k hPrefix, ?_⟩
    apply (hBad (encoding.lift trace) k).2
    rw [hRoundTrip trace]
    exact hViolation

/-- The safety verdict is preserved by a correct export. -/
theorem CorrectExport.safeModel_iff
    {netlist : Netlist} {model : Aiger.Model TargetVar}
    {encoding : Encoding TargetVar}
    (hCorrect : CorrectExport netlist model encoding) :
    Aiger.SafeModel model ↔ ¬ PropertyViolationReachable netlist :=
  not_congr hCorrect.badReachable_iff

end AigerBackend
