/-
Module: AIGER exporter sanity checks

Nothing in the correctness theorem depends on this module.  The first example
checks that the state invariant constraints reach the exported model: the
connection of two signals restricts the AIGER traces, and does not make the
model empty.  The second example shows that the remaining boundary hypothesis
is load-bearing: an output-only file is ambiguous with the legacy AIGER 1.0
convention that treats outputs as bad properties.  The third example is a
netlist whose constraint is a dead end: it has no infinite trace, but a
property violation is reachable in a finite execution.  The exported model
reaches a bad state, and an exporter that admits no state at all violates the
specification.
-/

import AigerBackend.Implementation

namespace AigerBackend
namespace Sanity

/-- Two inputs that a state invariant constraint equates, as for an input of
a module instance and the signal connected to it. -/
def connectedNetlist : Netlist where
  latchNext _ := none
  initial _ := True
  invarConstraint valuation := valuation 0 = valuation 1
  transitionConstraint _ := True
  assumptions _ := True
  outputs := []
  properties := []

/-- The initial condition is trivial: no reset value and no residual. -/
def connectedSplit : InitialSplit connectedNetlist where
  reset _ := none
  residual := []
  correct := by
    intro valuation
    simp [connectedNetlist]

/-- A concrete all-false trace. -/
def zeroTrace : Trace := fun _ _ => false

/-- The netlist admits the all-false trace. -/
theorem zeroTrace_isTrace : IsTrace connectedNetlist zeroTrace := by
  exact ⟨True.intro, fun _ _ _ h => by simp [connectedNetlist] at h,
    fun _ => rfl, fun _ => True.intro, fun _ => True.intro⟩

/-- The exported model is not empty. -/
theorem connected_export_has_trace :
    ∃ trace,
      Aiger.IsTrace (exportModel connectedNetlist connectedSplit) trace :=
  ⟨liftTrace zeroTrace,
    liftTrace_isTrace connectedNetlist connectedSplit zeroTrace
      zeroTrace_isTrace⟩

/-- The state invariant constraint is an AIGER constraint: the two inputs
agree in every time frame of every trace of the exported model.  This reads
the constraint off `exportModel`, and does not use the backend theorem. -/
theorem connected_export_inputs_agree
    (trace : Aiger.Trace ExportVar)
    (hTrace :
      Aiger.IsTrace (exportModel connectedNetlist connectedSplit) trace)
    (n : Nat) :
    trace n (.source 0) = trace n (.source 1) :=
  (hTrace.2.2 n).1

/-- A netlist with ordinary outputs but no asserted property. -/
def outputOnlyNetlist : Netlist where
  latchNext _ := none
  initial _ := True
  invarConstraint _ := True
  transitionConstraint _ := True
  assumptions _ := True
  outputs := [fun _ => false]
  properties := []

/-- The output-only case fails the serialization precondition: a legacy reader
will reinterpret the observation as a bad-state property. -/
theorem output_only_serialization_is_ambiguous :
    ¬ NotLegacyOutputOnly outputOnlyNetlist := by
  simp [NotLegacyOutputOnly, outputOnlyNetlist]

/-- One latch that is reset to false and is true in every later frame; the
state invariant constraint requires it to be false.  The only execution is
the initial frame, a dead end, and the property `latch` fails there. -/
def deadEndNetlist : Netlist where
  latchNext var := if var = 0 then some (fun _ => true) else none
  initial valuation := valuation 0 = false
  invarConstraint valuation := valuation 0 = false
  transitionConstraint _ := True
  assumptions _ := True
  outputs := []
  properties := [fun valuation => valuation 0]

/-- The reset of the latch is extracted; there is no residual condition. -/
def deadEndSplit : InitialSplit deadEndNetlist where
  reset var := if var = 0 then some false else none
  residual := []
  correct := by
    intro valuation
    constructor
    · intro hInitial
      refine ⟨?_, fun _ h => by simp at h⟩
      intro var nextValue value _ hReset
      by_cases hVar : var = 0
      · subst hVar
        simp at hReset
        subst hReset
        exact hInitial
      · simp [hVar] at hReset
    · intro h
      exact h.1 0 (fun _ => true) false (by simp [deadEndNetlist]) (by simp)

/-- The dead-end netlist has no infinite trace. -/
theorem deadEnd_no_trace (trace : Trace) : ¬ IsTrace deadEndNetlist trace := by
  rintro ⟨_, hLatch, hInvar, _, _⟩
  have hStep := hLatch 0 0 (fun _ => true) (by simp [deadEndNetlist])
  have hFalse : trace 1 0 = false := hInvar 1
  rw [hStep] at hFalse
  cases hFalse

/-- The property is violated by the finite execution of length one. -/
theorem deadEnd_violation_reachable :
    PropertyViolationReachable deadEndNetlist :=
  ⟨zeroTrace, 0,
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl,
      fun _ _ => True.intro, fun _ _ => True.intro⟩,
    ⟨fun valuation => valuation 0, List.mem_singleton_self _, rfl⟩⟩

/-- The exported model reaches a bad state. -/
theorem deadEnd_export_bad_reachable :
    Aiger.BadReachable (exportModel deadEndNetlist deadEndSplit) :=
  (export_badReachable_iff deadEndNetlist deadEndSplit).2
    deadEnd_violation_reachable

/-- An AIGER model without any state: its constraint is false. -/
def emptyModel : Aiger.Model ExportVar where
  latch _ := none
  constraint _ := False
  outputs := []
  bad := []
  fairness := []
  justice := []

/-- The empty model has the same (no) infinite traces as the dead-end
netlist, so an infinite-trace contract alone would accept it. -/
theorem emptyModel_same_infinite_traces :
    (∀ trace, IsTrace deadEndNetlist trace →
      Aiger.IsTrace emptyModel (liftTrace trace)) ∧
    (∀ trace, ¬ Aiger.IsTrace emptyModel trace) :=
  ⟨fun trace hTrace => absurd hTrace (deadEnd_no_trace trace),
    fun _ hTrace => hTrace.2.2 0⟩

/-- The finite-prefix clauses reject the empty model as an export of the
dead-end netlist. -/
theorem emptyModel_not_correct (encoding : Encoding ExportVar) :
    ¬ CorrectExport deadEndNetlist emptyModel encoding := by
  intro hCorrect
  obtain ⟨trace, k, hPrefix, _⟩ := deadEnd_violation_reachable
  exact (hCorrect.2.1 trace k hPrefix).2.2 k (Nat.le_refl k)

end Sanity
end AigerBackend
