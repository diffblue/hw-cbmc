/-
Module: Model of src/ebmc/output_aiger.cpp

Author: generated for diffblue/hw-cbmc

The C++ exporter maps every source variable to an AIGER variable, extracts
simple latch resets from the initial conjunction, guards residual initial
conditions with an auxiliary `first` latch, emits transition constraints and
assumptions as AIGER constraints, preserves outputs, and negates invariant
property bodies into bad-state signals.
-/

import AigerBackend.Specification

namespace AigerBackend

/-- Semantic names for variables emitted by the backend.  Numeric AIGER
literal allocation is intentionally separated from behavior. -/
inductive ExportVar
  | source (var : Nat)
  | first

/-- Project a target valuation onto the original netlist variables. -/
def project (valuation : Aiger.Valuation ExportVar) : Aiger.Valuation Nat :=
  fun var => valuation (.source var)

/-- Lift one source signal through the variable projection. -/
def liftSignal (signal : Aiger.Signal Nat) : Aiger.Signal ExportVar :=
  fun valuation => signal (project valuation)

/-- Lift one source condition through the variable projection. -/
def liftCondition (condition : Aiger.Condition Nat) :
    Aiger.Condition ExportVar :=
  fun valuation => condition (project valuation)

/-- The value of the auxiliary `first` latch: true only initially. -/
def firstValue : Nat → Bool
  | 0 => true
  | _ + 1 => false

/-- Lift a source trace and supply the auxiliary first-cycle signal. -/
def liftTrace (trace : Trace) : Aiger.Trace ExportVar :=
  fun n var => match var with
    | .source sourceVar => trace n sourceVar
    | .first => firstValue n

/-- Result of splitting the flattened initial conjunction into direct latch
resets and residual conditions.  `correct` is the semantic obligation of
`flatten_conjunction` and the reset-extraction loop. -/
structure InitialSplit (netlist : Netlist) where
  reset : Nat → Option Bool
  residual : List (Aiger.Condition Nat)
  correct : ∀ valuation,
    netlist.initial valuation ↔
      (∀ var nextValue value,
        netlist.latchNext var = some nextValue →
        reset var = some value → valuation var = value) ∧
      ∀ condition, condition ∈ residual → condition valuation

/-- Whether the C++ exporter allocates its auxiliary `first` latch. -/
def hasResidual (split : InitialSplit netlist) : Bool :=
  !split.residual.isEmpty

/-- A source latch after variable renaming and reset extraction. -/
def exportSourceLatch (split : InitialSplit netlist) (var : Nat) :
    Option (Aiger.Latch ExportVar) :=
  match netlist.latchNext var with
  | none => none
  | some nextValue => some {
      nextValue := liftSignal nextValue
      reset := split.reset var }

/-- The latch table emitted by the exporter. -/
def exportLatch (split : InitialSplit netlist) :
    ExportVar → Option (Aiger.Latch ExportVar)
  | .source var => exportSourceLatch split var
  | .first =>
      if split.residual.isEmpty then none
      else some { nextValue := fun _ => false, reset := some true }

/-- The auxiliary first-cycle constraints, denotationally equivalent to the
C++ gate `!(first && !condition)`. -/
def residualConditions (split : InitialSplit netlist) :
    Aiger.Condition ExportVar :=
  fun valuation =>
    ∀ condition, condition ∈ split.residual →
      valuation .first = false ∨ condition (project valuation)

/-- The elaborated AIGER model emitted by `output_aiger.cpp`. -/
def exportModel (netlist : Netlist) (split : InitialSplit netlist) :
    Aiger.Model ExportVar where
  latch := exportLatch split
  constraint := fun valuation =>
    liftCondition netlist.transitionConstraint valuation ∧
      liftCondition netlist.assumptions valuation ∧
      residualConditions split valuation
  outputs := netlist.outputs.map liftSignal
  bad := netlist.properties.map
    (fun property valuation => !(liftSignal property valuation))
  fairness := []
  justice := []

/-- Projection after lifting is the original valuation. -/
theorem project_liftTrace (trace : Trace) (n : Nat) :
    project (liftTrace trace n) = trace n := rfl

/-- Every source trace in the serialized subset lifts to an AIGER trace. -/
theorem liftTrace_isTrace (netlist : Netlist) (split : InitialSplit netlist)
    (trace : Trace) (hTrace : IsExportedTrace netlist trace) :
    Aiger.IsTrace (exportModel netlist split) (liftTrace trace) := by
  rcases hTrace with ⟨hInitial, hLatch, hTransition, hAssumption⟩
  have hSplit := (split.correct (trace 0)).1 hInitial
  refine ⟨?_, ?_, ?_⟩
  · intro var latch value hModelLatch hReset
    cases var with
    | source sourceVar =>
      simp only [exportModel, exportLatch, exportSourceLatch] at hModelLatch
      split at hModelLatch <;> rename_i hNext
      · contradiction
      · cases hModelLatch
        exact hSplit.1 sourceVar _ value hNext hReset
    | first =>
      simp only [exportModel, exportLatch] at hModelLatch
      split at hModelLatch
      · contradiction
      · cases hModelLatch
        cases hReset
        rfl
  · intro n var latch hModelLatch
    cases var with
    | source sourceVar =>
      simp only [exportModel, exportLatch, exportSourceLatch] at hModelLatch
      split at hModelLatch <;> rename_i hNext
      · contradiction
      · cases hModelLatch
        exact hLatch n sourceVar _ hNext
    | first =>
      simp only [exportModel, exportLatch] at hModelLatch
      split at hModelLatch
      · contradiction
      · cases hModelLatch
        cases n <;> rfl
  · intro n
    refine ⟨hTransition n, hAssumption n, ?_⟩
    intro condition hMember
    cases n with
    | zero => exact Or.inr (hSplit.2 condition hMember)
    | succ n => exact Or.inl rfl

/-- Every AIGER trace projects to a trace of the serialized netlist subset. -/
theorem projectTrace_isTrace
    (netlist : Netlist) (split : InitialSplit netlist)
    (trace : Aiger.Trace ExportVar)
    (hTrace : Aiger.IsTrace (exportModel netlist split) trace) :
    IsExportedTrace netlist (projectTrace project trace) := by
  rcases hTrace with ⟨hReset, hLatch, hConstraint⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (split.correct (project (trace 0))).2
    constructor
    · intro var nextValue value hNext hSplitReset
      apply hReset (.source var) {
        nextValue := liftSignal nextValue
        reset := split.reset var } value
      · simp [exportModel, exportLatch, exportSourceLatch, hNext]
      · exact hSplitReset
    · intro condition hMember
      have hNotEmpty : split.residual.isEmpty = false := by
        cases hResidual : split.residual with
        | nil => simp [hResidual] at hMember
        | cons head tail => rfl
      have hFirst : trace 0 .first = true := by
        apply hReset .first {
          nextValue := fun _ => false
          reset := some true } true
        · simp [exportModel, exportLatch, hNotEmpty]
        · rfl
      have hResidual := (hConstraint 0).2.2 condition hMember
      rcases hResidual with hFalse | hCondition
      · cases hFirst.symm.trans hFalse
      · exact hCondition
  · intro n var nextValue hNext
    apply hLatch n (.source var) {
      nextValue := liftSignal nextValue
      reset := split.reset var }
    simp [exportModel, exportLatch, exportSourceLatch, hNext]
  · intro n
    exact (hConstraint n).1
  · intro n
    exact (hConstraint n).2.1

/-- Ordinary output values are preserved exactly. -/
theorem outputValues_preserved
    (netlist : Netlist) (split : InitialSplit netlist)
    (trace : Aiger.Trace ExportVar) (n : Nat) :
    Aiger.OutputValues (exportModel netlist split) trace n =
      netlist.outputs.map (fun output => output (project (trace n))) := by
  simp [Aiger.OutputValues, exportModel, liftSignal]

/-- A generated bad-state signal is true exactly when one source invariant
property body is false. -/
theorem badAt_iff_propertyViolation
    (netlist : Netlist) (split : InitialSplit netlist)
    (trace : Aiger.Trace ExportVar) (n : Nat) :
    Aiger.BadAt (exportModel netlist split) trace n ↔
      PropertyViolationAt netlist (projectTrace project trace) n := by
  change
    (∃ bad,
      bad ∈ netlist.properties.map
        (fun property valuation => !(liftSignal property valuation)) ∧
      bad (trace n) = true) ↔
    ∃ property, property ∈ netlist.properties ∧
      property (project (trace n)) = false
  constructor
  · rintro ⟨bad, hBad, hTrue⟩
    rw [List.mem_map] at hBad
    obtain ⟨property, hMember, rfl⟩ := hBad
    exact ⟨property, hMember, by simpa [liftSignal] using hTrue⟩
  · rintro ⟨property, hMember, hFalse⟩
    refine ⟨fun valuation => !(liftSignal property valuation), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨property, hMember, rfl⟩
    · simp [liftSignal, hFalse]

/-- Projection and lifting functions used by the backend proof. -/
def exportEncoding : Encoding ExportVar where
  project := project
  lift := liftTrace

/-- **Backend theorem.** The denotational model of `output_aiger.cpp` satisfies
the implementation-independent exporter specification. -/
theorem export_correct (netlist : Netlist) (split : InitialSplit netlist)
    (hNotLegacy : NotLegacyOutputOnly netlist) :
    CorrectExport netlist (exportModel netlist split) exportEncoding := by
  exact ⟨
    hNotLegacy,
    project_liftTrace,
    liftTrace_isTrace netlist split,
    projectTrace_isTrace netlist split,
    outputValues_preserved netlist split,
    badAt_iff_propertyViolation netlist split⟩

end AigerBackend
