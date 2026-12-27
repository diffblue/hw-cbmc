/-
Module: Model of src/ebmc/output_aiger.cpp

Author: generated for diffblue/hw-cbmc

The C++ exporter maps every source variable to an AIGER variable, extracts
simple latch resets from the initial conjunction, guards residual initial
conditions with an auxiliary `first` latch, emits the state invariant
constraints (`netlist.constraints`), the transition constraints
(`netlist.transition`) and the assumptions as AIGER constraints, preserves
outputs, and negates invariant property bodies into bad-state signals.

The C++ skips a state invariant constraint that is the constant true.  This
does not change the conjunction, and is not modelled.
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
    liftCondition netlist.invarConstraint valuation ∧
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

/-- The lifted initial frame satisfies the emitted reset values. -/
theorem liftTrace_resetsHold (netlist : Netlist) (split : InitialSplit netlist)
    (trace : Trace) (hInitial : netlist.initial (trace 0)) :
    Aiger.ResetsHold (exportModel netlist split) (liftTrace trace 0) := by
  have hSplit := (split.correct (trace 0)).1 hInitial
  intro var latch value hModelLatch hReset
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

/-- A source latch step lifts to an AIGER latch step, including the step of
the auxiliary `first` latch. -/
theorem liftTrace_latchesStep (netlist : Netlist) (split : InitialSplit netlist)
    (trace : Trace) (n : Nat)
    (hStep : LatchesStep netlist (trace n) (trace (n + 1))) :
    Aiger.LatchesStep (exportModel netlist split)
      (liftTrace trace n) (liftTrace trace (n + 1)) := by
  intro var latch hModelLatch
  cases var with
  | source sourceVar =>
    simp only [exportModel, exportLatch, exportSourceLatch] at hModelLatch
    split at hModelLatch <;> rename_i hNext
    · contradiction
    · cases hModelLatch
      exact hStep sourceVar _ hNext
  | first =>
    simp only [exportModel, exportLatch] at hModelLatch
    split at hModelLatch
    · contradiction
    · cases hModelLatch
      cases n <;> rfl

/-- The source constraints of one frame give the AIGER constraint of the
lifted frame; the residual initial conditions are needed in frame `0` only. -/
theorem liftTrace_constraint (netlist : Netlist) (split : InitialSplit netlist)
    (trace : Trace) (n : Nat) (hInitial : netlist.initial (trace 0))
    (hInvar : netlist.invarConstraint (trace n))
    (hTransition : netlist.transitionConstraint (trace n))
    (hAssumption : netlist.assumptions (trace n)) :
    (exportModel netlist split).constraint (liftTrace trace n) := by
  have hSplit := (split.correct (trace 0)).1 hInitial
  refine ⟨hInvar, hTransition, hAssumption, ?_⟩
  intro condition hMember
  cases n with
  | zero => exact Or.inr (hSplit.2 condition hMember)
  | succ n => exact Or.inl rfl

/-- The emitted resets and the frame-`0` constraint of an AIGER execution give
the source initial condition. -/
theorem project_initial (netlist : Netlist) (split : InitialSplit netlist)
    (valuation : Aiger.Valuation ExportVar)
    (hReset : Aiger.ResetsHold (exportModel netlist split) valuation)
    (hConstraint : (exportModel netlist split).constraint valuation) :
    netlist.initial (project valuation) := by
  apply (split.correct (project valuation)).2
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
    have hFirst : valuation .first = true := by
      apply hReset .first {
        nextValue := fun _ => false
        reset := some true } true
      · simp [exportModel, exportLatch, hNotEmpty]
      · rfl
    rcases hConstraint.2.2.2 condition hMember with hFalse | hCondition
    · cases hFirst.symm.trans hFalse
    · exact hCondition

/-- An AIGER latch step projects to a source latch step. -/
theorem project_latchesStep (netlist : Netlist) (split : InitialSplit netlist)
    (current next : Aiger.Valuation ExportVar)
    (hStep : Aiger.LatchesStep (exportModel netlist split) current next) :
    LatchesStep netlist (project current) (project next) := by
  intro var nextValue hNext
  apply hStep (.source var) {
    nextValue := liftSignal nextValue
    reset := split.reset var }
  simp [exportModel, exportLatch, exportSourceLatch, hNext]

/-- Every finite source execution lifts to a finite AIGER execution of the
same length. -/
theorem liftTrace_isPrefix (netlist : Netlist) (split : InitialSplit netlist)
    (trace : Trace) (k : Nat) (hPrefix : IsPrefix netlist trace k) :
    Aiger.IsPrefix (exportModel netlist split) (liftTrace trace) k := by
  rcases hPrefix with ⟨hInitial, hLatch, hInvar, hTransition, hAssumption⟩
  exact ⟨liftTrace_resetsHold netlist split trace hInitial,
    fun n hn => liftTrace_latchesStep netlist split trace n (hLatch n hn),
    fun n hn => liftTrace_constraint netlist split trace n hInitial
      (hInvar n hn) (hTransition n hn) (hAssumption n hn)⟩

/-- Every finite AIGER execution projects to a finite source execution of
the same length. -/
theorem projectTrace_isPrefix
    (netlist : Netlist) (split : InitialSplit netlist)
    (trace : Aiger.Trace ExportVar) (k : Nat)
    (hPrefix : Aiger.IsPrefix (exportModel netlist split) trace k) :
    IsPrefix netlist (projectTrace project trace) k := by
  rcases hPrefix with ⟨hReset, hLatch, hConstraint⟩
  exact ⟨project_initial netlist split (trace 0) hReset
      (hConstraint 0 (Nat.zero_le k)),
    fun n hn => project_latchesStep netlist split _ _ (hLatch n hn),
    fun n hn => (hConstraint n hn).1,
    fun n hn => (hConstraint n hn).2.1,
    fun n hn => (hConstraint n hn).2.2.1⟩

/-- Every netlist trace lifts to an AIGER trace. -/
theorem liftTrace_isTrace (netlist : Netlist) (split : InitialSplit netlist)
    (trace : Trace) (hTrace : IsTrace netlist trace) :
    Aiger.IsTrace (exportModel netlist split) (liftTrace trace) := by
  rcases hTrace with ⟨hInitial, hLatch, hInvar, hTransition, hAssumption⟩
  exact ⟨liftTrace_resetsHold netlist split trace hInitial,
    fun n => liftTrace_latchesStep netlist split trace n (hLatch n),
    fun n => liftTrace_constraint netlist split trace n hInitial
      (hInvar n) (hTransition n) (hAssumption n)⟩

/-- Every AIGER trace projects to a netlist trace. -/
theorem projectTrace_isTrace
    (netlist : Netlist) (split : InitialSplit netlist)
    (trace : Aiger.Trace ExportVar)
    (hTrace : Aiger.IsTrace (exportModel netlist split) trace) :
    IsTrace netlist (projectTrace project trace) := by
  rcases hTrace with ⟨hReset, hLatch, hConstraint⟩
  exact ⟨project_initial netlist split (trace 0) hReset (hConstraint 0),
    fun n => project_latchesStep netlist split _ _ (hLatch n),
    fun n => (hConstraint n).1,
    fun n => (hConstraint n).2.1,
    fun n => (hConstraint n).2.2.1⟩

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
the implementation-independent exporter specification: finite executions,
infinite traces, outputs, and bad states correspond. -/
theorem export_correct (netlist : Netlist) (split : InitialSplit netlist) :
    CorrectExport netlist (exportModel netlist split) exportEncoding :=
  ⟨project_liftTrace,
    liftTrace_isPrefix netlist split,
    projectTrace_isPrefix netlist split,
    liftTrace_isTrace netlist split,
    projectTrace_isTrace netlist split,
    outputValues_preserved netlist split,
    badAt_iff_propertyViolation netlist split⟩

/-- **Safety preservation.** The exported AIGER model reaches a bad state in
some finite execution exactly when the source netlist reaches a property
violation in some finite execution. -/
theorem export_badReachable_iff (netlist : Netlist)
    (split : InitialSplit netlist) :
    Aiger.BadReachable (exportModel netlist split) ↔
      PropertyViolationReachable netlist :=
  (export_correct netlist split).badReachable_iff

end AigerBackend
