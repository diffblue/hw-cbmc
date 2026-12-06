/-
Module: Specification and proof of the AIGER front-end property interpretation

Author: generated for diffblue/hw-cbmc, src/aiger/aiger_ebmc_language.cpp

This module reuses the independent AIGER semantics from `Semantics.lean`.  It
models the temporal formulas built by the corrected C++ front end: bad signals
and legacy outputs are safety properties; each justice set denotes absence of
a fair generalized-Büchi witness; fairness entries are assumptions shared by
justice properties, never standalone properties.
-/

import AigerBackend.Semantics

namespace AigerFrontend

attribute [local instance] Classical.propDecidable

/-- The temporal fragment emitted by the AIGER front end. -/
inductive Formula (Var : Type)
  | truth
  | atom (signal : Aiger.Signal Var)
  | not (operand : Formula Var)
  | and (left right : Formula Var)
  | globally (operand : Formula Var)
  | eventually (operand : Formula Var)

/-- Infinite-path semantics of the emitted temporal fragment. -/
def Sat (trace : Aiger.Trace Var) : Formula Var → Nat → Prop
  | .truth, _ => True
  | .atom signal, n => signal (trace n) = true
  | .not operand, n => ¬ Sat trace operand n
  | .and left right, n => Sat trace left n ∧ Sat trace right n
  | .globally operand, n => ∀ m, n ≤ m → Sat trace operand m
  | .eventually operand, n => ∃ m, n ≤ m ∧ Sat trace operand m

/-- N-ary conjunction, matching CBMC's `conjunction`. -/
def conjunction : List (Formula Var) → Formula Var
  | [] => .truth
  | formula :: rest => .and formula (conjunction rest)

/-- Satisfaction of an n-ary conjunction. -/
theorem sat_conjunction (trace : Aiger.Trace Var)
    (formulas : List (Formula Var)) (n : Nat) :
    Sat trace (conjunction formulas) n ↔
      ∀ formula, formula ∈ formulas → Sat trace formula n := by
  induction formulas with
  | nil => simp [conjunction, Sat]
  | cons formula rest ih =>
    simp [conjunction, Sat, ih]

/-- `G F signal`, the recurrence condition used by AIGER justice/fairness. -/
def recurrent (signal : Aiger.Signal Var) : Formula Var :=
  .globally (.eventually (.atom signal))

/-- At the initial position, `G F signal` is exactly infinitely-often. -/
theorem sat_recurrent_iff (trace : Aiger.Trace Var)
    (signal : Aiger.Signal Var) :
    Sat trace (recurrent signal) 0 ↔
      Aiger.InfinitelyOften (fun n => signal (trace n) = true) := by
  constructor
  · intro h n
    exact h n (Nat.zero_le n)
  · intro h n _
    exact h n

/-- Generalized-Büchi acceptance for a list of signals. -/
def acceptance (signals : List (Aiger.Signal Var)) : Formula Var :=
  conjunction (signals.map recurrent)

/-- The acceptance formula means that every signal recurs. -/
theorem sat_acceptance_iff (trace : Aiger.Trace Var)
    (signals : List (Aiger.Signal Var)) :
    Sat trace (acceptance signals) 0 ↔
      ∀ signal, signal ∈ signals →
        Aiger.InfinitelyOften (fun n => signal (trace n) = true) := by
  rw [acceptance, sat_conjunction]
  constructor
  · intro h signal hMember
    apply (sat_recurrent_iff trace signal).1
    exact h (recurrent signal) (List.mem_map.mpr ⟨signal, hMember, rfl⟩)
  · intro h formula hMember
    rw [List.mem_map] at hMember
    obtain ⟨signal, hSignal, rfl⟩ := hMember
    exact (sat_recurrent_iff trace signal).2 (h signal hSignal)

/-- A bad signal means `G !bad`. -/
def badProperty (signal : Aiger.Signal Var) : Formula Var :=
  .globally (.not (.atom signal))

/-- The generated bad-state formula is exactly safety of that signal. -/
theorem sat_badProperty_iff (trace : Aiger.Trace Var)
    (signal : Aiger.Signal Var) :
    Sat trace (badProperty signal) 0 ↔
      ∀ n, signal (trace n) = false := by
  constructor
  · intro h n
    cases hValue : signal (trace n) with
    | false => rfl
    | true => exact False.elim (h n (Nat.zero_le n) hValue)
  · intro h n _ hTrue
    change signal (trace n) = true at hTrue
    rw [h n] at hTrue
    contradiction

/-- A justice property holds exactly when there is no fair witness. -/
def justiceProperty (model : Aiger.Model Var)
    (justice : List (Aiger.Signal Var)) : Formula Var :=
  .not (acceptance (justice ++ model.fairness))

/-- Correct polarity and fairness treatment for one justice set. -/
theorem sat_justiceProperty_iff (model : Aiger.Model Var)
    (justice : List (Aiger.Signal Var)) (trace : Aiger.Trace Var)
    (hTrace : Aiger.IsTrace model trace) :
    Sat trace (justiceProperty model justice) 0 ↔
      ¬ Aiger.JusticeWitness model justice trace := by
  rw [justiceProperty]
  simp only [Sat]
  rw [sat_acceptance_iff]
  constructor
  · intro h ⟨_, hAcceptance⟩
    apply h
    intro signal hMember
    rw [List.mem_append] at hMember
    cases hMember with
    | inl h => exact hAcceptance.2 signal h
    | inr h => exact hAcceptance.1 signal h
  · intro h hAll
    apply h
    refine ⟨hTrace, ?_⟩
    constructor
    · intro signal hMember
      exact hAll signal (List.mem_append.mpr (Or.inr hMember))
    · intro signal hMember
      exact hAll signal (List.mem_append.mpr (Or.inl hMember))

/-- Outputs are legacy bad-state properties only in output-only AIGER 1.0
models, following `aigsim` and the AIGER 1.9 convention. -/
def OutputsAreProperties (model : Aiger.Model Var) : Prop :=
  model.bad = [] ∧ model.justice = [] ∧ model.outputs ≠ []

/-- The property list produced by the corrected front end. -/
noncomputable def properties (model : Aiger.Model Var) : List (Formula Var) :=
  (if OutputsAreProperties model
   then model.outputs.map badProperty
   else []) ++
  model.bad.map badProperty ++
  model.justice.map (justiceProperty model)

/-- Every explicit bad entry is interpreted with safety polarity. -/
theorem explicit_bad_correct (model : Aiger.Model Var)
    (trace : Aiger.Trace Var) :
    (∀ signal, signal ∈ model.bad → Sat trace (badProperty signal) 0) ↔
      Aiger.Safe model trace := by
  constructor
  · intro h n ⟨signal, hMember, hTrue⟩
    have hFalse := (sat_badProperty_iff trace signal).1
      (h signal hMember) n
    rw [hFalse] at hTrue
    contradiction
  · intro h signal hMember
    apply (sat_badProperty_iff trace signal).2
    intro n
    cases hValue : signal (trace n) with
    | false => rfl
    | true =>
      exact False.elim (h n ⟨signal, hMember, hValue⟩)

/-- Fairness entries alone create no standalone property. -/
theorem fairness_only_has_no_properties (model : Aiger.Model Var)
    (hBad : model.bad = []) (hJustice : model.justice = [])
    (hOutputs : model.outputs = []) :
    properties model = [] := by
  simp [properties, OutputsAreProperties, hBad, hJustice, hOutputs]

/-- Outputs remain observables when a justice property is present. -/
theorem justice_disables_legacy_output_properties
    (model : Aiger.Model Var) (hJustice : model.justice ≠ []) :
    ¬ OutputsAreProperties model := by
  intro h
  exact hJustice h.2.1

/-- The signals that the front end turns into `G !signal` properties. -/
noncomputable def safetySignals (model : Aiger.Model Var) : List (Aiger.Signal Var) :=
  (if OutputsAreProperties model then model.outputs else []) ++ model.bad

/-- The property list is the safety properties of `safetySignals`, followed
by one property per justice set. -/
theorem properties_eq (model : Aiger.Model Var) :
    properties model =
      (safetySignals model).map badProperty ++
        model.justice.map (justiceProperty model) := by
  unfold properties safetySignals
  split <;> simp

/-- When there is no explicit bad or justice entry, every output, and
nothing else, becomes a safety property. -/
theorem properties_of_output_only (model : Aiger.Model Var)
    (hBad : model.bad = []) (hJustice : model.justice = [])
    (hOutputs : model.outputs ≠ []) :
    properties model = model.outputs.map badProperty := by
  have h : OutputsAreProperties model := ⟨hBad, hJustice, hOutputs⟩
  simp [properties, h, hBad, hJustice]

/-- Otherwise, outputs contribute no property: the properties are the bad
entries and the justice sets. -/
theorem properties_of_not_output_only (model : Aiger.Model Var)
    (h : ¬ OutputsAreProperties model) :
    properties model =
      model.bad.map badProperty ++
        model.justice.map (justiceProperty model) := by
  simp [properties, h]

/-- The safety properties hold on a trace exactly when no signal of
`safetySignals` is ever asserted. -/
theorem sat_safety_properties_iff (model : Aiger.Model Var)
    (trace : Aiger.Trace Var) :
    (∀ signal, signal ∈ safetySignals model →
        Sat trace (badProperty signal) 0) ↔
      ∀ n signal, signal ∈ safetySignals model →
        signal (trace n) = false := by
  constructor
  · intro h n signal hMember
    exact (sat_badProperty_iff trace signal).1 (h signal hMember) n
  · intro h signal hMember
    exact (sat_badProperty_iff trace signal).2 (fun n => h n signal hMember)

/-- Every property of the front end holds on a trace of the model exactly
when no safety signal is asserted and no justice set has a fair witness.
This is the complete specification of the property list, for one trace. -/
theorem properties_correct (model : Aiger.Model Var)
    (trace : Aiger.Trace Var) (hTrace : Aiger.IsTrace model trace) :
    (∀ formula, formula ∈ properties model → Sat trace formula 0) ↔
      (∀ n signal, signal ∈ safetySignals model →
          signal (trace n) = false) ∧
        ∀ justice, justice ∈ model.justice →
          ¬ Aiger.JusticeWitness model justice trace := by
  rw [properties_eq]
  constructor
  · intro h
    constructor
    · rw [← sat_safety_properties_iff]
      intro signal hMember
      exact h _ (List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨signal, hMember, rfl⟩)))
    · intro justice hMember
      rw [← sat_justiceProperty_iff model justice trace hTrace]
      exact h _ (List.mem_append.mpr
        (Or.inr (List.mem_map.mpr ⟨justice, hMember, rfl⟩)))
  · intro ⟨hSafety, hJustice⟩ formula hMember
    rcases List.mem_append.mp hMember with hMember | hMember
    · obtain ⟨signal, hSignal, rfl⟩ := List.mem_map.mp hMember
      exact (sat_safety_properties_iff model trace).2 hSafety signal hSignal
    · obtain ⟨justice, hJ, rfl⟩ := List.mem_map.mp hMember
      exact (sat_justiceProperty_iff model justice trace hTrace).2
        (hJustice justice hJ)

/-- The front end's properties hold on every trace of the model. -/
def ModelSatisfiesProperties (model : Aiger.Model Var) : Prop :=
  ∀ trace, Aiger.IsTrace model trace →
    ∀ formula, formula ∈ properties model → Sat trace formula 0

/-- The model-level specification of the front end: the properties hold
on all traces exactly when every infinite trace avoids the safety signals
and no justice set has a witness on any trace. -/
theorem model_satisfies_iff (model : Aiger.Model Var) :
    ModelSatisfiesProperties model ↔
      (∀ trace, Aiger.IsTrace model trace → ∀ n signal,
          signal ∈ safetySignals model → signal (trace n) = false) ∧
        ∀ justice, justice ∈ model.justice → ∀ trace,
          ¬ Aiger.JusticeWitness model justice trace := by
  constructor
  · intro h
    refine ⟨fun trace hTrace => ((properties_correct model trace hTrace).1
      (h trace hTrace)).1, fun justice hJ trace hW => ?_⟩
    exact ((properties_correct model trace hW.1).1 (h trace hW.1)).2
      justice hJ hW
  · intro ⟨hSafety, hJustice⟩ trace hTrace
    exact (properties_correct model trace hTrace).2
      ⟨hSafety trace hTrace, fun justice hJ => hJustice justice hJ trace⟩

/-- The explicit bad entries are checked on infinite traces, whereas AIGER
1.9 safety is defined on finite prefixes (`Aiger.SafeModel`).  A model that
is safe in the AIGER sense has only safe infinite traces; the converse does
not hold when constraints create dead ends, see the backend sanity checks
`deadEnd_no_trace` and `deadEnd_export_bad_reachable`. -/
theorem safeModel_implies_safe (model : Aiger.Model Var)
    (hSafe : Aiger.SafeModel model) (trace : Aiger.Trace Var)
    (hTrace : Aiger.IsTrace model trace) : Aiger.Safe model trace := by
  intro n hBad
  exact hSafe ⟨trace, n, hTrace.isPrefix n, hBad⟩

end AigerFrontend
