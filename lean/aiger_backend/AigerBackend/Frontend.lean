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

end AigerFrontend
