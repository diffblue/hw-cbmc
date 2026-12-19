/-
Module: Proofs — runs and products

Basic facts about the definitions in `Spec.Definitions`.
-/

import Buechi.Spec.Definitions

namespace Buechi

/-- Choose one run of a complete automaton over a word, together with the
fact that it stays in the states of the completeness witness. -/
noncomputable def completeRunIn (automaton : Automaton Letter State)
    (hInitial : HasInitial automaton) (hComplete : Complete automaton)
    (word : Path Letter) : Nat → {state // Classical.choose hComplete state}
  | 0 =>
    ⟨Classical.choose hInitial,
      (Classical.choose_spec hComplete).1 _ (Classical.choose_spec hInitial)⟩
  | n + 1 =>
    let current := completeRunIn automaton hInitial hComplete word n
    let hNext := (Classical.choose_spec hComplete).2 current.1 current.2 (word n)
    ⟨Classical.choose hNext, (Classical.choose_spec hNext).1⟩

/-- One run of a complete automaton over a word. -/
noncomputable def completeRun (automaton : Automaton Letter State)
    (hInitial : HasInitial automaton) (hComplete : Complete automaton)
    (word : Path Letter) : Path State :=
  fun n => (completeRunIn automaton hInitial hComplete word n).1

/-- The chosen run starts in an initial state. -/
theorem completeRun_initial (automaton : Automaton Letter State)
    (hInitial : HasInitial automaton) (hComplete : Complete automaton)
    (word : Path Letter) :
    automaton.init (completeRun automaton hInitial hComplete word 0) := by
  exact Classical.choose_spec hInitial

/-- Every step of the chosen run is an automaton transition. -/
theorem completeRun_step (automaton : Automaton Letter State)
    (hInitial : HasInitial automaton) (hComplete : Complete automaton)
    (word : Path Letter) (n : Nat) :
    automaton.step
      (completeRun automaton hInitial hComplete word n)
      (word n)
      (completeRun automaton hInitial hComplete word (n + 1)) := by
  let current := completeRunIn automaton hInitial hComplete word n
  exact (Classical.choose_spec
    ((Classical.choose_spec hComplete).2 current.1 current.2 (word n))).2

/-- Completeness and an initial state let every infinite word lift to a run. -/
theorem complete_has_run (automaton : Automaton Letter State)
    (hInitial : HasInitial automaton) (hComplete : Complete automaton)
    (word : Path Letter) :
    IsRun automaton word (completeRun automaton hInitial hComplete word) :=
  ⟨completeRun_initial automaton hInitial hComplete word,
    completeRun_step automaton hInitial hComplete word⟩

/-- Product paths are exactly system paths paired with automaton runs. -/
theorem isPath_product_iff
    (system : TransitionSystem S) (automaton : Automaton S Q)
    (path : Path (S × Q)) :
    IsPath (product system automaton) path ↔
      IsPath system (systemPath path) ∧
        IsRun automaton (systemPath path) (automatonRun path) := by
  constructor
  · rintro ⟨⟨hSystemInit, hAutomatonInit⟩, hStep⟩
    exact ⟨
      ⟨hSystemInit, fun n => (hStep n).1⟩,
      ⟨hAutomatonInit, fun n => (hStep n).2⟩⟩
  · rintro ⟨⟨hSystemInit, hSystemStep⟩, ⟨hAutomatonInit, hAutomatonStep⟩⟩
    exact ⟨
      ⟨hSystemInit, hAutomatonInit⟩,
      fun n => ⟨hSystemStep n, hAutomatonStep n⟩⟩

/-- Pairing a path and a run produces a path through the product. -/
theorem isPath_pairPath
    (system : TransitionSystem S) (automaton : Automaton S Q)
    {word : Path S} {run : Path Q}
    (hWord : IsPath system word) (hRun : IsRun automaton word run) :
    IsPath (product system automaton) (pairPath word run) := by
  exact (isPath_product_iff system automaton (pairPath word run)).2 ⟨hWord, hRun⟩

/-- Negating infinitely-often is the path formula eventually-always-not. -/
theorem not_infinitelyOften_iff_eventuallyAlways_not (p : Nat → Prop) :
    ¬ InfinitelyOften p ↔ EventuallyAlways (fun n => ¬ p n) := by
  classical
  constructor
  · intro hNotInfinitely
    apply Classical.byContradiction
    intro hNotEventually
    apply hNotInfinitely
    intro n
    apply Classical.byContradiction
    intro hNoWitness
    apply hNotEventually
    refine ⟨n, ?_⟩
    intro m hnm hpm
    exact hNoWitness ⟨m, hnm, hpm⟩
  · rintro ⟨n, hAfter⟩ hInfinitely
    obtain ⟨m, hnm, hpm⟩ := hInfinitely n
    exact hAfter m hnm hpm

/-- A predicate that holds infinitely often continues to do so when it implies
a second predicate pointwise. -/
theorem infinitelyOften_mono {p q : Nat → Prop}
    (hp : InfinitelyOften p) (hImp : ∀ n, p n → q n) :
    InfinitelyOften q := by
  intro n
  obtain ⟨m, hnm, hpm⟩ := hp n
  exact ⟨m, hnm, hImp m hpm⟩

end Buechi
