/-
Module: Proofs — the engine on `F G p`

Correctness of `check_FGp_conjunction` and of `check_property` for a property
that `is_FGp_conjunction` accepts, in the same form as the CTL theorems of
`Proof.Engine`: no assumption on the transition relation, and the engine
either fails or is right.

The `F G p` conjuncts are decided exactly, with or without dead ends
(`FGsym_eq_satAFG`).  Only the CTL conjuncts can make the engine fail, via
`needs_left_total`.
-/

import BddEngine.Proof.FairEG
import BddEngine.Proof.Engine
import BddEngine.Proof.Netlist

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type} {A : Type}

/-- What `is_FGp` requires of the operand of `F G`: a state predicate. -/
def FGItem.WellFormed : FGItem A → Prop
  | .fg p => temporalFree p = true
  | .ctl _ => True

/-! ### `bdd_enginet::check_states` -/

section CheckStates

variable (initial constraints : List (StateSet S))

/-- `check_states` reports `proved` exactly when every constrained initial
state is in `f`. -/
theorem checkStates_proved_iff (F : StateSet S) :
    checkStates initial constraints F = Verdict.proved ↔
      ∀ s, StateSet.allOf (initial ++ constraints) s → F s := by
  unfold checkStates
  by_cases hempty : conjunction (F.compl :: (initial ++ constraints)) = StateSet.empty
  · rw [ite_yes hempty]
    refine ⟨fun _ s hI => ?_, fun _ => rfl⟩
    exact Classical.byContradiction fun hn =>
      StateSet.eq_empty_iff.1 hempty s ((conjunction_cons_iff _ _ s).2 ⟨hn, hI⟩)
  · rw [ite_no hempty]
    constructor
    · intro h
      cases h
    · intro hall
      exfalso
      refine hempty (StateSet.eq_empty_iff.2 fun s hs => ?_)
      obtain ⟨hne, hI⟩ := (conjunction_cons_iff _ _ s).1 hs
      exact hne (hall s hI)

theorem checkStates_refuted_iff (F : StateSet S) :
    checkStates initial constraints F = Verdict.refuted ↔
      checkStates initial constraints F ≠ Verdict.proved := by
  unfold checkStates
  by_cases hempty : conjunction (F.compl :: (initial ++ constraints)) = StateSet.empty
  · rw [ite_yes hempty]
    exact ⟨fun h => (by cases h), fun h => absurd rfl h⟩
  · rw [ite_no hempty]
    exact ⟨fun _ h => (by cases h), fun _ => rfl⟩

theorem checkStates_ne_failure (F : StateSet S) :
    checkStates initial constraints F ≠ Verdict.failure := by
  unfold checkStates
  by_cases hempty : conjunction (F.compl :: (initial ++ constraints)) = StateSet.empty
  · rw [ite_yes hempty]; intro h; cases h
  · rw [ite_no hempty]; intro h; cases h

end CheckStates

/-- `check_CTL` is `check_states` of the BDD of the formula. -/
theorem checkCTL_eq_checkStates [Enumerated S] (R : S → S → Prop) (L : A → StateSet S)
    (initial constraints : List (StateSet S)) (φ : Formula A) :
    checkCTL R L initial constraints φ = checkStates initial constraints (eval R L φ) :=
  rfl

/-! ### The whole engine on an `F G p` conjunction -/

section Engine

variable [Enumerated S] (R : S → S → Prop) (L : A → StateSet S)
  (initial constraints : List (StateSet S)) (valid : StateSet S)
  (items : List (FGItem A))

/-- `FGp` agrees with the semantics of `F G p` for a state predicate `p`. -/
theorem evalItem_fg (p : Formula A) (hp : temporalFree p = true) :
    evalItem R L (.fg p) = (FGItem.fg p).sat R L := by
  show FGsym R (eval R L p) = satAFG R (sat R L p)
  rw [eval_eq_sat_of_needsRec R L p (needsRec_of_temporalFree p hp), FGsym_eq_satAFG]

/-- **The engine fails exactly when it has to**: a CTL conjunct needs
left-totality and a dead end is reachable from a constrained initial state. -/
theorem engineFG_failure_iff :
    engineFG R L initial constraints valid items = Verdict.failure ↔
      needsLeftTotalItems items = true ∧
        DeadEndReachable R valid (StateSet.allOf (initial ++ constraints)) := by
  rw [← deadEndReachableCode_iff, engineFG]
  by_cases hc : needsLeftTotalItems items = true ∧
      deadEndReachableCode R valid initial constraints
  · rw [ite_yes hc]
    exact ⟨fun _ => hc, fun _ => rfl⟩
  · rw [ite_no hc]
    exact ⟨fun h => absurd h (checkStates_ne_failure _ _ _), fun h => absurd h hc⟩

theorem engineFG_eq_checkStates
    (hv : engineFG R L initial constraints valid items ≠ Verdict.failure) :
    engineFG R L initial constraints valid items =
      checkStates initial constraints (evalItems R L items) := by
  have hc : ¬ (needsLeftTotalItems items = true ∧
      deadEndReachableCode R valid initial constraints) :=
    fun hc => hv (by rw [engineFG, ite_yes hc])
  rw [engineFG, ite_no hc]

/-- Unless the engine fails, every conjunct's BDD agrees with its semantics
on the constrained initial states. -/
theorem engineFG_agree
    (hvalid : ∀ s, StateSet.allOf (initial ++ constraints) s → valid s)
    (hsucc : ∀ s s', R s s' → valid s')
    (hok : ∀ it ∈ items, it.WellFormed)
    (hv : engineFG R L initial constraints valid items ≠ Verdict.failure) :
    ∀ s, StateSet.allOf (initial ++ constraints) s →
      ∀ it ∈ items, (evalItem R L it s ↔ it.sat R L s) := by
  intro s hI it hit
  cases it with
  | fg p =>
    rw [evalItem_fg R L p (hok _ hit)]
  | ctl f =>
    show eval R L f s ↔ sat R L f s
    cases hn : needsRec f with
    | false => rw [eval_eq_sat_of_needsRec R L f hn]
    | true =>
      have hno : ¬ DeadEndReachable R valid (StateSet.allOf (initial ++ constraints)) :=
        fun hd => hv ((engineFG_failure_iff R L initial constraints valid items).2
          ⟨by
            simp only [needsLeftTotalItems, List.any_eq_true]
            exact ⟨_, hit, hn⟩, hd⟩)
      exact eval_iff_sat_on R L (forwardClosed_reachable R _)
        (leftTotalOn_reachable R valid _ hvalid hsucc hno) f s (Reachable.init hI)

/-- **Soundness and completeness of `proved`** for `F G p`, and conjunctions
of `F G p` with CTL: if the engine does not fail, it reports `proved`
exactly when every conjunct holds in every constrained initial state. -/
theorem engineFG_proved_iff
    (hvalid : ∀ s, StateSet.allOf (initial ++ constraints) s → valid s)
    (hsucc : ∀ s s', R s s' → valid s')
    (hok : ∀ it ∈ items, it.WellFormed)
    (hv : engineFG R L initial constraints valid items ≠ Verdict.failure) :
    engineFG R L initial constraints valid items = Verdict.proved ↔
      HoldsFG R L (StateSet.allOf (initial ++ constraints)) items := by
  have hagree := engineFG_agree R L initial constraints valid items hvalid hsucc hok hv
  rw [engineFG_eq_checkStates R L initial constraints valid items hv,
    checkStates_proved_iff]
  constructor
  · intro h s hI it hit
    have h1 : StateSet.allOf (items.map (evalItem R L)) s := by
      have := h s hI
      rwa [evalItems, conjunction_eq_allOf] at this
    exact (hagree s hI it hit).1 (h1 _ (List.mem_map_of_mem hit))
  · intro h s hI
    rw [evalItems, conjunction_eq_allOf]
    intro P hP
    obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hP
    exact (hagree s hI it hit).2 (h s hI it hit)

/-- **Soundness and completeness of `refuted`**, likewise. -/
theorem engineFG_refuted_iff
    (hvalid : ∀ s, StateSet.allOf (initial ++ constraints) s → valid s)
    (hsucc : ∀ s s', R s s' → valid s')
    (hok : ∀ it ∈ items, it.WellFormed)
    (hv : engineFG R L initial constraints valid items ≠ Verdict.failure) :
    engineFG R L initial constraints valid items = Verdict.refuted ↔
      ¬ HoldsFG R L (StateSet.allOf (initial ++ constraints)) items := by
  rw [← engineFG_proved_iff R L initial constraints valid items hvalid hsucc hok hv,
    engineFG_eq_checkStates R L initial constraints valid items hv]
  exact checkStates_refuted_iff initial constraints _

/-- If every conjunct is `F G p`, the engine never fails: such a property
needs no left-totality. -/
theorem engineFG_ne_failure_of_fg
    (hall : ∀ it ∈ items, ∃ p, it = FGItem.fg p ∧ temporalFree p = true) :
    engineFG R L initial constraints valid items ≠ Verdict.failure := by
  intro h
  obtain ⟨hl, _⟩ := (engineFG_failure_iff R L initial constraints valid items).1 h
  simp only [needsLeftTotalItems, List.any_eq_true] at hl
  obtain ⟨it, hit, hn⟩ := hl
  obtain ⟨p, rfl, hp⟩ := hall it hit
  rw [FGItem.formula, needsRec_of_temporalFree p hp] at hn
  cases hn

end Engine

/-! ### On a netlist -/

section NetlistEngine

variable [Enumerated S] (N : NetlistSystem S) (L : A → StateSet S)
  (initial constraints : List (StateSet S))
  (hC : ∀ s, StateSet.allOf constraints s → N.constraint s)
  (items : List (FGItem A))

include hC

/-- **The engine on a netlist**, `proved`, for `F G p`. -/
theorem netlist_engineFG_proved_iff (hok : ∀ it ∈ items, it.WellFormed)
    (hv : engineFG (netlistR N) L initial constraints (validCode N) items ≠
      Verdict.failure) :
    engineFG (netlistR N) L initial constraints (validCode N) items = Verdict.proved ↔
      HoldsFG (netlistR N) L (StateSet.allOf (initial ++ constraints)) items :=
  engineFG_proved_iff (netlistR N) L initial constraints (validCode N) items
    (validCode_init N initial constraints hC) (validCode_succ N) hok hv

/-- **The engine on a netlist**, `refuted`, for `F G p`. -/
theorem netlist_engineFG_refuted_iff (hok : ∀ it ∈ items, it.WellFormed)
    (hv : engineFG (netlistR N) L initial constraints (validCode N) items ≠
      Verdict.failure) :
    engineFG (netlistR N) L initial constraints (validCode N) items = Verdict.refuted ↔
      ¬ HoldsFG (netlistR N) L (StateSet.allOf (initial ++ constraints)) items :=
  engineFG_refuted_iff (netlistR N) L initial constraints (validCode N) items
    (validCode_init N initial constraints hC) (validCode_succ N) hok hv

end NetlistEngine

end BddEngine
