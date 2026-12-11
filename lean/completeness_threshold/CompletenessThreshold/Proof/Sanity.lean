/-
Module: Proof, the theorems are not vacuous

* `ct` computes the expected thresholds on examples.
* The recurrence diameter cannot be lowered: a 2-bit counter has the
  recurrence diameter 3, a property of the form `G p` is violated only after 3
  transitions, and bounded model checking with bound 2 does not see it.
* A dead end makes a property vacuously true, not refuted: this is the meaning
  of an infinite counterexample, and `engine_sound` needs no hypothesis on
  dead ends.
-/

import CompletenessThreshold.Proof.Engine

namespace CompletenessThreshold
namespace Sanity

/-! ### Thresholds -/

section examples
variable (p q : Unit → Prop)

example : ct (some 255) (.X (.X (.G (.state p)))) = some 257 := by
  simp [ct, Formula.isState]

example : ct none (.G (.state p)) = none := by
  simp [ct, Formula.isState]

example : ct (some 3) (.G (.X (.state p))) = none := by
  simp [ct, Formula.isState]

example : ct (some 3) (.sAlways 0 5 (.F (.state p))) = some 8 := by
  simp [ct, Formula.isState]

example : ct none (.rangedAlways 1 4 (.state p)) = some 4 := by
  simp [ct, Formula.isState]

example : ct none (.rangedAlways 1 4 (.X (.state p))) = none := by
  simp [ct, Formula.isState]

/-- `a ##2 b ##1 c` spans three transitions. -/
example :
    ct none (.seqProp (.delay (.delay (.atom p) 2 (.atom q)) 1 (.atom p))) =
      some 3 := by
  simp [ct, ctSeq]

example : ct none (.seqProp (.other fun _ => True) : Formula Unit) = none := by
  simp [ct, ctSeq]

end examples

example : recurrenceDiameter 2 = some 3 := by decide
example : recurrenceDiameter 9 = none := by decide

/-! ### The recurrence diameter is tight -/

/-- A 2-bit counter from 0, with the constraint `v` on every timeframe. -/
def counter (v : Fin 4 × Unit → Prop) : System (Fin 4) Unit :=
  { init := fun s => s = 0
    valid := v
    trans := fun a s' => s' = a.1 + 1 }

theorem counter_bound : StateBound (Fin 4) (2 ^ 2) :=
  ⟨Fin.val, fun _ _ h => Fin.ext h, fun s => s.isLt⟩

theorem counter_state {v : Fin 4 × Unit → Prop} {π : Word (Fin 4 × Unit)}
    (hπ : IsPath (counter v) π) : ∀ u, (π u).1.val = u % 4 := by
  intro u
  induction u with
  | zero =>
    have := hπ.init
    simp only [counter] at this
    simp [this]
  | succ u ih =>
    have := hπ.trans u
    simp only [counter] at this
    rw [this, Fin.val_add, ih]
    simp [Nat.add_mod]

/-- The counter violates `G (s ≠ 3)` after exactly 3 transitions. -/
def notThree : Fin 4 × Unit → Prop := fun a => a.1 ≠ 3

theorem counter_path : IsPath (counter fun _ => True)
    (fun u => (⟨u % 4, Nat.mod_lt _ (by decide)⟩, ())) := by
  refine ⟨?_, fun _ => trivial, fun u => ?_⟩
  · simp only [counter]
    exact Fin.ext (by simp)
  · simp only [counter]
    apply Fin.ext
    simp [Fin.val_add, Nat.add_mod]

theorem counter_threshold_tight :
    HasCounterexample (counter fun _ => True)
        (Formula.G (.state notThree)).holds ∧
      ¬ Refutable (counter fun _ => True) 2
        (Formula.G (.state notThree)).holds ∧
      Refutable (counter fun _ => True) 3
        (Formula.G (.state notThree)).holds := by
  have hrd := recurrenceDiameter_isBound counter_bound
  have hct : ct (recurrenceDiameter 2) (Formula.G (.state notThree)) = some 3 := by
    simp [ct, Formula.isState, recurrenceDiameter]
  have hex : HasCounterexample (counter fun _ => True)
      (Formula.G (.state notThree)).holds := by
    refine ⟨_, counter_path, fun h => ?_⟩
    have := h 3
    exact this (by decide)
  refine ⟨hex, ?_, (ct_exact hrd hct (Nat.le_refl 3) _).2 hex⟩
  rintro (⟨π, hπ, hw⟩ | ⟨π, l, p, hπ, hq, hp, hl, hper⟩)
  · -- the first three letters of any path satisfy `G (s ≠ 3)`
    refine hw (fun u => if u ≤ 2 then π u else π 0) (fun t ht => by simp [ht]) ?_
    intro t
    show (if t ≤ 2 then π t else π 0).1 ≠ 3
    by_cases ht : t ≤ 2
    · simp only [ht, ite_true]
      intro h3
      have := counter_state hπ t
      rw [h3] at this
      have h5 : (3 : Nat) = t % 4 := this
      omega
    · simp only [ht, ite_false]
      intro h3
      have := counter_state hπ 0
      rw [h3] at this
      have h5 : (3 : Nat) = 0 % 4 := this
      omega
  · -- a loop of at most 3 letters needs a state to repeat
    have h1 := hper l (Nat.le_refl l)
    have h2 := counter_state hπ (l + p)
    have h3 := counter_state hπ l
    rw [h1] at h2
    omega

/-! ### Dead ends -/

/-- The counter with the constraint `s ≠ 3` on every timeframe: state 3 is
reachable only as a dead end. -/
def deadEnd : System (Fin 4) Unit := counter fun a => a.1 ≠ 3

/-- No infinite path exists, so every property holds on all of them, and the
engine's verdict PROVED is the verdict for the infinite-path semantics. -/
theorem deadEnd_no_path (π : Word (Fin 4 × Unit)) : ¬ IsPath deadEnd π := by
  intro hπ
  have h1 := hπ.valid 3
  have h2 := counter_state hπ 3
  exact h1 (Fin.ext (by rw [h2]; rfl))

theorem deadEnd_not_refutable (k : Nat) (Q : Word (Fin 4 × Unit) → Prop) :
    ¬ Refutable deadEnd k Q := by
  rintro (⟨π, hπ, _⟩ | ⟨π, _, _, hπ, _⟩) <;> exact deadEnd_no_path π hπ

end Sanity
end CompletenessThreshold
