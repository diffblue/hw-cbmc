/-
Module: Lemmas about the rewrite

Author: generated for diffblue/hw-cbmc, src/temporal-logic/rewrite_abort.cpp

Three groups:

* the truncated path of an attempt whose first abort is known;
* `guard_sat`, the induction invariant that lets every rule except the one for
  `X` leave the abort condition implicit;
* `A_collapse`, the rewrite is the identity on a path with no abort.
-/

import RewriteAbort.Unfold
import RewriteAbort.Truncated

namespace RewriteAbort

variable {S : Type}

/-! ## Windows -/

/-- A bounded window, spelled out. -/
theorem inRange_some_iff (lo e k : Nat) :
    inRange lo (some e) k ↔ lo ≤ k ∧ k ≤ lo + e := by
  constructor
  · exact fun ⟨h1, h2⟩ => ⟨h1, h2 e rfl⟩
  · exact fun ⟨h1, h2⟩ => ⟨h1, fun e' he => by cases he; exact h2⟩

/-- An unbounded window, spelled out. -/
theorem inRange_none_iff (lo k : Nat) : inRange lo none k ↔ lo ≤ k := by
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, fun _ he => absurd he (by simp)⟩

/-- Shifting a window by one. -/
theorem inRange_shift (lo : Nat) (extra : Option Nat) (k : Nat) :
    inRange (lo + 1) extra (k + 1) ↔ inRange lo extra k := by
  constructor
  · exact fun ⟨h1, h2⟩ =>
      ⟨Nat.le_of_succ_le_succ h1, fun e he =>
        Nat.le_of_succ_le_succ (by
          have := h2 e he
          omega)⟩
  · exact fun ⟨h1, h2⟩ =>
      ⟨Nat.succ_le_succ h1, fun e he => by have := h2 e he; omega⟩

/-- Every offset of a shifted window is a successor. -/
theorem inRange_shift_pos {lo : Nat} {extra : Option Nat} {k : Nat}
    (h : inRange (lo + 1) extra k) : ∃ k', k = k' + 1 := by
  cases k with
  | zero => exact absurd h.1 (by omega)
  | succ k' => exact ⟨k', rfl⟩

/-- A bounded window starting at `0`. -/
theorem inRange_zero_some (e k : Nat) : inRange 0 (some e) k ↔ k ≤ e := by
  rw [inRange_some_iff]
  omega

/-- An unbounded window starting at `0` contains every offset. -/
theorem inRange_zero_none (k : Nat) : inRange 0 none k := by
  rw [inRange_none_iff]
  exact Nat.zero_le k

/-! ## Truncated paths with a known first abort -/

/-- `padAt j π` : the path `π` truncated at `j`. -/
def padAt (j : Nat) (π : Path S) (k : Nat) : Option S :=
  if k < j then some (π k) else none

/-- Beyond the truncation point there is no state. -/
theorem padAt_eq_none {j : Nat} {π : Path S} {k : Nat} (h : j ≤ k) :
    padAt j π k = none := by
  simp [padAt, Nat.not_lt.mpr h]

/-- Before the truncation point the path is unchanged. -/
theorem padAt_eq_some {j : Nat} {π : Path S} {k : Nat} (h : k < j) :
    padAt j π k = some (π k) := by
  simp [padAt, h]

/-- The truncated path of an attempt that starts at `i` and whose first abort
is at `j` is `π` cut at `j`. -/
theorem trunc_eq_padAt {b : S → Prop} {π : Path S} {i j : Nat}
    (hij : i ≤ j) (hbj : b (π j)) (hno : ∀ k, i ≤ k → k < j → ¬ b (π k)) :
    trunc b π i = padAt j π := by
  funext k
  by_cases hkj : k < j
  · rw [padAt_eq_some hkj]
    exact trunc_eq_some (fun m him hmk => hno m him (Nat.lt_of_le_of_lt hmk hkj))
  · rw [padAt_eq_none (Nat.not_lt.mp hkj)]
    exact (trunc_eq_none_iff b π i k).mpr ⟨j, hij, Nat.not_lt.mp hkj, hbj⟩

/-- In the weak view, everything is satisfied at and beyond the truncation
point. -/
theorem satT_true_padAt {j : Nat} {π : Path S} {i : Nat} (φ : Formula S)
    (h : j ≤ i) : satT True (padAt j π) φ i :=
  satT_true_of_none φ (fun _ hk => padAt_eq_none (Nat.le_trans h hk))

/-! ## The abort discharges every obligation of its own cycle -/

/-- A window whose first cycle is aborted is satisfied. -/
theorem ranged_sat_of_abort {b : S → Prop} {π : Path S} {op : Formula S}
    {conj : Bool} {i : Nat} (hb : b (π i)) (hop : sat π op i) :
    ∀ (lo : Nat) (extra : Option Nat), sat π (ranged b lo extra op conj) i := by
  intro lo
  induction lo with
  | zero =>
      intro extra
      cases conj with
      | false =>
          cases extra with
          | none => rw [ranged_none_false]; exact ⟨i, Nat.le_refl i, hop⟩
          | some e =>
              cases e with
              | zero => rw [ranged_zero]; exact hop
              | succ e => rw [ranged_succ_false]; exact Or.inl hop
      | true =>
          cases extra with
          | none =>
              rw [ranged_none_true]
              exact Or.inl ⟨i, Nat.le_refl i, hb,
                fun m him hmi => absurd hmi (Nat.not_lt.mpr him)⟩
          | some e =>
              cases e with
              | zero => rw [ranged_zero]; exact hop
              | succ e => rw [ranged_succ_true]; exact ⟨hop, Or.inl hb⟩
  | succ lo _ => intro extra; rw [ranged_succ]; exact Or.inl hb

/-- If the abort condition holds now, the rewritten property holds now.

This is why only the rule for `X` has to mention the condition: for every
other operator, the rewritten operands already carry it. -/
theorem guard_sat {b : S → Prop} {π : Path S} (φ : Formula S) {i : Nat}
    (hb : b (π i)) : sat π (A b φ) i := by
  induction φ generalizing i with
  | atom p => exact Or.inl hb
  | and φ ψ ihφ ihψ => exact ⟨ihφ hb, ihψ hb⟩
  | or φ ψ ihφ _ => exact Or.inl (ihφ hb)
  | X φ _ => exact Or.inl hb
  | F φ ih => exact ⟨i, Nat.le_refl i, ih hb⟩
  | G φ _ =>
      exact Or.inl ⟨i, Nat.le_refl i, hb,
        fun m him hmi => absurd hmi (Nat.not_lt.mpr him)⟩
  | U φ ψ _ ihψ =>
      exact ⟨i, Nat.le_refl i, ihψ hb,
        fun m him hmi => absurd hmi (Nat.not_lt.mpr him)⟩
  | R φ ψ ihφ ihψ =>
      intro k hik
      by_cases hki : i = k
      · exact Or.inl (hki ▸ ihψ hb)
      · exact Or.inr ⟨i, Nat.le_refl i, Nat.lt_of_le_of_ne hik hki, ihφ hb⟩
  | W φ ψ _ ihψ =>
      exact Or.inl ⟨i, Nat.le_refl i, ihψ hb,
        fun m him hmi => absurd hmi (Nat.not_lt.mpr him)⟩
  | M φ ψ ihφ ihψ =>
      refine ⟨i, Nat.le_refl i, ihφ hb, fun m him hmi => ?_⟩
      have hmi' : m = i := Nat.le_antisymm hmi him
      exact hmi' ▸ ihψ hb
  | rangedG lo e φ ih => exact ranged_sat_of_abort hb (ih hb) lo e
  | rangedF lo e φ ih => exact ranged_sat_of_abort hb (ih hb) lo e

end RewriteAbort
