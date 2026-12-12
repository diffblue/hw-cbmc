/-
Module: Truncated paths and the two views

Author: generated for diffblue/hw-cbmc, src/temporal-logic/rewrite_abort.cpp

This is the *specification* side of the abort operators, and it is deliberately
written without reference to the rewrite it is used to judge.

1800-2017 F.5.3 evaluates an aborted attempt on the path **truncated** at the
cycle in which the abort condition holds, and takes one of two views of the
truncated tail: the *weak* view, in which every obligation that falls into the
tail is discharged, and the *strong* view, in which none is.  `accept_on` takes
the weak view and `reject_on` the strong one (F.5.3.1).

Both views are instances of one definition: a truncated path is a
`Nat → Option S` whose tail is `none`, and `satT top` reads `none` as the state
that satisfies every atom when `top` holds, and no atom when it does not.  The
temporal clauses are literally those of `sat`; only the atom clause differs.
That is what makes this a specification rather than a second copy of the
rewrite, which instead introduces the abort condition at every operator.
-/

import RewriteAbort.Semantics

attribute [local instance] Classical.propDecidable

namespace RewriteAbort

variable {S : Type}

/-- `satT top ρ φ i` : satisfaction of `φ` at position `i` of the possibly
truncated path `ρ`.  A position outside the path, `none`, satisfies an atom
exactly when `top` holds: `satT True` is the weak view and `satT False` the
strong view of 1800-2017 F.5.3. -/
def satT (top : Prop) (ρ : Nat → Option S) : Formula S → Nat → Prop
  | .atom p, i => match ρ i with
      | none => top
      | some s => p s
  | .and φ ψ, i => satT top ρ φ i ∧ satT top ρ ψ i
  | .or φ ψ, i => satT top ρ φ i ∨ satT top ρ ψ i
  | .X φ, i => satT top ρ φ (i + 1)
  | .F φ, i => ∃ k, i ≤ k ∧ satT top ρ φ k
  | .G φ, i => ∀ k, i ≤ k → satT top ρ φ k
  | .U φ ψ, i =>
      ∃ k, i ≤ k ∧ satT top ρ ψ k ∧ ∀ j, i ≤ j → j < k → satT top ρ φ j
  | .R φ ψ, i =>
      ∀ k, i ≤ k → satT top ρ ψ k ∨ ∃ j, i ≤ j ∧ j < k ∧ satT top ρ φ j
  | .W φ ψ, i =>
      (∃ k, i ≤ k ∧ satT top ρ ψ k ∧ ∀ j, i ≤ j → j < k → satT top ρ φ j) ∨
      (∀ k, i ≤ k → satT top ρ φ k)
  | .M φ ψ, i =>
      ∃ k, i ≤ k ∧ satT top ρ φ k ∧ ∀ j, i ≤ j → j ≤ k → satT top ρ ψ j
  | .rangedG lo e φ, i => ∀ k, inRange lo e k → satT top ρ φ (i + k)
  | .rangedF lo e φ, i => ∃ k, inRange lo e k ∧ satT top ρ φ (i + k)

/-- `trunc b π i` : the path `π` as seen by an attempt that started at `i` and
is truncated at the first cycle at or after `i` in which the abort condition
`b` holds.  A position is outside the path once an abort has happened at or
before it; note that the abort cycle itself is outside, because 1800-2017
16.12.11 checks the condition at every cycle of the evaluation, the last one
included. -/
noncomputable def trunc (b : S → Prop) (π : Path S) (i : Nat) (k : Nat) : Option S :=
  if ∃ j, i ≤ j ∧ j ≤ k ∧ b (π j) then none else some (π k)

/-! ## Elementary facts about `trunc` -/

/-- A position is outside the truncated path exactly when an abort has
happened at or before it. -/
theorem trunc_eq_none_iff (b : S → Prop) (π : Path S) (i k : Nat) :
    trunc b π i k = none ↔ ∃ j, i ≤ j ∧ j ≤ k ∧ b (π j) := by
  unfold trunc
  by_cases h : ∃ j, i ≤ j ∧ j ≤ k ∧ b (π j) <;> simp [h]

/-- Once a position is outside the truncated path, so is every later one. -/
theorem trunc_eq_none_mono {b : S → Prop} {π : Path S} {i k l : Nat}
    (hkl : k ≤ l) (h : trunc b π i k = none) : trunc b π i l = none := by
  rw [trunc_eq_none_iff] at h ⊢
  obtain ⟨j, hij, hjk, hb⟩ := h
  exact ⟨j, hij, Nat.le_trans hjk hkl, hb⟩

/-- The abort cycle itself is outside the truncated path. -/
theorem trunc_eq_none_of_abort {b : S → Prop} {π : Path S} {i k : Nat}
    (hik : i ≤ k) (hb : b (π k)) : trunc b π i k = none := by
  rw [trunc_eq_none_iff]
  exact ⟨k, hik, Nat.le_refl k, hb⟩

/-- If no abort has happened at or before `k`, the truncated path still shows
the state of `π`. -/
theorem trunc_eq_some {b : S → Prop} {π : Path S} {i k : Nat}
    (h : ∀ j, i ≤ j → j ≤ k → ¬ b (π j)) : trunc b π i k = some (π k) := by
  unfold trunc
  have : ¬ ∃ j, i ≤ j ∧ j ≤ k ∧ b (π j) := by
    intro ⟨j, hij, hjk, hb⟩
    exact h j hij hjk hb
  simp [this]

/-! ## The untruncated path

An attempt that is never aborted is evaluated by the ordinary semantics, in
either view. -/

/-- On a path with no position outside it, `satT` is `sat`. -/
theorem satT_of_total (top : Prop) (π : Path S) (φ : Formula S) (i : Nat) :
    satT top (fun k => some (π k)) φ i ↔ sat π φ i := by
  induction φ generalizing i with
  | atom p => exact Iff.rfl
  | and φ ψ ihφ ihψ => simp only [satT, sat, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [satT, sat, ihφ, ihψ]
  | X φ ih => simp only [satT, sat, ih]
  | F φ ih => simp only [satT, sat, ih]
  | G φ ih => simp only [satT, sat, ih]
  | U φ ψ ihφ ihψ => simp only [satT, sat, ihφ, ihψ]
  | R φ ψ ihφ ihψ => simp only [satT, sat, ihφ, ihψ]
  | W φ ψ ihφ ihψ => simp only [satT, sat, ihφ, ihψ]
  | M φ ψ ihφ ihψ => simp only [satT, sat, ihφ, ihψ]
  | rangedG lo e φ ih => simp only [satT, sat, ih]
  | rangedF lo e φ ih => simp only [satT, sat, ih]

/-! ## A fully truncated tail

The weak view discharges every obligation that falls outside the path; the
strong view discharges none. -/

/-- The weak view of a position whose whole future is outside the path. -/
theorem satT_true_of_none {ρ : Nat → Option S} {i : Nat} (φ : Formula S)
    (h : ∀ k, i ≤ k → ρ k = none) : satT True ρ φ i := by
  induction φ generalizing i with
  | atom p => simp only [satT, h i (Nat.le_refl i)]
  | and φ ψ ihφ ihψ => exact ⟨ihφ h, ihψ h⟩
  | or φ ψ ihφ ihψ => exact Or.inl (ihφ h)
  | X φ ih => exact ih (fun k hk => h k (Nat.le_trans (Nat.le_succ i) hk))
  | F φ ih => exact ⟨i, Nat.le_refl i, ih h⟩
  | G φ ih => exact fun k hik => ih (fun l hl => h l (Nat.le_trans hik hl))
  | U φ ψ ihφ ihψ =>
      exact ⟨i, Nat.le_refl i, ihψ h, fun j hij hji => absurd hji (Nat.not_lt.mpr hij)⟩
  | R φ ψ ihφ ihψ =>
      exact fun k hik => Or.inl (ihψ (fun l hl => h l (Nat.le_trans hik hl)))
  | W φ ψ ihφ ihψ =>
      exact Or.inl ⟨i, Nat.le_refl i, ihψ h,
        fun j hij hji => absurd hji (Nat.not_lt.mpr hij)⟩
  | M φ ψ ihφ ihψ =>
      refine ⟨i, Nat.le_refl i, ihφ h, fun j hij hji => ?_⟩
      have : j = i := Nat.le_antisymm hji hij
      exact this ▸ ihψ h
  | rangedG lo e φ ih =>
      exact fun k _ => ih (fun l hl => h l (Nat.le_trans (Nat.le_add_right i k) hl))
  | rangedF lo e φ ih =>
      exact ⟨lo, inRange_lo lo e,
        ih (fun l hl => h l (Nat.le_trans (Nat.le_add_right i lo) hl))⟩

end RewriteAbort
