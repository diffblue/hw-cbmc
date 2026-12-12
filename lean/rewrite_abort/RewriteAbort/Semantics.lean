/-
Module: Path semantics

Author: generated for diffblue/hw-cbmc, src/temporal-logic/rewrite_abort.cpp

Satisfaction of a property at a position on an infinite path.  This is the
semantics the Buechi construction in `src/temporal-logic/ltl_to_buechi.cpp`
targets, and the one `rewrite_abort` has to preserve.

**Infinite paths.**  A path is a total function `Nat → S`, so every position
has a successor.  That is what makes the weak and the strong form of a ranged
operator coincide, and it is an assumption, not a fact about the engine.
-/

import RewriteAbort.Syntax

namespace RewriteAbort

/-- An infinite path. -/
abbrev Path (S : Type) := Nat → S

variable {S : Type}

/-- `inRange lo extra k` : the offset `k` is inside the window that starts at
`lo` and has length `extra`, i.e. the SVA range `[lo:lo+extra]`, with
`extra = none` for `[lo:$]`.  The window always contains `lo`, see
`inRange_lo`. -/
def inRange (lo : Nat) (extra : Option Nat) (k : Nat) : Prop :=
  lo ≤ k ∧ ∀ e, extra = some e → k ≤ lo + e

/-- The window is never empty: its first offset is in it. -/
theorem inRange_lo (lo : Nat) (extra : Option Nat) : inRange lo extra lo :=
  ⟨Nat.le_refl lo, fun _ _ => Nat.le_add_right lo _⟩

/-- `sat π φ i` : the path `π` satisfies `φ` from position `i` onwards. -/
def sat (π : Path S) : Formula S → Nat → Prop
  | .atom p, i => p (π i)
  | .and φ ψ, i => sat π φ i ∧ sat π ψ i
  | .or φ ψ, i => sat π φ i ∨ sat π ψ i
  | .X φ, i => sat π φ (i + 1)
  | .F φ, i => ∃ k, i ≤ k ∧ sat π φ k
  | .G φ, i => ∀ k, i ≤ k → sat π φ k
  -- Strong until: `ψ` holds eventually, and `φ` holds strictly before it.
  | .U φ ψ, i => ∃ k, i ≤ k ∧ sat π ψ k ∧ ∀ j, i ≤ j → j < k → sat π φ j
  -- Weak release, the dual of `U`: `ψ` holds at every position, unless `φ`
  -- has held strictly before it.
  | .R φ ψ, i => ∀ k, i ≤ k → sat π ψ k ∨ ∃ j, i ≤ j ∧ j < k ∧ sat π φ j
  -- Weak until: strong until, or `φ` forever.
  | .W φ ψ, i =>
      (∃ k, i ≤ k ∧ sat π ψ k ∧ ∀ j, i ≤ j → j < k → sat π φ j) ∨
      (∀ k, i ≤ k → sat π φ k)
  -- Strong release, the dual of `W`: `φ` releases, and `ψ` holds up to and
  -- including the release.
  | .M φ ψ, i => ∃ k, i ≤ k ∧ sat π φ k ∧ ∀ j, i ≤ j → j ≤ k → sat π ψ j
  | .rangedG lo e φ, i => ∀ k, inRange lo e k → sat π φ (i + k)
  | .rangedF lo e φ, i => ∃ k, inRange lo e k ∧ sat π φ (i + k)

/-- Two properties are equivalent when they are satisfied by the same paths at
the same positions. -/
def Equiv (φ ψ : Formula S) : Prop :=
  ∀ (π : Path S) (i : Nat), sat π φ i ↔ sat π ψ i

/-! ## Classical helpers

Lean core has no `push_neg` and no `Nat.find`, and the arguments below need
both a least witness and the usual de Morgan steps on bounded quantifiers. -/

/-- If `p` holds somewhere then it has a least witness. -/
theorem exists_least (p : Nat → Prop) (n : Nat) (hn : p n) :
    ∃ m, p m ∧ ∀ k, k < m → ¬ p k := by
  by_cases h : ∃ k, k < n ∧ p k
  · obtain ⟨k, hkn, hk⟩ := h
    exact exists_least p k hk
  · exact ⟨n, hn, fun k hkn hk => h ⟨k, hkn, hk⟩⟩
termination_by n
decreasing_by exact hkn

/-- The negation of an implication. -/
theorem not_imp {a b : Prop} (h : ¬ (a → b)) : a ∧ ¬ b :=
  ⟨Classical.byContradiction fun ha => h fun ha' => absurd ha' ha,
    fun hb => h fun _ => hb⟩

/-- De Morgan on `∀ k ≥ i`. -/
theorem not_forall_ge {i : Nat} {q : Nat → Prop} (h : ¬ ∀ k, i ≤ k → q k) :
    ∃ k, i ≤ k ∧ ¬ q k := by
  obtain ⟨k, hk⟩ := Classical.not_forall.mp h
  exact ⟨k, (not_imp hk).1, (not_imp hk).2⟩

/-- De Morgan on `∀ j, i ≤ j → j < m`. -/
theorem not_forall_lt {i m : Nat} {q : Nat → Prop}
    (h : ¬ ∀ j, i ≤ j → j < m → q j) : ∃ j, i ≤ j ∧ j < m ∧ ¬ q j := by
  obtain ⟨j, hj⟩ := Classical.not_forall.mp h
  obtain ⟨hij, hj⟩ := not_imp hj
  obtain ⟨hjm, hq⟩ := not_imp hj
  exact ⟨j, hij, hjm, hq⟩

/-- De Morgan on `∀ j, i ≤ j → j ≤ m`. -/
theorem not_forall_le {i m : Nat} {q : Nat → Prop}
    (h : ¬ ∀ j, i ≤ j → j ≤ m → q j) : ∃ j, i ≤ j ∧ j ≤ m ∧ ¬ q j := by
  obtain ⟨j, hj⟩ := Classical.not_forall.mp h
  obtain ⟨hij, hj⟩ := not_imp hj
  obtain ⟨hjm, hq⟩ := not_imp hj
  exact ⟨j, hij, hjm, hq⟩

/-- De Morgan on an `inRange` quantifier. -/
theorem not_forall_inRange {lo : Nat} {extra : Option Nat} {q : Nat → Prop}
    (h : ¬ ∀ k, inRange lo extra k → q k) : ∃ k, inRange lo extra k ∧ ¬ q k := by
  obtain ⟨k, hk⟩ := Classical.not_forall.mp h
  exact ⟨k, (not_imp hk).1, (not_imp hk).2⟩

end RewriteAbort
