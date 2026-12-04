/-
Module: Path semantics

Author: generated for diffblue/hw-cbmc, src/temporal-logic/nnf.cpp

Satisfaction of a property at a position on an infinite path.  This is the
semantics the Buechi construction in `src/temporal-logic/ltl_to_buechi.cpp`
targets, and the one the rewrites in `nnf.cpp` have to preserve.

**Infinite paths.**  A path is a total function `Nat → S`, so every position
has a successor.  That is what makes the weak and the strong form of a ranged
operator coincide, and it is an assumption, not a fact about the engine: a
semantics over finite or truncated traces distinguishes them, and the BDD
engine's proof in `lean/bdd_engine` shows what goes wrong when a transition
relation has dead ends.
-/

import TemporalLogic.Spec.Syntax

namespace TemporalLogic

/-- An infinite path. -/
abbrev Path (S : Type) := Nat → S

variable {S : Type}

/-- `inRange lo hi k` : the offset `k` is inside the SVA range `[lo:hi]`,
where `hi = none` is `$`. -/
def inRange (lo : Nat) (hi : Option Nat) (k : Nat) : Prop :=
  lo ≤ k ∧ ∀ h, hi = some h → k ≤ h

/-- `sat π φ i` : the path `π` satisfies `φ` from position `i` onwards. -/
def sat (π : Path S) : Formula S → Nat → Prop
  | .atom p, i => p (π i)
  | .not φ, i => ¬ sat π φ i
  | .and φ ψ, i => sat π φ i ∧ sat π ψ i
  | .or φ ψ, i => sat π φ i ∨ sat π ψ i
  | .implies φ ψ, i => sat π φ i → sat π ψ i
  | .iff φ ψ, i => sat π φ i ↔ sat π ψ i
  | .ite c φ ψ, i => (sat π c i → sat π φ i) ∧ (¬ sat π c i → sat π ψ i)
  | .X φ, i => sat π φ (i + 1)
  | .F φ, i => ∃ k, i ≤ k ∧ sat π φ k
  | .G φ, i => ∀ k, i ≤ k → sat π φ k
  -- Strong until: `ψ` holds eventually, and `φ` holds strictly before it.
  | .U φ ψ, i => ∃ k, i ≤ k ∧ sat π ψ k ∧ ∀ j, i ≤ j → j < k → sat π φ j
  | .sUntil φ ψ, i => ∃ k, i ≤ k ∧ sat π ψ k ∧ ∀ j, i ≤ j → j < k → sat π φ j
  -- Weak release: `ψ` holds at every position, unless `φ` has held before.
  | .R φ ψ, i => ∀ k, i ≤ k → (sat π ψ k ∨ ∃ j, i ≤ j ∧ j < k ∧ sat π φ j)
  -- Weak until: strong until, or `φ` forever.
  | .W φ ψ, i =>
      (∃ k, i ≤ k ∧ sat π ψ k ∧ ∀ j, i ≤ j → j < k → sat π φ j) ∨
      (∀ k, i ≤ k → sat π φ k)
  -- `until_with` is `until` with the overlap: `φ` holds in the `ψ` cycle too.
  | .untilWith φ ψ, i =>
      (∃ k, i ≤ k ∧ (sat π φ k ∧ sat π ψ k) ∧ ∀ j, i ≤ j → j < k → sat π φ j) ∨
      (∀ k, i ≤ k → sat π φ k)
  | .sUntilWith φ ψ, i =>
      ∃ k, i ≤ k ∧ (sat π φ k ∧ sat π ψ k) ∧ ∀ j, i ≤ j → j < k → sat π φ j
  | .rangedG lo hi φ, i => ∀ k, inRange lo hi k → sat π φ (i + k)
  | .rangedF lo hi φ, i => ∃ k, inRange lo hi k ∧ sat π φ (i + k)

/-- Two properties are equivalent when they are satisfied by the same paths at
the same positions.  Every rewrite in `Impl/NNF.lean` is proved to be one of
these. -/
def Equiv (φ ψ : Formula S) : Prop :=
  ∀ (π : Path S) (i : Nat), sat π φ i ↔ sat π ψ i

namespace Equiv

variable {φ ψ χ : Formula S}

theorem refl (φ : Formula S) : Equiv φ φ := fun _ _ => Iff.rfl

theorem symm (h : Equiv φ ψ) : Equiv ψ φ := fun π i => (h π i).symm

theorem trans (h₁ : Equiv φ ψ) (h₂ : Equiv ψ χ) : Equiv φ χ :=
  fun π i => (h₁ π i).trans (h₂ π i)

end Equiv

/-! ## `until_with` is `until` with the overlap

The C++ reasons with this identity in its comments —
`φ until_with ψ ≡ φ until (φ ∧ ψ)` — so it is proved rather than assumed.
-/

theorem untilWith_eq (φ ψ : Formula S) : Equiv (.untilWith φ ψ) (.W φ (.and φ ψ)) :=
  fun _ _ => Iff.rfl

theorem sUntilWith_eq (φ ψ : Formula S) :
    Equiv (.sUntilWith φ ψ) (.sUntil φ (.and φ ψ)) :=
  fun _ _ => Iff.rfl

/-- SVA's `s_until` is LTL's `U`. -/
theorem sUntil_eq (φ ψ : Formula S) : Equiv (.sUntil φ ψ) (.U φ ψ) :=
  fun _ _ => Iff.rfl

/-- The weak operator is the strong one, or forever. -/
theorem W_eq (φ ψ : Formula S) : Equiv (.W φ ψ) (.or (.U φ ψ) (.G φ)) :=
  fun _ _ => Iff.rfl

end TemporalLogic
