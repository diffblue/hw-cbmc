/-
Module: Specification, the property fragment and its semantics

This module models no code.  `Formula` is the part of the normalized property
language that `completeness_threshold` (src/ebmc/completeness_threshold.cpp)
distinguishes; every operator it does not handle is `other`, with an arbitrary
semantics, so that the theorems quantify over everything the C++ may be given.

Semantics is over infinite words, as in the user's decision that a REFUTED
verdict is an infinite counterexample.  The SVA operators that are weak or
strong only differ on finite traces, so `always` and `G` have one semantics,
and so have `s_eventually` and `F`.  A sequence of booleans joined by constant
delays has no pending match on an infinite word, so `strong`, `weak`,
`implicit_strong` and `implicit_weak` of such a sequence also have one
semantics.
-/

import CompletenessThreshold.Spec.System

namespace CompletenessThreshold

variable {A : Type}

/-- Sequences.  `lead n rhs` is `##n rhs` (no left operand), and
`delay lhs n rhs` is `lhs ##n rhs`.  A range delay `##[a:b]` is in `other`. -/
inductive Seq (A : Type) where
  | atom (b : A → Prop)
  | lead (n : Nat) (rhs : Seq A)
  | delay (lhs : Seq A) (n : Nat) (rhs : Seq A)
  | other (sem : Word A → Prop)

/-- The number of transitions that a match spans. -/
def Seq.len : Seq A → Nat
  | .atom _ => 0
  | .lead n rhs => n + rhs.len
  | .delay lhs n rhs => lhs.len + n + rhs.len
  | .other _ => 0

/-- A match starts at position 0.  The right operand of `lhs ##n rhs` starts
`n` cycles after the last cycle of `lhs`. -/
def Seq.holds : Seq A → Word A → Prop
  | .atom b, w => b (w 0)
  | .lead n rhs, w => rhs.holds (shift n w)
  | .delay lhs n rhs, w => lhs.holds w ∧ rhs.holds (shift (lhs.len + n) w)
  | .other sem, w => sem w

/-- Properties.  `state p` is a property without temporal operator, and
`seqProp` stands for `strong`, `weak`, `implicit_strong` and `implicit_weak`.
`rangedAlwaysUnbounded` is `always [a:$]`. -/
inductive Formula (A : Type) where
  | state (p : A → Prop)
  | X (φ : Formula A)
  | G (φ : Formula A)
  | F (φ : Formula A)
  | always (φ : Formula A)
  | sEventually (φ : Formula A)
  | rangedAlways (a b : Nat) (φ : Formula A)
  | rangedAlwaysUnbounded (a : Nat) (φ : Formula A)
  | sAlways (a b : Nat) (φ : Formula A)
  | seqProp (s : Seq A)
  | other (sem : Word A → Prop)

/-- Truth of a property on an infinite word. -/
def Formula.holds : Formula A → Word A → Prop
  | .state p, w => p (w 0)
  | .X φ, w => φ.holds (shift 1 w)
  | .G φ, w => ∀ t, φ.holds (shift t w)
  | .F φ, w => ∃ t, φ.holds (shift t w)
  | .always φ, w => ∀ t, φ.holds (shift t w)
  | .sEventually φ, w => ∃ t, φ.holds (shift t w)
  | .rangedAlways a b φ, w => ∀ t, a ≤ t → t ≤ b → φ.holds (shift t w)
  | .rangedAlwaysUnbounded a φ, w => ∀ t, a ≤ t → φ.holds (shift t w)
  | .sAlways a b φ, w => ∀ t, a ≤ t → t ≤ b → φ.holds (shift t w)
  | .seqProp s, w => s.holds w
  | .other sem, w => sem w

end CompletenessThreshold
