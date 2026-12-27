/-
Module: Order-theoretic notions and small lemmas

Properties of functions on state sets that the fixed-point loops rely on, and
rewriting lemmas for `if`.
-/

import BddEngine.Basic.StateSets

namespace BddEngine

variable {S : Type}

theorem dite_pos {c : Prop} [Decidable c] {α : Sort u}
    {a : c → α} {b : ¬ c → α} (h : c) : (if h' : c then a h' else b h') = a h := by
  simp [h]

theorem dite_neg {c : Prop} [Decidable c] {α : Sort u}
    {a : c → α} {b : ¬ c → α} (h : ¬ c) : (if h' : c then a h' else b h') = b h := by
  simp [h]

theorem ite_yes {c : Prop} [Decidable c] {α : Sort u} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_no {c : Prop} [Decidable c] {α : Sort u} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- `τ` is monotone with respect to set inclusion. -/
def Monotone (τ : StateSet S → StateSet S) : Prop :=
  ∀ p q : StateSet S, p ⊆ q → τ p ⊆ τ q

/-- Each application of `τ` only adds states. -/
def Inflationary (τ : StateSet S → StateSet S) : Prop :=
  ∀ p : StateSet S, p ⊆ τ p

/-- Each application of `τ` only removes states. -/
def Deflationary (τ : StateSet S → StateSet S) : Prop :=
  ∀ p : StateSet S, τ p ⊆ p

end BddEngine
