/-
Module: Specification — transition systems and CTL

This module models no code.  It defines the semantics that the verdicts of
the BDD engine refer to: CTL with `EX`, `EU` and `EG` over infinite paths;
the other operators follow by duality.  A formula holds in a system if it
holds in all initial states.
-/

namespace NetlistCoi

structure System (S : Type) where
  /-- the initial states -/
  init : S → Prop
  /-- the transition relation -/
  trans : S → S → Prop

/-- CTL formulas with atomic propositions over the observations `A` -/
inductive Formula (A : Type) where
  | atom : (A → Prop) → Formula A
  | not : Formula A → Formula A
  | and : Formula A → Formula A → Formula A
  | EX : Formula A → Formula A
  | EU : Formula A → Formula A → Formula A
  | EG : Formula A → Formula A

variable {S A : Type}

/-- `s` satisfies `φ`; the atomic propositions are evaluated on `view s` -/
def Sat (M : System S) (view : S → A) : Formula A → S → Prop
  | .atom p, s => p (view s)
  | .not φ, s => ¬ Sat M view φ s
  | .and φ ψ, s => Sat M view φ s ∧ Sat M view ψ s
  | .EX φ, s => ∃ t, M.trans s t ∧ Sat M view φ t
  | .EU φ ψ, s => ∃ (n : Nat) (σ : Nat → S), σ 0 = s ∧ Sat M view ψ (σ n) ∧
      ∀ i, i < n → M.trans (σ i) (σ (i + 1)) ∧ Sat M view φ (σ i)
  | .EG φ, s => ∃ σ : Nat → S, σ 0 = s ∧
      ∀ i, M.trans (σ i) (σ (i + 1)) ∧ Sat M view φ (σ i)

/-- `φ` holds in all initial states -/
def Holds (M : System S) (view : S → A) (φ : Formula A) : Prop :=
  ∀ s, M.init s → Sat M view φ s

end NetlistCoi
