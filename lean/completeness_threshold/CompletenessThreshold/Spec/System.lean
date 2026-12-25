/-
Module: Specification — transition systems and completeness thresholds

This module models no code.  It says what a completeness threshold is.
-/

namespace CompletenessThreshold

structure System (S : Type) where
  /-- the initial states -/
  init : S → Prop
  /-- the transition relation -/
  trans : S → S → Prop

variable {S : Type}

/-- `s` is reachable from an initial state with `n` transitions. -/
def PathTo (M : System S) (n : Nat) (s : S) : Prop :=
  ∃ σ : Nat → S, M.init (σ 0) ∧
    (∀ j, j < n → M.trans (σ j) (σ (j + 1))) ∧ σ n = s

/-- `s` is reachable. -/
def Reachable (M : System S) (s : S) : Prop :=
  ∃ n, PathTo M n s

/-- `ct` is a completeness threshold: every reachable state is reachable
with at most `ct` transitions.  Hence, an invariant that holds in the
states reachable with at most `ct` transitions holds in all reachable
states, see `IsCT.invariant`. -/
def IsCT (M : System S) (ct : Nat) : Prop :=
  ∀ n s, PathTo M n s → ∃ m, m ≤ ct ∧ PathTo M m s

end CompletenessThreshold
