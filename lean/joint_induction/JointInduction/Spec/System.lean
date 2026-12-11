/-
Module: Specification — transition systems, paths and what "proved" means

This module models no code.  It says what the engine's verdict means.

A design is a transition system `M`.  A property is an invariant `AG p`
(`p` has no temporal operator).  As in ebmc, a counterexample is an
*infinite* path: a state without successor does not refute anything.
Assumptions (user-given `assume` properties, and properties proved earlier)
restrict the paths that count.
-/

namespace JointInduction

structure System (S : Type) where
  /-- the initial states -/
  init : S → Prop
  /-- the transition relation -/
  trans : S → S → Prop

variable {S : Type}

/-- A state predicate, i.e., the body `p` of a property `AG p`. -/
abbrev Pred (S : Type) := S → Prop

/-- `σ 0, ..., σ n` is a path: `n` steps, `n + 1` timeframes. -/
def IsPath (M : System S) (σ : Nat → S) (n : Nat) : Prop :=
  ∀ j, j < n → M.trans (σ j) (σ (j + 1))

/-- `σ` is an infinite path. -/
def IsInfPath (M : System S) (σ : Nat → S) : Prop :=
  ∀ j, M.trans (σ j) (σ (j + 1))

theorem IsInfPath.isPath {M : System S} {σ : Nat → S} (h : IsInfPath M σ)
    (n : Nat) : IsPath M σ n :=
  fun j _ => h j

/-- All the predicates of `As` hold in `s`. -/
def AllHold (As : List (Pred S)) (s : S) : Prop :=
  ∀ a ∈ As, a s

/-- `AG p` holds under the assumptions `As`: along every infinite path from an
initial state that satisfies the assumptions in every timeframe, `p` holds in
every timeframe. -/
def Holds (M : System S) (As : List (Pred S)) (p : Pred S) : Prop :=
  ∀ σ : Nat → S, M.init (σ 0) → IsInfPath M σ →
    (∀ j, AllHold As (σ j)) → ∀ j, p (σ j)

end JointInduction
