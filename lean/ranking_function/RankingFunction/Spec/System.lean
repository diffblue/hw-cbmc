/-
Module: Specification — transition systems, assumptions and liveness

This module models no code.  It says what the verdict PROVED of
`--ranking-function` means.

A design is a transition system `M`.  Its states are the valuations of all
variables of one timeframe, including the inputs.  `invar` holds in every
state of a path (ebmc's INVAR and the in-state constraints), `trans` between
consecutive states (ebmc's TRANS).

The property is `always s_eventually p` (equivalently `G F p`) or `AF p`,
with a state predicate `p`.  Liveness is a statement about *infinite* paths.

The assumptions are the user's `assume` properties.  The engine uses two
shapes, invariants `always q` and fairness assumptions
`always s_eventually q`; every other assumption is `other`, with an arbitrary
meaning on paths.
-/

namespace RankingFunction

structure System (S : Type) where
  /-- the initial states -/
  init : S → Prop
  /-- the in-state constraints -/
  invar : S → Prop
  /-- the transition relation -/
  trans : S → S → Prop

variable {S : Type}

/-- A state predicate. -/
abbrev Pred (S : Type) := S → Prop

/-- `σ` is an infinite path of `M`. -/
def IsInfPath (M : System S) (σ : Nat → S) : Prop :=
  ∀ t, M.invar (σ t) ∧ M.trans (σ t) (σ (t + 1))

/-- `q` holds infinitely often along `σ`: `G F q`. -/
def InfOften (q : Pred S) (σ : Nat → S) : Prop :=
  ∀ t, ∃ u, t ≤ u ∧ q (σ u)

/-- An assumption, classified as the engine classifies it. -/
inductive Assumption (S : Type) where
  /-- `always q` with a state predicate `q` -/
  | invariant (q : Pred S)
  /-- `always s_eventually q` with a state predicate `q` -/
  | fairness (q : Pred S)
  /-- any other assumption, with its meaning on paths -/
  | other (φ : (Nat → S) → Prop)

/-- The path `σ` satisfies the assumption. -/
def Assumption.Sat : Assumption S → (Nat → S) → Prop
  | .invariant q, σ => ∀ t, q (σ t)
  | .fairness q, σ => InfOften q σ
  | .other φ, σ => φ σ

/-- The paths that count: infinite paths from an initial state that satisfy
all the assumptions. -/
def FairPath (M : System S) (As : List (Assumption S)) (σ : Nat → S) : Prop :=
  M.init (σ 0) ∧ IsInfPath M σ ∧ ∀ a ∈ As, a.Sat σ

/-- `always s_eventually p` holds under the assumptions `As`. -/
def HoldsGF (M : System S) (As : List (Assumption S)) (p : Pred S) : Prop :=
  ∀ σ, FairPath M As σ → InfOften p σ

/-- `AF p` holds under the assumptions `As`. -/
def HoldsAF (M : System S) (As : List (Assumption S)) (p : Pred S) : Prop :=
  ∀ σ, FairPath M As σ → ∃ u, p (σ u)

end RankingFunction
