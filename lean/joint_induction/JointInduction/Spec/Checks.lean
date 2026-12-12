/-
Module: Specification — what the two solver queries establish

The engine asks a decision procedure two kinds of question.  They are
specified here, as statements about finite paths, and not as `Bool`
functions: an answer of "unsatisfiable" is the statement below, and an answer
of "satisfiable" comes with a witness path (see `Impl/Step.lean`).

* the *induction base* (`bmc` with bound `k`): no path from an initial state,
  satisfying the assumptions in timeframes `0, ..., k`, violates the property
  in one of these timeframes;
* the *joint induction step* for a set `S` of properties: no path, with no
  initial state constraint, satisfies the assumptions in timeframes
  `0, ..., k` and all properties of `S` in timeframes `0, ..., k-1`, and
  violates one of the properties of `S` in timeframe `k`.

In both, the path has `k + 1` transitions, and not `k`: `unwind`
(src/trans-word-level/unwind.cpp) adds the transition constraint in the last
timeframe as well, where the next-state symbols are those of a further
timeframe `k + 1`.  The state in timeframe `k` thus has a successor, on which
there is no other constraint.  With `k` transitions, the statements below
would say more than the solver establishes when a state without successor
violates a property.
-/

import JointInduction.Spec.System

namespace JointInduction

variable {S : Type} {ι : Type}

/-- Induction base for the property `p`, with the assumptions `As`. -/
def BaseHolds (M : System S) (As : List (Pred S)) (k : Nat) (p : Pred S) :
    Prop :=
  ∀ σ : Nat → S, M.init (σ 0) → IsPath M σ (k + 1) →
    (∀ j, j ≤ k → AllHold As (σ j)) → ∀ j, j ≤ k → p (σ j)

/-- The formula of the joint induction step, as a predicate on paths.
`inv : ι → Pred S` gives the body of each property; `S` is the cluster. -/
def StepCex (M : System S) (inv : ι → Pred S) (As : List (Pred S)) (k : Nat)
    (cluster : List ι) (σ : Nat → S) : Prop :=
  IsPath M σ (k + 1) ∧
  (∀ j, j ≤ k → AllHold As (σ j)) ∧
  (∀ j, j < k → ∀ i ∈ cluster, inv i (σ j)) ∧
  ∃ i ∈ cluster, ¬ inv i (σ k)

/-- The step query is unsatisfiable. -/
def StepUnsat (M : System S) (inv : ι → Pred S) (As : List (Pred S))
    (k : Nat) (cluster : List ι) : Prop :=
  ¬ ∃ σ, StepCex M inv As k cluster σ

end JointInduction
