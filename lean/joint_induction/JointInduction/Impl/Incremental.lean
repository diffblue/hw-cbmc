/-
Module: Implementation — the incremental joint induction step

Models the SAT-solver path of `joint_inductiont::induction_step`
(src/ebmc/joint_induction.cpp).  The design is unwound once, and the
properties are enabled and disabled with solver assumptions:

    // The assumptions hold in all timeframes.
    for(auto p : assumptions)
      for(std::size_t c = 0; c < no_timeframes; c++)
        solver.set_to_true(instantiate(invariant(*p), c, no_timeframes));

    for(auto p : S)
    {
      // g_P ==> P in timeframes 0, ..., k-1
      auto guard = solver.handle(symbol_exprt{
        "joint_induction::guard::" + std::to_string(p->number), bool_typet{}});

      for(std::size_t c = 0; c + 1 < no_timeframes; c++)
        solver.set_to_true(
          implies_exprt{guard, instantiate(invariant(*p), c, no_timeframes)});
      ...
    }

    while(!S.empty())
    {
      // a ==> at least one property of S is violated in timeframe k.
      // The activation literal a is assumed in this iteration only.
      ...
      solver.set_to_true(implies_exprt{activation, disjunction(disjuncts)});

      // Assume the properties of S in timeframes 0, ..., k-1.
      std::vector<exprt> solver_assumptions{activation};
      for(auto p : S)
        solver_assumptions.push_back(guards.at(p));

      solver.push(solver_assumptions);
      auto dec_result = solver();
      ...

The loop around the query is the one of `Impl/Step.lean`, `inductionStep`:
the dropping and the termination are unchanged.  Only the query differs.
The design is unwound by the same call to `unwind`, so the path has `k + 1`
transitions here as well (Spec/Checks.lean).
Here the permanent constraints are those for the *original* cluster `S0`
(the guards `γ`, a valuation, may be anything), and the query for the current
cluster `S ⊆ S0` assumes `γ i` for `i ∈ S` and the activation literal.
Activation literals of earlier iterations are not assumed, so their clauses
`a ==> ...` are satisfied by setting `a` false and constrain nothing; the
model does not carry them.

`Proof/Incremental.lean` shows that this query is satisfiable exactly when the
non-incremental query of `Impl/Step.lean` is.
-/

import JointInduction.Impl.Step

namespace JointInduction

attribute [local instance] Classical.propDecidable

variable {S ι : Type}

/-- A satisfying assignment of the incremental solver, under the assumptions
for the current cluster `cluster`; `S0` is the cluster the guards were
created for, and `γ` gives the value of the guard of each property. -/
def IncCex (M : System S) (inv : ι → Pred S) (As : List (Pred S)) (k : Nat)
    (S0 cluster : List ι) (γ : ι → Prop) (σ : Nat → S) : Prop :=
  -- unwinding and assumptions: permanent
  IsPath M σ (k + 1) ∧
  (∀ j, j ≤ k → AllHold As (σ j)) ∧
  -- `g_P ==> P` in timeframes 0, ..., k-1: permanent, for P in S0
  (∀ i ∈ S0, γ i → ∀ j, j < k → inv i (σ j)) ∧
  -- solver assumptions: the guards of the current cluster, and the
  -- activation literal
  (∀ i ∈ cluster, γ i) ∧
  (∃ i ∈ cluster, ¬ inv i (σ k))

/-- The answer of the incremental solver. -/
inductive IncResult (M : System S) (inv : ι → Pred S) (As : List (Pred S))
    (k : Nat) (S0 : List ι) : List ι → Type
  | unsat {cluster : List ι}
      (h : ¬ ∃ γ σ, IncCex M inv As k S0 cluster γ σ) :
      IncResult M inv As k S0 cluster
  /-- with the outcome of `solver.get(handles_k.at(p)).is_false()` for every
  property, as in `StepResult.sat` -/
  | sat {cluster : List ι} (γ : ι → Prop) (σ : Nat → S)
      (h : IncCex M inv As k S0 cluster γ σ) (handleFalse : ι → Bool) :
      IncResult M inv As k S0 cluster

/-- The solver, for the clusters the loop asks about: subsets of `S0`. -/
def IncOracle (M : System S) (inv : ι → Pred S) (As : List (Pred S))
    (k : Nat) (S0 : List ι) :=
  ∀ cluster : List ι, (∀ i ∈ cluster, i ∈ S0) → IncResult M inv As k S0 cluster

end JointInduction
