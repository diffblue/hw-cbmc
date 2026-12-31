/-
Module: Implementation — the joint induction step

Models `joint_inductiont::induction_step` (src/ebmc/joint_induction.cpp):

    void joint_inductiont::induction_step(clustert S)
    {
      ...
      while(!S.empty())
      {
        ...
        // All properties of S: time frames 0,...,k-1
        for(auto p : S)
          for(std::size_t c = 0; c + 1 < no_timeframes; c++)
            solver.set_to_true(instantiate(invariant(*p), c, no_timeframes));

        // At least one property of S is violated in time frame k.
        ...
        switch(solver())
        {
        case decision_proceduret::resultt::D_UNSATISFIABLE:
          {
            for(auto p : S)
              p->proved(engine);
          }
          return;

        case decision_proceduret::resultt::D_SATISFIABLE:
        {
          clustert remaining;
          std::size_t dropped = 0;

          for(std::size_t i = 0; i < S.size(); i++)
          {
            if(solver.get(handles[i]).is_false())
            {
              S[i]->inconclusive();
              dropped++;
            }
            else
              remaining.push_back(S[i]);
          }

          // If we can't tell which property is violated, give up on all of them.
          if(dropped == 0)
          {
            for(auto p : remaining)
              p->inconclusive();
            return;
          }

          S = std::move(remaining);
        }
        break;
        ...
      }
    }

The decision procedure is modelled as an `Oracle`: for every cluster it either
returns evidence of unsatisfiability (`StepUnsat`), or a witness path of the
step formula (`StepCex`) together with `handleFalse : ι → Bool`, where
`handleFalse i` is the outcome of `solver.get(handles[i]).is_false()`.

Nothing is assumed about `handleFalse`.  A decision procedure need not give a
value for a handle (`get` then returns nil, which is not false), and the
properties that are marked `proved` must hold whichever properties are
dropped.  `dropped_ne_nil` (Proof/Step.lean) is the only statement about a
`handleFalse` that agrees with the witness.

The result is the pair (proved, inconclusive).  The `while` loop is partial in
C++; here it is well-founded recursion on the length of the cluster, and
Lean's termination check is the proof that the loop terminates (the cluster
shrinks whenever the loop does not return).

Not modelled: the choice of the assumptions (`step_assumptions`), the cone of
influence, the unwinding, and the solver itself.  `As` is the list of step
assumptions, and the oracle is specified, not implemented.
-/

import JointInduction.Spec.Checks

namespace JointInduction

-- The `h` bound by `if h : ...` is used by the termination proof, not by the
-- branches.
set_option linter.unusedVariables false

variable {S ι : Type}

/-- The answer of the decision procedure to the step query for `cluster`. -/
inductive StepResult (M : System S) (inv : ι → Pred S) (As : List (Pred S))
    (k : Nat) : List ι → Type
  /-- D_UNSATISFIABLE -/
  | unsat {cluster : List ι} (h : StepUnsat M inv As k cluster) :
      StepResult M inv As k cluster
  /-- D_SATISFIABLE, with a model of the step formula, and with the outcome of
  `solver.get(handles[i]).is_false()` for every property `i` -/
  | sat {cluster : List ι} (σ : Nat → S) (h : StepCex M inv As k cluster σ)
      (handleFalse : ι → Bool) : StepResult M inv As k cluster

/-- The decision procedure, for every cluster the loop may ask about. -/
def Oracle (M : System S) (inv : ι → Pred S) (As : List (Pred S)) (k : Nat) :=
  ∀ cluster : List ι, StepResult M inv As k cluster

variable {M : System S} {inv : ι → Pred S} {As : List (Pred S)} {k : Nat}

/-- The properties whose handle is false: `dropped`. -/
def dropped (handleFalse : ι → Bool) (cluster : List ι) : List ι :=
  cluster.filter handleFalse

/-- The other properties: `remaining`. -/
def remaining (handleFalse : ι → Bool) (cluster : List ι) : List ι :=
  cluster.filter (fun i => !handleFalse i)

theorem remaining_length_lt {handleFalse : ι → Bool} {cluster : List ι}
    (hd : dropped handleFalse cluster ≠ []) :
    (remaining handleFalse cluster).length < cluster.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hd
  have hx' : x ∈ cluster ∧ handleFalse x = true := by simpa [dropped] using hx
  exact ⟨x, hx'.1, by simp [hx'.2]⟩

/-- `joint_inductiont::induction_step`. Returns the properties marked
`proved` and the properties marked `inconclusive`. -/
def inductionStep (O : Oracle M inv As k) (cluster : List ι) :
    List ι × List ι :=
  if cluster = [] then
    ([], [])
  else
    match O cluster with
    | .unsat _ => (cluster, [])
    | .sat _ _ handleFalse =>
      if hd : dropped handleFalse cluster = [] then
        -- `dropped == 0`: give up on all of them
        ([], cluster)
      else
        let r := inductionStep O (remaining handleFalse cluster)
        (r.1, dropped handleFalse cluster ++ r.2)
termination_by cluster.length
decreasing_by exact remaining_length_lt hd

end JointInduction
