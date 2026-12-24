/-
Module: Implementation — the loop of `do_ranking_function`

Models the proof attempts in `do_ranking_function`
(src/ebmc/ranking_function.cpp):

    std::vector<std::optional<exprt>> choices;
    if(fairness_conditions.empty())
      choices.push_back(std::nullopt);
    else
      for(auto &q : fairness_conditions)
        choices.push_back(q);

    for(auto &choice : choices)
    {
      result = is_ranking_function(..., invariants, choice, ...);

      if(result.first.is_true())
        break;
    }
    ...
    if(result.first.is_true())
      property.proved();
    else
      property.inconclusive();

`is_ranking_function` returns true exactly when the solver reports UNSAT.
The solver is the oracle `solve`; `solve c = true` is the UNSAT answer for
the query with choice `c`.  Its soundness is the hypothesis `SolverSound`.
-/

import RankingFunction.Impl.Query
import RankingFunction.Impl.Assumptions

namespace RankingFunction

variable {S : Type}

inductive Verdict where
  | proved
  | inconclusive
  deriving DecidableEq, Repr

/-- The fairness choices that are tried, in order. -/
def choices : List (Pred S) → List (Option (Pred S))
  | [] => [none]
  | q :: Fs => (q :: Fs).map some

/-- The loop over the choices: the first UNSAT answer proves the property. -/
def rankingCheck (solve : Option (Pred S) → Bool) :
    List (Option (Pred S)) → Verdict
  | [] => .inconclusive
  | c :: cs => if solve c then .proved else rankingCheck solve cs

/-- The verdict of `do_ranking_function` for the assumptions `As`. -/
def engine (As : List (Assumption S)) (solve : Option (Pred S) → Bool) :
    Verdict :=
  rankingCheck solve (choices (fairnessConditions As))

/-- An UNSAT answer of the solver is correct. -/
def SolverSound (M : System S) (Inv : List (Pred S)) (r : S → Int)
    (p : Pred S) (solve : Option (Pred S) → Bool) : Prop :=
  ∀ c, solve c = true → QueryUnsat M Inv r p c

end RankingFunction
