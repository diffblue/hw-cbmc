/-
Module: Implementation — the verdict of `do_ranking_function`

Models the proof attempt in `do_ranking_function`
(src/ebmc/ranking_function.cpp):

    auto result = is_ranking_function(
      ..., invariants, fairness_conditions, ...);
    ...
    if(result.first.is_true())
      property.proved();
    else
      property.inconclusive();

`is_ranking_function` returns true exactly when the solver reports UNSAT.
The solver is the oracle `solve`; `solve Fs = true` is the UNSAT answer for
the query with the fairness conditions `Fs`.  Its soundness is the
hypothesis `SolverSound`.
-/

import RankingFunction.Impl.Query
import RankingFunction.Impl.Assumptions

namespace RankingFunction

variable {S : Type}

inductive Verdict where
  | proved
  | inconclusive
  deriving DecidableEq, Repr

/-- The verdict for the fairness conditions `Fs`. -/
def rankingCheck (solve : List (Pred S) → Bool) (Fs : List (Pred S)) :
    Verdict :=
  if solve Fs then .proved else .inconclusive

/-- The verdict of `do_ranking_function` for the assumptions `As`. -/
def engine (As : List (Assumption S)) (solve : List (Pred S) → Bool) :
    Verdict :=
  rankingCheck solve (fairnessConditions As)

/-- An UNSAT answer of the solver is correct. -/
def SolverSound (M : System S) (Inv : List (Pred S)) (r : S → Int)
    (p : Pred S) (solve : List (Pred S) → Bool) : Prop :=
  ∀ Fs, solve Fs = true → QueryUnsat M Inv r p Fs

end RankingFunction
