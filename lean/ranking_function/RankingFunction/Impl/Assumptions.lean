/-
Module: Implementation — the classification of the assumptions

Models the loop over the assumptions in `do_ranking_function`
(src/ebmc/ranking_function.cpp):

    for(auto &p : properties.properties)
    {
      if(!p.is_assumed())
        continue;

      if(auto q = fairness_assumption(p.normalized_expr))
        fairness_conditions.push_back(*q);
      else if(auto q = invariant_assumption(p.normalized_expr))
        invariants.push_back(*q);
      else
        p.unsupported("assumption not supported by ranking function check");
    }

`fairness_assumption` accepts `always s_eventually q` and `G F q`,
`invariant_assumption` accepts `always q` and `G q`, each with a state
predicate `q` (no temporal operator).  That these shapes mean what the
constructors of `Assumption` say is part of the audit; every other
assumption is `Assumption.other`, which the engine ignores.
-/

import RankingFunction.Spec.System

namespace RankingFunction

variable {S : Type}

/-- The predicates of the invariant assumptions, in order. -/
def invariants : List (Assumption S) → List (Pred S)
  | [] => []
  | .invariant q :: As => q :: invariants As
  | _ :: As => invariants As

/-- The fairness conditions, in order. -/
def fairnessConditions : List (Assumption S) → List (Pred S)
  | [] => []
  | .fairness q :: As => q :: fairnessConditions As
  | _ :: As => fairnessConditions As

end RankingFunction
