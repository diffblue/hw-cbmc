/-
Module: Implementation — the solver query of `is_ranking_function`

Models `is_ranking_function` (src/ebmc/ranking_function.cpp), which builds
one query over two timeframes:

    // *no* initial state, two time frames
    word_level_unwind_optionst unwind_options;
    unwind_options.add_initial_state = false;
    unwind(transition_system.trans_expr, ..., solver, 2, ns, unwind_options);

    // The invariant assumptions hold in both timeframes.
    for(auto &invariant : invariants)
    {
      solver.set_to_true(instantiate(invariant, 0, 2));
      solver.set_to_true(instantiate(invariant, 1, 2));
    }

    exprt r_at_0 = instantiate(ranking_function, 0, 2);
    exprt r_at_1 = instantiate(ranking_function, 1, 2);

    exprt ranking_function_decreases = less_than_exprt(r_at_1, r_at_0);

    if(fairness_condition.has_value())
    {
      exprt ranking_function_increases = less_than_exprt(r_at_0, r_at_1);
      exprt q_at_0 = instantiate(*fairness_condition, 0, 2);
      solver.set_to_true(or_exprt{
        ranking_function_increases,
        and_exprt{q_at_0, not_exprt{ranking_function_decreases}}});
    }
    else
      solver.set_to_false(ranking_function_decreases);

    solver.set_to_false(instantiate(p, 0, 2));
    solver.set_to_false(instantiate(p, 1, 2));

`unwind` with two timeframes and no initial state asserts the in-state
constraints in timeframes 0 and 1, and the transition relation for t = 0
and t = 1 (src/trans-word-level/unwind.cpp).  The one for t = 1 refers to
timeframe 2, whose variables are otherwise unconstrained.  Hence the third
state `s₂` below.

The ranking function is a signed or unsigned bitvector
(`parse_ranking_function` rejects other types), and `less_than_exprt`
compares the integer values; it is modelled as a function into `Int` that
is bounded from below (see `Proof/Ranking.lean`).
-/

import RankingFunction.Spec.System

namespace RankingFunction

variable {S : Type}

/-- The step from `s` to `s'` violates the ranking condition.  Without
fairness condition, the ranking function must decrease; with fairness
condition `q`, it must not increase, and must decrease if `q s`. -/
def Violates (r : S → Int) : Option (Pred S) → S → S → Prop
  | none, s, s' => ¬ r s' < r s
  | some q, s, s' => r s < r s' ∨ (q s ∧ ¬ r s' < r s)

/-- A satisfying assignment of the query, with the invariant assumptions
`Inv`, ranking function `r`, property `p` and fairness choice `c`. -/
def QueryCex (M : System S) (Inv : List (Pred S)) (r : S → Int) (p : Pred S)
    (c : Option (Pred S)) (s₀ s₁ s₂ : S) : Prop :=
  M.invar s₀ ∧ M.invar s₁ ∧ M.trans s₀ s₁ ∧ M.trans s₁ s₂ ∧
  (∀ q ∈ Inv, q s₀ ∧ q s₁) ∧
  Violates r c s₀ s₁ ∧ ¬ p s₀ ∧ ¬ p s₁

/-- The solver answered UNSAT. -/
def QueryUnsat (M : System S) (Inv : List (Pred S)) (r : S → Int)
    (p : Pred S) (c : Option (Pred S)) : Prop :=
  ∀ s₀ s₁ s₂, ¬ QueryCex M Inv r p c s₀ s₁ s₂

end RankingFunction
