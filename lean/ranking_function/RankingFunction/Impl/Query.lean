/-
Module: Implementation — the solver query of `is_ranking_function`

Models `is_ranking_function` (src/ebmc/ranking_function.cpp), which builds
one query with one copy of the design per fairness condition (one copy if
there is none), each over two timeframes:

    exprt::operandst no_decrease;

    for(std::size_t copy = 0; copy < number_of_copies; copy++)
    {
      // *no* initial state, two time frames
      unwind(to_trans_expr(rename_copy(transition_system.trans_expr, copy)),
        ..., solver, 2, ns, unwind_options);

      // The invariant assumptions hold in both timeframes.
      for(auto &invariant : invariants)
      {
        solver.set_to_true(instantiate(rename_copy(invariant, copy), 0, 2));
        solver.set_to_true(instantiate(rename_copy(invariant, copy), 1, 2));
      }

      solver.set_to_false(instantiate(rename_copy(p, copy), 0, 2));
      solver.set_to_false(instantiate(rename_copy(p, copy), 1, 2));

      // all copies start with the same value of the ranking function
      if(copy != 0)
        no_decrease.push_back(equal_exprt{r_copy_at_0, r_at_0});

      if(!fairness_conditions.empty())
        no_decrease.push_back(
          instantiate(rename_copy(fairness_conditions[copy], copy), 0, 2));

      no_decrease.push_back(
        not_exprt{less_than_exprt{r_copy_at_1, r_copy_at_0}});
    }

    solver.set_to_true(
      or_exprt{less_than_exprt{r_at_0, r_at_1}, conjunction(no_decrease)});

`rename_copy` renames all symbols, so that the copies are independent.

`unwind` with two timeframes and no initial state asserts the in-state
constraints in timeframes 0 and 1, and the transition relation for t = 0
and t = 1 (src/trans-word-level/unwind.cpp).  The one for t = 1 refers to
timeframe 2, whose variables are otherwise unconstrained.  Hence the third
state of `Step` below.

The copies are given as a function from their index to a `Step`.  Copy 0
always exists; `copyConditions` are the conditions of the copies.

The ranking function is a signed or unsigned bitvector
(`parse_ranking_function` rejects other types), and `less_than_exprt`
compares the integer values; it is modelled as a function into `Int` that
is bounded from below (see `Proof/Ranking.lean`).
-/

import RankingFunction.Spec.System

namespace RankingFunction

variable {S : Type}

/-- The states of one copy in timeframes 0, 1 and 2. -/
structure Step (S : Type) where
  s₀ : S
  s₁ : S
  s₂ : S

/-- The constraints on each copy: a step of the design that satisfies the
invariant assumptions `Inv` and on which `p` does not hold. -/
def Step.Valid (M : System S) (Inv : List (Pred S)) (p : Pred S)
    (x : Step S) : Prop :=
  M.invar x.s₀ ∧ M.invar x.s₁ ∧ M.trans x.s₀ x.s₁ ∧ M.trans x.s₁ x.s₂ ∧
  (∀ q ∈ Inv, q x.s₀ ∧ q x.s₁) ∧ ¬ p x.s₀ ∧ ¬ p x.s₁

/-- The condition under which each copy must decrease: the fairness
conditions, or `true` for the only copy if there is none. -/
def copyConditions : List (Pred S) → List (Pred S)
  | [] => [fun _ => True]
  | q :: Fs => q :: Fs

/-- A satisfying assignment of the query, with the invariant assumptions
`Inv`, ranking function `r`, property `p` and fairness conditions `Fs`. -/
def QueryCex (M : System S) (Inv : List (Pred S)) (r : S → Int) (p : Pred S)
    (Fs : List (Pred S)) (x : Nat → Step S) : Prop :=
  (∀ i, i < (copyConditions Fs).length → (x i).Valid M Inv p) ∧
  (r (x 0).s₀ < r (x 0).s₁ ∨
   ∀ i q, (copyConditions Fs)[i]? = some q →
     r (x i).s₀ = r (x 0).s₀ ∧ q (x i).s₀ ∧ ¬ r (x i).s₁ < r (x i).s₀)

/-- The solver answered UNSAT. -/
def QueryUnsat (M : System S) (Inv : List (Pred S)) (r : S → Int)
    (p : Pred S) (Fs : List (Pred S)) : Prop :=
  ∀ x, ¬ QueryCex M Inv r p Fs x

end RankingFunction
