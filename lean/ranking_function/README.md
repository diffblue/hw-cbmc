# Ranking function check

Machine-checked soundness proof of `--ranking-function`
(`src/ebmc/ranking_function.cpp`: `do_ranking_function` and
`is_ranking_function`), including invariant and fairness assumptions, in
the style described in [`doc/LEAN-FOR-EBMC.md`](../../doc/LEAN-FOR-EBMC.md):
technique (A), spec-and-audit, with Lean core only (no Mathlib).

Audited C++: `src/ebmc/ranking_function.cpp` as of the commit
`ebmc: --ranking-function with multiple fairness assumptions`. To see the
changes to a function, use for example

    git log --oneline -L :is_ranking_function:src/ebmc/ranking_function.cpp

## Assumptions of the proof

Read these first.

* **The ranking function is bounded from below** (`hlo : ∀ s, lo ≤ r s`).
  `parse_ranking_function` only accepts signed and unsigned bitvectors,
  and `less_than_exprt` compares their integer values; the model is a
  function into `Int`.
* **The solver is sound** (`SolverSound`): when it answers UNSAT, the
  query has no solution.
* **The query means what `QueryCex` says.** `unwind`, `instantiate`,
  `rename_copy` and the solver encoding are not modelled; in particular,
  the copies of the design are independent. Furthermore, `p`, `q` and the
  ranking function are state predicates (respectively a state function)
  that `instantiate` evaluates in the given timeframe; `instantiate`
  rejects temporal operators, and `fairness_assumption` and
  `invariant_assumption` check for them.
* **The assumption shapes mean what `Assumption` says**: `always q` and
  `G q` are `invariant q`, `always s_eventually q` and `G F q` are
  `fairness q`. Everything else is `other`, with an arbitrary meaning.

No dead-end hypothesis is needed: liveness is a statement about infinite
paths, and every step of an infinite path satisfies the query's
constraints, including the transition relation from timeframe 1 that
`unwind` adds.

## Layout

| Directory | Contents |
|---|---|
| `RankingFunction/Spec/` | What is claimed; no code is modelled. `System.lean`: transition systems, assumptions, `HoldsGF` (`always s_eventually p`) and `HoldsAF` (`AF p`). |
| `RankingFunction/Impl/` | The models, with the C++ quoted in the module headers. `Query.lean`: the solver query of `is_ranking_function`. `Assumptions.lean`: the classification of the assumptions. `Engine.lean`: the verdict of `do_ranking_function`. |
| `RankingFunction/Proof/` | `Descent.lean`: no infinite descent of a bounded integer sequence; a non-increasing one is eventually constant. `Ranking.lean`: an UNSAT answer proves the property. `Engine.lean`: the verdict. |

## What is proved

* `engine_sound`: if `do_ranking_function` reports PROVED for
  `always s_eventually p`, then `p` holds infinitely often on every
  infinite path from an initial state that satisfies all assumptions,
  including those the engine ignores. `engine_sound_AF`: the same for
  `AF p`, which is also accepted.
* `ranking_sound`: the core argument. If the query with the fairness
  conditions `Fs` is UNSAT, then `p` holds infinitely often on every
  infinite path that satisfies the invariant and fairness assumptions. It
  needs no initial state: the query has none. Otherwise, from some point
  on, `p` never holds; the ranking function then never increases, and is
  eventually constant (`eventually_constant`). Every fairness condition
  holds at some later step; these steps, one per copy of the design, are a
  solution of the query.
* `queryUnsat_of_mem`, `queryUnsat_of_nil`: a ranking function that passes
  the check with one of the fairness conditions, or with none, passes the
  check with all of them, so adding a fairness assumption never turns
  PROVED into INCONCLUSIVE.
* `rankingCheck_inconclusive_iff`: INCONCLUSIVE is reported exactly when
  the solver answers SAT.

## Not modelled

* The witness trace that is reported with INCONCLUSIVE.
* `find_property` and the parsing of the ranking function.
* `neural_liveness.cpp`, which calls `is_ranking_function` without
  assumptions.

## Building

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean

`Axioms.lean` must report only `propext`, `Classical.choice` and
`Quot.sound`.
