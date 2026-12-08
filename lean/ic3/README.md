# Lean proof of the IC3 engine

A machine-checked correctness proof of the IC3/PDR algorithm implemented in
`src/ic3/ic3_solver.cpp`, the engine behind `--ic3`.  (Until `4c3d071c` this
engine was `--new-ic3` in `src/new-ic3/`; the previous engine is now
`--old-ic3` in `src/old-ic3/` and is not covered here.) Written for a human reader: every definition
carries a docstring, every module quotes the C++ it models, and the theorem
statements are meant to be understandable without reading any proof.

Audited C++ revision: `162c44de`.  The audit was done against `c4ace91d`; the
solver has since changed by

* the move to `src/ic3/` (include path and include guard);
* `0a76b1d3`, eager pushing in `block_frame`, which `Step.block` models
  through its storage level;
* `8bfefd09`, the parent-lemma optimization, which only changes the order in
  which `generalize` tries to drop literals; the model (`justified_of_core`)
  takes any `cube ⊆ reduced ⊆ core` and does not depend on that order;
* `c801b37d`, which replaces a frame solver by a fresh one after 500
  queries.  `get_solver` rebuilds it from the base CNF, the constraints and
  `frame_clauses`, i.e., from the clause set that `Frames.F` denotes, so the
  model does not see it;
* `162c44de` (#2642), which takes the transition constraints out of the
  lifting solver and adds them to the lift target.  `IC3/Lift.lean` models the lifting query as
  it is after that change.

The line-cited audit is in [`AUDIT.md`](AUDIT.md).

```bash
cd lean/ic3 && lake build
LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
```

## Assumptions

The proof is about the *algorithm*. It assumes, and does not prove:

1. **The SAT oracle answers correctly.** Every query appears as a hypothesis
   of a step constructor, stating what the implementation takes the answer to
   mean. The results hold for any solver that honours that; `IctMinisat` is
   not verified.

   **This assumption is known to fail** for a property or an assumption whose
   conversion to a netlist literal introduces auxiliary variables, e.g., one
   with a division. `new_minisat_solver` restricts the solver's decisions to
   the latches and the inputs; the auxiliary variables are neither, so the
   solver reports "satisfiable" for an assignment that leaves them unassigned
   and does not satisfy the constraints on them.
   `regression/ebmc/ic3/division1` is the KNOWNBUG test, a wrong `REFUTED`.
   `AUDIT.md` §3.8.
2. **The netlist/CNF encoding faithfully represents the design.** For the
   lifting query, `Denotes` in `IC3/Lift.lean` says what that means: a
   transition is a step of the next-state functions under an input that
   satisfies the invariant and the transition constraints, and a bad state
   falsifies the property under such an input.
3. **The C++ has no undefined behaviour**, and `IctMinisat`'s `releaseVar`,
   `conflict` core and `model` behave as documented.

The transition relation does **not** have to be left-total. No theorem here
assumes that every state, or every reachable state, has a successor: since
#2642, `lift` proves that the constraints hold for the states it adds to a
cube instead of assuming it.

That also bounds what `REFUTED` claims. `Counterexample` is a finite trace
from an initial state to a bad state. A bad state satisfies the transition
constraints under the input that falsifies the property, so it has a
successor, but nothing here shows that the trace extends to an infinite
path (`Denotes.bad_has_successor` is all there is). It does when no dead
end is reachable, i.e., when every reachable state has a successor; the
engine does not check that, see the comment in `initialize_base_cnf`.

Beyond the assumptions, these parts of the implementation are deliberately
not modelled, because they cannot affect a verdict if the queries they feed
answer correctly: the per-frame solver construction, recycling and CNF replay,
the activation-literal protocol and `releaseVar`, the Bloom-filter signature in
`subsumes`, the lazy `get_solver`, and the statistics counters. `AUDIT.md` §5.4
lists them, and §5.1–§5.3 the three arguments that remain open.

## What is proved

| Theorem | Statement |
|---|---|
| `IC3.safe_of_run_after_block` | **`PROVED` is correct**, with each hypothesis taken at the program point where the engine has it: `solve_bad(k)` unsat at the end of `block_frame`, then the clause moves of `propagate()`, then the empty-delta test |
| `IC3.safe_of_run` | the same, with both facts taken at one configuration |
| `IC3.converged_frame_is_inductive_invariant` | the converged frame as an emittable safety certificate: it contains `init`, is closed under transitions, excludes `bad` |
| `IC3.counterexample_of_run` | **`REFUTED` is correct**: a queued obligation whose cube contains an initial state yields a genuine counterexample with exactly `depth + 1` states |
| `IC3.counterexample_of_bad_initial_state` | the `initial_state_is_bad()` exit reports length 1 correctly |
| `IC3.Step.preserves_valid` | every action of `solve`/`block_frame`/`propagate` preserves the frame and queue invariants |
| `IC3.liftsInto_of_query`, `IC3.bad_of_query` | the lifting query of `lift` delivers what the two obligation-pushing steps assume: a cube of predecessors, and in `solve_bad` a cube of bad states |
| `IC3.justified_of_core` and friends | the *semantic* step from a query answer to `Justified` — the literal-level bookkeeping of `repair_init` and MIC supplies its `cube ⊆ reduced ⊆ core` hypotheses and is audited, not proved |
| `IC3.no_infinite_strengthening` | at a fixed depth, only finitely many *effective* steps are possible |
| `IC3.measure_le` | the explicit bound on those: `(depth + 1) · |S|` |

From the initial configuration, every step the implementation can take
preserves the invariants, and both verdicts are correct in any configuration
those steps can reach. The clause a `block` step stores is left free subject
to `Justified`, so every choice the generalization heuristics could make is
admissible, and `Generalize.lean` supplies the semantic half of that
obligation from the query answers.

Two links in that chain are hypotheses rather than theorems, and both are
visible in the statements rather than buried:

* **`hshrink` on the two blocking steps** — that `add_clause`'s deletion of
  subsumed clauses removes no state from any frame. For a deletion this is
  the step from `subsumes`'s sorted-vector inclusion to semantic implication,
  and clauses here are opaque state predicates, so the model has no
  vocabulary for it. Carried as an explicit audit obligation; a cube/clause
  syntax layer would turn it into a theorem.
* **`cube ⊆ reduced ⊆ core` in `Generalize.lean`** — the literal bookkeeping
  of `repair_init` and MIC, same reason.

Everything else between the C++ and the two verdict theorems is proved.

### Open: termination of the inner loop

One half is proved: the measure "states left in the frames" strictly
decreases on every *effective* step, so only finitely many of those can happen
at a fixed depth (`no_infinite_strengthening`, bounded by `measure_le`).

The missing half is that the loop cannot cycle while taking steps that are
*not* effective. `is_blocked` does not rule them out: it is a syntactic
subsumption test, so when `F_level` already excludes a cube by a conjunction
of stored clauses and no single one subsumes it, the engine blocks it again
and no frame loses a state. The genuine bound there is combinatorial —
finitely many distinct clauses over finitely many latches — and needs the
clause syntax layer.

The second gap is the queue. The loop re-pushes the same cube at the same
level after finding a predecessor:

```cpp
obligations.push({pred.value(), level - 1, depth + 1});
obligations.push({std::move(cube), level, depth});
```

so "the level strictly decreases" does not discharge it. Closing it needs the
queue's pop order in the model, which `Algorithm.lean` abstracts away —
abstracting it is also what makes the soundness results independent of the
priority-queue heuristic.

## Modules

| File | Models | Contents |
|---|---|---|
| `IC3/Basic.lean` | the netlist as a transition system | `Pred`, `TS`, reachability, `Safe`, `Trace`, `Counterexample`, `ReachesBadIn` |
| `IC3/Frames.lean` | `frame_clauses`, `get_solver` | the delta encoding of `F_0 … F_depth`, `Invariant`, `BadBlocked`, `Justified`, the three frame updates |
| `IC3/Soundness.lean` | `propagate()`'s convergence test | `safe_of_converged` |
| `IC3/Refutation.lean` | `proof_obligationt`, `block_frame` | `Obligation`, `Obligation.Sound`, `LiftsInto`, the length-`depth + 1` theorem |
| `IC3/Lift.lean` | `lift`, the inputs and the constraints of the netlist | `Netlist`, `Denotes`, `PredecessorQuery`, `BadQuery`, `liftsInto_of_query`, `bad_of_query`, `AssertedQuery`, `asserted_tied_input_unsound`, `asserted_dead_end_unsound` |
| `IC3/Generalize.lean` | `relative_induction`, `repair_init`, `generalize`, `ctg_down` | `justified_of_core`, `justified_of_unreachable`, `Justified.mono_down`, `blocked_of_superset` |
| `IC3/Algorithm.lean` | `solve`, `block_frame`, `propagate` | `Config`, `Valid`, the `Step` relation, `Step.preserves_valid`, the two verdict theorems |
| `IC3/Termination.lean` | the `while(true)` loops | `Enumerated`, `card`, the frame measure, `no_infinite_strengthening` |
| `IC3/Sanity.lean` | — | concrete runs of both verdicts, and the anti-vacuity obligations |

## Findings from the modelling

* **`lift` was unsound with the transition constraints asserted in the
  lifting solver; #2642 fixes it.** The query fixes the input values of the
  query solver's model. A state that violates a transition constraint under
  those values has no successor under them and satisfied the query
  vacuously, so a lifted cube could contain states that are not
  predecessors, or, in `solve_bad`, not bad. There are two kinds of such
  states:
  * a state that has a successor, but not for the fixed values, because a
    constraint ties an input to the state (`asserted_tied_input_unsound`,
    `asserted_bad_unsound`). The netlist has such inputs whenever a latch's
    next state is given by a constraint rather than a function, e.g., SMV
    `TRANS c ? next(x) = … : next(x) = …`, and the loop copies of
    `--liveness-to-safety`;
  * a state that has no successor for any input
    (`asserted_dead_end_unsound`).

  Left-totality, the assumption this development started with, rules out
  the second kind only. `regression/ebmc/ic3/transition_constraint1`
  (#2641), `transition_constraint2` and `transition_constraint3` are wrong
  `REFUTED` verdicts caused by it. #2642 keeps the transition constraints
  out of the lifting solver and adds them to the lift target, as was done
  for the invariant constraints already, so the query proves them:
  `liftsInto_of_query` and `bad_of_query` need no totality. `AUDIT.md` §3.1.
* **Restricting the solver's decisions breaks the SAT oracle for auxiliary
  variables.** See assumption 1 above and `AUDIT.md` §3.8. This is open.
* **The negated cube in the relative-induction query is load bearing.**
  `relative_induction` asserts `¬cube` at the current frame under an
  activation literal, so it establishes only `F_j ∧ c ∧ T ⟹ c'`. An earlier
  version of `Justified` demanded the stronger `F_j ∧ T ⟹ c'` and could not
  have justified a single real `block` step. The weaker form is legitimate
  because of the delta encoding: a clause stored at level `j + 1` is part of
  `F_j` too. `AUDIT.md` §2.1.
* **Frame monotonicity and the step property are free.** `F_i ⊆ F_{i+1}` and
  `F_i ∧ T ⊆ F_{i+1}` follow from the delta representation
  (`Frames.F_mono`, `Invariant.next_mem_succ`); they are not invariants the
  code has to maintain.
* **Level-0 clauses never need to be relatively inductive**, which is exactly
  what `block_frame`'s `if(level == 0)` branch provides.
* **The frame sequence is not a safety certificate between `new_frame()` and
  the end of `block_frame`**, which is why `BadBlocked` is separate from
  `Invariant`.
* **A constructor hypothesis must not be stronger than what the query
  delivers.** That direction is silent: the proofs still go through, but the
  real transition stops being an instance of `Step` and the theorems quietly
  stop applying to the code. Three instances were caught this way:
  `Justified` (above); the frame updates, which originally described the new
  clause sets *exactly* and so excluded every run in which `add_clause`
  deleted a subsumed clause, i.e. the common case; and the two
  obligation-pushing steps, which demanded that the pushed cube lies in the
  frame its query ran in. That holds for the state the solver returns, not
  for the cube `lift` widens it to, so it excluded every run in which a
  lifted cube leaves its frame. `AUDIT.md` §2.4.
* **`extract_state`'s don't-care skipping is sound only because every latch is
  a decision variable.** The unsat-core path of `lift` is safe either way, but
  its SAT fallback `return result.empty() ? full_state : result;` is sound
  only if `full_state` is a single state. A change that stops the solver from
  deciding every latch — such as restricting decisions to a cone of influence
  — breaks it. `AUDIT.md` §3.5.

## Anti-vacuity

A development like this fails most easily by proving something true about
nothing, so `IC3/Sanity.lean` is part of the proof:

* `latch_run` / `latch_safe_via_run` — a complete `PROVED` run built from
  `Step` constructors, following `solve()` through both frames: per frame a
  `new_frame`, a bad cube, a `block` and a drop. The second `block` deletes
  the clause that the first one stored, so `hshrink` is exercised where it
  is not trivial;
* `counter_run` / `counter_counterexample_via_run` — a complete `REFUTED` run,
  again through both frames: a `block` in frame 1, then the bad cube and two
  predecessor obligations in frame 2, with a concrete 3-state counterexample;
* `latch_block_strengthens` — a real step satisfying `Strengthens`, so the
  termination measure is not a statement about an empty set;
* `counter_frames_almost_invariant` — for an unsafe system, every hypothesis
  of `safe_of_converged` except `BadBlocked` holds, so that one carries
  weight;
* `asserted_tied_input_unsound`, `asserted_dead_end_unsound` — systems in
  which the lifting query with the constraints asserted lets through a cube
  that `LiftsInto` rejects, so the constraint conjunct of `PredecessorQuery`
  carries weight; `asserted_bad_unsound` is the same for `BadQuery`;
* `predecessorQuery_tied_input`, `predecessorQuery_dead_end` — on the same
  systems, the query with the constraints in the target lifts the genuine
  predecessor and rejects the over-generalized cube;
* `liftsInto_is_needed` — weakening `LiftsInto` to "the target is non-empty"
  makes the predecessor-obligation lemma false.
