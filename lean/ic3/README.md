# Lean proof of the IC3 engine

A machine-checked correctness proof of the IC3/PDR algorithm implemented in
`src/new-ic3/ic3_solver.cpp`. Written for a human reader: every definition
carries a docstring, every module quotes the C++ it models, and the theorem
statements are meant to be understandable without reading any proof.

Audited C++ revision: `c4ace91ddbe284246d6f11ddd423de39013dcaf1`.
The line-cited audit against that revision is in [`AUDIT.md`](AUDIT.md).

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
2. **The netlist/CNF encoding faithfully represents the design.** This
   includes left-totality of the transition relation, which `lift` relies on
   (see the comment in `initialize_base_cnf`) and which nothing checks.
3. **The C++ has no undefined behaviour**, and `IctMinisat`'s `releaseVar`,
   `conflict` core and `model` behave as documented.

Beyond the assumptions, these parts of the implementation are deliberately
not modelled, because they cannot affect a verdict if the queries they feed
answer correctly: the per-frame solver construction and CNF replay, the
activation-literal protocol and `releaseVar`, the Bloom-filter signature in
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
| `IC3/Generalize.lean` | `relative_induction`, `repair_init`, `generalize`, `ctg_down` | `justified_of_core`, `justified_of_unreachable`, `Justified.mono_down`, `blocked_of_superset` |
| `IC3/Algorithm.lean` | `solve`, `block_frame`, `propagate` | `Config`, `Valid`, the `Step` relation, `Step.preserves_valid`, the two verdict theorems |
| `IC3/Termination.lean` | the `while(true)` loops | `Enumerated`, `card`, the frame measure, `no_infinite_strengthening` |
| `IC3/Sanity.lean` | — | concrete runs of both verdicts, and the anti-vacuity obligations |

## Findings from the modelling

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
  stop applying to the code. Two instances were caught this way — `Justified`
  (above), and the frame updates, which originally described the new clause
  sets *exactly* and so excluded every run in which `add_clause` deleted a
  subsumed clause, i.e. the common case.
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
  `Step` constructors: two `new_frame`s, a bad cube, a `block`, a drop;
* `counter_run` / `counter_counterexample_via_run` — a complete `REFUTED` run
  with a concrete 3-state counterexample;
* `latch_block_strengthens` — a real step satisfying `Strengthens`, so the
  termination measure is not a statement about an empty set;
* `counter_frames_almost_invariant` — for an unsafe system, every hypothesis
  of `safe_of_converged` except `BadBlocked` holds, so that one carries
  weight;
* `liftsInto_is_needed` — weakening `LiftsInto` to "the target is non-empty"
  makes the predecessor-obligation lemma false.
