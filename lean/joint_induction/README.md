# Joint induction

Machine-checked soundness proof of `--joint-induction`
(`src/ebmc/joint_induction.cpp`, `joint_inductiont::induction_step`), in the
style described in [`doc/LEAN-FOR-EBMC.md`](../../doc/LEAN-FOR-EBMC.md):
technique (A), spec-and-audit, with Lean core only (no Mathlib).

Audited C++: `src/ebmc/joint_induction.cpp` as of the last commit that
changed this directory, git blob `dff81c62919ab6fd8fcf8e309002074f3d28b908`.
The blob is given, and not the commit, as the hash of a commit changes when a
branch is rebased. The file is unchanged if the following prints that hash:

    git rev-parse HEAD:src/ebmc/joint_induction.cpp

If it does not, the commits that changed a function since are given by, for
example,

    f=src/ebmc/joint_induction.cpp
    git log --oneline -L :induction_step:$f \
      $(git log -1 --format=%h -- lean/joint_induction)..HEAD

The audited functions are `induction_step` (the incremental step) and
`induction_step_non_incremental`.

## Layout

| Directory | Contents |
|---|---|
| `JointInduction/Spec/` | What is claimed; no code is modelled. `System.lean`: transition systems, paths, `Holds` (what `PROVED` means). `Checks.lean`: what the two solver queries (induction base, joint step) establish. |
| `JointInduction/Impl/` | `Step.lean`: the model of `induction_step`, with the C++ quoted in the module header. `Incremental.lean`: the incremental query. |
| `JointInduction/Proof/` | `Step.lean`: properties of the loop. `Soundness.lean`: the k-induction argument. `Incremental.lean`: the incremental query equals the plain one. |

## What is proved

* `induction_step_sound`: every property that `induction_step` marks `proved`
  holds (`Holds`) on all infinite paths from an initial state that satisfy
  the user's assumptions, for any `k`.
* `inductionStep_unsat`: the step query is unsatisfiable for exactly the set
  of properties marked `proved`. The step is checked for the set that is
  reported, not for a superset; this is the point of the dropping loop.
* `inductionStep_partition`: every property of the cluster ends up `proved`
  or `inconclusive`.
* The loop terminates (Lean accepts `inductionStep` as a total function, with
  the cluster length as measure).
* `dropped_ne_nil`: if the handle of every property that the witness of the
  step formula violates in timeframe `k` reads false, then `dropped == 0` is
  not taken. The give-up branch is only for decision procedures that do not
  give these values.

The decision procedure is an *oracle with evidence*, not a `Bool`: "unsat"
is the statement `StepUnsat`, "sat" comes with a path satisfying the step
formula.

The first three results hold whichever properties the loop drops. The outcome
of `solver.get(handles[i]).is_false()` is an arbitrary function `handleFalse`
in the model, which need not agree with the witness; only `dropped_ne_nil`
has a hypothesis about it.

## The solver queries, and states without successor

A counterexample is an infinite path, as everywhere in ebmc. The two solver
queries (base and step) are about finite paths, and `Spec/Checks.lean` says
which: `k + 1` timeframes *and a transition out of the last one*. `unwind`
adds the transition constraint in every timeframe, including the last, so
that the state in timeframe `k` has a successor.

This matters when a state has no successor (a dead end, e.g., owing to an
SMV `TRANS` constraint). For

    VAR x : 0..3;
    INIT x = 0
    TRANS (x = 0 & next(x) = 0) | (x = 1 & next(x) = 2)
    LTLSPEC G x != 2

`--joint-induction --bound 1` reports `PROVED`: the step is unsatisfiable, as
the state `x = 2` has no successor. A specification of the step with `k`
transitions is satisfied by the path `1, 2`, and "unsat" would then claim
more than the solver has established.

The proof needs no assumption about dead ends, reachable or not. Every window
of an infinite path has the further transition, so the queries, as specified,
are exactly what the induction over an infinite path uses.

## Assumptions and what is not modelled

* `hbase`: each property of the cluster passed the induction base, i.e.
  `bmc` with bound `k` reported `PROVED_WITH_BOUND`, with the user's
  assumptions in force. The BMC encoding is not modelled.
* `hQ`: the other step assumptions are properties proved *without bound*
  earlier (`step_assumptions`), with the same user assumptions.
  `PROVED_WITH_BOUND` ones must not be used, and a proved `cover` says the
  opposite; the proof needs the hypothesis, and the audit has to check the
  filter in `step_assumptions`. Audited: `is_proved()` is the status `PROVED`
  only, and `supported` rejects `cover`. With `--joint-induction` given on
  the command line no property is `PROVED` when the engine starts, so there
  are no such assumptions, and no regression test has one. A caller of
  `joint_induction(k, ...)` that passes `PROVED` properties has to make sure
  that `hQ` holds for them.
* The in-state constraints of the transition system (`trans_expr.invar()`:
  SMV `INVAR`, and the definitions of Verilog wires) are not a part of
  `System`. `unwind` adds them in the timeframes `0, ..., k`, exactly as the
  step does for the user's assumptions; they are to be read as members of
  the list of user assumptions.
* Not modelled: the choice of the cluster in `operator()`, handling of
  unsupported assumptions and properties, `instrument_past`, cone of
  influence, `unwind`/`instantiate`, and the solver. That `p` and its
  `instantiate`d copies denote the same predicate in every timeframe is
  assumed by `StepCex`.
* Properties are state predicates `AG p`; `p` has no temporal operator.

## Incremental step

The SAT-solver path of `induction_step` unwinds once, and enables the
properties with guard literals and an activation literal
(`Impl/Incremental.lean`). The surrounding loop is the same function as
before; `Proof/Incremental.lean` proves

* `incCex_iff`: for a cluster inside the original one, the incremental
  query is satisfiable exactly when the non-incremental one is;
* `inductionStep_ofInc_eq`: the loop asks the solver only about sub-clusters
  of the original cluster, so the result does not depend on any answer
  outside that domain (`inductionStep_congr`);
* `incremental_step_sound`: the soundness theorem for the incremental
  engine.

Activation literals of earlier iterations are not carried in the model: they
are not assumed afterwards, and their clauses `a ==> ...` constrain nothing.
`induction_step_non_incremental` (SMT back ends) is the model of
`Impl/Step.lean`; `step_trans` (cone of influence) is not modelled.

## Building

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean

`Axioms.lean` must report only `propext`, `Classical.choice` and
`Quot.sound`.
