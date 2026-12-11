# Joint induction

Machine-checked soundness proof of `--joint-induction`
(`src/ebmc/joint_induction.cpp`, `joint_inductiont::induction_step`), in the
style described in [`doc/LEAN-FOR-EBMC.md`](../../doc/LEAN-FOR-EBMC.md):
technique (A), spec-and-audit, with Lean core only (no Mathlib).

Audited C++: `src/ebmc/joint_induction.cpp`: `induction_step` of the
`EBMC: experimental --joint-induction engine` commit (`d5c97046`), and the
incremental step and `induction_step_non_incremental` of the
`EBMC: incremental joint induction step` commit (`2b4b09c8`). To check that a
function has not changed since, use for example

    git log --oneline -L :induction_step:src/ebmc/joint_induction.cpp 2b4b09c8..HEAD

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
  the cluster length as measure). `dropped_ne_nil`: with a witness of the
  step formula, `dropped == 0` is not taken, so the give-up branch is only
  for solvers that cannot deliver a model.

The decision procedure is an *oracle with evidence*, not a `Bool`: "unsat"
is the statement `StepUnsat`, "sat" comes with a path satisfying the step
formula.

A counterexample is an infinite path, as everywhere in ebmc. Finite
unrollings (base and step) are statements about finite paths; every finite
prefix of an infinite path is such a path, so dead ends cannot make the
engine claim more than the infinite-path semantics gives.

## Assumptions and what is not modelled

* `hbase`: each property of the cluster passed the induction base, i.e.
  `bmc` with bound `k` reported `PROVED_WITH_BOUND`, with the user's
  assumptions in force. The BMC encoding is not modelled.
* `hQ`: the other step assumptions are properties proved *without bound*
  earlier (`step_assumptions`). `PROVED_WITH_BOUND` ones must not be used,
  and a proved `cover` says the opposite; the proof needs the hypothesis,
  and the audit has to check the filter in `step_assumptions`.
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
