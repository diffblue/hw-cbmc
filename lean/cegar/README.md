# CEGAR

Machine-checked soundness proof of the localization-abstraction CEGAR
engine `--cegar` (`src/ebmc/cegar/`), in the style described in
[`doc/LEAN-FOR-EBMC.md`](../../doc/LEAN-FOR-EBMC.md): spec-and-audit, with
Lean core only (no Mathlib).

Audited C++: `src/ebmc/cegar/` at commit `c2a45cf2b` (the
`EBMC: --cegar is a localization-abstraction CEGAR engine` commit).

## Layout

| Directory | Contents |
|---|---|
| `Cegar/Spec/` | What is claimed. `Design.lean`: netlists, runs of the abstract model with visible latches `V`, counterexamples, `Holds`. `Queries.lean`: what the solver queries of `verify` establish, and the support hypotheses. |
| `Cegar/Impl/` | `Refine.lean`: the model of `initial_abstraction` and `refine`. |
| `Cegar/Proof/` | `Abstraction.lean`, `SimplePath.lean`, `Precision.lean`, `Refine.lean`, and `Soundness.lean`, which states one theorem per verdict. |

## The model

A state is a valuation of the latches; everything else that is free in a
timeframe (inputs, nondeterministic AIG variables) is the input of the
timeframe. The initial-state constraint holds in timeframe 0; the in-state
constraints, the transition constraints and the assumptions hold in every
timeframe. In the abstract model with visible latches `V`, only the latches
in `V` are joined with their next-state function between timeframes, as in
`bmc_cegart::unwind_timeframe`; the concrete model has all latches visible,
as in `bmc_cegart::simulate`.

## What is proved

* `abstraction_sound`: if the property holds in the abstract model, it
  holds in the concrete model.
* `shortcut`, `shortest_simple`: when the visible states of a
  counterexample agree in timeframes `1 ≤ i < j`, the timeframes
  `i, ..., j-1` can be cut out. Hence, a shortest counterexample has pairwise
  different visible states in timeframes `1, 2, ...`. Timeframe 0 is
  excluded, since the initial-state constraint restricts the latches that are
  not visible in timeframe 0 only; this is why `verify` starts the
  simple-path constraint of the base instance at timeframe 1.
* `simple_path_sound` (verdict `verdict_proved_simple_path`): no
  counterexample with length `< k` with pairwise different visible states in
  timeframes `1, ..., j`, and no run with length `k` from an initial state
  with that property, imply that the property holds.
* `k_induction_sound` (verdict `verdict_proved_induction`): no such
  counterexample with length `≤ k`, and no run with length `k` from any
  state with pairwise different visible states in timeframes `0, ..., k`
  that satisfies the property in timeframes `0, ..., k-1` and violates it in
  timeframe `k`, imply that the property holds.
* `bounded_sound` (verdict `verdict_bounded`, `--bound k`): no concrete
  counterexample with length `≤ k`.
* `verdict_refuted`: the run that `simulate` finds is a concrete
  counterexample.
* `precise_of_closed`, `refine_none_closed`, `verdict_precise`: once
  `refine` finds no latch to add, the visible latches are closed under the
  dependencies of the next-state functions and contain the support of the
  property and the constraints, and every abstract counterexample can be
  replayed on the concrete model. So the branch "spurious counterexample on
  precise abstraction" in `bmc_cegart::operator()` is unreachable.
* `refine_decreases`: every refinement step makes a latch visible that was
  not, so the CEGAR loop terminates.

The solver is an oracle: "unsatisfiable" is the statement in
`Spec/Queries.lean`. The statements are those of the clauses that the
incremental solver instances hold when the query is asked: the base
instance at bound `k` has the simple-path constraints for all pairs of
timeframes in `1, ..., k`, so its counterexample check is `NoSimpleCex`, not
the plain BMC check. The proofs account for that.

## Assumptions and what is not modelled

* `NextReads` and `PropConsReads`: `bmc_cegart::support` computes the latches
  in the combinational support of an AIG literal. The proof takes as
  hypotheses that the next-state function of `l` reads only the latches in
  `deps l`, and that the property, the assumptions and the constraints read
  only the latches that `initial_abstraction` makes visible. The AIG and the
  traversal are not modelled.
* A counterexample is a finite run, as in the bit-level BMC engine. A
  refutation whose last state has no successor that satisfies the
  constraints is not a counterexample on infinite paths; the proved verdicts
  hold for both readings.
* Not modelled: the translation to the netlist, the unwinding into CNF, the
  SAT solver, the order of the queries within a bound, the per-property
  loop in `bmc_cegar`, the handling of unsupported properties and
  assumptions, and the trace output.

## IC3 and BDDs for the abstract model

With `--ic3` or `--bdd`, the abstract model is checked by the IC3 solver or
by BDD-based backward reachability instead of BMC
(`src/ebmc/cegar/abstract_engines.cpp`), on a netlist in which the
next-state function of each latch that is not visible is a fresh input.
This is the abstract model of `abstraction_sound`; the proved verdicts then
rest on the correctness of those engines (see `lean/ic3` and
`lean/bdd_engine`) and are not proved here. An abstract counterexample
from these engines is checked on the concrete model in the same way as one
from BMC, and hence, `verdict_refuted` and `verdict_precise` apply.

## Building

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean

`Axioms.lean` must report only `propext`, `Classical.choice` and
`Quot.sound`.
