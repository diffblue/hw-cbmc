# Audit: `src/ic3/ic3_solver.cpp` against the Lean model

Audited revision: **`162c44de`**, file `src/ic3/ic3_solver.cpp` (1006 lines)
and `ic3_solver.h` (203 lines).
Model: `lean/ic3/`.

The audit was done against `c4ace91d`, when this engine was `--new-ic3` in
`src/new-ic3/`.  `4c3d071c` made it the default `--ic3` engine and moved it
to `src/ic3/`; the previous engine is now `--old-ic3` in `src/old-ic3/`.  The
solver changed only in its include path and include guard.  The later
changes, each re-audited:

* `0a76b1d3`, eager pushing in `block_frame` (from line 949), modelled by the
  generalized `Step.block` (see 3.7);
* `8bfefd09`, the parent-lemma optimization in `generalize`, which changes
  the order in which MIC tries to drop literals and nothing else (see 4.2);
* `c801b37d`, the recycling of frame solvers in `get_solver` (see 5.4);
* `162c44de` (#2642), the lifting solver and the lift target (see 3.1).

Line citations are for the revision above.  The commit that adds this proof
also gives the modelled functions comments that name their Lean model and
theorems; those shift the line numbers and change no code.

Freshness check for any function in the table:

```bash
git log --oneline -L :<function>:src/ic3/ic3_solver.cpp 162c44de..HEAD
```

The commit that adds this proof shows up for most functions, since it adds
the comments mentioned above; any other commit means the audit entry is
stale. Pass the bare function name — `git` splits on `:`, so the
`ic3_solvert::`-qualified form fails.

Classification used below:
`MATCH` · `SOUND-OPT` (extra C++ behaviour, proved harmless) ·
`INCOMPLETENESS` (may lose convergence or minimality, never soundness) ·
`LEAN-GAP` (the model was too coarse or wrong) · `SUSPECTED-BUG` ·
`UNMODELLED` (deliberately out of scope).

---

## 1. Correspondence table

| C++ | Lean | Class |
|---|---|---|
| `solve()` frame loop | `Step.newFrame`, `Steps` | MATCH |
| `solve()`: `initial_state_is_bad()` → `refuted(1)` | `counterexample_of_bad_initial_state` | MATCH |
| `solve()`: `propagate()` true → `PROVED` | `safe_of_run` | MATCH |
| `block_frame`: `solve_bad(k)` → push at depth 0 | `Step.pushBad` | MATCH |
| `block_frame`: `is_blocked` → `continue` | `Step.drop` | MATCH |
| `block_frame`: `init_intersects(cube)` → `refuted(depth+1)` | `counterexample_of_run` | MATCH |
| `block_frame`: `level == 0` → `add_clause(0, …)` | `Step.blockAtZero` | MATCH |
| `block_frame`: predecessor found → two pushes | `Step.pushPredecessor` | MATCH |
| `block_frame`: blocked → eager push to `push_to`, `add_clause(push_to, …)`, re-queue at `push_to+1` | `Step.block` (storage level `m`) | MATCH, see 3.7 |
| `propagate()`: push a clause up | `Step.propagate` | MATCH |
| `propagate()`: `frame_clauses[i].empty()` → converged | `F_succ_subset_of_empty_delta` | MATCH |
| delta frames (`frame_clauses`, `get_solver`) | `Frames.F` | MATCH |
| `relative_induction` unsat core → `core` | `justified_of_core` | MATCH |
| `relative_induction` `to_next(l).is_false()` branch | `justified_of_unreachable` | MATCH |
| `relative_induction` `if(core.empty()) core = cube;` | `justified_of_cube` | MATCH |
| `repair_init` | `justified_of_core` (the `reduced` parameter) | MATCH |
| `generalize` / MIC literal dropping | `justified_of_core` + `blocked_of_superset` | MATCH |
| `ctg_down` join step | `justified_of_core` | MATCH |
| `ctg_down` CTG `add_clause(min(level+1, size-1), …)` | `Justified.mono_down` for the level only | UNMODELLED, dead at `CTG_MAX = 0`, see 4.3 |
| `lift` (predecessor) | `PredecessorQuery`, `liftsInto_of_query` | MATCH since #2642; was a bug, see 3.1 |
| `lift` (against the property, in `solve_bad`) | `BadQuery`, `bad_of_query` | MATCH since #2642; was a bug, see 3.1 |
| `add_clause` subsumption deletion | `Step.block`'s `hshrink` | MATCH + audit obligation, see 3.2 |
| `add_clause` redundancy early return | `Step.block` with `f' = f` | MATCH, see 3.6 |
| `is_blocked` syntactic subsumption | `blocked_of_superset` | INCOMPLETENESS, see 4.1 |
| `init_intersects` fast path | — | UNMODELLED, can flip a verdict, see 3.3 |
| level-ordered `std::priority_queue` | `Obligation.sound_requeue`, queue as a list | SOUND-OPT, see 3.4 |
| `MIC_FAIL_MAX`, activity sort, `JOIN_MAX`, `CTG_MAX` | clause left free in `Step.block` | INCOMPLETENESS, see 4.2 |
| `extract_state` skipping don't-care bits | — | SOUND-OPT with a precondition, see 3.5 |
| `constraint_lit` protocol | `Netlist.con` for `lift`; otherwise partly, see 5.1 | LEAN-GAP |
| `new_minisat_solver`: decisions restricted to latches and inputs | assumption 1 of `README.md` | SUSPECTED-BUG, confirmed by `division1`; see 3.8 |
| frame-solver construction and recycling, `releaseVar`, Bloom signature, `recording_cnft` replay, statistics | — | UNMODELLED |
| netlist → CNF (`unwind`), `bmc_map`, `collect_latches_and_inputs` | — | UNMODELLED (stated assumption) |

---

## 2. Findings in the model, fixed during the audit

### 2.1 `Justified` was stronger than what the implementation establishes — **fixed**

The first version of `Justified` demanded

> `F_j ∧ T ⟹ c'`

while `relative_induction` runs the query with the *negated cube asserted at
the current frame*:

```cpp
if(WITH_NEGATED_CUBE)
{
  // Activation literal for ¬cube at timeframe 0
  act = mkLit(S.newVar());
  ...
}
```

so what it establishes is only `F_j ∧ c ∧ T ⟹ c'`. Had the model stayed as it
was, no `block` step of the real implementation could have been justified.

`Justified` now carries the `c s` hypothesis. Worth recording *why* the
assumption is legitimate: in the delta encoding a clause stored at level
`j + 1` also belongs to `F_j`, so `Invariant.lemmas_relatively_inductive`,
which quantifies over the *updated* frames, is equivalent either way. The
proof of `Invariant.of_strengthening` now discharges the hypothesis with
`Frames.lemma_mem`. This is the one place where the delta encoding is load
bearing for soundness rather than merely convenient.

### 2.2 `TS.bad` is input-existential — **fixed (documentation)**

`prop_current` may depend on the inputs, and `solve_bad` lifts against it with
the query solver's input values fixed. A state is therefore bad when *some*
input falsifies the property, exactly as `TS.next` is input-existential. The
model always used it that way; only the docstring claimed otherwise, which
would have misled a reader into thinking `Counterexample` does not account for
input choices. It does: the witnessing inputs exist by construction.
`Denotes.bad` in `Lift.lean` now states this reading, and `bad_of_query`
derives the cube of bad states from the lifting query.

### 2.3 `top_frame_excludes_bad` cannot be an invariant — **fixed (restructured)**

`new_frame()` appends a frame with no clauses, so the new top frame contains
every state, bad ones included, until `block_frame(k)` is done. Keeping that
property as a field of `Invariant` would have made `Step.newFrame`
unprovable. It is now a separate predicate, `BadBlocked`, supplied at the
point `solve_bad(k)` returns unsat. The split documents a real property of the
algorithm: between `new_frame()` and the end of `block_frame`, the frame
sequence is *not* a safety certificate.

### 2.4 The pushed cubes were required to lie in their frame — **fixed**

`Step.pushBad` and `Step.pushPredecessor` used to carry a hypothesis
`hframe`: the bad cube is contained in `F_k`, and the predecessor cube in
`F_{level-1}`, on the grounds that `solve_bad(k)` and
`solve_relative(level - 1, …)` run their queries in those solvers.

That is true of the state the solver returns, and false of what is pushed.
Both functions hand the state to `lift`, and the lifted cube is the unsat
core of a query that does not mention the frame: it keeps the literals
needed to reach the target, not the ones a frame clause needs. On
`regression/ebmc/ic3/proved1.sv`, 3 of the 9 lifted cubes contain states
outside the frame their query ran in.

So every run in which a lifted cube leaves its frame was not a `Steps`
chain, and neither verdict theorem applied to it. No proof used the
hypothesis, so it is removed. This is the third instance of a constructor
hypothesis that was stronger than what the implementation has.

---

## 3. Sound, but relying on a precondition worth stating

### 3.1 `lift`'s postcondition — **was unsound, fixed by #2642**

`lift(query_solver, full_state, target_clause)` asserts
`act → target_clause ∨ ¬constraint_lit` in a solver holding the base CNF, then
assumes `act`, the query solver's input values, and `full_state`. Unsat
therefore means

> `state ∧ inputs ∧ CNF ⟹ ¬target_clause ∧ constraint_lit`

Since #2642 the base CNF is the AIG only:

```cpp
unwind_options.add_constraints = false;
unwind_options.add_transition_constraints = false;
```

and `constraint_lit` is the conjunction of the invariant constraints
(`netlist.constraints`) and the transition constraints
(`netlist.transition`). The AIG gives every gate and every next-state function
as a total function of the latches and the inputs, so the left-hand side is
satisfiable for every state and every input: the implication cannot hold
vacuously.

* For a predecessor, `target_clause = {¬l' : l ∈ cube}`. Every state of the
  lifted cube satisfies the constraints under the fixed input values, and its
  successor under them is in the cube. This is `PredecessorQuery`, and
  `liftsInto_of_query` gives `LiftsInto`. `liftsInto_is_needed` in
  `Sanity.lean` shows the transition part cannot be dropped from `LiftsInto`.
* In `solve_bad`, `target_clause = {prop_current}` with
  `prop_current = ¬c_all ∨ P`. Every state of the lifted cube satisfies the
  constraints and falsifies the property under the fixed input values. This
  is `BadQuery`, and `bad_of_query` gives `cube ⊆ ts.bad`.

Neither theorem needs the transition relation to be left-total. Two things
remain audit obligations. `Denotes` has to hold of the netlist, which is the
stated encoding assumption. And the queries are stated for one value of all
inputs: the inputs are decision variables, so the query solver's model
assigns each of them; an input without a value is left out of the
assumptions, which makes the answer hold for each of its values.

**The bug.** Until #2642, `unwind` asserted `netlist.transition` in the base
CNF regardless of `add_constraints`, so the lifting solver assumed the
transition constraints (`AssertedQuery`). A state that violates one of them
under the fixed input values has no successor under these values, satisfies
the implication vacuously, and MiniSAT's core can drop the literals that
exclude it. The C++ comment and the first version of this audit took
left-totality of `T`, i.e., a successor for *some* input, to rule that out.
It does not, and it is not checked either. There are two kinds of such
states:

* A transition constraint ties an input to the current state. That happens
  for every latch whose next state is given by a constraint instead of a
  function: the netlist uses a fresh input as its next-state literal, plus a
  transition constraint, e.g., for SMV
  `TRANS c ? next(x) = … : next(x) = …` and for the loop copies that
  `--liveness-to-safety` creates. The state has a successor, but not for the
  fixed input value. `asserted_tied_input_unsound` is the one-latch instance
  (`x' = i`, constraint `i = x`), and `asserted_bad_unsound` the same for
  `solve_bad`. `regression/ebmc/ic3/transition_constraint1` (#2641),
  `liveness-to-safety/passing3.new-ic3` (#2638) and
  `regression/ebmc/ic3/transition_constraint2` are wrong `REFUTED` verdicts
  caused by it.
* A state has no successor for any input. `asserted_dead_end_unsound` is the
  instance, and `regression/ebmc/ic3/transition_constraint3` the wrong
  `REFUTED`. Such a system is not left-total, which the engine used to
  assume; the lifting does not have to depend on that, and no longer does.

`liftsInto_of_assertedQuery` states the precondition that the asserted form
needs and that nothing provided: every state of the cube satisfies the
constraints under the fixed input values.

A first version of #2642 left the inputs in the AIG support of
`netlist.transition` free instead. That repairs the first kind of state
only.

### 3.2 `add_clause` deletes subsumed clauses, and leaves them in built solvers

Deleting from `frame_clauses[j]` a clause that the new one subsumes does not
change any frame's denotation, because the subsuming clause is stored at a
level `≥ j`. The comment "The subsumed clauses stay in already-built solvers,
which is harmless" is correct for the same reason — a solver holding a
redundant clause decides the same queries.

The model covers the deletion, but not for free. An earlier version of
`Step.block` described the new clause sets with an *iff*, which forbids any
removal: every `Step` then preserved every stored clause, so a run in which
the deletion fired was not a `Steps` chain at all and neither verdict theorem
applied to it. That is the common case, not a corner — the deletion scans
levels `0..level` while `is_blocked` scans `≥ level`, so it is not pre-empted.

The frame updates are now stated as one-directional provenance plus
`hshrink : ∀ j, f'.F ts j ⊆ f.F ts j`. `hshrink` is an **audit obligation**:
for a deletion it is exactly "the clause that subsumes implies the clause
deleted", i.e. the step from `subsumes`'s sorted-vector inclusion with its
Bloom pre-filter to semantic implication. Clauses in the model are opaque
state predicates, so this cannot be stated here; it is discharged by
inspecting `subsumes` and `negate_cube`, and a cube/clause syntax layer is
what would make it a theorem.

### 3.3 `init_intersects`'s syntactic fast path

With `init_is_unique_state` and all cube bits forced, the function answers
from `init_values` without a solver call. The model has no counterpart: it uses
`ts.init` directly. The equivalence of the fast path and the solver is a
property of `analyze_initial_state`, which establishes `init_values[i]` only
when flipping bit `i` makes the init solver unsat. Not modelled, low risk,
worth a unit test rather than a proof.

### 3.6 `add_clause`'s redundancy early return

```cpp
for(std::size_t j = level; j < frame_clauses.size(); j++)
  for(const auto &existing : frame_clauses[j])
    if(subsumes(existing, new_clause))
      return;
```

The frames are unchanged and the obligation is still re-queued. The general
form of `Step.block` covers it with `f' = f`: provenance and `hshrink` hold
trivially, and the constructor never requires the stored clause to appear in
the new frames.

At this revision the branch cannot fire from `block_frame` at all, and the
argument is worth recording because it is not obvious and CTG breaks it:
`is_blocked(cube, level)` has just returned false and scans exactly the levels
`≥ level` that the redundancy check scans, and `generalize` only ever drops
literals, so `negate_cube(generalized)` is a subset of `negate_cube(cube)` and
no clause at those levels can subsume it. The argument depends on the frames
not moving between the `is_blocked` test and the `add_clause` — which is
precisely what a CTG `add_clause` inside `generalize` would do.


### 3.7 Eager pushing stores the clause above `level`

```cpp
std::size_t push_to = level;
while(push_to < k && relative_induction(push_to, generalized, nullptr, false))
  push_to++;
add_clause(push_to, negate_cube(generalized));
if(push_to + 1 <= k)
  obligations.push({std::move(cube), push_to + 1, depth});
```

`Step.block` takes the storage level `m` (`push_to`) with `o.level ≤ m` and
`Justified cl m`.  The initial `solve_relative(level - 1, …)` gives
`Justified cl level`, and each successful loop query is relative induction
against `F_push_to`, which is `Justified cl (push_to + 1)`.  The loop does not
add clauses, so the frames do not move between `is_blocked` and `add_clause`
and the argument of 3.6 still holds for every level `≥ push_to ≥ level`.  The
loop's `relative_induction` calls overwrite `core`, which nothing reads
afterwards.  The re-queue level is free in `Step.block`.

### 3.4 The priority queue is a heuristic

`std::priority_queue` with `std::greater` on `level` decides *which*
obligation is popped. In the model the queue is a list and
`Obligation.sound_requeue` shows the level cannot affect obligation soundness,
so the pop order cannot affect either verdict. This is the theorem behind the
header's caveat that the counterexample is genuine but not necessarily
shortest.

### 3.5 `extract_state` skips don't-care bits — a live hazard for the COI work

```cpp
auto val = S.modelValue(to_minisat(latch.current));
...
// skip don't-care (unknown) bits — smaller cubes
```

If a latch is unassigned in the model, the returned "full state" is a *cube*,
not a single state. The unsat-core path of `lift` is safe either way, because
it proves the implication for the whole cube. The **SAT fallback is not**:

```cpp
return result.empty() ? full_state : result;
```

Returning `full_state` is sound only because that cube is a single state, and
that holds only because every latch is a decision variable:

```cpp
for(const auto &latch : latches)
  S->setDecisionVar(latch.current.var_no(), true);
```

Any change that stops the solver from deciding every latch breaks
`LiftsInto` for the fallback path. The COI/domain experiment recorded in the
project notes — a separate in-domain decision heap, deciding only the
assumption cone — does exactly that. If that work lands, `extract_state` and
the `lift` fallback must be revisited together. Not a bug at this revision;
flagged because the model makes the dependency explicit and the code does not.

### 3.8 Decisions are restricted to latches and inputs — **unsound with auxiliary variables**

```cpp
for(IctMinisat::Var v = 0; v < S->nVars(); v++)
  S->setDecisionVar(v, false);
for(const auto &latch : latches)
  S->setDecisionVar(latch.current.var_no(), true);
for(auto l : input_lits)
  S->setDecisionVar(l.var_no(), true);
```

(`new_minisat_solver`, lines 372–377.) The comment's argument, "AIG gates use
full Tseitin encoding, so BCP totalizes any latch+input assignment", holds
for the gates. It does not hold for AIG variable nodes that are neither
latches nor inputs of the netlist's variable map. `build_property_literal`
and the conversion of the assumptions in `ic3_engine.cpp` use
`aig_prop_constraintt`, whose `new_variable()` creates such nodes, e.g., for
the quotient and the remainder of a division, and ties them to the state by
entries of `netlist.constraints`. The solver never decides them, stops with
them unassigned, and reports "satisfiable" for an assignment that does not
satisfy these constraints.

So assumption 1 of `README.md` fails for the frame solvers and the lifting
solver on such a netlist. `regression/ebmc/ic3/division1` is the KNOWNBUG
test: `x / 3 < 6` for a four-bit `x` is `REFUTED` with a counterexample of
length 5; `--k-induction` proves it, and so does `--ic3` once every variable
is a decision variable. A division in the design is not affected: there the
auxiliary variables are inputs of the variable map.

The model cannot see this, since the oracle's answers are hypotheses of the
step constructors. Open at this revision.

---

## 4. Incompleteness, not unsoundness

### 4.1 `is_blocked` is a syntactic test

A cube is reported blocked only if some stored clause *subsumes* its negation.
Semantic blocking by a conjunction of clauses is missed, so obligations are
sometimes re-processed. `blocked_of_superset` is the soundness side; the
incompleteness costs work, never correctness.

It does, however, cost the termination argument. A re-blocked cube yields a
clause that removes no state from any frame, so the step is not a
`Strengthens` and the frame measure does not move. `Termination.lean` used to
claim `is_blocked` supplied that effectiveness; it does not, and the
docstring now says so.

### 4.3 CTG's second `add_clause` is unmodelled, and dead

`ctg_down` calls `add_clause` from inside `generalize`
(`ic3_solver.cpp:727`), i.e. inside what the model treats as a single `block`
step. `Step.block` stores one clause at one level, so a second addition
cannot be expressed, and two `block` steps will not do either since each pops
the queue head. `Justified.mono_down` justifies the *clamped level*, not the
step.

With `CTG_MAX = 0` the branch is dead. Enabling it needs a new constructor,
and introduces a second problem in the same place: `Step.block`'s `hjust` is
evaluated against the pre-step frames, but after a CTG `add_clause` the
deciding `relative_induction` query runs against a strictly smaller
`F_{level-1}`, so the fact the solver returns would be *weaker* than the
constructor demands. That is the dangerous direction — the real transition
would not be an instance of `Step`. Since the project notes record enabling
CTG as the largest measured win available, this is the first thing to fix
before it is turned on.

### 4.2 Generalization strength

`MIC_FAIL_MAX = 2` aborts MIC after two consecutive failed drops, the sort by
parent lemma and activity fixes which literal is tried first, `JOIN_MAX = 3`
bounds the joins, and
`CTG_MAX = 0` disables CTG entirely. None of these can affect a verdict: in
`Step.block` the stored clause is arbitrary subject to `Justified`, so every
choice these heuristics could make is admissible. Note `CTG_MAX = 0` makes the
whole CTG branch of `ctg_down` dead code in the shipped configuration; it is
modelled anyway (`Justified.mono_down` covers its clamped level) because the
notes record that enabling it was the single largest measured improvement.

---

## 5. Open items

### 5.0 A fact the C++ has and the model records

`block_frame` dispatches `level == 0` before `solve_relative` is ever called,
so a predecessor step always has `level > 0`. This is not needed for
soundness — weaker hypotheses only enlarge the relation — but without it the
relation admits a level-0 obligation re-pushing itself at `0 - 1 = 0`
forever, with the frames untouched, which no termination argument can
survive. It is a constructor hypothesis, `Step.pushPredecessor`'s `hlevel`.

The solver state behind a pushed cube lies in the frame its query ran in.
The pushed cube does not, and the model no longer says so; see 2.4.

### 5.1 The `constraint_lit` five-case argument — partially modelled (LEAN-GAP)

The constructor comment claims that every obligation chain is a genuine
*constraint-satisfying* counterexample, by five separate routes: the initial
state via the init solver, each lifted cube via its lift core, each unlifted
full-state cube via the constraint unit in the frame solver that produced it,
and the bad state via the weakened property `prop_current = ¬c_all ∨ P`.

The model absorbs the constraints into `TS`: `init`, `next` and `bad` are all
read as already constrained. That is sound but it hides the argument, which is
the most intricate claim in the file and spread over four call sites.

`Lift.lean` makes the constraints explicit for the two uses of `lift`:
`Netlist.con` is `constraint_lit`, which since #2642 includes the transition
constraints, `PredecessorQuery` and `BadQuery` carry the constraint conjunct
that the lift core proves, and `Denotes` says how `TS` absorbs it. The other
routes, i.e., the init solver, the constraint unit of the frame solver for an
unlifted cube, and the weakened property in the frame query, are still read
off `TS`. Making those theorems needs the constraints as a separate
component of `TS`. Worth doing; not done.

The absorption is also asymmetric and the required reading has to be stated:
`Frames.F` is not constraint-restricted, while the C++ frame solvers assert
`constraint_lit` as a unit, so a query postcondition quantified over
`F ts j` covers more states than the unsat answer does. Sound only if
`TS.next s s'` carries the source state's constraints, which `Basic.lean` now
says.

### 5.2 `core` as shared mutable state — audit item, not a proof item

`relative_induction` writes the member `core`; `ctg_down` calls it in a loop;
`block_frame` then reads the `core` left by the *last* nested call:

```cpp
auto pred = solve_relative(level - 1, cube);
...
cubet generalized = generalize(level - 1, core);
```

Traced by hand at this revision the value read is the core of the intended
query: `solve_relative` → `relative_induction` sets `core` and returns, and
nothing runs in between. The functional model has no counterpart — `Justified`
is about the clause that *is* stored, whatever produced it — so this can only
ever be an audit item. It is the kind of coupling that a later edit breaks
silently; a reviewer should re-check it whenever `generalize` or `ctg_down`
changes.

### 5.3 Termination of the inner loop

`no_infinite_strengthening` proves that only finitely many steps can
strengthen a frame at a fixed depth. The remaining gap is that `block_frame`'s
inner loop cannot cycle *without* strengthening, which needs the queue's pop
order in the model. See `README.md`.

### 5.4 Not audited

`collect_latches_and_inputs`, `replay_base_cnf`, `to_next`, `negate_cube`,
`subsumes`/the Bloom signature, `average_clause_size` and the statistics
counters. These are encoding and bookkeeping; the first is part of the
stated netlist assumption, and the rest cannot affect the verdict if the
queries they feed answer correctly.

Three functions that used to be on this list have been looked at since:

* `initialize_base_cnf`, as far as the lifting solver and `constraint_lit`
  are concerned (3.1). That `unwind` encodes the AIG faithfully remains part
  of the netlist assumption.
* `new_minisat_solver`, which is where assumption 1 fails (3.8).
* `get_solver`. It builds the level-`i` solver from the base CNF, the
  constraint unit, the initial-state units at level 0, and the clauses of
  `frame_clauses[j]` for `j ≥ i`, which is `Frames.F`. Since `c801b37d` it
  also replaces a solver by a fresh one, built the same way, after
  `SOLVER_RECYCLE_LIMIT = 500` queries, so a reference to a frame solver is
  only valid until the next `get_solver` call for that level.
  `relative_induction`, `solve_bad` and `propagate` each fetch the solver,
  run one query, read the model or the conflict, and are done with it before
  the next call; `lift` receives the query solver by reference and does not
  call `get_solver`. A later edit that keeps a solver reference across a
  nested `relative_induction` call would break this silently.

---

## 6. Summary

Two unsoundnesses in the C++.

`lift` ran with the transition constraints asserted in the lifting solver
(§3.1). It was found after the audit by a failing regression test, confirmed
in #2641 and fixed in #2642. The model missed it because it took `lift`'s
postconditions as hypotheses, and the audit read the query under a too-weak
assumption; `Lift.lean` now derives both postconditions from the query, for
the code as it is after the fix.

The restriction of the SAT solver's decisions to latches and inputs makes
the oracle wrong for auxiliary variables (§3.8). It is open; the KNOWNBUG
test is `regression/ebmc/ic3/division1`.

The other findings were in the Lean model, and three of them would have made
the theorems inapplicable to the shipped code while still compiling:

* `Justified` was stronger than what the `relative_induction` query
  establishes (§2.1);
* the frame updates were stated exactly enough to exclude `add_clause`'s
  deletion of subsumed clauses, i.e. most real runs (§3.2);
* the pushed cubes were required to lie in their frame, which a lifted cube
  need not (§2.4).

All three are fixed. Two links remain hypotheses rather than theorems, both
labelled in the statements: `hshrink` on the blocking steps, and the
`cube ⊆ reduced ⊆ core` chain in `Generalize.lean`. One hazard is recorded
for work in flight (§3.5), one argument in the C++ remains un-mechanised
(§5.1), one piece of coupling can only be watched (§5.2), and the two halves
of termination that are open are §5.3 and §4.1.
