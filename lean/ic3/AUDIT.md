# Audit: `src/ic3/ic3_solver.cpp` against the Lean model

Audited revision: **`4c3d071caa4ed9bd01d717cc612f81b5a2868c94`**, file
`src/ic3/ic3_solver.cpp` (944 lines) and `ic3_solver.h` (197 lines).
Model: `lean/ic3/`.

The audit was done against `c4ace91d`, when this engine was `--new-ic3` in
`src/new-ic3/`.  `4c3d071c` made it the default `--ic3` engine and moved it
to `src/ic3/`; the previous engine is now `--old-ic3` in `src/old-ic3/`.  The
solver changed only in its include path and include guard, so the line
numbers below are unchanged.

Freshness check for any function in the table:

```bash
git log --oneline -L :<function>:src/ic3/ic3_solver.cpp 4c3d071c..HEAD
```

Non-empty output means the audit entry is stale. Pass the bare function name —
`git` splits on `:`, so the `ic3_solvert::`-qualified form fails.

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
| `block_frame`: blocked → `add_clause(level, …)`, re-queue at `level+1` | `Step.block` | MATCH |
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
| `lift` (predecessor) | `liftsInto_of_query`, `fixed_constrained_input_unsound` | SUSPECTED-BUG, confirmed by `transition_constraint1`; see 3.1 |
| `lift` (against the property, in `solve_bad`) | `Step.pushBad`'s `cube ⊆ ts.bad` | MATCH, see 2.1 |
| `add_clause` subsumption deletion | `Step.block`'s `hshrink` | MATCH + audit obligation, see 3.2 |
| `add_clause` redundancy early return | `Step.block` with `f' = f` | MATCH, see 3.6 |
| `is_blocked` syntactic subsumption | `blocked_of_superset` | INCOMPLETENESS, see 4.1 |
| `init_intersects` fast path | — | UNMODELLED, can flip a verdict, see 3.3 |
| level-ordered `std::priority_queue` | `Obligation.sound_requeue`, queue as a list | SOUND-OPT, see 3.4 |
| `MIC_FAIL_MAX`, activity sort, `JOIN_MAX`, `CTG_MAX` | clause left free in `Step.block` | INCOMPLETENESS, see 4.2 |
| `extract_state` skipping don't-care bits | — | SOUND-OPT with a precondition, see 3.5 |
| `constraint_lit` protocol | partly; see 5.1 | LEAN-GAP |
| frame-solver construction, `releaseVar`, Bloom signature, `recording_cnft` replay, statistics | — | UNMODELLED |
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

### 2.3 `top_frame_excludes_bad` cannot be an invariant — **fixed (restructured)**

`new_frame()` appends a frame with no clauses, so the new top frame contains
every state, bad ones included, until `block_frame(k)` is done. Keeping that
property as a field of `Invariant` would have made `Step.newFrame`
unprovable. It is now a separate predicate, `BadBlocked`, supplied at the
point `solve_bad(k)` returns unsat. The split documents a real property of the
algorithm: between `new_frame()` and the end of `block_frame`, the frame
sequence is *not* a safety certificate.

---

## 3. Sound, but relying on a precondition worth stating

### 3.1 `lift`'s postcondition — **unsound with constrained inputs**

`lift(query_solver, full_state, target_clause)` asserts `act → target_clause`
in a solver holding the base CNF, then assumes `act`, the query solver's input
values, and `full_state`. Unsat therefore means

> `state ∧ inputs ∧ CNF ⟹ ¬target_clause`

For a predecessor, `target_clause = {¬l' : l ∈ cube} ∪ {¬constraint_lit}`,
so `¬target = cube' ∧ constraint_lit`: every successor of a state of the
lifted cube *under the fixed input values* is in the cube, and the state
satisfies the invariant constraints. `QueryUnsat` in `Lift.lean` is this
statement without the constraint conjunct. `liftsInto_is_needed` in
`Sanity.lean` shows the transition part cannot be dropped from
`LiftsInto`.

`unwind_options.add_constraints = false` for the lifting solver is one
precondition (otherwise the implication would hold only modulo the
constraints). The other is that the implication is not vacuous: every state
of the cube needs a successor *under the fixed input values*
(`TotalFor`), and then `liftsInto_of_query` gives `LiftsInto`.
The C++ comment and the first version of this audit assumed only
left-totality of `T`, i.e., a successor for *some* input, and nothing checks
either.

Left-totality is not enough. The netlist's transition constraints
(`netlist.transition`, which `unwind` asserts regardless of
`add_constraints`) can tie an input to the current state. That happens for
every latch whose next state is given by a constraint instead of a function:
the netlist uses a fresh input as its next-state literal, plus a transition
constraint, e.g., for SMV `TRANS next(x) = …` and for the loop copies that
`--liveness-to-safety` creates. With that input fixed, a state that violates
the constraint has no successor, satisfies the implication vacuously, and
MiniSAT's core can drop the literals that exclude it. The lifted cube then
contains a state that is not a predecessor, and the obligation chain becomes
a spurious counterexample. `fixed_constrained_input_unsound` is the
one-latch instance (`x' = i`, constraint `i = x`);
`regression/ebmc/ic3/transition_constraint1` (#2641) and
`liveness-to-safety/passing3.new-ic3` (#2638) are wrong `REFUTED` verdicts
caused by it.

Two ways to restore `TotalFor`, both proved:

* fix only inputs that cannot decide whether a successor exists
  (`Independent`); `liftsInto_of_query_independent`. The inputs outside the
  AIG support of `netlist.transition` qualify, since the next-state functions
  are total. This is the fix in #2642; that the support computation yields
  `Independent` is an audit obligation, not a theorem, as the model has no
  AIG.
* fix no input at all; `liftsInto_of_query_all_free`. This loses some
  generalization, but is sound under plain left-totality — the input values
  are not what makes the lifting sound.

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
(`ic3_solver.cpp:694`), i.e. inside what the model treats as a single `block`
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

`MIC_FAIL_MAX = 2` aborts MIC after two consecutive failed drops, the activity
sort fixes which literal is tried first, `JOIN_MAX = 3` bounds the joins, and
`CTG_MAX = 0` disables CTG entirely. None of these can affect a verdict: in
`Step.block` the stored clause is arbitrary subject to `Justified`, so every
choice these heuristics could make is admissible. Note `CTG_MAX = 0` makes the
whole CTG branch of `ctg_down` dead code in the shipped configuration; it is
modelled anyway (`Justified.mono_down` covers its clamped level) because the
notes record that enabling it was the single largest measured improvement.

---

## 5. Open items

### 5.0 Facts the C++ has and the model now records

`solve_bad(k)` runs its query in the level-`k` solver, so the bad cube is
contained in `F_k`; `solve_relative(level - 1, …)` likewise gives
`pred ⊆ F_{level-1}`; and `block_frame` dispatches `level == 0` before
`solve_relative` is ever called, so a predecessor step always has
`level > 0`. None of the three is needed for soundness — weaker hypotheses
only enlarge the relation — but without the last one the relation admits a
level-0 obligation re-pushing itself at `0 - 1 = 0` forever, with the frames
untouched, which no termination argument can survive. All three are now
constructor hypotheses (`Step.pushBad`'s `hframe`, `Step.pushPredecessor`'s
`hframe` and `hlevel`).

### 5.1 The `constraint_lit` five-case argument — partially modelled (LEAN-GAP)

The constructor comment claims that every obligation chain is a genuine
*constraint-satisfying* counterexample, by five separate routes: the initial
state via the init solver, each lifted cube via its lift core, each unlifted
full-state cube via the constraint unit in the frame solver that produced it,
and the bad state via the weakened property `prop_current = ¬c_all ∨ P`.

The model absorbs the constraints into `TS`: `init`, `next` and `bad` are all
read as already constrained. That is sound but it hides the argument, which is
the most intricate claim in the file and spread over four call sites. Making
it a theorem needs constraints as a separate component of `TS` and a lift
postcondition that mentions them. Worth doing; not done.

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

`initialize_base_cnf`, `collect_latches_and_inputs`, `replay_base_cnf`,
`new_minisat_solver`, `get_solver`'s lazy construction, `to_next`,
`negate_cube`, `subsumes`/the Bloom signature, `average_clause_size` and the
statistics counters. These are encoding and bookkeeping; the first two are
part of the stated netlist assumption, and the rest cannot affect the verdict
if the queries they feed answer correctly.

---

## 6. Summary

One unsoundness in the C++: `lift` fixes inputs that a transition
constraint ties to the state (§3.1), found after the audit by a failing
regression test, and confirmed and fixed in #2641/#2642. The model missed it
because it took `lift`'s postcondition as a hypothesis, and the audit read
the query under a too-weak assumption; `Lift.lean` now derives the
postcondition from the query. The other findings were in the Lean model, and
two of them would have made the theorems inapplicable to the shipped code
while still compiling:

* `Justified` was stronger than what the `relative_induction` query
  establishes (§2.1);
* the frame updates were stated exactly enough to exclude `add_clause`'s
  deletion of subsumed clauses, i.e. most real runs (§3.2).

Both are fixed. Two links remain hypotheses rather than theorems, both
labelled in the statements: `hshrink` on the blocking steps, and the
`cube ⊆ reduced ⊆ core` chain in `Generalize.lean`. One hazard is recorded
for work in flight (§3.5), one argument in the C++ remains un-mechanised
(§5.1), one piece of coupling can only be watched (§5.2), and the two halves
of termination that are open are §5.3 and §4.1.
