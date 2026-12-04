# Audit: `src/new-ic3/ic3_solver.cpp` against the Lean model

Audited revision: **`c4ace91ddbe284246d6f11ddd423de39013dcaf1`**, file
`src/new-ic3/ic3_solver.cpp` (944 lines) and `ic3_solver.h` (197 lines).
Model: `lean/ic3/`.

Freshness check for any function in the table:

```bash
git log --oneline -L :<function>:src/new-ic3/ic3_solver.cpp c4ace91d..HEAD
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
| `ctg_down` CTG `add_clause(min(level+1, size-1), …)` | `Justified.mono_down` | MATCH |
| `lift` (predecessor) | `Obligation.LiftsInto` | MATCH, see 3.1 |
| `lift` (against the property, in `solve_bad`) | `Step.pushBad`'s `cube ⊆ ts.bad` | MATCH, see 2.1 |
| `add_clause` subsumption deletion | `Invariant.of_strengthening` | SOUND-OPT, see 3.2 |
| `is_blocked` syntactic subsumption | `blocked_of_superset` | INCOMPLETENESS, see 4.1 |
| `init_intersects` fast path | — | SOUND-OPT, see 3.3 |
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

### 3.1 `lift`'s postcondition

`lift(query_solver, full_state, target_clause)` asserts `act → target_clause`
in a solver holding the base CNF, then assumes `act`, the query solver's input
values, and `full_state`. Unsat therefore means

> `state ∧ inputs ∧ CNF ⟹ ¬target_clause`

For a predecessor, `target_clause = {¬l' : l ∈ cube} ∪ {¬constraint_lit}`,
so `¬target = cube' ∧ constraint_lit`: every state of the lifted cube steps
into the cube *and* satisfies the invariant constraints. That is
`Obligation.LiftsInto` plus the constraint conjunct. `liftsInto_is_needed` in
`Sanity.lean` shows the transition part cannot be dropped from the statement.

Two preconditions make this work and both are explicit in the code:
`unwind_options.add_constraints = false` for the lifting solver (otherwise the
implication would hold only modulo the constraints), and left-totality of `T`
(otherwise a state with no successor satisfies the implication vacuously). The
left-totality assumption is stated in the C++ comment and is **not** checked
anywhere; it is a property of the netlist encoding, which this development
assumes.

### 3.2 `add_clause` deletes subsumed clauses, and leaves them in built solvers

Deleting from `frame_clauses[j]` a clause that the new one subsumes does not
change any frame's denotation, because the subsuming clause is stored at a
level `≥ j`. `Invariant.of_strengthening` covers it: its hypotheses are
provenance and frame containment, both of which hold. The comment "The
subsumed clauses stay in already-built solvers, which is harmless" is correct
for the same reason — a solver holding a redundant clause decides the same
queries.

### 3.3 `init_intersects`'s syntactic fast path

With `init_is_unique_state` and all cube bits forced, the function answers
from `init_values` without a solver call. The model has no counterpart: it uses
`ts.init` directly. The equivalence of the fast path and the solver is a
property of `analyze_initial_state`, which establishes `init_values[i]` only
when flipping bit `i` makes the init solver unsat. Not modelled, low risk,
worth a unit test rather than a proof.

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

No unsoundness found at this revision. Three findings were in the Lean model
rather than the C++ (§2) — the `Justified`/negated-cube mismatch is the one
that mattered, since the first model could not have justified a single real
`block` step. One hazard is recorded for work in flight (§3.5), one argument
in the C++ remains un-mechanised (§5.1), and one piece of coupling can only be
watched, not proved (§5.2).
