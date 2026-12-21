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

Four changes, #2698 to #2701, are audited in §7, against `00a99722`, the
head of #2701.  The counterexample trace that `ic3_engine.cpp` computes
(#2694) is audited in §8, against the commit that adds it and with its line
numbers.  The polarity hint of #2016 is audited in §9, against the commit
of #2016 that adds §9, on top of `594de89e`.

Line citations are for the revision above, except in §7, §8 and §9.  The commit that adds this proof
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
| initial-state constraint that mentions an input (`--reset`) | assumption 2 of `README.md` | SUSPECTED-BUG, confirmed by `reset1`; see 3.9 |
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
obligation is popped. In the model the queue is a list, and the steps that
consume an obligation (`drop`, `pushPredecessor`, `block`, `blockAtZero`) take
any member of it: their hypothesis is `c.queue.Perm (o :: rest)`, which
`Step.pop_any` supplies for every queued `o`, so the minimum-level pop of the
C++ is an instance whatever the list order. `Sanity.drop_non_head` checks
that a non-head obligation can be taken. `Obligation.sound_requeue` shows the
level cannot affect obligation soundness, so the pop order cannot affect
either verdict. This is the theorem behind the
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

#2700 is that change; §7.3 revisits the two.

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
step constructors. Open at this revision; #2700 fixes it for the frame
solvers, see §7.3.

---

### 3.9 The initial-state constraint may mention an input — **wrong `REFUTED`, not modelled**

`TS.init` is a predicate over the latches. A netlist whose initial-state
constraint mentions an input is not an instance of `TS`, because there the
initial state and the bad state of timeframe 0 share one input value, and
`TS.init` and `TS.bad` quantify their inputs separately. A `Counterexample`
of `TS` of length 1 need not be a counterexample of the design.

`--reset` makes the constraint mention an input. In
`regression/ebmc/CLI/reset3.sv`, `data` is a latch that is 1 after the first
clock, `rst` is an input, and the property is disabled when `rst` holds.
With `--reset main.rst`, `rst = 1` in the initial state, so there is no
counterexample of length 1; `--ic3` reports `REFUTED` with one, taking
`rst = 1` for the initial state and `rst = 0` for the bad one. BMC and
k-induction report `PROVED`. `regression/ebmc/ic3/reset1` is the KNOWNBUG
test; `smv-netlist/array_assignment.sv --reset main.rst` and
`k-induction/disable_iff1.sv --reset main.reset` behave the same way.

The Lean model has no repair for this. Making the state contain the inputs
of its timeframe (`S` = latches × inputs, `next` leaving the next inputs
free) would put `init` and `bad` on the same input, and the proof would then
show what `init_intersects` and `solve_bad` at level 0 have to establish,
which is where the C++ is wrong. That is open. Until then `REFUTED` is
proved only for counterexamples of `TS`.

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
the oracle wrong for auxiliary variables (§3.8). It is open at the audited
revision; the KNOWNBUG test is `regression/ebmc/ic3/division1`. #2700, which
is under review, fixes it for the frame solvers (§7.3).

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

---

## 7. The changes of #2698 to #2701

Audited revision for this section: **`00a99722`**, the head of #2701, file
`src/ic3/ic3_solver.cpp` (1702 lines) and `ic3_solver.h` (436 lines).  The
four PRs are stacked in the order below; #2698 to #2700 are in `main` as
`58d6df0c`, `abdab2ab` and `2f882107`, #2701 is not.

| C++ | Lean | Class |
|---|---|---|
| `solve_query`: conflict budget, then all variables are decision variables (#2698) | — | SOUND-OPT, see 7.1 |
| `lemma_log`, appended in `add_clause` and `propagate` | `Frames.AddsOnly`, `Step.addsOnly`, `LoggedSteps` | MATCH + audit obligation, see 7.2 |
| `pool_lookup`: the replay of the log, `vlevel`, `log_pos` | `replay`, `Stored.advance`, `Stored.inFrames_advance`, `replay_append` | MATCH |
| `pool_lookup`: the three tests on the bit vectors | `Stored.Hits`, `Stored.Satisfies` | MATCH + audit obligation, see 7.2 |
| `relative_induction`: pool hit, no lifting | `query_sat_of_hit`, `not_justified_of_hit` | MATCH |
| `relative_induction`: pool hit, `lift` with `lift_inputs_override` | `predecessorQuery_of_stored`, `liftsInto_of_stored` | MATCH |
| `propagate`: pool hit | `not_pushable_of_hit` | MATCH |
| `pool_insert`: state, inputs and successor of a model | `Stored.Genuine`, `Stored.inFrames_of_subset` | MATCH, with assumption 2 |
| `pool_insert`: successor values outside the decided cones | `Domain.implied_holds_in_completion` | MATCH |
| the ring buffer, `CTI_POOL_SIZE`, `CTI_POOL_MAX_BYTES`, the scan order | — | SOUND-OPT: which valid entry hits does not matter |
| `prepare_query`, `add_lemma_to_solver`, `perm_base`, `perm_init` (#2700) | `Domain.Det` for the clauses of `E` | MATCH + audit obligation, see 7.3 |
| the comment on `prepare_query`, steps 1 to 3 | `Domain.completion_is_model` | MATCH |
| the comment on `prepare_query`, last paragraph | `Domain.implied_holds_in_completion` | MATCH, needs the trail |
| `extract_state` and `lift` on a partial model | `liftsInto_of_partial_inputs` | MATCH, closes 3.5 |
| `lift()` "is still refuted by propagation" | — | UNMODELLED, performance only |
| `propagate`: the witness check (#2701) | `witness_valid_of_log`, `not_pushable_of_witness` | MATCH |
| `block_frame`: the witness of the failed last push | `witness_of_failed_push`, `witness_of_model`, `witness_of_hit` | MATCH, see 7.4 |
| `propagate`: witness reset when the clause moves up | — | MATCH: the witness is for the frame it was taken in |

### 7.1 The query fallback (#2698)

`solve_query` (from line 244) takes the assumptions as a `bvt` and converts
them to MiniSat literals itself; with #2700 it also takes the cube and the
roots of the query, for `prepare_query`.  It runs the query with a budget of
`fallback_conflict_budget` conflicts (default
`DEFAULT_FALLBACK_CONFLICT_BUDGET`, 10000; settable with
`set_fallback_conflict_budget`, which the unit test uses with 0), and on
`l_Undef` makes every variable a decision variable of that solver, counts
the switch in `num_fallbacks` (shown in the `IC3:` progress line) and solves
again.  The budget, the counter and the set of decision variables are not
part of the query.  A result other than
`l_Undef` is the result of a regular solve, and after `l_Undef` nothing of
the abandoned search is read.  The hypotheses of the step constructors are
therefore those of the final answer, and the model is unchanged.

With #2700, a solver that has fallen back branches on all variables and its
models are total; `prepare_query` and `add_lemma_to_solver` return early
for it (`if(st.all) return;`).  `Domain.completion_is_model` covers that
case as well: every variable is assigned, so every variable is `Det`.

### 7.2 The pool of counterexamples to induction (#2699)

What `Reuse.lean` takes from the C++, to be checked against the code:

* **The log is complete.**  `frame_clauses` gains a clause in two places:
  `add_clause` (`frame_clauses[level].push_back`, with
  `lemma_log.emplace_back(level, new_clause.clause)` at line 935 just
  before it) and `propagate` (`frame_clauses[i + 1].push_back(fc)`, with
  `lemma_log.emplace_back(i + 1, fc.clause)` at line 1523).  `new_frame`
  appends an empty frame.  These are the entries of `Step.addsOnly`.  A
  later edit that adds a clause to a frame without logging it would make
  pool entries and push witnesses stale without any test noticing.
* **The bit tests establish `Hits` and `Satisfies`, never more.**  A missing
  value counts against the entry where all completions have to pass (`t` in
  the cube; a logged clause is satisfied) and for it where one completion is
  enough (`s` not in the cube).  `Stored.Hits` has exactly this shape:
  `dst ⊆ cube`, and `∃ s, src s ∧ ¬ cube s`.
* **The bit conventions.**  `s_val` and `t_val` hold the value of the latch
  variable, not of the literal `latch.current`; the successor value is the
  model value of `latch.next ^ latch.current.sign()`; a cube literal `l`
  asks for the value `!l.sign()`.  Checked by reading; the identical-search
  check of #2699 and a diagnostic build that re-solved every hit (140817
  hits, none wrong) support it.
* **`core` is not written on a hit.**  `relative_induction` returns `false`
  before the query; `solve_relative`, `ctg_down` and the push loop of
  `block_frame` read `core` only after `true`.  This extends 5.2.
* **An entry is valid from the level of its query.**  `pool_insert(S, level)`
  sets `vlevel = level`; the model satisfies the clauses of the levels
  `≥ level` and, at level 0, the initial-state units, which is `F_level`.
  `Stored.inFrames_of_subset` extends it to the levels above.

The verdicts do not depend on any of this, except through the state that
`lift` returns when its own query is satisfiable; `liftsInto_of_stored`
covers that case.

### 7.3 The decision restriction (#2700)

`prepare_query` (from line 571) makes the leaves of the cones of the
assumptions and the latches of the cube decision variables;
`add_lemma_to_solver` (line 489) the latches of every frame clause that the
solver receives; `get_solver` (line 851) the leaves of the cone of
`constraint_lit` (`perm_base`) and, at frame 0, those leaves of the cones of
the initial-state units that the units do not fix (`perm_init`, line 886).
`prepare_query` is called by `solve_query` only (line 251), before every
query of a frame solver.

The model's `E` is the set of non-gate clauses of a frame solver, and the
audit obligation is that every variable of every such clause is `Det`:

| clause | why its variables are determined |
|---|---|
| a frame clause, also one that was subsumed later | latches; `add_lemma_to_solver` is the only way a frame clause enters a solver (three call sites), and `perm` is never cleared |
| `¬cube ∨ ¬act` | the cube's latches (`cone_add(l)`), and `act`, an assumption |
| the unit `constraint_lit` | `perm_base` |
| the initial-state units, frame 0 | `perm_init`, or assigned by the units themselves |
| the assumptions, as unit clauses | `cone_add(to_next(l))`, `cone_add(r)` |
| `¬cube ∨ ¬act` of an earlier query, after `releaseVar(~act)` | satisfied by the unit `¬act`: one true literal with a determined variable is enough, `Domain.eval_of_true_det` |

`Closed` for every clause is what MiniSat's `search` returns `l_True` with:
no decision variable is unassigned, and `propagate()` returned no conflict.
It is part of assumption 3.

Findings:

* **3.5 is closed.**  `extract_state` returns a cube when latches are
  unassigned, and `lift`'s fallback returns that cube.  Every state of it
  is a predecessor: by `Domain.completion_is_model`, every completion of
  the latches and inputs is a model of the query, which includes the
  constraint unit and the assumptions `cube'`.
* **3.8 is fixed for the frame solvers.**  The cone leaves are the
  variables without a gate, whatever the variable map says about them, so
  the auxiliary variables of `aig_prop_constraintt` are decided when they
  are in a cone.  `regression/ebmc/ic3/division1` is `PROVED` and becomes a
  CORE test in #2700.  The lifting solver still does not decide them, so
  its "satisfiable" can be wrong; `lift` uses that answer only to return
  the state it was given, which is a predecessor by the previous item.  An
  "unsatisfiable" of the lifting solver is right for any decision set.
* **`perm_init` is needed**, `Domain.init_gate_counterexample`.  Without it
  a frame-0 query can be answered "satisfiable" with no initial state
  behind it.
* **The cone condition is sufficient, not necessary**,
  `Domain.det_is_not_necessary`: `get_solver` decides a leaf of an
  initial-state unit even when another leaf already fixes the unit.
* **Not proved:** that the query of `lift` is refuted by propagation alone.
  If the lifting solver had to branch, it would branch on latches and
  inputs that are all assumed; the claim matters for speed only.  It does
  not hold when the cones of the target or of `constraint_lit` contain
  auxiliary variables, which `lift` does not assume and the lifting solver
  does not decide: the query can then be answered "satisfiable", and `lift`
  returns the state unchanged (the comment in `initialize_init_solver`).
  This is the lifting solver of the 3.8 item above; it costs
  generalization only.

`Domain.lean` does not model learnt clauses (implied by the others),
constant literals (`add_minisat_clause` removes them) and the gate that
`cnft::lor` creates for the weakened property (an AND gate up to the
polarity of its output).

### 7.4 The push witness (#2701)

The witness is modelled as the set of completions of its known values.
The invariant is that every completion has a successor that violates the
clause, and that *some* completion is a state of `F_i`.

The check at the top of the loop body of `propagate` (from line 1423) reads
the witness of the clause and the log from `log_pos`, skips entries of a
level below `i`, and requires a literal that the known values make true in
every other entry, so all completions satisfy the entry:
`witness_valid_of_log`.  A valid witness gives `not_pushable_of_witness`.

* The witness is taken from the model of the failed push query in
  `propagate`, whose completions are all states of `F_i` with a successor
  outside the clause, or from the query that ends the eager push loop of
  `block_frame` (line 1652).  The latter is `F_m ∧ ¬g ∧ T ∧ g'`, which is
  why the capture is conditional on `WITH_NEGATED_CUBE`.  Every completion
  is in `F_m` before `add_clause`, and `witness_of_failed_push` needs one
  completion that satisfies the new clause.
* When a SAT call answers that last query, the model assigns the latches of
  the cube (`prepare_query`, item (b)), so every completion satisfies the
  new clause: `witness_of_model`.
* When the pool answers it, the witness is the stored state of the pool
  entry: `witness_of_hit`.  `Stored.Hits` gives only *one* completion
  outside the cube, because a latch of the cube can be unknown in the
  entry.  Other completions can then violate the new clause and are not in
  `F_m` after `add_clause` (`Sanity.pool_witness_is_partial`).  The version
  of the proof audited against `ffed19a5` asked for every completion to
  satisfy the new clause (`hcl : src ⊆ cl` in `witness_of_failed_push`) and
  claimed here that the pool gives that; it does not.  The invariant above
  is what the engine maintains, and the C++ comments on
  `frame_clauset::witness`, `propagate` and `block_frame` now state it.
* A skipped clause stays in the delta of `F_i`, as after a satisfiable
  query, so the test `frame_clauses[i].empty()` sees the same frame.

### 7.5 What remains open for these four

* The step from the CNF model of `Domain.lean` to `Stored.Genuine` and to
  `PredecessorQuery` is assumption 2, not a theorem.
* The completeness of `lemma_log` (7.2) and the decision of every cone leaf
  (7.3) are audit obligations.
* The trail argument is modelled by `Domain.Implied`, not derived from
  MiniSat's data structures.

---

## 8. The counterexample trace (#2694)

Audited revision for this section: the commits of #2694, file
`src/ic3/ic3_engine.cpp` (386 lines).  The solver does not change, except
that `number_of_frames()` becomes public in `ic3_solver.h` (line 99); it has
no side effect.  No step of `Algorithm.lean` changes.  The model is
`IC3/Unwinding.lean`.

| C++ | Lean | Class |
|---|---|---|
| `compute_counterexample`, `::unwind` on `bmc_mapt` (line 122) | `Unwinding` | MATCH |
| the property fails in the last timeframe (line 141) | `ExactQuery` | MATCH |
| the first query, with `result.counterexample_length` (line 230) | `exactQuery_of_run`, `exactQuery_of_bad_initial_state` | MATCH, with assumption 2 and `InitInputFree` |
| the second query, `any_frame` (lines 130–137, 243–249) | `AnyFrameQuery` | MATCH |
| the cut after the first failure (lines 149–158) | `exactQuery_of_anyFrameQuery` | MATCH |
| the length of the second query, `std::max(…, number_of_frames() + 1)` (line 246) | — | UNMODELLED, completeness only |
| `property.failure("IC3 counterexample cannot be reproduced")` (line 377) | — | MATCH: not a verdict |
| a trace as the witness of a cover property (`apply_result`, line 256) | `counterexample_of_exactQuery` | MATCH |
| `trace_requested` (line 68), `netlist_trace_supported` (line 185) | — | UNMODELLED, choose whether a trace is computed |
| `bmc_mapt`, `::unwind`, `satcheckt`, `compute_trans_trace` | — | UNMODELLED, those of bounded model checking |

### 8.1 What the trace query asks for

`::unwind` (`src/trans-netlist/unwind_netlist.cpp`) asserts
`netlist.initial` in timeframe 0, `netlist.constraints` and
`netlist.transition` in every timeframe, the last one included, and joins
the latches of consecutive timeframes (`unwind_latches`).  `Unwinding` has
these three fields; `Netlist.con` is the conjunction of the two kinds of
constraints, as for `constraint_lit`, and `Netlist.step` the next-state
functions.  The initial-state constraint `init` takes the inputs of
timeframe 0, since `netlist.initial` can mention them.  The property
literal is `prop_lit` itself, not the weakened `prop_current`; the
constraints of the last timeframe are asserted, so that is the same, and it
is what `Netlist.viol` and `Denotes.bad` say.

### 8.2 Why the first query is satisfiable

`exactQuery_of_run` composes `counterexample_of_run` with
`exactQuery_of_counterexample`: at the `REFUTED` exit of `block_frame`
(`ic3_solver.cpp`, line 1523), the query of length `depth + 1` has an
answer.  `exactQuery_of_bad_initial_state` is the exit at line 1577.  Both
need `Denotes`, i.e., assumption 2 of `README.md`, and `InitInputFree`:
every initial state of `ts`, with any input that satisfies the
constraints, satisfies `netlist.initial`.  The comment on
`compute_counterexample` says so.

Hence the first query is unsatisfiable only when an assumption fails:

* assumption 1, the oracle, for which `division1` was the instance before
  #2700;
* `InitInputFree`, which `--reset` breaks: `reset_trace_shape` is
  `regression/ebmc/ic3/reset_trace1` in miniature.  The solver's
  counterexample of length 1 is one of `ts`, the query of length 1 has no
  answer, and the query with `any_frame` of length 2 has one.

### 8.3 The second query and the `FAILURE`

The second query asks for the property to fail in some timeframe of an
unwinding of `max(depth + 1, number_of_frames() + 1)` timeframes, and the
trace is cut after the first failure.  `exactQuery_of_anyFrameQuery` shows
that the cut trace is an answer of `ExactQuery` for its own length, with
the property holding before; `counterexample_of_exactQuery` that such an
answer is a counterexample of `ts` when the converse of `InitInputFree`
holds (`InitSound`).  For the design, it is a counterexample by
construction of the unwinding.

The length of the window is a heuristic.  Nothing is claimed about
it: if it is too short, the engine reports `FAILURE` instead of `REFUTED`,
which is not a verdict.  `spurious1` is a design for which no window can
help, since the property holds.

### 8.4 What this changes about `REFUTED`

When a trace is computed, `REFUTED` (and, for a cover property, `PROVED`)
is reported only with an answer of a trace query, which is a
counterexample of the design whatever the IC3 solver did.  It then rests on
bounded model checking, not on assumptions 1 and 2.  When no trace is
computed, because none is asked for or because `netlist_trace_supported`
fails, the engine behaves as before, and `reset1` is still a wrong
`REFUTED` (§3.9).  The trace can be longer than the solver's
counterexample (`reset_trace1`).

---

## 9. The polarity hint (#2016)

Audited revision for this section: the commit of #2016 that adds it, on
top of `594de89e`, file `src/ic3/ic3_solver.cpp` (1645 lines) and
`ic3_solver.h` (427 lines).

| C++ | Lean | Class |
|---|---|---|
| `set_target_polarity` (lines 1096–1117), called by `relative_induction` before a SAT call that asks for a predecessor (lines 1195–1197) | assumption 1 of `README.md`; `Domain.Closed`, `Domain.Implied` | SOUND-OPT: not part of the query |

`set_target_polarity` calls `S.setPolarity` for the variable of
`latch.next` of every latch of the cube, and nothing else.  MiniSat reads
the preferred polarity in `pickBranchLit` only
(`src/old-ic3/minisat/minisat/core/Solver.cc`, lines 270–271), once it has
chosen a decision variable.  The hint changes neither the clauses, nor the
assumptions, nor the set of decision variables, and so not the query:

* **The step constructors.**  Their hypotheses are about the answer of the
  query (assumption 1): "unsatisfiable" with a conflict over the
  assumptions, or "satisfiable" with an assignment.  The hint can change
  which conflict or which assignment the solver returns, not that it is
  one.  `justified_of_core`, `liftsInto_of_query` and the other theorems
  that the answer feeds hold for every answer.
* **The decision restriction (§7.3).**  `Domain.lean` assumes about the
  final state of the solver only `Closed` for every clause, and `Det` for
  the variables of the non-gate clauses, which `prepare_query` provides by
  making them decision variables.  Neither mentions the polarity in which a
  variable was decided.  `setPolarity` does not touch the decision flag, so
  the hint makes no variable a decision variable or stops one from being
  one.  `Implied` takes the decisions and assumptions as an arbitrary set
  of literals (`Implied.given`), so a decision in either polarity is
  covered, and `implied_holds_in_completion` holds for the trail of a
  hinted search as well.
* **The pool and the push witness (§7.2, §7.4).**  `pool_insert(S, level)`
  stores the model of the hinted query; `Stored.Genuine` and
  `Stored.inFrames_of_subset` are about any model of the query.  The hint
  is set after `pool_lookup` and only when there is no hit, so a reused
  answer is not affected.  The push witness of #2701 is not in `main` at
  `594de89e`; in #2701, `block_frame` takes it from the push queries of
  the eager push loop, which call `relative_induction` without a
  predecessor (line 1586 here) and are not hinted, and `witness_of_model`
  is about any model of such a query, also one found under a polarity left
  over from an earlier hinted query of the same solver.
* **The hinted queries.**  Two calls of `relative_induction` ask for a
  predecessor: `solve_relative` (line 1269, lifted, for
  `Step.pushPredecessor`) and `ctg_down` (line 1320, not lifted).  The
  latter's predecessor is only a cube that `ctg_down` tries to block with
  a query of its own (line 1331, §4.3); which model it comes from does not
  matter.
* **The fall-back of #2698 (§7.1).**  After it, every variable is a
  decision variable, gates included, and the hint is consulted for a
  `latch.next` that is a gate.  That is a search heuristic too.

The model is unchanged.

An observation that is about speed only: the variables that the hint
sets are exactly those of the assumptions `cube'` of the query that
follows (`to_next(l)` is `latch.next` up to the sign, lines 1214–1219), and
MiniSat assigns the assumptions before it makes a decision of its own
(`search`, lines 763–776 of `Solver.cc`).  The hint is therefore not
consulted in the query it is set for.  It persists, as MiniSat never
resets `user_pol`, and is consulted in later queries of the same solver in
which such a variable is an unassigned decision variable, until
`get_solver` recycles the solver (`SOLVER_RECYCLE_LIMIT`).
