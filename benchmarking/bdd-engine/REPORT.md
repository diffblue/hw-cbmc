# BDD engine performance: optimisations, ablation, proofs

Branch `dkr/bdd-perf` (uncommitted working tree on top of `79f1fb329`).

Safety (HWMCC'08): 366 solved, against 213 for NuSMV and 278 for NuSMV
`-dynamic` on the instances any tool solves. Liveness (HWMCC'13, see
[Liveness](#liveness)): 77 of 182 solved, against 26 for NuSMV and 47 for
NuSMV `-dynamic`. No wrong verdicts in either.

## Setup

* HWMCC'08, 585 AIGER safety benchmarks, converted to SMV. ebmc gets
  `LTLSPEC G p`, NuSMV 2.7.0 gets the same model with `INVARSPEC p`, which is
  NuSMV's fastest path for invariants.
* 60 s wall-clock timeout, 3 GB address-space limit, between 3 and 8 jobs at
  once on a shared 48-core machine. Times are noisy, but the solved counts
  are robust.
* Verdicts are checked against the reference column of
  `hwmcc08results.csv`. No configuration produced a wrong verdict.

## Headline

| Tool | Solved / 585 | Of the 354 instances any tool solves |
|---|---|---|
| ebmc `--bdd`, before (miniBDD) | 189 | 189 |
| NuSMV 2.7.0, default | 213 | 213 |
| NuSMV 2.7.0, `-dynamic` | — | 278 |
| ebmc `--bdd`, after | **366** | **354** |

* The 366 are the 354 plus 12 that no other configuration or tool solved;
  all verdicts match the reference.
* The new engine solves a strict superset of what NuSMV solves, with or
  without dynamic reordering.
* On the instances both solve, the new engine is faster by a geometric mean
  of 1.38× against NuSMV `-dynamic`, 1.85× against NuSMV default, and 3.0×
  against the old engine.

## The optimisations

| # | Optimisation | Where | Switch |
|---|---|---|---|
| P | New BDD package: complement edges, a hashed unique table per variable, a global computed table, deferred reference-counted GC | `src/ebmc/hw_bdd.*` | — (replaces miniBDD) |
| R | Dynamic reordering by group sifting, with current/next variables grouped; it is triggered when the live node count doubles | `hw_bdd.cpp` | `--bdd-no-reorder` |
| D | Static variable order from a DFS of the AIG, starting at the properties and constraints and following the latches | `bdd_engine.cpp` | `--bdd-no-dfs-order` |
| C | Construction of the BDDs for the cone of the needed literals only, releasing intermediate nodes | `build_BDDs` | — |
| I | Invariant check as forward, backward or bidirectional reachability. Bidirectional races the two directions by deterministic work, and abandons a step whose work exceeds twice the other side's | `check_AGp` | `--bdd-direction` |
| F | Frontier sets: the image is taken of the new states only, in `check_AGp`, `EF`, `EU` and `EG_fair` | `backward_lfp`, `check_AGp` | `--bdd-no-frontier` (CTL only) |
| X | Fused relational product (`and_exists`) | `apply_schedule` | `--bdd-no-and-exists` |
| Q | Early quantification schedule, including quantification of variables that occur in no conjunct | `make_schedule` | `--bdd-no-early-quantification` |
| O | Greedy ordering of conjuncts for early quantification | `order_conjuncts` | `--bdd-no-order-conjuncts` |
| K | Clustering of conjuncts up to 5000 nodes | `make_schedule` | `--bdd-cluster-threshold 0` |
| S | Frontier minimisation by restrict, with the reached states as don't-cares | `check_AGp`, `backward_lfp` | `--bdd-no-restrict` |
| N | Cone of influence | `cone_of_influence` | `--bdd-no-coi` |

## Ablation

On the 354 instances that some tool solves, 60 s. PAR-2 counts an unsolved
instance as 120 s.

| Configuration | Solved | Δ | PAR-2 |
|---|---|---|---|
| all | 354 | — | 1044 |
| −R reordering | 296 | −58 | 8067 |
| forward only (−I) | 281 | −73 | 9534 |
| backward only (−I) | 322 | −32 | 4451 |
| −Q early quantification | 322 | −32 | 5009 |
| −O conjunct ordering | 338 | −16 | 3079 |
| −X and_exists | 346 | −8 | 1969 |
| −D DFS order | 347 | −7 | 1813 |
| −K clustering | 349 | −5 | 1461 |
| −S restrict | 354 | 0 | 1022 |
| −N COI | 354 | 0 | 1043 |
| package only (P, with C and F; the old algorithms otherwise) | 237 | −117 | 14574 |
| old engine (miniBDD) | 189 | −165 | 20852 |

## Interactions

| Pair | Each alone | Together | If additive | Kind |
|---|---|---|---|---|
| −R, −D | −58, −7 | −73 | −65 | superadditive: a good static order matters more without reordering |
| −R, forward only | −58, −73 | −143 | −131 | superadditive |
| −R, backward only | −58, −32 | −76 | −90 | subadditive: backward relies less on reordering |
| −K, −O | −5, −16 | −22 | −21 | about additive; they overlap little |
| forward only, backward only | −73, −32 | — | — | complementary: each solves instances the other does not, and bidirectional solves the union and more |

Two interactions were found and fixed during development:

1. **Bidirectional search × direction heuristic.** Choosing the direction
   with the smaller frontier BDD diverged on a 32-bit counter, where the
   forward frontier stays one state wide for 2³² steps
   (`regression/verilog/SVA/followed-by1`). The fix races the two
   directions by work done instead.
2. **Bidirectional search × reordering.** On `pdtpmsheap`, forward alone
   takes 3 s. In the bidirectional search the backward side kept large BDDs
   alive, so sifting took 21 s of a timed-out run. A single unbounded
   backward image also starved the race. The fix gives each step a work
   budget of twice the other side's total work; an over-budget step is
   abandoned without changing the state. Capping reordering work against
   operation work was also tried, and it starved reordering during BDD
   construction (−25 instances), so it was dropped.

Also fixed: the reorder trigger counted garbage nodes, which caused 26
reorderings in 8.5 s on `eijkS526` (1.5 s after the fix).

Not effective on this suite: S (restrict) and N (COI, which removes
variables on only 45 instances; HWMCC models are already reduced).

## Proofs (Lean 4, no sorry or axioms beyond propext, Classical.choice, Quot.sound)

* `lean/bdd_engine` (extended):
  * the frontier fixed point equals the old least fixed point
    (`backwardLfp_eq_EUsym`);
  * bidirectional `check_AGp` is correct for every direction oracle and
    every number of abandoned steps, and reports the shortest counterexample
    (`checkAGp_found_shortest`);
  * the forward image is the post-image of `netlistR`, at the set level and
    at the level of BDD variables (`postImg_eq_post`);
  * schedules with any permutation and clustering, with or without
    `and_exists` or early quantification, equal the monolithic product
    (`applySchedule_eq`), and the `last_use` computation is proved, which
    removes the former `LastUseOK` gap;
  * COI preserves every verdict (`coi_netlist_*`).

  New assumptions: M12 restrict, M13 permutation, M14 COI traversal, A12
  finitely many abandons.
* `lean/hw_bdd` (new): canonicity of complement-edge ROBDDs, which justifies
  the old M1 and proves M3; correctness and well-formedness of `mk`, and,
  ite, xor, exists, and_exists, rename and restrict under a transparent
  computed table; adjacent-level swaps preserve every function, and groups
  stay contiguous. Not modelled: reference counting and GC, table layout,
  the sifting heuristic (any sequence of swaps is covered), and abandoned
  operations (assumption B).

## Liveness

### Setup

* HWMCC'13 liveness track, 185 AIGER files with one justice property each;
  182 convert to SMV (three `6s364j*` fail in the AIGER front end).
* ebmc gets `LTLSPEC !(G F p1 & ... & G F pn)`; NuSMV 2.7.0 gets the same
  model with `JUSTICE p_i` and `CTLSPEC !(EG TRUE)`. The properties were
  written from the AIGER justice section directly, as ebmc's own AIGER
  justice front end is wrong (the KNOWNBUG tests in `regression/ebmc/aiger`).
* 60 s, 3 GB, at most 8 jobs at once. Verdicts are checked against the
  HWMCC'13 results (153 known: 80 sat, 73 uns).

### Headline

| Tool | Solved / 182 | sat | uns | wrong |
|---|---|---|---|---|
| NuSMV 2.7.0, default | 26 | 16 | 10 | 0 |
| NuSMV 2.7.0, `-dynamic` | 47 | 23 | 24 | 0 |
| ebmc `--bdd`, before this work | — (property shape not supported without `--buechi`) | | | |
| ebmc `--bdd`, after | **77** | 37 | 40 | 0 |

* 33 solved only by ebmc, 3 only by NuSMV `-dynamic` (`cujc128f`,
  `lmcs06abp4p2`, `lmcs06abp4p3`; the latter two are solved by some ebmc
  configurations, see below).
* On the 44 instances both solve, ebmc is faster by a geometric mean of
  1.99× against NuSMV `-dynamic`, and by 5.8× against NuSMV default on 26.
* NuSMV crashes (SIGSEGV) on 27 instances.

### A correctness bug found on the way

The first version gave a **wrong verdict** on `arbi0s08p03` (a fair cycle
where there is none). EX quantifies the inputs of the current state, i.e.
it uses `netlistR`, which lets a state take the transitions of any state
that differs from it in its inputs only (`Proof/Netlist.lean`,
`designR_ne_netlistR`). A fairness condition that reads an input was thus
evaluated with one input value, and the transition taken with another. The
same bug is in the old engine's `F G p` for `p` that reads inputs
(`regression/ebmc/bdd-liveness/fair_input1.smv`, which the old engine
refutes). The fix computes the fair EG over the design relation `designR`:

* if `f` reads inputs, over pairs of a state and its inputs, with
  `EX_with_inputs`, which does not quantify the current inputs;
* if only a fairness condition reads inputs, as a condition on the
  transition (option T below): the sets stay sets of states, and the states
  with a fair transition into Z are computed once per iteration;
* otherwise as before, which is then equivalent.

### The optimisations

| # | Optimisation | Switch |
|---|---|---|
| L1 | Direct check of `!(G F p1 & … & G F pn)` as the complement of the Emerson-Lei fair EG true, rather than via a Büchi product | — |
| T | Fairness conditions that read inputs as conditions on transitions | `--bdd-no-fair-transitions` |
| E | Early exit: stop the fair-EG iteration once no initial state is left | `--bdd-no-early-exit` |
| W | The until within the current iterate Z instead of within f (same greatest fixpoint) | `--bdd-fair-el` turns it off |
| Rr | Fair EG within the reachable states, with the reachability steps interleaved with the iterations and similar work for each; each side's step is abandoned at twice the other side's work; once complete, the iteration continues from Z ∧ R | `--bdd-no-reach-restrict` |
| B | Bounded clustering: a cluster is only formed if both operands are small, and the conjunction is abandoned after 100× the threshold in steps | — |
| G | GC keeps the computed-table entries whose nodes survive (was: clear the table) | — |
| Ro | Reordering work counts as steps in budgeted operations, and sifting stops between groups once the budget is exceeded | — |

Plus all the safety optimisations (P, R, D, C, F, X, Q, O, K, N) above.

Development history on the 182 instances, which shows what Rr, B and Ro
were worth: a race of the restricted and unrestricted computations with
geometrically growing budgets solved 71, as did no restriction at all,
with 7 instances solved by only one of the two each (e.g. `cunim2`: 4.5 s
unrestricted, timeout in the race, because the restriction makes the BDDs
larger and an abandoned attempt loses all its work). Interleaving without
abandoning iterations solved 75, and with abandoning, 77. B turned
`lmcs06abp4p0/1` from timeouts into 23 s and 6 s, where the clustering of
a 490k-node constraint blew up in `prepare`. Ro cut `arbi0s08p03` from 31 s
to 7.5 s, where one sifting during an attempt that would have been
abandoned took 25 s.

### Ablation

On the 81 instances that some tool or configuration solves; PAR-2 as above.

| Configuration | Solved | Δ | PAR-2 |
|---|---|---|---|
| all | 77 | — | 917 |
| −R reordering | 36 | −41 | 5471 |
| −K clustering | 70 | −7 | 1829 |
| −Rr reach restriction | 71 | −6 (−8, +2) | 1446 |
| −D DFS order | 72 | −5 (−7, +2) | 1591 |
| −O conjunct ordering | 72 | −5 (−7, +2) | 1577 |
| −E early exit | 76 | −1 | 1050 |
| −T fairness on transitions | 76 | −1 (−2, +1) | 1053 |
| −F frontier | 76 | −1 | 992 |
| −N COI | 77 | 0 | 922 |
| −W (classic Emerson-Lei) | 78 | +1 | 852 |

### Interactions

| Pair | Each alone | Together | Kind |
|---|---|---|---|
| −Rr, −E | −6, −1 | −7 | additive |
| −Rr, −R | −6, −41 | −41 | subsumed: without reordering, the instances that need the restriction are not solved anyway |
| Rr, abandoning | race: 71; interleaved: 75; interleaved and abandoning: 77 | | the restriction pays only if no work is lost when switching to it |
| T, inputs | — | — | T only matters when a fairness condition reads inputs; there it trades a per-iteration image with inputs against sets of pairs (`arbi0s16bugp03`: 29 s with T, timeout without) |

* Reordering matters even more than for safety (−41 of 77, against −58 of
  354): the fair EG nests fixpoints, and the BDDs of the inner ones are
  much larger than a reachability frontier.
* W is not effective: it is within noise of the classic version
  (`lmcs06abp4p2` takes 31–57 s and is on the edge of the timeout). It is
  a candidate for removal.
* COI is again not effective; the HWMCC models are already reduced.
* The safety suite was re-run after B, G and Ro: still 354/354 solved, no
  wrong verdicts, 1.06× faster.

### Proofs

`lean/bdd_engine`, now 108 theorems (`Axioms.lean`), clean build, no new
axioms:

* `EXinputsCode_eq_pre`, `BddEX.EXwithInputs_eq_pre`: `EX_with_inputs` is
  the pre-image of `designR`.
* `egLoop_spec`, `egStart_agree`: for every interleaving of reachability
  steps and iterations and every finite pattern of abandoned attempts, the
  result of `EG_fair` agrees on the care set with the fair EG, within f or
  within f ∧ Reachable; with the early exit, it is a superset without care
  states. `EGfairCode_withInputs` (exact, no assumption, for f reading
  inputs), `EGtrans_agree` (T), `satEGfair_netlistR_eq` (no inputs).
* `reachNext_inv`, `reachNext_complete`, `reachable_netlistR_closed`,
  `satEGfair_inter_domain`: the resumable reachability returns exactly the
  reachable states, which contain the care set and are closed under
  successors, so restricting to them preserves the fair EG on them.
* `checkFairCycleFree_proved_iff`, `checkFairCycleFree_refuted_iff`: PROVED
  iff no constrained initial state has a `designR` path on which each p_i
  holds infinitely often (the AIGER justice semantics).
* `FGcode_holds_iff`, `FGcode_eq_satAFG`: `F G p` over `designR`, with p
  that may read inputs; `FGcode_eq_FGsym`: unchanged for p without inputs.
* `applySchedule_eq` now holds for any clustering oracle, which covers B.

New assumption M11, for T and the input-free mode only: input equality is
an equivalence; `TRANS` does not constrain the next inputs; and the
initial states are closed under changing inputs (as in AIGER). A12 is
extended to the interleaving. `lean/hw_bdd`: G and Ro are covered (the
computed table is transparent; partial sifting is a sequence of swaps);
the sources are re-pinned.

Tests: unit tests pass (149 cases); the regression suites pass except
`neural-liveness/counter1`, which also fails before this work; six new
tests in `regression/ebmc/bdd-liveness` for inputs in fairness conditions
and `F G p`, which the version before the fix fails.

## Reproduce

Scripts are in `/local/home/dkr/bddperf/scripts` (`run1.sh`, `runall.sh`,
`ablate.sh`, `summary.py`), and the configurations in `configs.txt`. For
liveness: `ablate-live.sh` with `configs-live.txt`, the instance lists
`live.txt` and `live-union.txt`, and `EXP=expected-live.csv` for
`summary.py`.
