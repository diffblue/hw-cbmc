# Lean proof: correctness and termination of the BDD engine

A machine-checked model of the BDD engine — `src/ebmc/bdd_engine.cpp` and
`src/ebmc/bdd_model_checker.cpp` — with proofs that

* every loop in the engine terminates, and
* every verdict it reports is correct: `proved` and `refuted` are exactly the
  CTL semantics of the property (or, for `F G p` and its conjunctions with CTL,
  the semantics on all infinite paths), and `FAILURE: dead-end state is reachable`
  is reported exactly when the property needs a left-total transition
  relation and a dead end is reachable.

No assumption on the transition relation is needed, except for the modes
of the liveness checks that do not keep the inputs (M11).

For a top-level `AG p`, the proof also covers the counterexample: the trace
that `compute_counterexample` returns is a path of the design with exactly
the number of states that `check_AGp` found (`found(k)`), from an initial
state to a state that violates `p`, under the assumptions M9 and M10 and a condition that the C++ does not
guarantee (see [Counterexamples](#counterexamples)). A conjunction of `AG p`
properties is checked as `AG` of the conjunction, and gets the same
counterexample. Every other refuted property is reported without a
counterexample. For `F G p`, the proof also
shows that a lasso-shaped counterexample exists whenever the engine refutes
(over `netlistR`, M7); the engine does not compute it.

The optimisations of the image computation and of the fixed points are
covered, for every setting of the options in `bdd_optionst` and of
`--bdd-direction`:

* `EF` and `EU` use the frontier fixed point `backward_lfp`, which returns
  exactly the least fixed point of the old code;
* `check_AGp` searches forwards from the initial states, backwards from the
  bad states, or alternating; for every choice of directions its verdict is
  correct, and `found(k)` means that the shortest counterexample has exactly
  `k` states;
* the forward image `post` is the image of the relation whose pre-image `EX`
  computes;
* the schedules of `make_schedule`/`apply_schedule` (ordering, clustering,
  early quantification, `and_exists`) compute the monolithic
  `∃ vars. conjunction`, given only that `support()` is complete;
* the cone-of-influence reduction `cone_of_influence` preserves every
  verdict: CTL and `AG p` properties, `F G p` conjunctions, the dead-end
  check, and the length of the counterexample of `check_AGp`;
* the liveness checks follow the design relation `designR`, in which the
  inputs of a state are those of its outgoing transition: `EX_with_inputs`
  is the pre-image of `designR`; `EG_fair`, in each of its three modes
  (keeping the inputs, fairness on transitions, input-free), with or
  without `fair_until_within_iterate` and the early exit on the care set,
  decides whether an initial state has a fair `designR` path;
  `check_fair_cycle_free` decides the AIGER justice property
  `!(G F p1 & ... & G F pn)`; and the interleaving of `EG_fair` with the
  resumable forward reachability `reach_step` (after which the iteration
  continues within the reachable states) does not change any verdict, for
  every interleaving and every pattern of abandoned attempts.

Audited against the working tree of branch `dkr/bdd-perf` (uncommitted
changes on top of commit `79f1fb329`), which replaces miniBDD by the BDD
package `hw_bdd` and adds the optimisations above. The previous audit was
against commit `2819302c4` (#2624 adds the dead-end check; #2637 adds the
`F G p` path: `FGp`, `FGp_conjunction`, `check_FGp_conjunction`,
`check_states` and `EG_fair`). Since then, `compute_counterexample` asserts
the `always` assumptions and takes the state predicate from `check_AGp`
(modelled, `Impl/Counterexample.lean`), and `AGp_conjunction_to_AGp` was
added (property normalisation, M5); #2763 adds `ID_xor`, `ID_xnor`,
`ID_nand`, `ID_nor`, `ID_if` and `ID_cond` to `bdd_enginet::CTL`, modelled
here by `xorN`, `xnorN`, `nandN`, `norN`, `iteF` and `condN`, and moves
where `bdd_enginet` converts atomic propositions, which stays outside the
model; #2661 adds Boolean `ID_notequal` to `bdd_enginet::CTL`, modelled by
`neqF`, and rejects properties whose atomic propositions contain a
temporal operator or cannot be converted with AND nodes only
(`atomic_propositions_supported`, `get_atomic_propositions`), which is
control flow around the proved core and not modelled. From here on,
whenever the C++ changes, update this pin to the commit that changed it,
or note here that only comments changed.
Lean 4.36.0, **no external dependencies** (Lean core only, so it builds
offline; Mathlib is deliberately not used).

```bash
cd lean/bdd_engine && lake build      # a few seconds, must be warning-free
```

For the methodology, and for how CBMC idioms map onto Lean, see
[`doc/LEAN-FOR-EBMC.md`](../../doc/LEAN-FOR-EBMC.md).

---

## Layout: specification, implementation, proof

The development keeps what is claimed apart from what is modelled:

| Directory | Contents | May refer to |
|---|---|---|
| `Basic/` | state sets, finiteness, order notions | — |
| `Spec/` | the specification: transition systems, paths, reachability, left-totality, dead ends, CTL and its semantics `sat`, what a verdict means (`Holds`), the transition relation a netlist is meant to denote (`designR`), the justice property over it, and what `conjoin_and_quantify` should compute | `Basic/` |
| `Impl/` | models of the C++ functions, each quoting the code it models, and the transition relation `netlistR` that the engine's `EX` induces | `Basic/`, `Spec/` |
| `Proof/` | the theorems that `Impl/` meets `Spec/`, and the counterexamples in `Proof/Deadends.lean` | everything |

So a reader checks two things separately: that `Spec/` says what one wants,
and that `Impl/` is a faithful reading of the C++. Neither needs the proofs.
The only proof obligations inside `Impl/` are the termination arguments that
Lean requires with a definition (`decreasing_by`), and the
inflationary/deflationary lemmas that the fixed-point loops take as
arguments.

## What this proof does and does not claim

**It is a proof about the algorithm, not about the C++.** There is no formal
semantics of C++ here. Each `Impl/` module quotes the C++ it models, so the
step from code to model is checkable by eye. It is an audit, not a mechanised
refinement. If the C++ changes, the model does not follow automatically.

**Not modelled at all** (and therefore not covered by any theorem here):

| Not modelled | Consequence |
|---|---|
| `make_netlist`, `build_BDDs`, `aig2bdd`, `instantiate_convert`, `get_atomic_propositions` | The model starts from the transition conjuncts, in-state constraint conjuncts, initial conjuncts and a labelling of the atomic propositions. Whether those faithfully represent the Verilog/SMV design, and how `get_atomic_propositions` computes the labelling without creating an AIG node the rest of the netlist has not already accounted for, are a separate question. |
| `property_supported`, `LTL_to_CTL`, `SVA_to_LTL`, `LTL_with_FG`, `AGp_conjunction_to_AGp` | The proof starts from a CTL formula, or from the list of conjuncts of an `F G p` property (`FGItem`). A property that is mistranslated into either before it reaches the engine is outside the statement. In particular `G F G p`, which `LTL_with_FG` replaces by `F G p`, is not modelled as such. |
| `compute_trans_trace`, `bmc_mapt`, the CNF encoding of `unwind`, the solver's `P_ERROR` outcome | `compute_counterexample` is modelled (`Impl/Counterexample.lean`) as a function of the satisfying assignments of the unwinding (M10). How the solver's model becomes the printed trace is not modelled. |
| the BDD package `hw_bdd` (`hw_bdd.{h,cpp}`) | Its operations are modelled by their meaning on sets of valuations (M1, M12); a separate proof covers the package. |
| `order_conjuncts` | Modelled as an arbitrary permutation of the conjuncts (M13). |
| the choice of direction in `check_AGp` (`direction`, `forward_work`, `backward_work`) | Modelled as an arbitrary oracle: the theorems hold for every sequence of directions, so for `FORWARD`, `BACKWARD` and `BIDIRECTIONAL` alike. |
| the clustering test `bounded_and` (operand sizes, the nested step budget `100 * cluster_threshold`, the size of the result) | Modelled as an arbitrary predicate of the position and the two operands (`ImageParams.small`); when it succeeds, its value is the conjunction. A conjunction abandoned within its nested budget only makes the test fail; one that exceeds an enclosing limit rethrows and abandons the enclosing operation (A12). |
| the AIG traversal of `cone_of_influence` | Not modelled: the proof assumes the properties of its result (`CoiOK`, M14). |
| the BDD variable order (`dfs_order`) | Has no effect on the sets the BDDs denote. |
| unsupported properties and assumptions (including the rejection by `atomic_propositions_supported` and `get_atomic_propositions`), `--show-bdds`, the `INCONCLUSIVE` downgrade of refuted properties under unsupported assumptions, liveness-to-safety, `set_options`, variable reordering, statistics | Control flow around the proved core. Reordering is internal maintenance of `hw_bdd`: they change neither the set a BDD denotes nor, by canonicity (M1), any equality test, so they do not affect any semantics. While `count_reorder_steps` is set (in `EG_fair` around `reach_step`), the swaps count towards the step limit and reordering stops between groups once it is exceeded; the next operation is then abandoned, which A12 covers. Garbage collection keeps the computed-table entries whose nodes survive, which does not change any result (the `hw_bdd` proof). |
| the work budgets of `check_AGp` and `EG_fair` (`set_step_limit`, `budget_exceededt`, `reach_work`, `iteration_work`, the budget formulas) | Modelled as oracles: `check_AGp` may abandon iterations; `EG_fair` may run a step of `reach_step` or an iteration in any order (`EGChoices.reachFirst`) and abandon any finite number of attempts before each completed one (`EGChoices.abandons`, A12). |
| `fair_cycle_free` (the recogniser of `!(G F p1 & ... & G F pn)`) | The model of `check_fair_cycle_free` starts from the BDDs of the `p_i`. |
| `depends_on_inputs` as a support test | Modelled as "not input-invariant", which is what the support of a reduced ordered BDD gives (M1). |

## Assumptions

* **M1 — BDD canonicity and semantics.** `hw_bdd` is reduced and ordered,
  so two BDDs have the same edge iff they denote the same set, and
  `is_false()` holds iff the set is empty. This is what lets
  `image.e == x.e` be modelled by Lean's `=` on `StateSet` (extensional via
  `funext`/`propext`). The other operations are modelled by their meaning:
  `exists(f, cube)` quantifies the variables of the cube, `and_exists(f, g,
  cube)` is `exists(f & g, cube)`, and `rename(f, map)` substitutes `map v`
  for each `v` (its precondition, that `map` is injective on the support, is
  supported by `BddEX.imageNext_indep_cur` for `next_to_current`).
* **M2 — Finite state space.** `Enumerated S`: a netlist has finitely many
  latches and inputs. Used only for the termination measures.
* **M3 — `support()` is complete.** The early-quantification schedule is
  correct only if a variable absent from `support(b)` really cannot influence
  `b` (`SupportOK`, in terms of `Indep`, in `Spec/EarlyQuantification.lean`).
  Given M3, the schedule that `make_schedule` computes is proved correct
  (`EarlyQuant.scheduleOK_lastUse`, `EarlyQuant.applySchedule_eq`).
* **M4 — The netlist and the atomic-proposition BDDs are faithful.** See the
  first row of the table above.
* **M5 — Property normalisation is faithful.** See the second row.
* **M6 — Trace printing.** See the third row. The *content* of the trace
  is covered by M9 and M10.
* **M7 — Inputs.** A state is a valuation of the latches *and* the inputs.
  `EX` quantifies the current-state input variables away, so in `netlistR`
  (`Impl/Netlist.lean`) the successors of a state are those of *some* choice
  of its inputs, while atomic propositions still read the inputs of the state
  itself. The proof shows that the engine computes CTL over exactly this
  relation. The intended relation is `designR` (`Spec/Netlist.lean`), in
  which the inputs of a state determine its successors;
  `netlistR_iff_designR` states the difference. On `IVAR a; next(b) := a`,
  the engine refutes `AG (a -> AX b)`, which holds (`designR_ne_netlistR`,
  and the KNOWNBUG test `regression/ebmc/BDD/AX_input1`, #2623). The same
  defect reaches `EG`/`AF`: on `IVAR i; VAR x; next(x) := i`, the engine
  refutes `AF !(i & !x)`, which also holds (KNOWNBUG test
  `regression/ebmc/BDD/AF_input1`). The correctness theorems for CTL and `AG p`
  below are proved for `netlistR`; on a design where an atomic proposition
  reads an input, this is not `designR`, the intended relation. The liveness
  checks (`EG_fair`, `check_fair_cycle_free`, `FGp`) are now proved for
  `designR`; see M11.
* **M8 — BDD variables.** The theorems about `EX` and `post` at the level of
  BDD variables (`Proof/EX.lean`) assume what `allocate_vars` and
  `build_BDDs` establish: every variable pair consists of two distinct fresh
  variables (`WF`), and the argument of `EX`/`post` and the constraint
  conjuncts depend on current-state variables only (`CurOnly`). For `post`
  they also assume that the transition conjuncts depend only on variables
  that belong to a pair (`PairOnly`; `allocate_vars` allocates every
  variable as part of a pair). The earlier assumption `LastUseOK` on the
  `last_use` computation is no longer needed: `make_schedule` is modelled
  and proved correct given M3.
* **M9 — Shape of the unwinding** (`UnwindingFaithful`,
  `Impl/Counterexample.lean`). Used only for the counterexample. The inputs
  equivalence `inputEq` is an equivalence relation; `trans s s'` does not
  depend on the inputs of `s'` (the transition conjuncts are `next_l == f_l(s)`
  for the latches `l`, and AIG literals over the current state); the
  initial-state conjuncts do not read the inputs. The last one is the caveat
  that already applies to `check_AGp` (see below). Also, the literal that
  `instantiate_convert` yields for `p` in `compute_counterexample` denotes the
  same set of states as `CTL(p)`, and the literals in `assumption_literals`
  denote the `always` assumptions of the BDD engine's constraints; this is
  stated by using `sat (netlistR N) L p` for both, and the same constraint
  list for both, and belongs with M4.
* **M10 — SAT oracle.** `satcheckt` answers `P_SATISFIABLE` iff the CNF
  that `unwind` and `compute_counterexample` produce has a model, and
  returns one; and the models of that CNF, restricted to the latches and
  inputs of the timeframes, are exactly the valuations that satisfy
  `Unwinds` and `FailsIn`. `computeCex` takes any such model. Nothing is
  proved about the solver, the Tseitin encoding of `gate_and`, `l_set_to` or
  `set_equal`, or `bmc_mapt`.
* **M11 — inputs in the liveness checks.** When `EG_fair` keeps the inputs
  (`f` depends on them, or a fairness set does and `fair_on_transitions`
  is off), it is exact for `designR` with no assumption
  (`EGfairCode_withInputs`), also within the reachable states. The other
  two modes compute, for `designR`, the states some input-variant of which
  has a fair path (`egHyps_trans` with `semTrans`, `satEGfair_netlistR_eq`). That needs (a) `inputEq` to
  be an equivalence (`InputEquiv`; true for `toNetlist`,
  `BddEX.toNetlist_inputEquiv`), and (b) `NextInputFree`: the transition
  relation does not constrain the inputs of the successor state. For the
  netlist of a transition relation, (b) holds when no transition conjunct
  depends on the next-state variable of an input
  (`BddEX.toNetlist_nextInputFree`); the latch conjuncts
  `aig2bdd(next) == next_bdd` satisfy this, and for `TRANS` it is the
  condition that `TRANS` does not mention the next value of an input. For
  the verdict, the constrained initial states must be closed under changing
  the inputs (`IClosed`), which holds when the initial-state predicate does
  not read the inputs (`BddEX.toNetlist_iClosed`; as in AIGER, where only
  latches are reset). If it reads them, the input-keeping mode and the
  other two can disagree, and only the former is the `designR` semantics.
* **M12 — `restrict_care`.** `mgr.restrict_care(f, c)` returns a BDD that
  agrees with `f` on every state in `c` (`RestrictCare` in
  `Impl/Frontier.lean`). Nothing is assumed about the states outside `c`.
  With `c = frontier | !reached` this gives `frontier ⊆ from ⊆ reached`
  (`fromSet_between`), which is all `backward_lfp` and `check_AGp` need.
* **M13 — `order_conjuncts` permutes.** The greedy loop of `order_conjuncts`
  is not modelled; the model assumes only that it returns a permutation of
  its input (each index is picked once, by the `done` flags). Every theorem
  holds for every permutation.
* **M14 — the cone of influence.** `cone_of_influence` computes a set `V`
  of variables and splits the initial-state literals into kept and dropped
  ones such that (`CoiOK` in `Impl/Coi.lean`): every atomic proposition,
  constraint, TRANS literal and kept initial literal depends only on `V`;
  the next-state function of every latch in `V` depends only on `V`; and the
  dropped initial literals are single variables outside `V` (or their
  negations) that are consistent with each other. This is what the AIG
  traversal establishes (a syntactic cone contains the semantic
  dependencies); the traversal itself is not modelled. The netlist is
  modelled over named variables (`VarNetlist`); that `build_BDDs` builds the
  conjuncts of this netlist is part of M4.
* **A12 — abandoned steps.** In `BIDIRECTIONAL` mode each image step of
  `check_AGp` runs under a work budget (`mgr.set_step_limit`); a step that
  throws `budget_exceededt` is abandoned, and the loop `continue`s with the
  sets, frontiers and step counts unchanged (only the work counters, which
  steer the direction, change). The model lets the oracle abandon any
  number of iterations before each completed step (`AGpChoices.abandons`);
  every verdict theorem and `checkAGp_found_shortest` hold for every such
  run (`agpLoop_abandon`, `agpLoop_spec`). Assumed, not proved: the number
  of consecutive abandons is finite, i.e. a needed step is eventually
  completed. The C++ argues this from the budgets growing geometrically;
  it is what makes the modelled loop terminate, and it depends on the work
  counts of the BDD package, which are not modelled.
  The same holds for `EG_fair` with a `reach_step`: a call of `reach_step`
  assigns `reach_reached`/`reach_frontier` only once it completes, so an
  abandoned call leaves them unchanged and the next one resumes from them
  (`reachNext`); an abandoned iteration leaves `z` unchanged. The model
  allows any finite number of abandons before each completed action
  (`EGChoices.abandons`) and any order of the actions
  (`EGChoices.reachFirst`); the C++ argues finiteness from each side's
  budget being twice the other side's work, with a minimum. Assumed, too:
  an abandoned attempt has no other effect; the caches that an attempt can
  leave behind (`backward_with_inputs_schedule`, the schedules of
  `prepare()`) are assigned only once complete, and a cluster abandoned in
  `bounded_and` within its own budget is just not formed. The state of
  `reach_step` is kept across calls and properties; the theorems hold for
  every state that satisfies the reachability invariant (`ReachInv`).

There is no assumption on the transition relation. Earlier versions of this
proof needed `LeftTotal R` over the whole state space (every valuation has a
successor). That fails for every netlist with an INVAR, an `always p`
assumption or a `TRANS` that excludes some latch valuation, even if no
reachable state is a dead end. The dead-end check of #2624 makes the
assumption unnecessary.

## Left-totality and dead ends

Terms: `R` is *left-total* if every state has a successor, *right-total* if
every state has a predecessor, and *total* if both. Only left-totality
matters here; nothing needs right-totality.

The reference semantics `sat` (`Spec/CTL.lean`) reads `EX` and `AX` as
one-step pre-images and the other operators over infinite paths.

| Operators | Correct without left-totality? | Theorem |
|---|---|---|
| `EX`, `AX`, `EG`, `AF`, Boolean connectives | yes, on every state | `eval_eq_sat_of_needsRec` |
| `F G p` on all paths, via fair `EG` (`FGp`, `EG_fair`) | yes, on every state: a state without an infinite path satisfies it vacuously | `FGsym_eq_satAFG` |
| `exists_repeat` | finite pigeonhole for `Enumerated`: among `g 0 … g |S|` two are equal |
| `lassoPath_isPath`, `lassoPath_infinitely_often`, `not_satAFG_of_lasso` | a lasso (`IsLassoFG`) denotes an infinite path with `!p` infinitely often, so it refutes `A F G p` |
| `lasso_of_not_satAFG` | if `A F G p` fails at `s`, there is a lasso from `s` (finite pigeonhole on the first `|S|+1` positions with `!p`) |
| `engineFG_refuted_lasso`, `netlist_engineFG_refuted_lasso` | if the engine refutes a conjunction of `F G p` properties, a constrained initial state has a lasso for one of them, over `netlistR` (M7), with the earlier `FGp` (`engineFG`). Existence only: the C++ computes no counterexample for `F G p` |
| `EF`, `AG`, `EU`, `AR`, `AU`, `ER` (anywhere in the formula) | only on states that cannot reach a dead end | `eval_iff_sat_on`, `Deadends.not_sat_EF_true` |
| top-level `AG p`, `p` without temporal operators (`check_AGp`) | yes, as finite reachability, forwards, backwards or alternating | `checkAGp_proved_iff` |

`needs_left_total` is the C++ version of this table, and `reject_dead_ends`
computes the dead ends — the states that satisfy the constraints for some
input but have no successor — and whether one is reachable from a
constrained initial state. `deadEndReachableCode_iff` shows that this test
is exact, and `leftTotalOn_reachable` that, if it fails, the reachable states
are forward closed and have no dead end, which is all `eval_iff_sat_on`
needs.

Two consequences of the reference semantics to be aware of:

* With a reachable dead end, `EX`/`AX` are one-step while `EG`/`AF` are about
  infinite paths, so a state can satisfy `EX true` but not `EG true`. NuSMV
  instead restricts all operators to fair states (those on an infinite path),
  so the verdicts can differ from NuSMV's when a dead end is reachable.
* A top-level `AG p` is decided by finite reachability: `proved` iff no
  initial state reaches a state that satisfies the constraints and violates
  `p`. This is the invariant reading that BMC also uses; it can differ from
  the infinite-path `AG p` when a dead end is reachable.
* `check_AGp` intersects with `initial_BDDs` only, while `check_CTL` and
  `Holds` use the initial states that satisfy the constraints. Every state
  on a path after the first satisfies the constraints up to the choice of
  inputs (`reach_in_constraint`), so the two agree unless the initial-state
  predicate reads the inputs.

## Hygiene of the development

No `sorry`, no `axiom`, no `partial def`, no `native_decide`. The theorems
depend only on `propext`, `Classical.choice` and `Quot.sound`, which
`Axioms.lean` reports:

```bash
cd lean/bdd_engine
lake build
LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
```

`.github/workflows/lean-proof.yaml` runs the build (failing on any warning),
greps for the four constructs above, and checks that `Axioms.lean` reports no
axiom beyond those three — in particular no `sorryAx`.

---

## Counterexamples

`check_AGp` is the only place that calls `compute_counterexample`, with the
state predicate `p` and the number `k` of `found(k)`. A conjunction
`AG p_1 & ... & AG p_n` gets there too, as `AG (p_1 & ... & p_n)`
(`AGp_conjunction_to_AGp`, part of the property normalisation, M5).
`check_CTL` and `check_FGp_conjunction` end in `check_states`, which sets the
verdict and computes nothing else.

**What the C++ guarantees for a top-level `AG p` that is refuted** (or a
`cover` that is proved, which is the same loop with the verdict flipped):

* `k` is the least number for which an initial state reaches
  `!p & constraints` in `k - 1` steps of `netlistR`, for every choice of
  directions (`agpStart_found_min`, `agpStart_found_path`, from
  `agpStart_found`), so `k` is neither too small nor too large. With the
  cone-of-influence reduction, `check_AGp` runs on the reduced netlist, and
  `coi_netlist_checkAGp_eq` gives the same `k` as for the full netlist,
  which `compute_counterexample` unwinds.
* Every trace that `compute_counterexample` returns has exactly `k` states, the
  failing state is the last one, and it is a path of the design (`designR`,
  `isCexAG_designR`) from an initial state (`computeCex_sound`,
  `cex_of_unwinding_sound`). Unlike the fixed point, the trace is over the
  design with its own inputs, not over `netlistR` with its input quantification
  (M7), so M7 does not enter into the trace.
* If, in addition, every state that violates `p` and satisfies the constraints
  has a successor for the transition constraints of the netlist (`hbad`),
  `compute_counterexample` returns a trace (`computeCex_trace_of_refuted`,
  `check_AGp_counterexample`).

**What it does not guarantee** (findings, each with a reproducer):

1. **A refuted property that is neither a top-level `AG p` nor a conjunction
   of them has no counterexample.** This covers the other CTL properties
   (`!EF !x`, `AF`, `AX`, …) and `F G p`, a lasso-shaped counterexample.
   `check_states` only sets the verdict. There is no message that says no
   trace is available. Nothing is modelled and nothing can be proved: there is
   no output. Reproducer `regression/ebmc/BDD/no_counterexample2` (KNOWNBUG).
   The proof shows that a counterexample exists in each case
   (`netlist_engine_refuted_iff`, `netlist_engineFG_refuted_iff`:
   `¬ Holds`, i.e. an initial state outside `sat`); for `F G p`, by the
   definition of `satAFG`, that is an infinite path with `!p` infinitely often.
   For `F G p` the proof also shows that a *lasso* exists
   (`netlist_engineFG_refuted_lasso`, below). This is existence only: it says
   what a counterexample would look like, not that the C++ produces one, and
   it does not.
2. **`unwind` asserts `netlist.transition` in the last timeframe.** If the
   state that violates `p` has no successor for the `TRANS` constraints,
   the unwinding is unsatisfiable, and `compute_counterexample` throws
   "SAT solver says UNSAT!", which makes the engine report an error although
   the property is refuted (`transition_counterexample1_unsat`; the KNOWNBUG
   test `regression/ebmc/BDD/transition_counterexample1`, already present).
   This is `hbad`.

`compute_counterexample` does not check that the trace satisfies the assumptions
or the property: it trusts the unwinding. Finding 2 is the case in which the
unwinding and the BDD constraints differ. The unwinding asserts the
`always` assumptions in every timeframe, as the BDD engine's constraints
include them (`regression/ebmc/BDD/assumption_counterexample1`).

### Lasso counterexamples to `F G p`

`IsLassoFG R p s i j π` (`Spec/Lasso.lean`) says that `π 0 … π j` is a path of
`R` of `j` steps from `s` (`π 0 = s`), `i < j`, the loop returns (`π i = π j`),
and some `k` with `i ≤ k < j` has `¬ p (π k)`. `lassoPath i j π` is the
infinite path that follows the stem and repeats the loop.

* `lassoPath_isPath`, `lassoPath_infinitely_often`, `not_satAFG_of_lasso`:
  a lasso is a genuine witness. `lassoPath` is an infinite path of `R` from `s`
  with `!p` infinitely often, so `satAFG R p s` fails.
* `lasso_of_not_satAFG`: conversely, if `satAFG R p s` fails and the state
  space is finite (`Enumerated`), there is a lasso from `s`. The proof takes the
  first `|S| + 1` positions of the path at which `!p` holds. By the finite
  pigeonhole principle (`exists_repeat`, from `List.Nodup.length_le_of_subset`)
  two of them are at the same state; the loop runs between them and contains
  that violating state. No infinite pigeonhole principle is used.
* `engineFG_refuted_lasso`, `netlist_engineFG_refuted_lasso`: if every conjunct
  is `F G p` for a state predicate and `check_FGp_conjunction` reports
  `refuted`, some constrained initial state has a lasso for one of the
  conjuncts. It is about `engineFG`, i.e. the earlier `FGp`
  (`FGcode_eq_FGsym`), and it is a lasso of `netlistR N` (M7), as are all
  results about those fixed points: the inputs of a state are quantified away, so it need not be a
  path of `designR`.

For a conjunction with CTL conjuncts, a refutation can come from a CTL
conjunct, and no lasso is claimed. Not proved: that a lasso corresponds to a
trace of the design, and anything about an implementation that would compute
one. The C++ (`bdd_enginet::check_states`, `check_FGp_conjunction`) produces
no counterexample for `F G p` today (KNOWNBUG
`regression/ebmc/BDD/no_counterexample2`).

## Termination

| C++ | Lean (`Impl/`) | How termination is discharged |
|---|---|---|
| `bdd_model_checkert::fixedpoint`, inflationary callers (`backward_lfp` with `options.frontier` off, `AU`) | `lfpFrom` | measure `card x.compl`, checked by Lean |
| the `while(!frontier.is_false())` loop of `bdd_model_checkert::backward_lfp` (`EF`, `EU`) | `frontierLoop` | measure `card x.compl`, plus one while the frontier is not empty, checked by Lean |
| `bdd_model_checkert::fixedpoint`, deflationary caller (`EG`) | `gfpFrom` | measure `card x`, checked by Lean |
| `bdd_model_checkert::fixedpoint`, caller `EG_fair` | `gfpPost` | measure `card x`, checked by Lean; the loop recurses only while `τ x ⊆ x`, which `gfpPost_isFixed` shows for the starting point and `Monotone τ` |
| the `while(true)` loop in `check_AGp` | `agpLoop` | lexicographic measure (`card forward.compl + card backward.compl`, abandoned iterations still to come), checked by Lean, for every choice of directions; that the abandons before each completed step are finitely many is A12 |
| the `while(true)` loop of `EG_fair`, with the interleaved `reach_step` | `egLoop` | lexicographic measure (`card z`, plus, while not restricted, `card reached.compl + 2`; abandoned attempts still to come), checked by Lean: an iteration shrinks `z`, a step of `reach_step` grows the reached states or completes and restricts; it recurses only while `τ f z ⊆ z`, which `egLoop_spec` shows for every iterate; finitely many abandons is A12 |
| the loops of `make_schedule` and `apply_schedule` | `clusterLoop`, `lastUseLoop`, `applyLoop` | structural on the list of conjuncts |
| the `bdd_enginet::CTL` recursion | `eval` | structural on the formula |

The C++ `fixedpoint` is a `while(true)` whose termination depends on the
`tau` the caller passes; `lfpFrom`, `gfpFrom` and `gfpPost` make that
obligation explicit and discharge it. `lfpFrom`/`gfpFrom` need the required
property for each of the four `tau`s: `tauEF_infl`, `tauEG_defl`,
`tauEU_infl`, `tauAU_infl`; `gfpPost` instead needs `Monotone τ`
(`tauEGfair_mono`) and `τ f ⊆ f` for its starting point `f`
(`tauEGfair_subset`). The fallback of `backward_lfp` passes `tauEU R guard init`, so
`tauEU_infl` covers `EF` too; `tauEF` remains as the step of the reference
fixed point `EFsym`.

## Correctness

The headline theorems for CTL and `AG p`, all in `Proof/`, are about
`netlistR` (`Impl/Netlist.lean`), the relation the engine's `EX` induces;
see **M7** above for how that differs from the intended `designR` when an
atomic proposition reads an input. The liveness theorems are about
`designR` (M11).

What `check_AGp` leaves to heuristics and to the BDD package is a parameter
`ch : AGpChoices S` of `engine` and `checkAGp`: `frontier_restrict`,
`restrict_care` (M12) and the direction of each step. The models of `EX`,
`post` and the schedules take the options of `bdd_optionst`, the
`support()` and clustering-size oracles (`EarlyQuant.ImageParams`) and the
output of `order_conjuncts` as parameters. Every theorem holds for every
value of these parameters.

| Theorem | Statement |
|---|---|
| `netlist_engine_proved_iff`, `netlist_engine_refuted_iff` | for a netlist and a property that is not a top-level `AG p`: unless the engine fails, it reports `proved` iff every constrained initial state satisfies the property, and `refuted` iff not |
| `engine_failure_iff` | the engine reports `failure` iff the property needs left-totality and a dead end is reachable |
| `engine_AGp_proved_iff`, `engine_AGp_cover_proved_iff` | a top-level `AG p` never fails, and is decided by finite reachability, with the verdict flipped for `cover` |
| `eval_iff_sat_on` | `bdd_enginet::CTL` computes `sat` on every forward-closed set without dead ends |
| `eval_eq_sat_of_needsRec` | …and everywhere, for formulas without `EF`, `AG`, `EU`, `AU`, `ER`, `AR` |
| `deadEndReachableCode_iff`, `deadEnds_netlist` | `reject_dead_ends` and `dead_ends` compute what they claim |
| `checkAGp_proved_iff`, `checkAGp_cover_proved_iff`, `checkAGp_saturated_iff` | the bidirectional `check_AGp` reports `saturated` iff no initial state reaches a bad state, for every choice of directions and of abandoned (over-budget) iterations, with or without `frontier_restrict`, and every `restrict_care` (`agpLoop_spec`, `agpStart_saturated_iff` in `Proof/Bidirectional.lean`) |
| `checkAGp_found_shortest`, `agpStart_found` | if `check_AGp` reports `found(k)`, the shortest path from an initial state to a bad state has exactly `k-1` steps: one exists, and none is shorter. So `compute_counterexample(property, p, k)` asks for a counterexample with the minimal number of states. This strengthens the earlier `agpLoop_refuted_sound` (at most `k-1` steps) |
| `agpStart_found_min`, `agpStart_found_path` | the same as a finite path `σ` of `netlistR` of exactly `k-1` steps from an initial state to a bad state, and no initial state that reaches a bad state within fewer steps (`reachWithin`), as `compute_counterexample` needs it |
| `unwinds_of_netlistR_path`, `unwinding_sat_of_refuted` | a path of `netlistR` gives a model of the SAT unwinding with `k` timeframes (the unwinding picks the input values that the transition needs), if the violating state has a `TRANS` successor |
| `cex_of_unwinding_sound`, `computeCex_sound` | every model of the unwinding in which `p` fails is a counterexample (`IsCexAG`) of exactly `k-1` steps on the design: from an initial state, constraints in every state, `trans` between consecutive states, last state violates `p` (M9, M10) |
| `computeCex_trace_of_refuted`, `check_AGp_counterexample` | `check_AGp` followed by `compute_counterexample` returns a trace, which is such a counterexample, if no violating state is a `TRANS` dead end (`hbad`) |
| `transition_counterexample1_unsat` | `hbad` cannot be dropped: the unwinding can be unsatisfiable for a refuted property |
| `backwardLfp_eq_EUsym`, `EFcode_eq_EFsym`, `EUcode_eq_EUsym` | the frontier fixed point `backward_lfp`, which `EF` and `EU` call, returns exactly the least fixed point of the old code, for every setting of `frontier`/`frontier_restrict` and every `restrict_care`; so `EFsym_eq_reach`, `EUsym_eq_euntil` and everything that depends on them hold for the new code |
| `BddEX.EX_eq_pre`, `BddEX.EXmonolithic_eq_pre` | the `EX` and `EX_monolithic` of `bdd_model_checker.cpp`, modelled over BDD variables — in-state constraints conjoined on both sides, `current_to_next`, next-state variables and current-state *input* variables quantified, `EX` with the `backward_schedule` of `make_schedule` — compute exactly the pre-image of `netlistR`, given M3, M8 and M13 |
| `EXcode_eq_pre` | the same, for the reading of `EX` as a set of states (`EXcode`); `BddEX.EXmonolithic_eq_EXcode` connects the two readings |
| `BddEX.postImg_eq_post`, `BddEX.postImg_eq_postCode`, `postCode_eq_post` | the forward image `post` — inputs of the argument quantified, the `forward_schedule` over the transition and constraint conjuncts quantifying all current-state variables, `next_to_current`, constraints conjoined — computes exactly the image of `netlistR`, the dual of `EX`, given M3, M8 and M13 |
| `netlistR_iff_designR`, `designR_ne_netlistR` | how the relation the engine checks differs from the intended one (M7) |
| `coi_netlist_engine_eq`, `coi_netlist_engineFG_eq`, `coi_netlist_deadEndReachable_iff` | the cone-of-influence reduction preserves the engine's verdict for every property (CTL, top-level `AG p`, `F G p` conjunctions), including `failure` from the dead-end check, given M14, for any choices of directions and `restrict_care` on either side |
| `coi_netlist_checkAGp_eq`, `coi_checkAGp_eq`, `coi_pathOfLength_iff` | …and `check_AGp` returns the same result on the reduced system, so `found(k)` reports the same `k`: the paths from the initial to the bad states have the same lengths |
| `coiRel_netlist`, `coiSystem_netlist`, `eval_comap`, `evalItems_comap` | why: the full relation is a functional bisimulation of the reduced one along the projection onto `V` (a removed latch is unconstrained, so every reduced successor lifts; the next-state functions in `V`, TRANS and the constraints depend only on `V`, so every full successor projects), the dropped initial literals extend every reduced state, and every BDD of the full system is the preimage of the reduced one |
| `EarlyQuant.applySchedule_eq`, `EarlyQuant.conjoinAndQuantify_eq`, `BddEX.EX_eq_EXmonolithic` | `apply_schedule` with the schedule of `make_schedule` equals the monolithic `∃ vars. conjunction`, for every permutation of the conjuncts, every clustering, with and without early quantification and `and_exists`, and with the early exit on `false`, given M3; so `EX` and `EX_monolithic` agree |
| `EarlyQuant.scheduleOK_lastUse`, `EarlyQuant.run_eq` | the `last_use` computation of `make_schedule` yields a schedule with `ScheduleOK` given M3, and interleaving along such a schedule is sound |
| `eval_andN`, `eval_orN` | `bdd_enginet::CTL` on an `ID_and` or `ID_or` with any number of operands is the fold of its operands into `mgr.True()` or `mgr.False()` |
| `eval_xorN`, `eval_xnorN`, `eval_nandN`, `eval_norN` | the same for `ID_xor`, `ID_xnor`, `ID_nand`, `ID_nor` |
| `eval_neqF` | `bdd_enginet::CTL` on an `ID_notequal` with Boolean operands is the symmetric difference (`StateSet.xor`) of its operands |
| `eval_iteF`, `eval_condN` | `bdd_enginet::CTL` on an `ID_if` is the usual if-then-else; on an `ID_cond`, the chain of condition/value pairs read from the first to the last, falling through to the final operand |
| `satAF_eq`, `satAG_eq`, `satER_eq`, `satAR_eq`, `AXsym_eq_preAll` | the one-line duals in `bdd_model_checker.h` (`AX = !EX!`, `AF = !EG!`, `AG = !EF!`, `ER = !AU!!`, `AR = !EU!!`) |
| `netlist_engineFG_proved_iff`, `netlist_engineFG_refuted_iff` | (with the earlier `FGp`, see `FGcode_eq_FGsym`) the same for `F G p` and for conjunctions of `F G p` with CTL (`check_FGp_conjunction`): unless the engine fails, `proved` iff every constrained initial state satisfies every conjunct. The `F G p` conjuncts never make the engine fail (`engineFG_ne_failure_of_fg`); a CTL conjunct can, exactly as for `engine_failure_iff` (`engineFG_failure_iff`) |
| `EGfairsym_eq_satEGfair` | the earlier `bdd_model_checkert::EG_fair`, the Emerson-Lei fixed point `Z = f & AND_i EX E[f U (Z & fair_i)]`, is the set of states with an infinite path in `f` on which every `fair_i` holds infinitely often; no assumption on the transition relation |
| `FGsym_eq_satAFG` | the earlier `bdd_enginet::FGp` computes the states all of whose infinite paths satisfy `F G p`: the complement of `EG_fair(true, {!p})` |
| `EXinputsCode_eq_pre`, `BddEX.EXwithInputs_eq_pre` | `EX_with_inputs` (next-state variables quantified, current-state inputs kept) is exactly the pre-image of `designR`, as a set of states and over BDD variables, given M3, M8 and M13 |
| `egLoop_spec`, `egStart_agree` | the loop of `EG_fair`, for every interleaving with `reach_step` and every finite pattern of abandoned attempts, returns, for the domain `f` or (once `reach_step` has returned the reachable states `D`) `f & D`, the greatest fixed point, or, with the early exit, a set that contains it and has no state of `care`; so both agree on `care`. Key step: an iterate `z` contains the greatest fixed point within `f`, hence `z & D` contains the one within `f & D`, and the step from `z & D` stays inside `z & D` |
| `reachNext_inv`, `reachNext_complete`, `reachable_netlistR_closed`, `iClosed_reachable` | `reach_step` keeps the invariant of the reachability and, once the frontier is empty, returns exactly the reachable states, for every `restrict_care`; they contain the initial states, are closed under `netlistR` and `designR`, and (M11) under changing the inputs within the constraints |
| `satEGfair_inter_domain` | within a forward-closed `D`, restricting `f` to `D` does not change the fair `EG` on `D` |
| `egHyps_state`, `egHyps_trans`, `semTrans_subset_tauELtrans`, `tauELtrans_fix_subset` | each mode satisfies the hypotheses of the loop: the state modes with the fair `EG` of their relation, for both settings of `fair_until_within_iterate`; the transition mode (`Z = f & AND_i E[W U (Z & G_i)]`, `G_i = ∃inputs. fair_i & EX_with_inputs(Z)`, `W = Z` or `f`) with `semTrans f`, the states of `f` an input-variant of which has a fair `designR` path in `f` (M11) |
| `EGfairCode_withInputs` | when `EG_fair` keeps the inputs, it computes, on every reachable state of `care` (every state of `care` without `reach_step`), exactly the states with a `designR` path inside `f` on which each fairness set holds infinitely often; no assumption |
| `EGfairCode_exists_iff` | in every mode, with or without `reach_step`, some state of `I` is in the result iff some state of `I` has a fair `designR` path (M11) |
| `checkFairCycleFree_proved_iff`, `checkFairCycleFree_refuted_iff` | `check_fair_cycle_free` reports `proved` iff no constrained initial state starts an infinite `designR` path on which each `p_i` holds infinitely often (`FairCycleFree`, the AIGER justice semantics), and `refuted` otherwise, for every interleaving with `reach_step`, every pattern of abandoned attempts, with or without `reach_restrict` and `early_exit`, every option and every `restrict_care` (M11) |
| `FGcode_holds_iff`, `FGcode_eq_satAFG`, `checkStates_conjunction_proved_iff` | `FGp`, through the new `EG_fair` and for `p` that may read the inputs, decides `A F G p` over `designR` in every constrained initial state, with `reach_step` (`FGp_within_reachable`, from `check_FGp_conjunction`) or without (M11); without `reach_step` it is exactly `satAFG (designR N) p` when `EG_fair` keeps the inputs. The verdict of a conjunction is the conjunction of the verdicts |
| `FGcode_eq_FGsym` | for input-free `p` and without `reach_step`, the new `FGp` is the earlier `FGsym` over `netlistR`; so `engineFG` and its theorems describe `FGp_conjunction` for such `p` without `FGp_within_reachable`. With it (`check_FGp_conjunction`), the `F G p` conjuncts are covered up to the verdict by `FGcode_holds_iff` and `checkStates_conjunction_proved_iff` |
| `Deadends.engine_rejects_EF_true` | on a system with a reachable dead end, the engine fails on `EF true`, which it would otherwise prove although `sat` says it does not hold |

## Module map

| File | Contents |
|---|---|
| `Basic/StateSets.lean` | `hw_bddt` as the set it denotes; `!`, `&`, `\|`, `is_false()`, `allOf` |
| `Basic/Cardinality.lean` | finiteness of the valuation space; the termination measure |
| `Basic/Lemmas.lean` | monotone/inflationary/deflationary functions; `if` lemmas |
| `Spec/TransitionSystem.lean` | pre-images and images, paths, paths of a given length and shortest paths, `Reachable`, `Reach`, left-totality, dead ends |
| `Spec/CTL.lean` | CTL syntax and the semantics `sat` |
| `Spec/Verdict.lean` | verdicts, and `Holds` |
| `Spec/FG.lean` | fair `EG` and `A F G p` over infinite paths, the conjuncts of an `F G p` property (`FGItem`), and `HoldsFG` |
| `Spec/Netlist.lean` | the netlist, and the relation `designR` it is meant to denote |
| `Spec/Counterexample.lean` | finite paths, and what a counterexample to `AG p` is (`IsCexAG`) |
| `Spec/Lasso.lean` | what a lasso counterexample to `F G p` is (`IsLassoFG`), and the infinite path it denotes (`lassoPath`) |
| `Spec/Liveness.lean` | the justice property `FairCycleFree` over `designR`; input-invariance, input projection, `InputEquiv`, `NextInputFree` (M11), `IClosed` |
| `Spec/EarlyQuantification.lean` | quantification over BDD variables, `monolithic`, `ScheduleOK`, `SupportOK` (M3) |
| `Impl/Fixedpoint.lean` | `bdd_model_checkert::fixedpoint` |
| `Impl/ModelChecker.lean` | `EX` … `AR` and the earlier `EG_fair` of `bdd_model_checkert`; the least fixed points `EFsym`, `EUsym` of the old `EF`, `EU` |
| `Impl/Frontier.lean` | `restrict_care` (M12), `backward_lfp`, and `EF`/`EU` on top of it |
| `Impl/Engine.lean` | `bdd_enginet::CTL`, `check_CTL`, the bidirectional `check_AGp`, `is_AGp`, `needs_left_total`, `dead_ends`, `reject_dead_ends`, `check_property`; `FGp`, `FGp_conjunction`, `check_FGp_conjunction`, `check_states` |
| `Impl/Netlist.lean` | `netlistR`; the C++ `EX`, `post` and the `valid` set of `dead_ends`, as sets of states |
| `Impl/EX.lean` | `current_to_next`, `next_to_current`, `project_next`, `project_inputs`, the parts of `prepare()` they use, `EX_monolithic`, `EX`, `EX_with_inputs` and `post`, over BDD variables; the netlist that a `bdd_transition_relationt` denotes |
| `Impl/Coi.lean` | the netlist over named variables, `cone_of_influence` (the reduced netlist), and `CoiOK` (M14) |
| `Impl/Liveness.lean` | `EX_with_inputs`, `depends_on_inputs`, `reach_step`, the three modes of `EG_fair` and its loop interleaved with `reach_step`, `check_fair_cycle_free`, `FGp` |
| `Impl/EarlyQuantification.lean` | `make_schedule` (clustering, `last_use`), `apply_schedule`, `and_exists`, `conjoin_and_quantify` |
| `Impl/Counterexample.lean` | `compute_counterexample`: the CNF of `unwind` as `Unwinds`, the clause as `FailsIn`, the result `computeCex`; the assumption `UnwindingFaithful` |
| `Proof/TransitionSystem.lean` | path constructions, reachability lemmas |
| `Proof/Fixedpoint.lean` | `lfpFrom`/`gfpFrom`/`gfpPost` compute least/greatest fixed points |
| `Proof/Frontier.lean` | `backward_lfp` computes the old least fixed point |
| `Proof/Bidirectional.lean` | the `check_AGp` loop: verdict and shortest counterexample, for every choice of directions |
| `Proof/CTL.lean` | the duals of the path quantifiers |
| `Proof/ModelChecker.lean` | the fixed points are `Reach`, `EUntil`, `AUntil`, `satEG`; path semantics on a forward-closed set without dead ends; locality |
| `Proof/FairEG.lean` | `EG_fair` is `satEGfair`; `FGp` is `satAFG`. The path for the fixed point is built in an extended state space that carries the index of the fairness set being approached and the steps left |
| `Proof/FGEngine.lean` | correctness of `check_states`, `check_FGp_conjunction` and of the whole engine on `F G p` conjunctions |
| `Proof/Engine.lean` | correctness of `eval`, `check_CTL`, `check_AGp`, `reject_dead_ends` and of the whole engine |
| `Proof/Netlist.lean` | `EXcode` is the pre-image of `netlistR`; `netlistR` versus `designR`; the engine theorems for a netlist |
| `Proof/EX.lean` | the models of `EX` and `post` over BDD variables compute `EXcode` and `postCode`; renaming |
| `Proof/EarlyQuantification.lean` | correctness of `make_schedule`/`apply_schedule` and `conjoin_and_quantify` |
| `Proof/Counterexample.lean` | `found(k)` of `check_AGp` as a finite path of `k-1` steps, and none shorter; the unwinding is satisfiable and every model is a counterexample; where that stops |
| `Proof/Lasso.lean` | finite pigeonhole; a lasso is an infinite path with `!p` infinitely often; a refuted `A F G p` has a lasso; the engine refuting `F G p` gives a lasso |
| `Proof/Coi.lean` | cone of influence, abstractly: a functional bisimulation preserves every BDD and every verdict |
| `Proof/CoiNetlist.lean` | cone of influence on the netlist |
| `Proof/Liveness.lean` | `EX_with_inputs`; the steps of each mode of `EG_fair`; the input-free mode versus `designR`; `reach_step`; the interleaved loop of `EG_fair` |
| `Proof/LivenessEngine.lean` | the modes combined; `check_fair_cycle_free` and `FGp` over `designR`; M11 for the netlist of a transition relation |
| `Proof/Deadends.lean` | why the dead-end check is needed, and what maximal-path semantics would say |
| `Axioms.lean` | not part of the library: prints the axiom dependencies of the theorems above, for CI |
