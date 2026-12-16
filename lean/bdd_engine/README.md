# Lean proof: correctness and termination of the BDD engine

A machine-checked model of the BDD engine — `src/ebmc/bdd_engine.cpp` and
`src/ebmc/bdd_model_checker.cpp` — with proofs that

* every loop in the engine terminates, and
* every verdict it reports is correct: `proved` and `refuted` are exactly the
  CTL semantics of the property (or, for `F G p` and its conjunctions with CTL,
  the semantics on all infinite paths), and `FAILURE: dead-end state is reachable`
  is reported exactly when the property needs a left-total transition
  relation and a dead end is reachable.

No assumption on the transition relation is needed.

Audited against commit `2819302c4` (#2624 adds the dead-end check; #2637
adds the `F G p` path: `FGp`, `FGp_conjunction`, `check_FGp_conjunction`,
`check_states` and `EG_fair`). Since then the C++ has changed only by
comments that name, for each modelled function, its Lean model and the
theorems about it, except for #2575, which also narrows the gap in **M6**
below: `Impl/Unwind.lean` models `unwind`
(`src/trans-netlist/unwind_netlist.cpp`) as used by
`compute_counterexample`, and `Proof/Unwind.lean` shows that relaxing the
transition constraints at the last timeframe only weakens the SAT instance
(`unwindSat_true_imp_false`), that a satisfiable relaxed instance is a sound
counterexample (`unwindSat_false_sound`), and, on the netlist of the
regression test the PR adds, that the relaxation is exactly what is needed
(`Unwind.fix_matters`).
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
| `Spec/` | the specification: transition systems, paths, reachability, left-totality, dead ends, CTL and its semantics `sat`, what a verdict means (`Holds`), the transition relation a netlist is meant to denote (`designR`), and what `conjoin_and_quantify` should compute | `Basic/` |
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
| `make_netlist`, `build_BDDs`, `aig2bdd`, `instantiate_convert` | The model starts from the transition conjuncts, in-state constraint conjuncts, initial conjuncts and a labelling of the atomic propositions. Whether those faithfully represent the Verilog/SMV design is a separate question. |
| `property_supported`, `LTL_to_CTL`, `SVA_to_LTL`, `LTL_with_FG` | The proof starts from a CTL formula, or from the list of conjuncts of an `F G p` property (`FGItem`). A property that is mistranslated into either before it reaches the engine is outside the statement. In particular `G F G p`, which `LTL_with_FG` replaces by `F G p`, is not modelled as such. |
| `compute_counterexample` (SAT-based netlist unwinding) | `Proof/Unwind.lean` shows that the SAT instance, if satisfiable, is a sound counterexample (`unwindSat_false_sound`), and that relaxing the transition constraints at the last timeframe only weakens it (`unwindSat_true_imp_false`). It does not show the converse, that a counterexample of the requested length makes the instance satisfiable, i.e. that the SAT unwinding is *complete* — nor does it model the bit-level encoding (`netlist.transition`/`netlist.constraints` as BDD-engine-style conjunct lists, `bmc_mapt`, the literal translation) that `unwind_netlist.cpp` actually performs. |
| unsupported properties and assumptions, `--show-bdds`, the `INCONCLUSIVE` downgrade of refuted properties under unsupported assumptions, liveness-to-safety | Control flow around the proved core. |

## Assumptions

* **M1 — BDD canonicity.** miniBDD is reduced and ordered, so two BDDs are
  structurally equal iff they denote the same set, and `is_false()` holds iff
  the set is empty. This is what lets `(image == x).is_true()` be modelled by
  Lean's `=` on `StateSet` (extensional via `funext`/`propext`).
* **M2 — Finite state space.** `Enumerated S`: a netlist has finitely many
  latches and inputs. Used only for the termination measures.
* **M3 — `support()` is complete.** The early-quantification schedule is
  correct only if a variable absent from `support(b)` really cannot influence
  `b` (`Indep` in `Spec/EarlyQuantification.lean`).
* **M4 — The netlist and the atomic-proposition BDDs are faithful.** See the
  first row of the table above.
* **M5 — Property normalisation is faithful.** See the second row.
* **M6 — Counterexample extraction.** See the third row: soundness is
  proved, completeness is not, and the model is at the level of states and
  the transition relation `designR` denotes, not of BDD-engine-style
  conjunct lists or bits.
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
  `regression/ebmc/BDD/AF_input1`). The correctness theorems below are
  proved for `netlistR`; on a design where an atomic proposition reads an
  input, this is not `designR`, the intended relation.
* **M8 — BDD variables.** The theorems about `EX` at the level of BDD
  variables (`Proof/EX.lean`) assume what `allocate_vars` and `build_BDDs`
  establish: every variable pair consists of two distinct fresh variables
  (`WF`), and the argument of `EX` and the constraint conjuncts depend on
  current-state variables only (`CurOnly`). For `EX` with early
  quantification, they also assume `LastUseOK`: the `quantify_after` vector
  that `last_use` computes quantifies each variable after its last
  occurrence, and only omits variables that occur in no conjunct. This
  follows from M3 and a correct `last_use`, neither of which is proved.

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
| `EF`, `AG`, `EU`, `AR`, `AU`, `ER` (anywhere in the formula) | only on states that cannot reach a dead end | `eval_iff_sat_on`, `Deadends.not_sat_EF_true` |
| top-level `AG p`, `p` without temporal operators (`check_AGp`) | yes, as finite reachability | `checkAGp_proved_iff` |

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
  that the `check_AGp` loop reaches satisfies the constraints up to the
  choice of inputs (`reach_in_constraint`), so the two agree unless the
  initial-state predicate reads the inputs.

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

## Termination

| C++ | Lean (`Impl/`) | How termination is discharged |
|---|---|---|
| `bdd_model_checkert::fixedpoint`, inflationary callers (`EF`, `EU`, `AU`) | `lfpFrom` | measure `card x.compl`, checked by Lean |
| `bdd_model_checkert::fixedpoint`, deflationary caller (`EG`) | `gfpFrom` | measure `card x`, checked by Lean |
| `bdd_model_checkert::fixedpoint`, caller `EG_fair` | `gfpPost` | measure `card x`, checked by Lean; the loop recurses only while `τ x ⊆ x`, which `gfpPost_isFixed` shows for the starting point and `Monotone τ` |
| the `while(true)` loop in `check_AGp` | `agpLoop` | measure `card states.compl`, checked by Lean |
| the `bdd_enginet::CTL` recursion | `eval` | structural on the formula |

The C++ `fixedpoint` is a `while(true)` whose termination depends on the
`tau` the caller passes; `lfpFrom`, `gfpFrom` and `gfpPost` make that
obligation explicit and discharge it. `lfpFrom`/`gfpFrom` need the required
property for each of the four `tau`s: `tauEF_infl`, `tauEG_defl`,
`tauEU_infl`, `tauAU_infl`; `gfpPost` instead needs `Monotone τ`
(`tauEGfair_mono`) and `τ f ⊆ f` for its starting point `f`
(`tauEGfair_subset`).

## Correctness

The headline theorems, all in `Proof/`, are about `netlistR`
(`Impl/Netlist.lean`), the relation the engine actually checks; see **M7**
above for how that differs from the intended `designR` when an atomic
proposition reads an input.

| Theorem | Statement |
|---|---|
| `netlist_engine_proved_iff`, `netlist_engine_refuted_iff` | for a netlist and a property that is not a top-level `AG p`: unless the engine fails, it reports `proved` iff every constrained initial state satisfies the property, and `refuted` iff not |
| `engine_failure_iff` | the engine reports `failure` iff the property needs left-totality and a dead end is reachable |
| `engine_AGp_proved_iff`, `engine_AGp_cover_proved_iff` | a top-level `AG p` never fails, and is decided by finite reachability, with the verdict flipped for `cover` |
| `eval_iff_sat_on` | `bdd_enginet::CTL` computes `sat` on every forward-closed set without dead ends |
| `eval_eq_sat_of_needsRec` | …and everywhere, for formulas without `EF`, `AG`, `EU`, `AU`, `ER`, `AR` |
| `deadEndReachableCode_iff`, `deadEnds_netlist` | `reject_dead_ends` and `dead_ends` compute what they claim |
| `agpLoop_refuted_sound` | if the `check_AGp` loop exits at `iteration == k`, a witness reaches the target within `k-1` steps, so `compute_counterexample(property, iteration)` asks for the right number of timeframes |
| `BddEX.EX_eq_pre`, `BddEX.EXmonolithic_eq_pre` | the `EX` and `EX_monolithic` of `bdd_model_checker.cpp`, modelled over BDD variables — in-state constraints conjoined on both sides, `current_to_next`, next-state variables and current-state *input* variables quantified — compute exactly the pre-image of `netlistR`, given M8 |
| `EXcode_eq_pre` | the same, for the reading of `EX` as a set of states (`EXcode`); `BddEX.EXmonolithic_eq_EXcode` connects the two readings |
| `netlistR_iff_designR`, `designR_ne_netlistR` | how the relation the engine checks differs from the intended one (M7) |
| `EarlyQuant.conjoinAndQuantify_eq`, `BddEX.EX_eq_EXmonolithic` | early quantification equals the monolithic conjunction for a schedule with `ScheduleOK`, so `EX` and `EX_monolithic` agree given `LastUseOK`. Not proved: that `last_use` yields such a schedule |
| `eval_andN`, `eval_orN` | `bdd_enginet::CTL` on an `ID_and` or `ID_or` with any number of operands is the fold of its operands into `mgr.True()` or `mgr.False()` |
| `satAF_eq`, `satAG_eq`, `satER_eq`, `satAR_eq`, `AXsym_eq_preAll` | the one-line duals in `bdd_model_checker.h` (`AX = !EX!`, `AF = !EG!`, `AG = !EF!`, `ER = !AU!!`, `AR = !EU!!`) |
| `netlist_engineFG_proved_iff`, `netlist_engineFG_refuted_iff` | the same for `F G p` and for conjunctions of `F G p` with CTL (`check_FGp_conjunction`): unless the engine fails, `proved` iff every constrained initial state satisfies every conjunct. The `F G p` conjuncts never make the engine fail (`engineFG_ne_failure_of_fg`); a CTL conjunct can, exactly as for `engine_failure_iff` (`engineFG_failure_iff`) |
| `EGfairsym_eq_satEGfair` | `bdd_model_checkert::EG_fair`, the Emerson-Lei fixed point `Z = f & AND_i EX E[f U (Z & fair_i)]`, is the set of states with an infinite path in `f` on which every `fair_i` holds infinitely often; no assumption on the transition relation |
| `FGsym_eq_satAFG` | `bdd_enginet::FGp` computes the states all of whose infinite paths satisfy `F G p`: the complement of `EG_fair(true, {!p})` |
| `Deadends.engine_rejects_EF_true` | on a system with a reachable dead end, the engine fails on `EF true`, which it would otherwise prove although `sat` says it does not hold |
| `unwindSat_false_sound` | if `unwind`'s SAT instance for `compute_counterexample` is satisfiable with the transition constraints relaxed at the last timeframe, a genuine counterexample exists |
| `unwindSat_true_imp_false`, `unwindSat_iff_of_leftTotal` | the relaxation only weakens the instance, and makes no difference at all when the transition relation is left-total |
| `Unwind.fix_matters` | on the netlist of `regression/ebmc/BDD/transition_counterexample1.smv`, a counterexample exists, the relaxed instance finds it, and the instance before this change could not, solely because of the deadend at the end of the path |

## Module map

| File | Contents |
|---|---|
| `Basic/StateSets.lean` | `mini_bddt` as the set it denotes; `!`, `&`, `\|`, `is_false()`, `allOf` |
| `Basic/Cardinality.lean` | finiteness of the valuation space; the termination measure |
| `Basic/Lemmas.lean` | monotone/inflationary/deflationary functions; `if` lemmas |
| `Spec/TransitionSystem.lean` | pre-images, paths, `Reachable`, `Reach`, left-totality, dead ends |
| `Spec/CTL.lean` | CTL syntax and the semantics `sat` |
| `Spec/Verdict.lean` | verdicts, and `Holds` |
| `Spec/FG.lean` | fair `EG` and `A F G p` over infinite paths, the conjuncts of an `F G p` property (`FGItem`), and `HoldsFG` |
| `Spec/Netlist.lean` | the netlist, and the relation `designR` it is meant to denote |
| `Spec/EarlyQuantification.lean` | quantification over BDD variables, `monolithic`, `ScheduleOK` |
| `Impl/Fixedpoint.lean` | `bdd_model_checkert::fixedpoint` |
| `Impl/ModelChecker.lean` | `EX` … `AR` and `EG_fair` of `bdd_model_checkert` |
| `Impl/Engine.lean` | `bdd_enginet::CTL`, `check_CTL`, `check_AGp`, `is_AGp`, `needs_left_total`, `dead_ends`, `reject_dead_ends`, `check_property`; `FGp`, `FGp_conjunction`, `check_FGp_conjunction`, `check_states` |
| `Impl/Netlist.lean` | `netlistR`; the C++ `EX` and the `valid` set of `dead_ends`, as sets of states |
| `Impl/EX.lean` | `current_to_next`, `project_next`, `project_inputs`, `EX_monolithic` and `EX`, over BDD variables; the netlist that a `bdd_transition_relationt` denotes |
| `Impl/EarlyQuantification.lean` | `conjoin_and_quantify` |
| `Impl/Unwind.lean` | `unwind` (`src/trans-netlist/unwind_netlist.cpp`) as used by `compute_counterexample`: `unwindSat`, with the `lastTransition` option modelling `add_transition_constraints_at_last_timeframe` |
| `Proof/TransitionSystem.lean` | path constructions, reachability lemmas |
| `Proof/Fixedpoint.lean` | `lfpFrom`/`gfpFrom`/`gfpPost` compute least/greatest fixed points |
| `Proof/CTL.lean` | the duals of the path quantifiers |
| `Proof/ModelChecker.lean` | the fixed points are `Reach`, `EUntil`, `AUntil`, `satEG`; path semantics on a forward-closed set without dead ends; locality |
| `Proof/FairEG.lean` | `EG_fair` is `satEGfair`; `FGp` is `satAFG`. The path for the fixed point is built in an extended state space that carries the index of the fairness set being approached and the steps left |
| `Proof/FGEngine.lean` | correctness of `check_states`, `check_FGp_conjunction` and of the whole engine on `F G p` conjunctions |
| `Proof/Engine.lean` | correctness of `eval`, `check_CTL`, `check_AGp`, `reject_dead_ends` and of the whole engine |
| `Proof/Netlist.lean` | `EXcode` is the pre-image of `netlistR`; `netlistR` versus `designR`; the engine theorems for a netlist |
| `Proof/EX.lean` | the model of `EX` over BDD variables computes `EXcode` |
| `Proof/EarlyQuantification.lean` | correctness of `conjoin_and_quantify` |
| `Proof/Deadends.lean` | why the dead-end check is needed, and what maximal-path semantics would say |
| `Proof/Unwind.lean` | soundness of `unwindSat`; the `lastTransition` option only weakens it, and makes no difference under left-totality; the worked example behind `regression/ebmc/BDD/transition_counterexample1.desc` |
| `Axioms.lean` | not part of the library: prints the axiom dependencies of the theorems above, for CI |
