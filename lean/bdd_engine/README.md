# Lean proof: correctness and termination of the BDD engine

A machine-checked model of the BDD engine — `src/ebmc/bdd_engine.cpp` and
`src/ebmc/bdd_model_checker.cpp` — with proofs that

* every loop in the engine terminates, and
* every verdict it reports is correct: `proved` and `refuted` are exactly the
  CTL semantics of the property (or, for `F G p` and its conjunctions with CTL,
  the semantics on all infinite paths), and `FAILURE: dead-end state is reachable`
  is reported exactly when the property needs a left-total transition
  relation and a dead end is reachable,
* the inputs that are part of the state are kept by `EX`; only the
  nondeterministic choices (`is_choice`) are quantified, so without choices
  the CTL verdicts are those over the intended relation `designR`, and
* `F G p` is decided on the infinite paths of `designR`, also when `p`
  reads a choice (`EG_fair` with fairness conditions on the transitions,
  `EX(f, on_transition)`).

No assumption on the transition relation is needed, except M11 below for
relating `EG_fair` and `F G p` to `designR`.

For a top-level `AG p`, the proof also covers the counterexample: the trace
that `compute_counterexample` returns is a path of the design of exactly the
length the loop found, from an initial state to a state that violates `p`,
under the assumptions M9 and M10 (see [Counterexamples](#counterexamples)). A conjunction of `AG p`
properties is checked as `AG` of the conjunction, and gets the same
counterexample. Every other refuted property is reported without a
counterexample. For `F G p`, the proof also
shows that a lasso-shaped counterexample exists whenever the engine refutes
(over `netlistR`, M7); the engine does not compute it.

Audited against this commit (#2624 adds the dead-end check; #2637 adds the
`F G p` path: `FGp`, `FGp_conjunction`, `check_FGp_conjunction`,
`check_states` and `EG_fair`; #2772 makes `compute_counterexample` assert
the `always` assumptions and take the state predicate from `check_AGp`
(modelled, `Impl/Counterexample.lean`), and adds `AGp_conjunction_to_AGp`
(property normalisation, M5); #2763 adds `ID_xor`, `ID_xnor`,
`ID_nand`, `ID_nor`, `ID_if` and `ID_cond` to `bdd_enginet::CTL`, modelled
here by `xorN`, `xnorN`, `nandN`, `norN`, `iteF` and `condN` — none of
which need a new `Formula` constructor or a new case of `eval` — and also
moves where `bdd_enginet` converts atomic propositions, which stays
outside the model, same as `get_atomic_propositions` always was; the "not
modelled" table below now names it too; #2661 adds Boolean
`ID_notequal` to `bdd_enginet::CTL`, modelled by `neqF`, and rejects
properties whose atomic propositions contain a temporal operator or
cannot be converted with AND nodes only (`atomic_propositions_supported`,
`get_atomic_propositions`), which is control flow around the proved core
and not modelled; #2840 adds the `on_transition` argument of `EX` and the mode of
`EG_fair` for fairness conditions that depend on a choice, with the
precondition that `f` does not (`depends_on_choices`), modelled in
`Impl/Liveness.lean` and `Impl/EX.lean`; #2575 makes `unwind` no longer
assert the transition constraints in the last timeframe of the unwinding,
also for `compute_counterexample` (modelled by `Unwinds` in
`Impl/Counterexample.lean`); this commit, #2687, splits the inputs into
inputs of the state and nondeterministic choices: `EX` quantifies only the
choices (`is_choice`, `project_choices`), and `dead_ends` and
`EX_monolithic` project the choices only. From here on, whenever the C++
changes, update this pin to the commit that changed it, or note here that
only comments changed.

`Impl/Unwind.lean` and `Proof/Unwind.lean` compare the unwinding with the
one before #2575, which asserted the transition constraints in the last
timeframe as well (`lastTransition`), at the level of states
(`UnwindPath`, which agrees with `Unwinds` under M9,
`unwindPath_iff_unwinds`):
relaxing the transition constraints at the last timeframe only weakens the
SAT instance (`unwindSat_true_imp_false`), a satisfiable relaxed instance is
a counterexample of the netlist (`unwindSat_false_sound`), and, on the netlist of
`regression/ebmc/BDD/transition_counterexample1`, the relaxation is exactly
what is needed (`Unwind.fix_matters`).
The relaxation is sound for the design only if the transition constraints
of the netlist all refer to the next state (M4): with an in-state
constraint among them, it finds violations that the design does not have,
exactly those whose last state violates the constraint
(`unwindPath_moveToTrans_iff`, `Misplaced.in_state_matters`), which is why #2575 also moves the
additional definitions of nets into the in-state constraints.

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
| `make_netlist`, `build_BDDs`, `aig2bdd`, `instantiate_convert`, `get_atomic_propositions` | The model starts from the transition conjuncts, in-state constraint conjuncts, initial conjuncts and a labelling of the atomic propositions. Whether those faithfully represent the Verilog/SMV design, and how `get_atomic_propositions` computes the labelling without creating an AIG node the rest of the netlist has not already accounted for, are a separate question. |
| `property_supported`, `LTL_to_CTL`, `SVA_to_LTL`, `LTL_with_FG`, `AGp_conjunction_to_AGp` | The proof starts from a CTL formula, or from the list of conjuncts of an `F G p` property (`FGItem`). A property that is mistranslated into either before it reaches the engine is outside the statement. In particular `G F G p`, which `LTL_with_FG` replaces by `F G p`, is not modelled as such. |
| `compute_trans_trace`, `bmc_mapt`, the CNF encoding of `unwind`, the solver's `P_ERROR` outcome | `compute_counterexample` is modelled (`Impl/Counterexample.lean`) as a function of the satisfying assignments of the unwinding (M10). How the solver's model becomes the printed trace is not modelled. |
| unsupported properties and assumptions (including the rejection by `atomic_propositions_supported` and `get_atomic_propositions`), `--show-bdds`, the `INCONCLUSIVE` downgrade of refuted properties under unsupported assumptions, liveness-to-safety | Control flow around the proved core. |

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
  first row of the table above. Every theorem is about the system the
  netlist denotes (`designR`), so a netlist that differs from the design
  makes all of them true and useless. One part of M4 matters in
  particular for dead ends and counterexamples: **the transition
  constraints of the netlist are those of the design, and its in-state
  constraints are those of the design.** A transition constraint holds
  only in states with a successor. An in-state constraint of the design
  among the transition constraints of the netlist creates dead ends that
  the design does not have, and the relaxed unwinding of
  `compute_counterexample` finds violations in them, exactly in the models
  whose last state violates it (`unwindPath_moveToTrans_iff`,
  `Misplaced.in_state_matters`). Before #2575, `trans_to_netlist` put the
  additional definitions of a net, e.g. a second driver, among the
  transition constraints; it now puts them among the in-state
  constraints. `trans_to_netlist` decides by whether a conjunct mentions
  the next state, which is not the same: a conjunct of an SMV `TRANS`
  that only mentions the current state, e.g. `TRANS x`, is a transition
  constraint of the design, and the netlist makes it an in-state
  constraint (`convert_constraints`). The states that violate it are then
  not dead ends but absent, and `AG x` is proved although a violation is
  reachable. This part of M4 fails; the KNOWNBUG test is
  `regression/ebmc/BDD/trans_current_state1`.
* **M5 — Property normalisation is faithful.** See the second row.
* **M6 — Trace printing.** See the third row. The *content* of the trace
  is covered by M9 and M10.
* **M7 — Inputs and choices.** A state is a valuation of the latches *and*
  the inputs. Some inputs are nondeterministic choices
  (`variable_pairt::is_choice`: the inputs that the netlist conversion
  introduces, `NONDET` variables, SMV `IVAR`s that `INIT` does not read;
  one that `INIT` reads is a latch). The choices depend on the property:
  `bdd_enginet` checks the properties in groups that read the same
  choices, each with a relation in which the choices it reads are inputs
  of the state (`is_choice` cleared, `choices_read`), and the model here
  is the engine for one such relation. `choiceEq` relates states
  that differ in their choices only, `inputEq` those that differ in their
  inputs only. `EX` quantifies the current-state copies of the choices, so
  in `netlistR` (`Impl/Netlist.lean`) the successors of a state are those
  of *some* value of its choices, while atomic propositions still read the
  choices of the state itself; the inputs that are not choices are part of
  the state. The proof shows that the engine computes CTL over exactly this
  relation. `designR` (`Spec/Netlist.lean`) is the relation in which every
  input, choices included, determines the successors;
  `netlistR_iff_designR` states the difference, and without choices the
  two are equal (`netlistR_eq_designR`, `netlist_engine_proved_iff_designR`).
  So `AG (a -> AX b)` on `VAR a; next(b) := a` is proved
  (`axInputState_AX`, the CORE test `regression/ebmc/BDD/AX_input1`), and
  so is `AF !(i & !x)` on `VAR i; VAR x; next(x) := i`
  (`regression/ebmc/BDD/AF_input1`). A choice that the property does not
  read is quantified, as NuSMV does for an `IVAR`: `EX some_var` on
  `IVAR some_input; next(some_var) := some_input` holds
  (`regression/ebmc/BDD/EX_input1`), while with `VAR some_input` it does
  not (`EX_input2`). A choice that the property reads is part of the state
  for it, so `G F (!en | d)` on `IVAR en; next(d) := en` is proved
  (`regression/ebmc/BDD/GF_ivar1`), as by NuSMV. If the engine quantified
  a choice that the property reads, it would, e.g., refute
  `AG (a -> AX b)` on `IVAR a; next(b) := a`, which holds over `designR`
  (`designR_ne_netlistR`). `EG_fair`, and hence `F G p`, follows
  `designR` also for choices: when a fairness condition depends on a
  choice, `EG_fair` evaluates it on the transitions of the path
  (`G_i = EX(Z, {fair_i})`), and its result is the
  choice projection of the fair `EG` of `designR` (`EGfairCode_trans`,
  `EGfairCode_eq_projChoices`); on `regression/smv/LTL/smv_ltlspec_FG2`
  and `regression/ebmc/BDD/FG_input1`/`FG_input2` (conditions on an
  `IVAR`) the engine agrees with `designR`.
* **M8 — BDD variables.** The theorems about `EX` at the level of BDD
  variables (`Proof/EX.lean`) assume what `allocate_vars` and `build_BDDs`
  establish: every variable pair consists of two distinct fresh variables
  (`WF`), and the argument of `EX` and the constraint conjuncts depend on
  current-state variables only (`CurOnly`). For `EX` with early
  quantification, they also assume `LastUseOK`: the `quantify_after` vector
  that `last_use` computes quantifies each variable after its last
  occurrence, and only omits variables that occur in no conjunct. This
  follows from M3 and a correct `last_use`, neither of which is proved.

* **M9 — Shape of the unwinding** (`UnwindingFaithful`,
  `Impl/Counterexample.lean`). Used only for the counterexample. The inputs
  equivalence `inputEq` is an equivalence relation that `choiceEq` refines
  (the choices are inputs); `trans s s'` does not
  depend on the inputs of `s'` (the transition conjuncts are `next_l == f_l(s)`
  for the latches `l`, and constraints that refer to the next state, see
  M4); the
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
* **M11 — Choices in `EG_fair`.** The theorems that relate `EG_fair` and
  `FGp` to `designR` assume that `choiceEq` is an equivalence
  (`ChoiceEquiv`) and that the transition relation does not constrain the
  choices of the successor state (`NextChoiceFree`, `Spec/Liveness.lean`):
  the choices of a state are those of its own outgoing transition. They
  hold for the netlist of a transition relation if no transition conjunct
  depends on the next-state variable of a choice, i.e. no `TRANS` refers
  to `next(i)` for an `IVAR i` (`BddEX.toNetlist_choiceEquiv`,
  `BddEX.toNetlist_nextChoiceFree`). The verdicts (`FGcode_holds_iff`,
  `netlist_engineFGnet_proved_iff`) also need the constrained initial
  states to be closed under changing the choices (`ChoiceClosed`), which
  holds if no initial-state conjunct reads a choice
  (`BddEX.toNetlist_choiceClosed`). `EG_fair` requires (`PRECONDITION`)
  that `f` does not depend on a choice; the theorems take this as
  `ChoiceInv N f`. `depends_on_choices` is "not choice-invariant" by M1
  and M3 (`BddEX.toNetlist_choiceInv_iff`). Without M11, the mode for
  choice-free fairness conditions is still exactly the fair `EG` of
  `netlistR` (`EGfairCode_choiceFree`).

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
| `F G p` on all paths, via fair `EG` (`FGp`, `EG_fair`) | yes, on every state: a state without an infinite path satisfies it vacuously | `FGsym_eq_satAFG`, `FGcode_holds_iff` |
| `EF`, `AG`, `EU`, `AR`, `AU`, `ER` (anywhere in the formula) | only on states that cannot reach a dead end | `eval_iff_sat_on`, `Deadends.not_sat_EF_true` |
| top-level `AG p`, `p` without temporal operators (`check_AGp`) | yes, as finite reachability | `checkAGp_proved_iff` |

`needs_left_total` is the C++ version of this table, and `reject_dead_ends`
asks whether a state of `dead_ends` — the states, with their inputs, that
satisfy the constraints for some value of the choices but have no successor
— is reachable from a constrained initial state. `deadEnds_netlist` shows
that `dead_ends` is the set of dead ends of `netlistR`,
`deadEndReachableCode_iff` and `netlist_engine_failure_iff` that the test is
exact, and `leftTotalOn_reachable` that, if it fails, the reachable states are forward closed and have no dead
end, which is all `eval_iff_sat_on` needs. The generic theorems of
`Proof/Engine.lean` are stated for any set `dead` with `DeadComplete`;
`deadEndsCode R valid`, the dead ends of `R` themselves, is one
(`deadComplete_deadEndsCode`), and so is `dead_ends` on a netlist
(`deadComplete_deadEndsNetCode`). An earlier `dead_ends` quantified all
inputs, `valid & !project_inputs(EX(true))`, and missed a dead end caused
by an input that is part of the state; `Deadends.stateInput_deadEnd` keeps
that case (`regression/ebmc/BDD/deadend_input1`) as a regression lemma.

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
  values of the choices (`reach_in_constraint`), so the two agree unless
  the initial-state predicate reads a choice.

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
state predicate `p` and the loop's `iteration`. A conjunction
`AG p_1 & ... & AG p_n` gets there too, as `AG (p_1 & ... & p_n)`
(`AGp_conjunction_to_AGp`, part of the property normalisation, M5).
`check_CTL` and `check_FGp_conjunction` end in `check_states`, which sets the
verdict and computes nothing else.

**What the C++ guarantees for a top-level `AG p` that is refuted** (or a
`cover` that is proved, which is the same loop with the verdict flipped):

* `iteration` is the least `k` for which an initial state reaches
  `!p & constraints` in `k - 1` steps of `netlistR`
  (`agpLoop_refuted_min`, `agpLoop_refuted_path`), so `k` is neither too small
  nor too large.
* Every trace that `compute_counterexample` returns has exactly `k` states, the
  failing state is the last one, and it is a path of the design (`designR`,
  `isCexAG_designR`) from an initial state (`computeCex_sound`,
  `cex_of_unwinding_sound`). Unlike the fixed point, the trace is over the
  design with its own inputs, not over `netlistR` with its quantification of
  the choices (M7), so M7 does not enter into the trace.
* `compute_counterexample` returns a trace (`computeCex_trace_of_refuted`,
  `check_AGp_counterexample`). The last state need not have a successor for
  the transition constraints of the netlist: since #2575 the unwinding does
  not assert them in the last timeframe (`transition_counterexample1_sat`,
  `regression/ebmc/BDD/transition_counterexample1`).

**What it does not guarantee** (a finding, with a reproducer):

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

Before #2575, `unwind` also asserted `netlist.transition` in the last
timeframe. If the state that violates `p` had no successor for the `TRANS`
constraints, the unwinding was unsatisfiable, and `compute_counterexample`
threw "SAT solver says UNSAT!" although the property is refuted
(`Unwind.fix_matters`).

`compute_counterexample` does not check that the trace satisfies the assumptions
or the property: it trusts the unwinding. The unwinding asserts the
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
  conjuncts. It is a lasso of `netlistR N` (M7), as are all results about the
  fixed points: the choices of a state are quantified away, so it need not be a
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
| `bdd_model_checkert::fixedpoint`, inflationary callers (`EF`, `EU`, `AU`) | `lfpFrom` | measure `card x.compl`, checked by Lean |
| `bdd_model_checkert::fixedpoint`, deflationary caller (`EG`) | `gfpFrom` | measure `card x`, checked by Lean |
| `bdd_model_checkert::fixedpoint`, caller `EG_fair` (both modes) | `gfpPost` | measure `card x`, checked by Lean; the loop recurses only while `τ x ⊆ x`, which `gfpPost_isFixed` shows for the starting point and `Monotone τ` |
| the `while(true)` loop in `check_AGp` | `agpLoop` | measure `card states.compl`, checked by Lean |
| the `bdd_enginet::CTL` recursion | `eval` | structural on the formula |

The C++ `fixedpoint` is a `while(true)` whose termination depends on the
`tau` the caller passes; `lfpFrom`, `gfpFrom` and `gfpPost` make that
obligation explicit and discharge it. `lfpFrom`/`gfpFrom` need the required
property for each of the four `tau`s: `tauEF_infl`, `tauEG_defl`,
`tauEU_infl`, `tauAU_infl`; `gfpPost` instead needs `Monotone τ`
(`tauEGfair_mono`, `tauEGfairTrans_mono`) and `τ f ⊆ f` for its starting
point `f` (`tauEGfair_subset`, `tauEGfairTrans_subset`).

## Correctness

The headline theorems, all in `Proof/`, are about `netlistR`
(`Impl/Netlist.lean`), the relation the engine actually checks; see **M7**
above for how that differs from `designR` when an atomic proposition reads
a choice (without choices the two are equal).  The theorems about `EG_fair`
and `F G p` with conditions on choices (`EGfairCode_*`, `FGcode_*`,
`netlist_engineFGnet_*`) are about `designR`, given M11.

| Theorem | Statement |
|---|---|
| `netlist_engine_proved_iff`, `netlist_engine_refuted_iff` | for a netlist and a property that is not a top-level `AG p`: unless the engine fails, it reports `proved` iff every constrained initial state satisfies the property, and `refuted` iff not |
| `netlist_engine_proved_iff_designR` | …and without choices, over `designR`, the relation in which the inputs are part of the state |
| `netlist_engine_failure_iff` | the engine reports `failure` exactly when the property needs left-totality and a dead end is reachable |
| `engine_failure_iff` | generically, for the set `dead` that `dead_ends` returns: `failure` iff the property needs left-totality and a state of `dead` is reachable |
| `engine_AGp_proved_iff`, `engine_AGp_cover_proved_iff` | a top-level `AG p` never fails, and is decided by finite reachability, with the verdict flipped for `cover` |
| `eval_iff_sat_on` | `bdd_enginet::CTL` computes `sat` on every forward-closed set without dead ends |
| `eval_eq_sat_of_needsRec` | …and everywhere, for formulas without `EF`, `AG`, `EU`, `AU`, `ER`, `AR` |
| `deadEndReachableCode_iff`, `deadEndReachable_iff_of` | the test of `reject_dead_ends` decides whether a state of `dead` is reachable, which is a reachable dead end if `dead` is sound and complete |
| `deadEnds_netlist`, `deadSound_deadEndsNetCode`, `deadComplete_deadEndsNetCode` | `dead_ends`, `valid & !EX(true)` with `valid = project_choices(constraints)`, is the set of dead ends of `netlistR`, and contains every reachable one |
| `Deadends.stateInput_deadEnd` | regression (`VAR i; TRANS !i`): the earlier `valid & !project_inputs(EX(true))` missed the reachable dead end `i = true`, so the engine proved `EF true`, which does not hold; the current `dead_ends` makes the engine report `failure` |
| `agpLoop_refuted_sound` | if the `check_AGp` loop exits at `iteration == k`, a witness reaches the target within `k-1` steps |
| `agpLoop_refuted_min`, `agpLoop_refuted_path` | …and in no fewer: there is a path of `netlistR` of exactly `k-1` steps from an initial state to the target, so `compute_counterexample(property, iteration)` asks for exactly the right number of timeframes |
| `unwinds_of_netlistR_path`, `unwinding_sat_of_refuted` | a path of `netlistR` gives a model of the SAT unwinding with `k` timeframes (the unwinding picks the input values that the transition needs); the violating state needs no `TRANS` successor |
| `cex_of_unwinding_sound`, `computeCex_sound` | every model of the unwinding in which `p` fails is a counterexample (`IsCexAG`) of exactly `k-1` steps on the design: from an initial state, constraints in every state, `trans` between consecutive states, last state violates `p` (M9, M10) |
| `computeCex_trace_of_refuted`, `check_AGp_counterexample` | `check_AGp` followed by `compute_counterexample` returns a trace, which is such a counterexample |
| `transition_counterexample1_sat` | the unwinding is satisfiable when the last state of the counterexample is a `TRANS` dead end |
| `BddEX.EX_eq_EXcode`, `BddEX.EX_eq_pre` | the `EX` of `bdd_model_checker.cpp`, modelled over BDD variables — in-state constraints conjoined on both sides, `current_to_next`, next-state variables and current-state variables of the *choices* quantified with early quantification — computes exactly the pre-image of `netlistR`, given M8 |
| `EXcode_eq_pre` | the same, for the reading of `EX` as a set of states (`EXcode`) |
| `BddEX.EXmonolithic_eq_EXcode`, `BddEX.EXmonolithic_eq_pre`, `BddEX.EX_eq_EXmonolithic` | `EX_monolithic`, which quantifies the same variables after a monolithic conjunction, computes `EXcode` too, so it agrees with `EX` given `LastUseOK` |
| `netlistR_iff_designR`, `netlistR_eq_designR`, `designR_ne_netlistR`, `axInputState_AX` | how the relation the engine checks relates to `designR`: equal without choices, different for an `IVAR` (M7) |
| `EarlyQuant.conjoinAndQuantify_eq`, `BddEX.conjoinAndQuantify_exConjuncts` | early quantification equals the monolithic conjunction for a schedule with `ScheduleOK`, given `LastUseOK`. Not proved: that `last_use` yields such a schedule |
| `eval_andN`, `eval_orN` | `bdd_enginet::CTL` on an `ID_and` or `ID_or` with any number of operands is the fold of its operands into `mgr.True()` or `mgr.False()` |
| `eval_xorN`, `eval_xnorN`, `eval_nandN`, `eval_norN` | the same for `ID_xor`, `ID_xnor`, `ID_nand`, `ID_nor` |
| `eval_neqF` | `bdd_enginet::CTL` on an `ID_notequal` with Boolean operands is the symmetric difference (`StateSet.xor`) of its operands |
| `eval_iteF`, `eval_condN` | `bdd_enginet::CTL` on an `ID_if` is the usual if-then-else; on an `ID_cond`, the chain of condition/value pairs read from the first to the last, falling through to the final operand |
| `satAF_eq`, `satAG_eq`, `satER_eq`, `satAR_eq`, `AXsym_eq_preAll` | the one-line duals in `bdd_model_checker.h` (`AX = !EX!`, `AF = !EG!`, `AG = !EF!`, `ER = !AU!!`, `AR = !EU!!`) |
| `netlist_engineFG_proved_iff`, `netlist_engineFG_refuted_iff` | the same for `F G p` and for conjunctions of `F G p` with CTL (`check_FGp_conjunction`), when no `F G p` operand reads a choice: unless the engine fails, `proved` iff every constrained initial state satisfies every conjunct. The `F G p` conjuncts never make the engine fail (`engineFG_ne_failure_of_fg`); a CTL conjunct can, exactly as for `engine_failure_iff` (`engineFG_failure_iff`) |
| `EGfairsym_eq_satEGfair` | `bdd_model_checkert::EG_fair`, the Emerson-Lei fixed point `Z = f & AND_i EX E[f U (Z & fair_i)]`, is the set of states with an infinite path in `f` on which every `fair_i` holds infinitely often; no assumption on the transition relation |
| `FGsym_eq_satAFG` | `bdd_enginet::FGp` computes the states all of whose infinite paths satisfy `F G p`: the complement of `EG_fair(true, {!p})` |
| `exists_repeat` | finite pigeonhole for `Enumerated`: among `g 0 … g |S|` two are equal |
| `lassoPath_isPath`, `lassoPath_infinitely_often`, `not_satAFG_of_lasso` | a lasso (`IsLassoFG`) denotes an infinite path with `!p` infinitely often, so it refutes `A F G p` |
| `lasso_of_not_satAFG` | if `A F G p` fails at `s`, there is a lasso from `s` (finite pigeonhole on the first `|S|+1` positions with `!p`) |
| `engineFG_refuted_lasso`, `netlist_engineFG_refuted_lasso` | if the engine refutes a conjunction of `F G p` properties, a constrained initial state has a lasso for one of them, over `netlistR` (M7). Existence only: the C++ computes no counterexample for `F G p` |
| `EXonCode_nil`, `fairInto_eq_EXonCode`, `BddEX.EXon_eq_projChoices` | `EX(f, on_transition)` — `EX` with the conditions added as conjuncts after the transition conjuncts — is the choice projection of the pre-image of `designR` restricted to the transitions that satisfy the conditions (given M8 and `LastUseOK` for the conjuncts, for the model over BDD variables) |
| `EGfairCode_choiceFree` | when no fairness condition depends on a choice, `EG_fair` is the unchanged `EGfairsym (netlistR N)`; no assumption |
| `gfpPost_tauEGfairTrans`, `EGfairCode_trans` | when some fairness condition depends on a choice, the transition-based Emerson-Lei fixed point `Z = f & AND_i E[f U (Z & G_i)]`, `G_i = EX(Z, {fair_i})`, is `semTrans`: the states of `f` some choice-variant of which starts an infinite `designR` path inside `f` on which every `fair_i` holds infinitely often (M11). The proof keeps closure under changing the choices along the iteration (`gfpPost_inv`, `choiceClosed_tauEGfairTrans`) |
| `satEGfair_netlistR_eq` | for choice-invariant `f` and fairness sets, the fair `EG` of `netlistR` is the choice projection of that of `designR` (M11) |
| `EGfairCode_eq_projChoices` | in both modes, for `f` that does not depend on a choice, `EG_fair` is the choice projection of the fair `EG` of `designR` (M11) |
| `FGcode_eq`, `FGcode_holds_iff` | `FGp` is the complement of that projection, and `F G p` holds in every state of a `ChoiceClosed` set `I` according to `FGp` iff every infinite `designR` path from `I` satisfies `F G p`, also for `p` that reads a choice (M11) |
| `FGcode_eq_FGsym` | for `p` that does not read a choice, `FGp` is the old `FGsym (netlistR N)`, so `engineFG` and the theorems above about it model `check_FGp_conjunction` when no `F G p` operand reads a choice; no assumption |
| `netlist_engineFGnet_proved_iff`, `netlist_engineFGnet_refuted_iff` | the whole engine on an `F G p` conjunction of a netlist, with `FGp` as the C++ computes it (`engineFGnet`): unless it fails, `proved` iff every constrained initial state satisfies every conjunct, the `F G p` conjuncts over `designR` and the CTL conjuncts over `netlistR` (`HoldsFGdesign`; M11, `ChoiceClosed`) |
| `Deadends.engine_rejects_EF_true` | on a system with a reachable dead end, the engine fails on `EF true`, which it would otherwise prove although `sat` says it does not hold |
| `unwindSat_false_sound` | if `unwind`'s SAT instance for `compute_counterexample` is satisfiable with the transition constraints relaxed at the last timeframe, a genuine counterexample exists |
| `unwindSat_true_imp_false`, `unwindSat_iff_of_leftTotal` | the relaxation only weakens the instance, and makes no difference at all when the transition relation is left-total |
| `Unwind.fix_matters` | on the netlist of `regression/ebmc/BDD/transition_counterexample1.smv`, a counterexample exists, the relaxed instance finds it, and the instance before this change could not, solely because of the deadend at the end of the path |
| `unwindPath_iff_unwinds` | under M9, a model of `Unwinds` with `n + 1` timeframes whose last frame is in the target is exactly an `UnwindPath` without `lastTransition`, so the theorems about `unwindSat` are about the CNF of `computeCex` |
| `unwindPath_moveToTrans_iff`, `unwindSat_moveToTrans_true_last` | if an in-state constraint `c` of the design is among the transition constraints of the netlist, a model of the relaxed instance is a model for the design iff its last state satisfies `c`; the instance with `lastTransition` enforces `c` in the last state (M4) |
| `Misplaced.in_state_matters`, `Misplaced.spurious_last`, `Misplaced.old_unsat` | on a net with two drivers (`regression/verilog-rtl/primitive_gates/nand4.sv`, one bit), the design has no counterexample, the relaxed instance finds one when the second driver is a transition constraint, and none when it is an in-state constraint; every model of the former violates `c` in its last state; with `lastTransition`, the instance has no model ("SAT solver says UNSAT!") |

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
| `Spec/Netlist.lean` | the netlist with `inputEq` and `choiceEq`, and the relation `designR` in which all inputs are part of the state |
| `Spec/Counterexample.lean` | finite paths, and what a counterexample to `AG p` is (`IsCexAG`) |
| `Spec/Lasso.lean` | what a lasso counterexample to `F G p` is (`IsLassoFG`), and the infinite path it denotes (`lassoPath`) |
| `Spec/Liveness.lean` | `ChoiceEquiv`, `NextChoiceFree` (M11), `ChoiceInv`, `projChoices`, `ChoiceClosed`; `HoldsFGdesign`, `F G p` conjunctions with `F G p` over `designR` |
| `Spec/EarlyQuantification.lean` | quantification over BDD variables, `monolithic`, `ScheduleOK` |
| `Impl/Fixedpoint.lean` | `bdd_model_checkert::fixedpoint` |
| `Impl/ModelChecker.lean` | `EX` … `AR` and `EG_fair` of `bdd_model_checkert` |
| `Impl/Engine.lean` | `bdd_enginet::CTL`, `check_CTL`, `check_AGp`, `is_AGp`, `needs_left_total`, `dead_ends`, `reject_dead_ends`, `check_property`; `FGp`, `FGp_conjunction`, `check_FGp_conjunction`, `check_states` |
| `Impl/Netlist.lean` | `netlistR`; the C++ `EX`, `EX_monolithic` and `dead_ends` (with its `valid` set), as sets of states |
| `Impl/EX.lean` | `current_to_next`, `project_next`, `project_inputs`, `project_choices`, `EX_monolithic`, `EX` and `EX` with `on_transition` (`EXon`), over BDD variables; the netlist that a `bdd_transition_relationt` denotes |
| `Impl/Liveness.lean` | `EX(f, on_transition)` (`EXonCode`) and `depends_on_choices` as sets of states; `EG_fair` with its two modes (`EGfairCode`, `tauEGfairTrans`); `FGp` (`FGcode`); `check_FGp_conjunction` on a netlist (`engineFGnet`) |
| `Impl/EarlyQuantification.lean` | `conjoin_and_quantify` |
| `Impl/Counterexample.lean` | `compute_counterexample`: the CNF of `unwind` as `Unwinds`, the clause as `FailsIn`, the result `computeCex`; the assumption `UnwindingFaithful` |
| `Impl/Unwind.lean` | `unwind` (`src/trans-netlist/unwind_netlist.cpp`) as used by `compute_counterexample`, at the level of states: `UnwindPath` and `unwindSat`, with `lastTransition` selecting the unwinding before #2575, which asserted the transition constraints in the last timeframe as well |
| `Proof/TransitionSystem.lean` | path constructions, reachability lemmas |
| `Proof/Fixedpoint.lean` | `lfpFrom`/`gfpFrom`/`gfpPost` compute least/greatest fixed points; `gfpPost_inv`, an invariant of the loop |
| `Proof/CTL.lean` | the duals of the path quantifiers |
| `Proof/ModelChecker.lean` | the fixed points are `Reach`, `EUntil`, `AUntil`, `satEG`; path semantics on a forward-closed set without dead ends; locality |
| `Proof/FairEG.lean` | `EG_fair` is `satEGfair`; `FGp` is `satAFG`. The path for the fixed point is built in an extended state space that carries the index of the fairness set being approached and the steps left |
| `Proof/FGEngine.lean` | correctness of `check_states`, `check_FGp_conjunction` and of the whole engine on `F G p` conjunctions |
| `Proof/Engine.lean` | correctness of `eval`, `check_CTL`, `check_AGp`, `reject_dead_ends` and of the whole engine, for any `DeadComplete` result of `dead_ends` |
| `Proof/Netlist.lean` | `EXcode` is the pre-image of `netlistR`; `netlistR` versus `designR`; `dead_ends`; the engine theorems for a netlist |
| `Proof/EX.lean` | the model of `EX` over BDD variables and `EX_monolithic` compute `EXcode`, that of `EX` with `on_transition` the choice projection of the pre-image of `designR` restricted to the transitions that satisfy the conditions |
| `Proof/Liveness.lean` | `EG_fair` with fairness conditions on choices, `FGp` and `check_FGp_conjunction` over `designR`; M11 and `ChoiceClosed` for the netlist of a transition relation |
| `Proof/EarlyQuantification.lean` | correctness of `conjoin_and_quantify` |
| `Proof/Counterexample.lean` | the loop of `check_AGp` finds the shortest path; the unwinding is satisfiable and every model is a counterexample; the dead-end example `transition_counterexample1` |
| `Proof/Lasso.lean` | finite pigeonhole; a lasso is an infinite path with `!p` infinitely often; a refuted `A F G p` has a lasso; the engine refuting `F G p` gives a lasso |
| `Proof/Deadends.lean` | why the dead-end check is needed, what maximal-path semantics would say, and a dead end that an earlier `dead_ends` missed |
| `Proof/Unwind.lean` | `UnwindPath` agrees with `Unwinds`; soundness of `unwindSat`; dropping `lastTransition` only weakens it, and makes no difference under left-totality; the worked example behind `regression/ebmc/BDD/transition_counterexample1.desc`; what a current-state constraint among the transition constraints does (M4) |
| `Axioms.lean` | not part of the library: prints the axiom dependencies of the theorems above, for CI |
