# Lean proof: correctness and termination of the BDD engine

A machine-checked model of the BDD engine — `src/ebmc/bdd_engine.cpp` and
`src/ebmc/bdd_model_checker.cpp` — with proofs that

* every loop in the engine terminates, and
* every verdict it reports is exactly the CTL path semantics of the property.

Audited against commit `c4ace91d`. Lean 4.36.0, **no external dependencies**
(Lean core only, so it builds offline; Mathlib is deliberately not used).

```bash
cd lean/bdd_engine && lake build      # a few seconds, must be warning-free
```

For the methodology, and for how CBMC idioms map onto Lean, see
[`doc/LEAN-FOR-CBMC.md`](../../doc/LEAN-FOR-CBMC.md).

---

## What this proof does and does not claim

**It is a proof about the algorithm, not about the C++.** There is no formal
semantics of C++ here. Each Lean module quotes the C++ it models in its
header, so the step from code to model is checkable by eye — but it is an
audit, not a mechanised refinement. If the C++ changes, the model does not
follow automatically.

**Proved:** termination of every loop; and that `bdd_enginet::CTL`,
`check_CTL` and `check_AGp` compute exactly what CTL says they should, given
the assumptions below.

**Not modelled at all** (and therefore not covered by any theorem here):

| Not modelled | Consequence |
|---|---|
| `make_netlist`, `build_BDDs`, `aig2bdd`, `instantiate_convert` | The model starts from the transition conjuncts, in-state constraint conjuncts, initial conjuncts and a labelling of the atomic propositions. Whether those faithfully represent the Verilog/SMV design is a separate question. |
| `property_supported`, `LTL_to_CTL`, `SVA_to_LTL` | The proof starts from a CTL formula. A property that is mistranslated into CTL before it reaches the engine is outside the statement. |
| `compute_counterexample` (SAT-based netlist unwinding) | The proof shows a counterexample of the requested length *exists*; it does not show that the SAT unwinding finds it. |
| unsupported properties and assumptions, `--show-bdds`, the `INCONCLUSIVE` downgrade of refuted properties under unsupported assumptions, liveness-to-safety | Control flow around the proved core. |

## Assumptions

Each assumption is either a property of the surrounding code that the proof
relies on, or a restriction on when the theorems apply.

* **M1 — BDD canonicity.** miniBDD is reduced and ordered, so two BDDs are
  structurally equal iff they denote the same set, and `is_false()` holds iff
  the set is empty. This is what lets `(image == x).is_true()` be modelled by
  Lean's `=` on `StateSet` (extensional via `funext`/`propext`). If the BDD
  package were not canonical, the convergence tests would be unsound and
  nothing below would hold.
* **M2 — Finite state space.** `Enumerated S`: a netlist has finitely many
  latches and inputs. Used only for the termination measures.
* **M3 — `support()` is complete.** The early-quantification schedule is
  correct only if a variable absent from `support(b)` really cannot influence
  `b` (`Indep` in `EarlyQuantification.lean`). `support()` must therefore
  visit every node — which is why its `visited` set is keyed on node numbers
  and not on variable indices.
* **M4 — The netlist and the atomic-proposition BDDs are faithful.** See the
  first row of the table above.
* **M5 — Property normalisation is faithful.** See the second row.
* **M6 — Counterexample extraction.** See the third row.
* **M7 — No dead ends (`LeftTotal R`).** `LeftTotal R` is
  `∀ s, ∃ s', R s s'`, i.e. seriality: every state has a successor. That is
  all the proofs use — nothing needs `R` to be connex, right-total or
  deterministic, which is why the predicate is not just called `Total`.
  Six operators need it, through the three lemmas that have to continue a
  path: `EF` and `AG` (via `reach_eq_satEF`), `EU` and `AR` (via
  `euntil_eq_satEU`), `AU` and `ER` (via `auntil_eq_satAU`). `EX`, `AX`, `EG`
  and `AF` need no assumption on `R`, and neither does the `check_AGp`
  reachability check.
  A netlist's own transition relation is serial, but `constraint_conjuncts` —
  which carries the netlist constraints and the supported `always p`
  assumptions — can make the effective relation partial.
  `Netlist.leftTotal_netlistR_iff` says exactly when, and `Deadends.lean` shows
  what then goes wrong: on a dead-end state the engine's `AF` reports that
  `AF false` *holds*. The engine still agrees there with the infinite-path
  semantics — which is why `AF` needs no hypothesis above — but the
  infinite-path semantics is itself vacuous once dead ends exist, so the
  verdict is wrong under the maximal-path semantics one actually wants.
  `Deadends.AFmax_eq_satAF` shows seriality is exactly the missing
  hypothesis.
* **M8 — Inputs.** A state is a valuation of the latches *and* the inputs;
  the current-state input variables that `EX` quantifies away are modelled by
  the `inputEq` relation of `NetlistSystem`.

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

| C++ | Lean | How termination is discharged |
|---|---|---|
| `bdd_model_checkert::fixedpoint`, inflationary callers (`EF`, `EU`, `AU`) | `lfpFrom` | measure `card x.compl`, checked by Lean |
| `bdd_model_checkert::fixedpoint`, deflationary caller (`EG`) | `gfpFrom` | measure `card x`, checked by Lean |
| the `while(true)` loop in `check_AGp` | `agpLoop` | measure `card states.compl`, checked by Lean |
| the `bdd_enginet::CTL` recursion | `eval` | structural on the formula |

The C++ `fixedpoint` is a `while(true)` whose termination depends on the
`tau` the caller passes; the two Lean functions make that obligation explicit
and discharge it. The required property is proved for each of the four
`tau`s: `tauEF_infl`, `tauEG_defl`, `tauEU_infl`, `tauAU_infl`.

## Correctness

| Theorem | Statement |
|---|---|
| `eval_eq_sat` | `bdd_enginet::CTL` returns exactly the set of states satisfying the formula, for all of CTL |
| `checkCTL_proved_iff` | `check_CTL` reports `proved` iff every constrained initial state satisfies the property |
| `checkAGp_proved_iff` | `check_AGp` reports `proved` iff no constrained initial state can reach a `!p` state |
| `checkAGp_cover_proved_iff` | for `property.is_exists_path()` (SVA `cover`, which `normalize_property` turns into `always !q`) the inverted verdict is correct |
| `agpLoop_refuted_sound` | if the loop exits at `iteration == k`, a witness reaches `!p` within `k-1` steps — so `compute_counterexample(property, iteration)` asks for the right number of timeframes |
| `agpLoop_saturated_sound` | soundness of `Property proved` with **no** assumption on the transition relation, i.e. `check_AGp` is dead-end robust |
| `EXcode_eq_pre` | the `EX` of `bdd_model_checker.cpp` — in-state constraints conjoined on both sides, next-state variables and current-state *input* variables quantified — is exactly the pre-image of the derived relation |
| `EarlyQuant.conjoinAndQuantify_eq` | early quantification equals the monolithic conjunction, i.e. `EX` and `EX_monolithic` agree |
| `AXsym_eq_preAll`, `satAF_eq`, `satAG_eq`, `satER_eq`, `satAR_eq` | the one-line duals in `bdd_model_checker.h` (`AF = !EG!`, `AG = !EF!`, `ER = !AU!!`, `AR = !EU!!`) really are the universal path quantifiers |
| `Deadends.engine_disagrees_with_maximal_paths` | with a dead end the engine's `AF` reports that `AF false` holds |

The reference semantics is the usual CTL path semantics (`CTL.lean`): `satEG`
is "there is an infinite path on which …", `satAU` is "on every infinite path
…", and so on. The fixed points are connected to it through inductive
characterisations (`Reach`, `EUntil`, `AUntil`), each proved equal both to
the fixed point and to the path semantics.

## Module map

| File | Models |
|---|---|
| `StateSets.lean` | `mini_bddt` as the set it denotes; `!`, `&`, `|`, `is_false()` |
| `Cardinality.lean` | finiteness of the valuation space; the termination measure |
| `Fixedpoint.lean` | `bdd_model_checkert::fixedpoint`; least/greatest fixed-point characterisation |
| `TransitionSystem.lean` | pre-images, paths, dead ends, reachability, the choice-based path construction |
| `CTL.lean` | CTL syntax (one constructor per case of `bdd_enginet::CTL`) and path semantics |
| `ModelChecker.lean` | `EX`, `EF`, `EG`, `EU`, `AU` and the derived `AX`, `AF`, `AG`, `ER`, `AR` |
| `Engine.lean` | `bdd_enginet::CTL`, `check_CTL`, `check_AGp`, the `is_exists_path` verdict flip, the n-ary `and`/`or` folds |
| `Netlist.lean` | what `build_BDDs` produces, and the relation the engine effectively checks |
| `EarlyQuantification.lean` | `conjoin_and_quantify` (Burch, Clarke, McMillan, Dill, Hwang early quantification) |
| `Deadends.lean` | necessity of the left-totality assumption M7 |
| `Axioms.lean` | not part of the library: prints the axiom dependencies of the theorems above, for CI |
