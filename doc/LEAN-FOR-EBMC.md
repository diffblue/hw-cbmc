# Checking CBMC-style C++ with Lean

Notes on using Lean 4 to verify the algorithms implemented in this
repository. Written against the CBMC idiom (`irept`/`exprt`, `literalt`/`bvt`,
`PRECONDITION`, `std::unique_ptr` members, mutable solver state), and
applicable to any engine under `src/`.

A finished, machine-checked instance of technique (A) below lives in
[`lean/bdd_engine`](../lean/bdd_engine): the BDD engine
(`src/ebmc/bdd_engine.cpp` and `src/ebmc/bdd_model_checker.cpp`). Section 7
says what it proves, section 8 collects the Lean mechanics it ran into.

---

## 1. Division of labour: what Lean is for

There is no usable formal semantics of C++ in Lean 4 today, so Lean never
talks about the C++ directly. Use it for the part that needs unbounded
reasoning, and use other tools for the rest.

| Question | Tool | Why |
|---|---|---|
| Is the algorithm sound for all inputs and all bounds? | **Lean** | Unbounded induction over frames/traces; nothing else here does it. |
| Does the algorithm terminate? | **Lean** | Needs a measure argument. |
| Does the implementation match the algorithm? | **Lean model + line-cited audit + trace replay (§3)** | Not mechanisable end to end; see below. |
| UB, overflow, out-of-bounds, iterator invalidation | **CBMC on itself**, `-fsanitize=address,undefined`, assertions | Lean models values, not memory. |
| Is the SAT solver correct? | DRAT/LRAT proof checking, differential solvers | Out of Lean's reach at useful cost. |
| Is the netlist encoding faithful to the Verilog? | separate effort | A different, larger problem. |

Corollary: Lean findings are always of the form "the algorithm you *say* you
implement is sound, and here is the audited mapping from your code to it".
The mapping is the weak link, so §3 and §5 exist to make it checkable rather
than asserted.

---

## 2. Three techniques, increasing cost

**(A) Spec-and-audit.** Hand-write the abstract algorithm in Lean, prove it,
then audit the C++ against it in a table with pinned line citations. Cheap,
catches design-level bugs, misses implementation-level ones. This is the
baseline and should always be done first.

**(B) Executable mirror model + trace replay.** Write the Lean model so it
also *runs*, instrument the C++ to log every decision, and replay the log
through the Lean model. Disagreement is a bug in one of the two. This is the
highest value-per-hour technique for this kind of code and the one most
people skip. See §3.

**(C) Transliteration.** Mirror the C++ control flow statement-by-statement in
Lean (`StateM` over a record that has the same fields as the class) and prove
properties of that. Makes the audit table nearly mechanical because the
structures line up, but the proofs get uglier — you inherit the loop shapes
and the mutable state. Reserve it for the two or three functions where the
subtlety actually lives, and keep the rest abstract.

Recommended combination: **A for the whole engine, C for the subtle
functions, B as the continuous check that A and C still describe the shipped
code.**

---

## 3. Trace replay: the practical equivalence check

Instead of proving `C++ ≡ Lean`, make the two agree observably on every run.

**Instrument the C++** behind a flag (e.g. `--engine-trace <file>`) that logs
one record per externally visible step, in order. For a SAT-based unbounded
engine that is roughly:

```
Q      level kind assumptions...   -> R sat|unsat (model... | core...)
CLAUSE level lit...                (clause added, after subsumption)
DROP   level lit...                (clause removed as subsumed)
PUSH   from to lit...              (clause moved up a frame)
OBL    push|pop level depth lit... (obligation queue traffic)
FRAME  k                           (new frame)
VERDICT proved | refuted n
```

**Run the Lean model over the log.** The logged solver answers *are* the
oracle: the model's oracle operation reads the next `Q`/`R` record instead of
calling a solver. Then check, step by step:

* every oracle query the model wants matches the next logged query (same
  level, same assumption multiset after canonicalisation);
* every clause the model adds matches the logged `CLAUSE`, as a canonical
  sorted literal list;
* the data structures agree after each step, compared as sets;
* the verdicts agree, including the counterexample length.

This converts an unprovable equivalence claim into a falsifiable one, and it
is how you find the "the code does one more thing than the model" class of
difference. Three properties make it worth the instrumentation cost:

* it runs on a real benchmark corpus (e.g. HWMCC AIGs), so coverage is far
  beyond hand-written tests;
* a disagreement is self-localising: the first differing record names the
  function;
* it keeps working after the C++ changes, unlike a line-cited table.

Shrink a disagreement by replaying the prefix of the log and dumping both
states, then cut the input design down (fewer latches) until the log is a few
hundred records.

Do **not** link the C++ into Lean via `@[extern]` for this. It is possible
(the Lean FFI wants `extern "C"` shims) but you would be marshalling `bvt`s
and solver handles across the boundary for no extra information over a log
file.

---

## 4. Architecture of the Lean side

Keep three layers and a bridge, so that readability, provability and
executability do not fight each other:

```lean
/-- One step of the algorithm, as a relation. Proofs live here. -/
inductive Step : Config → Config → Prop

/-- The same algorithm, executable, for trace replay. `partial` on purpose. -/
partial def run (log : TraceReader) : Config → Config

/-- Bridge: every executable step is a legal abstract step. -/
theorem run_step_sound : run_step log c = some c' → Step c c'
```

Rules of thumb:

* **Never `partial def` in the proved core.** `partial` silently gives you an
  opaque constant, and the soundness theorem becomes a statement about
  nothing. An unbounded loop becomes a `Step` relation plus a separate
  measure theorem — or, when a measure is available, a well-founded
  definition (§5); only a replay driver should be `partial`.
* **Mutable members become an explicit state record.** A field written by one
  method and read later by another must be a field of the Lean configuration,
  not a function result — otherwise the model quietly fixes an aliasing bug
  the C++ may still have.
* **Model solver queries as specifications, not as `Bool` functions.** An
  oracle that returns `unsat` must *deliver evidence*; an oracle that returns
  `sat` must deliver a witness state. If the oracle is an opaque `Bool`, the
  soundness theorem degenerates.
* **Specification, implementation and proofs in separate modules.** Put
  what is claimed (semantics, invariants, what a verdict means) in modules
  that model no code, the models of the C++ in modules that quote the code
  they model, and the theorems in a third set. A reviewer can then check that
  the specification says what one wants, and that the models are faithful
  readings of the C++, without reading a single proof.
  [`lean/bdd_engine`](../lean/bdd_engine) uses `Spec/`, `Impl/` and `Proof/`
  directories. The only proof obligations that cannot leave the
  implementation modules are the ones Lean requires with a definition, such
  as `decreasing_by`.
* **Safety properties are finite reachability.** In ebmc, a safety
  property (`AG p`, `G p`, an invariant) is refuted iff a violation is
  reachable along a finite path that satisfies the constraints and
  assumptions; the path need not extend to an infinite one (see
  `AGENTS.md`). Write the specification of a safety verdict that way. An
  infinite-path specification is weaker when dead ends are reachable: it
  accepts `PROVED` for a property with a reachable violation in a dead end.
* **Statements readable without the proofs.** Abbreviations like
  `abbrev StateSet S := S → Prop` and named invariants do more for a human
  reader than any amount of proof tidying.
* **Decidability where it is free.** `Cube`/`Clause` as `List Lit` with
  `DecidableEq` gives `#guard` sanity checks and exhaustive small-model
  testing without extra libraries.

---

## 5. Mapping the CBMC idiom, with the traps

| C++ | Lean | Trap to encode or to check |
|---|---|---|
| `literalt` | `structure Lit where v : Nat; neg : Bool` | **Constants are a reserved variable number.** `literal.h`: `const_var_no() = 0x7FFFFFFF`, and `is_true()` means *constant and sign set* — `true` is the **negative** literal of that variable. A naive `(Nat × Bool)` model represents `const_literal(true)` as an ordinary literal and loses the invariant "no constant literal is ever in a cube". Model constants as a separate constructor and make the invariant explicit. |
| default `literalt()` | — | Default construction is `unused_var_no()`, not false. Struct fields holding literals can be default-constructed; a model with no "unused" value hides that. |
| `bvt` / cube / clause | `List Lit`, but three distinct Lean types | All three are the same C++ type, and the intended semantics (conjunction vs disjunction) exists only in the name. Distinct Lean types stop a negation being applied twice. |
| cube as `bvt` | `List Lit` + a canonicalisation lemma | A `bvt` is an *ordered list with possible duplicates*, and heuristics reorder it. Order is semantically irrelevant but affects which lemma you get; prove the denotation is order- and duplicate-insensitive, then compare canonically in replay. |
| `tvt` | `Option Bool` | Three-valued initial values: a two-valued model turns "unforced latch" into "false". |
| `std::optional<T>` | `Option T` | Direct. |
| lazily created solver objects (`std::unique_ptr` members) | a `Nat`-indexed function plus an "exists up to level n" field | Lazy creation plus delta frames means *which clauses a given solver object contains* depends on when it was created. This is where a model is most likely to be wrong. |
| `size_t` arithmetic | `Nat` | `Nat` subtraction truncates and `size_t` wraps: both hide bugs, in different directions. Audit every `level - 1`, `size() - 1`, `i + 1 < size()` against the empty/zero case. |
| `PRECONDITION` / `INVARIANT` | hypothesis on the Lean function | Each one is a free lemma to state — and a claim to check. |
| `UNREACHABLE` | `absurd`/`False.elim` with a proof | Proving the branch unreachable is a genuine obligation, not boilerplate. |
| `irept`/`exprt` trees (front ends) | mutual inductive + a `WellFormed` predicate | Do not model the generic `irept`. Model the *subset of operators the pass actually handles* and make the unhandled case explicit — unhandled-operator fallthrough is the classic front-end bug. |
| `std::sort` with a `float` comparator | ordering as an opaque permutation | Activity comparators are not a strict weak ordering if a NaN appears, which is UB in `std::sort`. Treat the order as arbitrary, and let the proofs not depend on it — which also documents that the verdict must not depend on heuristics. |
| iteration while mutating | pure fold over a snapshot | Where the C++ copies to avoid invalidation, the model matches for free; where it does *not* copy, flag it. |
| `mini_bddt` | `abbrev StateSet S := S → Prop` | Model the *denotation*, not the DAG. Reduced-ordered canonicity then becomes a stated assumption, and it is what licenses the next two rows. Modelling nodes buys nothing unless you are proving the BDD package itself. |
| `(a == b).is_true()`, `is_false()` | `a = b`, `p = empty` | With `funext` and `propext`, equality of `StateSet` *is* extensional equality, so a fixed-point loop's convergence test needs no congruence side conditions. This single modelling choice removes most of the friction from BDD code. |
| `while(true)` with a convergence test | well-founded recursion with `termination_by` | The loop is partial in C++: termination is a property of the step function the caller passes. Make that a hypothesis and let Lean's termination checker *be* the termination proof. |
| `std::function<mini_bddt(mini_bddt)> tau` | function argument plus `Inflationary τ` / `Deflationary τ` | One C++ function, two Lean functions. That mirrors reality: the callers split exactly that way, and the split is where the termination argument lives. |
| `for(const auto &c : conjuncts) x = x & c` | `List` plus one `foldl` spec lemma | Keep the list and prove `conjunction l s ↔ ∀ p ∈ l, p s` once. Folding into a single abstract conjunct instead loses the correspondence with the vector the code iterates, and hides the empty-vector behaviour (`mgr.True()` vs `mgr.False()` seeds). |
| `exists(bdd, var)` over input variables | an "agrees on the latches" relation on states; states are latches **and** inputs | The engine's sets are cylinders over the input variables. Model that explicitly and the code's `EX` is provably an ordinary pre-image of a *derived* relation, so the standard theory applies unchanged. Pretending states are latches only silently assumes what should be proved. Then check that the derived relation is the one you want: in the BDD engine the successors of a state are those of *some* choice of its inputs, while atomic propositions read the state's own inputs, so with `next(b) := a` for an input `a` the engine refutes `AG (a -> AX b)` (KNOWNBUG `regression/ebmc/BDD/AX_input1`, #2623). The proof is faithful to that behaviour; it does not make it right. |
| `support()` + last-use scheduling | semantic independence predicate + a schedule predicate | Early quantification is correct only if a variable missing from `support` really cannot influence the BDD — i.e. `support` must visit every *node*, not every *variable*. State it as an assumption and the proof tells you which traversal bug would invalidate it. |

---

## 6. Keeping the audit from rotting

A line-cited table is wrong the moment someone edits the file, so build in
drift detection:

* Pin the audited commit in the table header and in every citation.
* Per audited function, use `git log -L` emptiness as the freshness check:

  ```bash
  git log --oneline -L :check_AGp:src/ebmc/bdd_engine.cpp <audited-sha>..HEAD
  ```

  Non-empty output means that function changed since the audit. Note that a
  `::`-qualified name does **not** work (`git` splits on `:`); pass the bare
  function name.
* Keep the mapping table next to the Lean sources, with a script that prints
  the audited functions that have drifted. That is a two-line loop, and it is
  the difference between a living document and an archaeological one.
* Link the other way too: from the C++ to the Lean. Give each modelled
  function a comment that names the Lean definition modelling it and the
  theorems about it, so that someone editing the C++ sees which proofs
  depend on the code they are changing. For example, in
  `src/ebmc/bdd_engine.cpp`:

  ```cpp
  // Modelled in Lean: lean/bdd_engine/BddEngine/Impl/Engine.lean, checkAGp
  // Theorems: checkAGp_proved_iff, checkAGp_cover_proved_iff,
  //   agpLoop_refuted_sound (lean/bdd_engine/BddEngine/Proof/Engine.lean)
  ```

  Do the same for each `PRECONDITION`, branch or loop counter a theorem
  relies on. These comments go stale just like the table, so a script that
  checks them against the Lean sources (every named file and declaration
  exists, and every modelled function has a comment) is to follow.
* If a trace-replay harness (§3) exists, drift matters much less: re-run it.

---

## 7. Worked example: the BDD engine

[`lean/bdd_engine`](../lean/bdd_engine) is technique (A) carried to
completion on about 1300 lines of C++, in about 3000 lines of Lean core (no
Mathlib; it builds offline in seconds). Useful as a template, and as
calibration for what a spec-and-audit actually buys.

**Shape of the development.** Specification, implementation and proofs are
separate (§4). `Spec/` defines transition systems, reachability,
left-totality and dead ends, CTL and its path semantics, what a verdict
means, and the relation the netlist induces. `Impl/` models the fixed-point
loop, the CTL operators, the engine's decision functions, the dead-end check,
the netlist's `EX` and early quantification, each module headed by the C++ it
models, quoted verbatim. `Proof/` connects the two.

**What it establishes.** Every loop terminates (three cardinality measures,
all checked by Lean; the recursive descent over the formula is structural).
Every verdict is correct, with no assumption on the transition relation:
for a property that is not a top-level `AG p`, the engine either reports a
failure, exactly when the property needs left-totality and a dead end is
reachable, or reports `proved` iff every constrained initial state satisfies
the property (`netlist_engine_proved_iff`, `engine_failure_iff`). A top-level
`AG p` is decided by finite reachability, with the verdict inverted for
`cover`.

**What it bought that reading alone did not.**

* *The hidden assumption, named, and then discharged.* Six of the
  operators — `EF` and `AG`, `EU` and `AR`, `AU` and `ER` — need every
  reachable state to have a successor. A dead end can come from `TRANS`, from
  an INVAR or from an `always p` assumption. The first version of the proof
  assumed that the relation is *left-total* (every state has a successor) on
  the whole state space. That was too strong to be useful: a constraint that
  excludes a single latch valuation already breaks it, even if no reachable
  state is a dead end. Stating the assumption on the part of the state space
  the algorithm can visit pointed at a cheap check in the engine: compute the
  reachable dead ends once and reject the affected properties. With that
  check, the theorems need no hypothesis on the relation.
* *Which parts are robust anyway.* `EX`, `AX`, `EG` and `AF` need no
  assumption on the relation at all, and neither does `check_AGp` — it is
  backward reachability, and its soundness theorem has no hypothesis on the
  relation. `AF` is in that list for an uncomfortable reason: it is `!EG!`,
  it does agree with the infinite-path semantics, and the infinite-path
  semantics is *itself* vacuous once dead ends exist. Agreement with the
  reference semantics is reassurance only to the extent the reference is the
  semantics you want — which is why the development also proves that
  left-totality is exactly what separates maximal paths from infinite ones.
* *A loop counter justified.* `check_AGp` passes its `iteration` to
  `compute_counterexample` as a timeframe count; the refutation theorem
  proves the witness really is reachable within `iteration - 1` steps.
* *The optimisation, not just the algorithm.* Early quantification is the one
  place in that engine where a wrong schedule silently changes the answer.
  Its correctness is proved for every schedule in which no quantified
  variable occurs in a later conjunct. That the last-use computation produces
  such a schedule is checked by inspection only.

**What it did not find.** Differential testing against NuSMV found a bug the
proof had absorbed into its model: the input quantification described in §5.
The theorem was true, about a relation that is not the intended one. Run a
differential test against an independent tool alongside any spec-and-audit
proof; it checks the specification, which the proof cannot.

**What it does not cover, and should be said out loud.** `make_netlist`,
`build_BDDs`/`aig2bdd`, `instantiate_convert`, `get_atomic_propositions`,
`LTL_to_CTL`, `SVA_to_LTL` and `compute_counterexample` are all outside the
model. A spec-and-audit proof of
the decision core does not touch them, and that is the honest summary of the
technique: it secures the algorithm and tells you where the remaining risk is
concentrated.

---

## 8. Lean mechanics: core-only, and the traps

Mathlib is a large dependency and needs network access; a model of one engine
does not need it. What you give up, and what to write instead:

| Missing from Lean core | Replacement |
|---|---|
| `Finset`, `Fintype` | `class Enumerated S where elems : List S; complete : ∀ s, s ∈ elems`, plus a counting function and two lemmas (monotone, strict). About 40 lines, and enough for every termination measure. |
| `Set`, lattice notation | `abbrev StateSet S := S → Prop` with `HasSubset`/`Union`/`Inter` instances (those three classes *are* in core) and a hand-rolled complement. |
| `Nat.find` | Don't. Define the loop by well-founded recursion and prove things with the generated `foo.induct`; "the least stabilising index" is never needed. |
| `push_neg`, the `not_forall` family | `Classical.not_forall` is in core; add a three-line `¬(a → b) → a ∧ ¬b`. Everything else is `Classical.byContradiction`. |
| `Monotone`, `OrderHom` | Define `Monotone`/`Inflationary`/`Deflationary` yourself: three lines, and the names then mean exactly what the proof needs. |
| `Function.iterate` | `def walk (f : S → S) (s : S) : Nat → S` by recursion; the equations are then `rfl`. |

Pitfalls that cost real time (Lean 4.36):

* **A docstring must be immediately followed by the declaration.** `/-- … -/`
  then `open Classical in def`, `set_option … in def` or `omit … in theorem`
  is a *parse error*, with a misleading message. Put the modifier *before*
  the docstring, or make the option file-level.
* **`variable` inclusion ignores `termination_by`/`decreasing_by`.** An
  instance used only in the measure is silently left out of the definition's
  signature; the error surfaces as "failed to synthesize instance" on the
  `termination_by` line. Write such binders explicitly in the definition.
* **`fun_induction` rewrites the goal; `foo.induct` does not.** For a
  well-founded definition, `fun_induction` unfolds one level in the goal,
  which then no longer matches the induction hypothesis. Prefer
  `refine foo.induct args (motive := fun x => …) ?_ ?_ x`. Note that `induct`
  drops the definition's hypothesis arguments — the motive carries them — and
  that an extra hypothesis to generalise belongs *inside* the motive as an
  implication rather than in a `generalizing` clause.
* **`foo.eq_def` is the unfolding lemma** for a well-founded definition
  (plain `rw [foo]` fails). Pair it with your own `dite_pos`/`dite_neg`
  helpers: core's `dif_pos`/`dif_neg` are deprecated, and
  `simp [foo.eq_def]` loops on a recursive definition.
* **`by` inside an anonymous constructor swallows the comma.**
  `⟨fun h => by cases h, fun h => …⟩` parses `cases h, fun h => …` as one
  tactic, with an error about induction targets. Write `(by cases h)`.
* **Classical decidability.** `attribute [local instance]
  Classical.propDecidable` at the top of the file makes `if p s then … else …`
  work in both definitions and proofs; `open Classical in` only covers one
  declaration (and collides with the docstring rule above).
* **Model the `is_true()`/`is_false()` tests, not the BDD operations.** The
  temptation is to axiomatise the `mini_bddt` operations and reason about
  them. Don't: denote, and let `funext`/`propext` do the work.

---

## 9. Anti-patterns

* **A model written from the paper, not from the code.** Then the audit finds
  "differences" everywhere and the exercise stalls. Write the model from the
  code's *structure* and keep the textbook version as a separate refinement
  target if you want one.
* **Proving the data structures.** Signatures, activity floats, priority
  queues and hash maps are heuristics or implementation detail; model them as
  "some order" or "some sound subset test". Prove at the algorithm layer.
* **`partial def` plus a soundness theorem.** Vacuous; see §4.
* **An oracle that returns `Bool`.** Vacuous in a subtler way; see §4.
* **A model that fixes bugs silently.** Any place where the Lean version is
  "obviously nicer" than the C++ is a candidate difference — write it down
  instead of normalising it away.
* **Letting the proof diverge from the shipped configuration.** A constant
  that makes a code path dead today must be noted as such, or the next reader
  is misled in both directions.
