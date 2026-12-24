# Lean proof of the Büchi product encoding

A machine-checked proof of the semantic reduction implemented by
`src/ebmc/instrument_buechi.cpp` and `src/temporal-logic/ltl_to_buechi.cpp`:
a property is valid in a transition system exactly when the synchronous
product with an automaton for its negation has no accepting path.  The proof
also covers EBMC's split between a liveness signal and early rejection through
an accepting error state with an unconditional self-loop.

Audited C++ revision: `d91111eb51517c758b4068e36a301136789e96b8`.  Two commits
changed modelled code since the previous pin (`a24a0d9a2`): `ab8cd99fb`
(`instrument_buechi` now generates the LTL property `F G !live`/`G !error`
directly, instead of `AF AG !live`/`AG !error`, fixing a BDD-engine
unsoundness for nondeterministic automata, #2547 — see assumption 6) and
`620ebb2d7` (`ltl_to_buechi` eliminates `accept_on`/`reject_on`/
`disable iff` via `rewrite_abort` before the property reaches Spot; this runs
before the part of `ltl_to_buechi` the proof models, so no model change was
needed). Since `d91111eb5` the C++ has changed only by comments that name,
for each modelled function, its Lean model and the theorems about it.  For
the methodology, see [`doc/LEAN-FOR-EBMC.md`](../../doc/LEAN-FOR-EBMC.md).

```bash
cd lean/buechi && lake build
LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
```

## Assumptions

1. **Spot recognises the negation.** `Spot.RecognizesNegation` assumes that the
   automaton that `ltl2tgba` prints for `not_exprt{property.normalized_expr}`,
   read as `Hoa.toAutomaton`, accepts exactly the model paths that violate the
   source property.  Spot, its PSL parser and `ltl_sva_to_string.cpp` are not
   verified here.
   For the verified `ltl2tgba` of [`lean/ltl2tgba`](../ltl2tgba),
   [`lean/ltl2tgba_buechi`](../ltl2tgba_buechi) derives this assumption, and
   assumptions 3 and 5, from its correctness theorem, given that the HOA
   text round-trips and that `ltl_sva_to_string` is faithful.
2. **The HOA automaton and the C++ expressions match the model.** The parsed
   `hoat` is a `Hoa.Automaton`, `hoa_label_to_expr` denotes `Hoa.Label.eval`,
   and the expressions that `ltl_to_buechi` builds (`init`, `trans`,
   `liveness_signal`, `error_signal`), conjoined with the model in
   `instrument_buechi`, denote `product` with `Hoa.toAutomaton`,
   `Hoa.livenessSignal` and `Hoa.errorSignal`.  `Impl/Hoa.lean` quotes the
   C++ for each; the correspondence is checked by inspection against the
   audited revision, not against a formal semantics of C++ or `exprt`.  HOA
   parsing and the renaming of the state symbol are not modelled.
3. **Successive products are complete and initialized.** Spot is invoked with
   `--complete`, and the HOA `Start:` header supplies an initial state.  The
   assumption is `Hoa.Complete` for the printed automaton (start states and
   edge destinations are states, and every state has an enabled edge for
   every model state) and a non-empty `Start:` list.
   `valid_lift_hoa_product_iff` proves that then adding one property's
   automaton cannot remove model paths needed when the next property is
   instrumented.  `Complete` asks for successors only of the states a
   witness names (`CompleteOn`), not of every number: the HOA automaton has
   no transitions from numbers that are not states, so completeness over all
   of `Nat` could never hold for it
   (`Sanity.loopHoa_not_complete_on_all_numbers`).
4. **Paths are infinite.** `Path S` is `Nat → S`.  The theorem therefore
   concerns the infinite-path semantics targeted by Büchi acceptance.  It does
   not assign accepting semantics to finite dead ends.  If a system has no
   initialized infinite path, `Valid` and the universal implementation
   condition are both vacuously true; `Sanity.acceptingLoop_is_rejected`
   separately demonstrates a non-vacuous instance.
5. **HOA state numbers are distinct** (`Hoa.WellFormed`).  `ltl_to_buechi`
   looks states up by number in `state_map`.  That `is_error_state` selects
   only accepting states with an unconditional self-loop
   (`ErrorStatesSound`) is proved, `Hoa.errorStatesSound`.
6. **The acceptance operators have path semantics.** The headline theorem
   proves `F G !live` on every product path.  `instrument_buechi` generates
   this as LTL `F`/`G` nodes directly; only the safety-only fallback (no
   liveness component) still uses CTL `AG`, which coincides with `G` on a
   single path.  A branching-time CTL interpretation of `F G !live` is
   outside the theorem and is not equivalent; the machine-checked
   `path_FG_does_not_imply_branching_AFAG` counterexample records that
   boundary — it is why `instrument_buechi` had to move off the earlier
   `AF AG !live` encoding (#2547).
7. **`grapht::shortest_loop` is correct.** `buechi_acceptance_cleanup` drops
   the acceptance of states that `shortest_loop` finds on no cycle of
   `hoat::graph()`.  The model (`Hoa.OnCycle`) assumes that it finds a loop
   exactly when there is one; given that, the cleanup does not change the
   language (`Hoa.cleanup_accepts_iff`).

## Separation of concerns

The development deliberately keeps general mathematics, the desired
specification, and the C++-specific encoding apart.

`Spec/` says what is claimed and models no code, `Impl/` models the C++ and
quotes it, and `Proof/` holds the theorems.  The specification and the
faithfulness of the models can each be checked without reading the proofs.

| Module | Role |
|---|---|
| `Spec/Definitions.lean` | general paths, transition systems, automata, runs, Büchi acceptance, and synchronous products |
| `Spec/SpotLanguage.lean` | isolated ω-language contract required from Spot's translation |
| `Spec/Specification.lean` | validity and accepting product paths |
| `Impl/Encoding.lean` | the obligations `instrument_buechi` emits, in terms of the meaning of `liveness_signal` and `error_signal` |
| `Impl/Hoa.lean` | `ltl_to_buechi` and `buechi_acceptance_cleanup` over the HOA automaton: `is_error_state`, `is_safety_only`, the automaton, the signals |
| `Proof/Product.lean` | runs and product paths |
| `Proof/Specification.lean` | product emptiness |
| `Proof/Encoding.lean` | the liveness/error split is product emptiness |
| `Proof/Hoa.lean` | the signals mean what `Impl/Encoding.lean` says, the cleanup preserves the language, and the end-to-end theorem |
| `Proof/Sanity.lean` | anti-vacuity checks and the path-versus-branching-time counterexample; no correctness theorem depends on it |

## What is proved

| Theorem | Statement |
|---|---|
| `isPath_product_iff` | product paths are exactly model paths paired with automaton runs |
| `valid_lift_complete_product_iff` | a complete initialized automaton product preserves properties over the original path, justifying successive property instrumentation |
| `Hoa.toAutomaton_complete`, `Hoa.valid_lift_hoa_product_iff` | under `Hoa.Complete` and a start state, the cleaned-up HOA automaton is complete and initialized, so the previous row applies to it |
| `hasAcceptingProductPath_iff` | an accepting product path exists exactly when the automaton accepts a model path |
| `product_emptiness_correct` | under `Spot.RecognizesNegation`, source validity is equivalent to product emptiness |
| `canEnterError_yields_acceptingProductPath` | an enabled transition into an error state can be chosen and extended to an accepting run |
| `implementationCondition_iff_noAcceptingProductPath` | EBMC's liveness/error split is exactly product emptiness |
| `instrumentation_correct` | under the translator and error-state assumptions, the emitted path condition is equivalent to source validity |
| `Hoa.errorStatesSound` | `is_error_state` selects only accepting states with an unconditional self-loop |
| `Hoa.livenessSignal_iff`, `Hoa.errorSignal_iff` | the liveness and error signals that `ltl_to_buechi` builds denote `Live` and `CanEnterError` |
| `Hoa.cleanup_accepts_iff` | `buechi_acceptance_cleanup` does not change the language of the automaton |
| `Hoa.instrumentation_correct_hoa` | under the Spot contract for the printed automaton and distinct state numbers, the property is valid iff the condition `instrument_buechi` emits holds on every path of the product with the cleaned-up automaton |
| `path_FG_does_not_imply_branching_AFAG` | anti-vacuity: the proved path condition does not justify replacing it with branching-time `AF AG` |
| `Sanity.loopHoa_toAutomaton_complete`, `Sanity.loopHoa_not_complete_on_all_numbers` | anti-vacuity: a concrete HOA automaton satisfies the completeness assumption, and would not satisfy completeness over every number |

The error signal is intentionally modelled as “an error transition is
enabled,” not “this run chose the error successor.”  The C++ expression uses
the source automaton state and edge label but not the next-state variable.  The
proof shows why this is sound under universal checking: if the edge is enabled,
a different nondeterministic run can choose it and remain accepting forever.

When the automaton has no acceptance component, the semantic condition is
trivially true.  The C++ represents that case as `AG true` so safety-only
engines such as k-induction retain a supported property shape; this syntactic
compatibility choice does not change the theorem.

## Related Lean work

A public-code and web search found no Lean formalisation of Spot's concrete
LTL/PSL language, translation pipeline, or HOA output.  A direct inspection of
Spot's `next` branch at
[`71c329b6`](https://gitlab.lre.epita.fr/spot/spot/-/tree/71c329b69d4e446720505367ade6726f7478f0de)
found no Lean or other proof-assistant source files and no references to a
mechanised formalisation.  The concrete language is implemented by sources
such as the [LTL/PSL grammar](https://gitlab.lre.epita.fr/spot/spot/-/blob/71c329b69d4e446720505367ade6726f7478f0de/spot/parsetl/parsetl.yy),
with semantics documented separately in
[`doc/tl/tl.tex`](https://gitlab.lre.epita.fr/spot/spot/-/blob/71c329b69d4e446720505367ade6726f7478f0de/doc/tl/tl.tex).
Related reusable work does exist:

* [CSLib](https://github.com/leanprover/cslib) provides Apache-2.0 Lean
  definitions and results for ω-acceptors and Büchi automata.
* [Atlas Lean's LTL development](https://github.com/facebookresearch/atlas-lean/blob/main/CSLibExt/Logics/LTL/FullBuchi.lean)
  proves correctness of a tableau translation from full LTL to Büchi
  automata, but it is not a formalisation of Spot or its PSL extensions.
* [LeanearTemporalLogic](https://github.com/mrigankpawagi/LeanearTemporalLogic)
  formalises LTL path semantics and transition systems in Lean 4; its own
  README describes the project as work in progress, and its source tree does
  not contain a Spot or Büchi translation.
* A published [HOL4 formalisation of an LTL-to-Büchi translation](https://link.springer.com/10.1007/978-3-319-94821-8_18)
  verifies a related construction in another theorem prover.

These descriptions are paraphrased from the linked project documentation and
source for licensing compliance.  This proof remains dependency-free because
none of the available Lean developments models the Spot-specific contract,
and importing their Mathlib/CSLib stacks would not discharge that assumption.

## What is not proved

* Spot's implementation or the language accepted by a generated HOA automaton.
* Parsing HOA, converting labels back to `exprt` (beyond the meaning
  `Hoa.Label.eval`), symbol renaming, or bit-vector encoding of the automaton
  state.
* `grapht::shortest_loop` (assumption 7).
* Correctness of source-language normalisation, SVA sequence semantics, or
  `$past` instrumentation.
* The branching-time CTL interpretation of `F G !live`.  `Sanity.lean`
  exhibits a counterexample.  `regression/smv/LTL-buechi/GFp1.desc`, the
  direct instance, was fixed by #2547 and is now `CORE`; `GFp2.desc` remains
  `KNOWNBUG` for a property of a different shape, `G(p -> F q)`, outside the
  `F G p` case that fix covers.
* Correctness of SAT, BDD, or other downstream decision procedures.

`Axioms.lean` prints the dependencies of every headline result.  They use only
Lean's standard `propext`, `Classical.choice`, and `Quot.sound`; the project has
no `sorry`, custom axiom, opaque or partial definition, or external dependency.
