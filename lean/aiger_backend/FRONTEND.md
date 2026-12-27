# Lean proof of EBMC's AIGER front end

A machine-checked proof of the property interpretation implemented by
`src/aiger/aiger_ebmc_language.cpp` after the semantic fixes in #2590, #2591,
and #2592.  The proof reuses the independent AIGER 1.9 semantics in
`AigerBackend/Semantics.lean`; parser and implementation-specific temporal
formulas are kept in `Frontend.lean`.

Audited corrected C++ tree: `55d7373362bcce67205e64a5f4e99bcb453a0ab0`.

The proof PR must not be treated as a correspondence proof for an older C++
tree: before those fixes, the implementation used the wrong justice polarity,
created standalone fairness properties, and treated outputs as bad properties
in files that also had justice entries.  `FrontendSanity.lean` records all
three distinctions as machine-checked anti-vacuity results.

## Specification

The general AIGER semantics defines:

* bad entries as safety violations;
* fairness as recurrence assumptions;
* each justice set as a generalized-Büchi witness condition, requiring every
  member and every shared fairness signal to occur infinitely often;
* ordinary outputs as observations.

The legacy output-only AIGER 1.0 convention is represented separately:
outputs become bad-state properties only when the model has outputs but no
explicit bad or justice entries.

## What is proved

| Theorem | Statement |
|---|---|
| `sat_recurrent_iff` | the generated `G F signal` formula is exactly infinitely-often |
| `sat_acceptance_iff` | conjunction of per-signal recurrence is generalized-Büchi acceptance, not recurrence of a simultaneous conjunction |
| `sat_badProperty_iff` | `G !bad` is exactly safety of one bad signal |
| `sat_justiceProperty_iff` | the generated negated acceptance condition holds exactly when no fair justice witness exists |
| `explicit_bad_correct` | all explicit bad formulas hold exactly when no bad entry is ever asserted |
| `fairness_only_has_no_properties` | fairness entries are not fabricated as standalone properties |
| `justice_disables_legacy_output_properties` | outputs remain observations when justice is present |
| `properties_of_output_only`, `properties_of_not_output_only` | the property list is exactly the outputs for an output-only model, and otherwise exactly the bad entries followed by the justice sets |
| `properties_correct` | on a trace of the model, all properties hold iff no bad signal (or legacy output) is asserted and no justice set has a fair witness |
| `model_satisfies_iff` | the same statement for all traces of the model |
| `safeModel_implies_safe` | AIGER finite-prefix safety implies safety of every infinite trace; the converse fails with dead ends (see the backend `deadEnd_*` checks), because `G !bad` is checked on infinite paths |

## Anti-vacuity

`FrontendSanity.lean` constructs a permanently true justice witness.  The
positive acceptance condition is true on that trace while the AIGER property,
its negation, is false.  It also constructs fairness-only and
output-plus-justice models to show that the other two policy choices are
load-bearing.

## Trust boundary

* The proof starts after AIGER parsing and literal elaboration.  Correctness of
  the vendored parser, `lit_to_expr`, symbol creation, AND equations, and latch
  transition construction is audited but not machine checked.
* The temporal semantics in `Frontend.lean` covers exactly the `G`, `F`,
  negation, and conjunction fragment emitted by the corrected C++.
* The proof does not establish correctness of word-level BMC or another
  downstream engine for those formulas.
* Bad-state properties are independent of fairness, matching AIGER 1.9.
* Empty justice sets follow the standard empty-conjunction semantics and are
  accepting on every fair trace.

The project builds and runs its axiom audit with the commands in
`lean/aiger_backend/README.md`.
