# Lean proof of EBMC's AIGER backend

A machine-checked proof of the denotational core of
`src/ebmc/output_aiger.cpp`.  For the subset the C++ serializes, the generated
AIGER model has the same infinite traces, ordinary outputs, assumptions, and
bad-state violations as the source EBMC netlist.  The proof includes the
auxiliary `first` latch used to encode residual initial-state constraints.

Audited C++ revision: `0ad1087935a3f35d81846d7815b6b4ca08aac02d`.

```bash
cd lean/aiger_backend && lake build
LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
```

## Separation of concerns

The AIGER semantics is intentionally independent of EBMC and of the exporter.

| Module | Role |
|---|---|
| `AigerBackend/Semantics.lean` | general denotational AIGER 1.9 traces, resets, latch transitions, constraints, outputs, bad signals, fairness, and justice |
| `AigerBackend/Netlist.lean` | source EBMC netlist semantics |
| `AigerBackend/Specification.lean` | implementation-independent trace/output/bad preservation contract |
| `AigerBackend/Implementation.lean` | model of `output_aiger.cpp` and the headline proof |
| `AigerBackend/Sanity.lean` | anti-vacuity counterexample for omitted `netlist.constraints`; the correctness proof does not depend on it |

`Semantics.lean` models an elaborated AIGER model: literals and AND gates have
already been interpreted as Boolean functions.  This keeps the language
semantics reusable by the [separate front-end proof](FRONTEND.md) while leaving numeric
literal allocation and parser syntax outside the semantic definition.

## Assumptions and trust boundary

1. **AIG literals denote the modelled Boolean functions.** `to_aiger_lit`, AND
   gate allocation, and the AIGER writer are audited by inspection.  The proof
   does not formalize CBMC's `literalt`, AIGER's packed integer literals, or
   `aiger_write_generic`.
2. **`InitialSplit.correct`.** The result of `flatten_conjunction` and the
   reset-extraction loop must partition the source initial condition into
   direct latch resets and residual conditions.  The backend theorem takes
   this exact semantic obligation; it does not verify the mutable C++ map and
   work-stack implementation.
3. **The variable map is well formed.** Source latch variables are distinct
   primary AIG variables, their next-state functions have the denotation used
   by `Netlist.latchNext`, and the auxiliary `first` latch is fresh.
4. **Only supported properties reach the writer.** The C++ rejects covers,
   non-invariant properties, and non-literal invariant bodies.  The model's
   `properties` are precisely the accepted invariant bodies; assumptions are
   precisely the accepted invariant assumptions.
5. **`netlist.constraints` is trivial for full equivalence.** The current C++
   serializes `netlist.transition` but does not serialize
   `netlist.constraints`.  The proof establishes unconditional equivalence to
   `IsExportedTrace`, the subset actually written, and full netlist equivalence
   only under `InvarConstraintTrivial`.
6. **The file is not output-only without a bad property.** AIGER's legacy
   five-count header gives outputs bad-state meaning.  `NotLegacyOutputOnly`
   requires either no outputs or at least one emitted bad property; otherwise
   the denotational model cannot claim that outputs remain mere observations
   after serialization and re-import.

## What is proved

| Theorem | Statement |
|---|---|
| `liftTrace_isTrace` | every source trace in the serialized subset extends with the `first` latch to a target AIGER trace |
| `projectTrace_isTrace` | every target AIGER trace projects to a source trace in that subset |
| `outputValues_preserved` | module output values are unchanged |
| `badAt_iff_propertyViolation` | an AIGER bad signal is asserted exactly when a source invariant body is false |
| `export_correct` | under `NotLegacyOutputOnly`, the implementation model satisfies the independent `CorrectExport` specification |
| `full_trace_lifts` / `target_trace_projects_to_full_trace` | full trace equivalence follows when the omitted invariant constraint is trivial |
| `omitted_invariant_constraint_matters` | anti-vacuity: a nontrivial omitted constraint changes the trace language |

The residual-initial encoding is covered in both directions.  The emitted
`first` latch is true in the initial state and false thereafter, so each AIGER
constraint `!(first && !condition)` requires `condition` exactly at time zero.
Direct latch literals become reset values; latches without one remain
uninitialized.

Assumptions become target constraints at every time frame.  Asserted invariant
bodies become their negations in the bad-state list.  Ordinary outputs are
lifted without changing their Boolean value.  The backend emits no fairness or
justice entries; those fields are empty in `exportModel`.

## Known boundary exposed by the proof

The theorem cannot establish full netlist equivalence without
`InvarConstraintTrivial`.  `Sanity.omitted_invariant_constraint_matters`
constructs a netlist rejected solely by `netlist.constraints`; its serialized
subset admits a trace.  This is the existing exporter gap in
`output_aiger.cpp`, not assumptions hidden by the proof.

The theorem also cannot cover an output-only model with no bad property.  The
AIGER writer uses the legacy five-count header in that case, and readers such
as EBMC interpret each output as a safety property.  The abstract exporter
model treats outputs as observations, so `NotLegacyOutputOnly` excludes this
round-trip ambiguity.  `output_only_serialization_is_ambiguous` shows that the
condition is not vacuous.

## What is not proved

* Parsing or writing AIGER ASCII/binary syntax, symbol names, comments, or
  numeric literal ordering.
* Correctness of `make_netlist`, Boolean expression conversion, or the
  `var_map` invariants.
* The algorithmic correctness of `flatten_conjunction` or reset extraction;
  their result is captured by `InitialSplit.correct`.
* Properties rejected by the C++ exporter, including covers and non-invariant
  temporal properties.
* Full netlist semantics when `netlist.constraints` is nontrivial.
* Correctness of an external AIGER model checker.

`Axioms.lean` checks every headline result.  The development has no external
Lean dependency and uses no `sorry`, custom axiom, opaque or partial
definition, or `native_decide`.
