# Lean proof of EBMC's AIGER backend

A machine-checked proof of the denotational core of
`src/ebmc/output_aiger.cpp`.  For the properties the C++ accepts, the
generated AIGER model has the same finite executions, the same infinite
traces, the same ordinary outputs and assumptions, and the same bad-state
violations as the source EBMC netlist.  Safety is preserved in the finite
sense of AIGER 1.9 and of EBMC's bounded model checking: a bad state is
reachable in the AIGER model exactly when a property violation is reachable
in the netlist, including when constraints create dead ends.  The proof
includes the state invariant constraints of the netlist and the auxiliary
`first` latch used to encode residual initial-state constraints.

Audited C++ revision: `2b54776bb5dc6eff26c501a914fd68392328d34f`.  This is
the exporter with the change that writes `netlist.constraints`
([#2688](https://github.com/diffblue/hw-cbmc/pull/2688)).

```bash
cd lean/aiger_backend && lake build
LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
```

## Separation of concerns

The AIGER semantics is intentionally independent of EBMC and of the exporter.

| Module | Role |
|---|---|
| `AigerBackend/Semantics.lean` | general denotational AIGER 1.9 finite executions and infinite traces, resets, latch transitions, constraints, outputs, bad signals, fairness, and justice |
| `AigerBackend/Netlist.lean` | source EBMC netlist semantics |
| `AigerBackend/Specification.lean` | implementation-independent execution/trace/output/bad preservation contract, and the derived safety preservation |
| `AigerBackend/Implementation.lean` | model of `output_aiger.cpp` and the headline proof |
| `AigerBackend/Sanity.lean` | sanity checks: a state invariant constraint restricts the exported model without emptying it, the output-only boundary is not vacuous, and a dead-end violation is preserved; the correctness proof does not depend on it |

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
5. **The file is not output-only without a bad property.** AIGER's legacy
   five-count header gives outputs bad-state meaning.  `NotLegacyOutputOnly`
   requires either no outputs or at least one emitted bad property; otherwise
   the denotational model cannot claim that outputs remain mere observations
   after serialization and re-import.  This is a precondition of the
   unmodelled serialization step, like assumption 1, and not a conclusion of
   `export_correct`; see below.

## Finite executions and infinite traces

AIGER 1.9 safety and EBMC's bounded model checking are finite: a
counterexample is an execution of frames `0` to `k` that satisfies the resets,
the latch steps between consecutive frames, and the constraints in every frame
up to `k`, and that asserts a bad state in frame `k`.  It need not extend to an
infinite trace.  The two semantics differ when constraints have dead ends,
which are common in EBMC input: `assume property`, SMV `INVAR` and `TRANS`,
and the port equalities in `netlist.constraints`.  `IsPrefix` (in both
`Semantics.lean` and `Netlist.lean`) is this finite semantics, and
`Aiger.BadReachable` and `PropertyViolationReachable` are the corresponding
safety verdicts; finite reachability is ebmc's semantics for safety
properties (see `AGENTS.md`).  `CorrectExport` requires the correspondence of finite
executions of every length, and additionally that of infinite traces, which is
the semantics relevant to fairness and justice.

## What is proved

| Theorem | Statement |
|---|---|
| `liftTrace_isPrefix` | every finite source execution extends with the `first` latch to a target AIGER execution of the same length |
| `projectTrace_isPrefix` | every finite target AIGER execution projects to a source execution of the same length |
| `liftTrace_isTrace` | every source trace extends with the `first` latch to a target AIGER trace |
| `projectTrace_isTrace` | every target AIGER trace projects to a source trace |
| `outputValues_preserved` | module output values are unchanged |
| `badAt_iff_propertyViolation` | an AIGER bad signal is asserted exactly when a source invariant body is false |
| `export_correct` | the implementation model satisfies the independent `CorrectExport` specification |
| `CorrectExport.badReachable_iff` | any export satisfying `CorrectExport` reaches a bad state in a finite execution exactly when the source reaches a property violation in a finite execution |
| `export_badReachable_iff` | this safety preservation for the model of `output_aiger.cpp` |
| `connected_export_has_trace` / `connected_export_inputs_agree` | sanity: with a state invariant constraint that equates two inputs, the exported model has a trace, and the inputs agree on each of its traces |
| `deadEnd_no_trace` / `deadEnd_export_bad_reachable` | sanity: a netlist whose constraint is a dead end has no infinite trace, yet its finite property violation is a reachable bad state of the export |
| `emptyModel_same_infinite_traces` / `emptyModel_not_correct` | sanity: a model without any state has the same (no) infinite traces as that netlist, but `CorrectExport` rejects it |

The residual-initial encoding is covered in both directions.  The emitted
`first` latch is true in the initial state and false thereafter, so each AIGER
constraint `!(first && !condition)` requires `condition` exactly at time zero.
Direct latch literals become reset values; latches without one remain
uninitialized.

The state invariant constraints (`netlist.constraints`), the transition
constraints (`netlist.transition`) and the assumptions become target
constraints at every time frame.  The source traces are those of the full
netlist semantics, `IsTrace`; no constraint of the netlist is left out.  The
C++ skips a state invariant constraint that is the constant true, which does
not change the conjunction and is not modelled.  Asserted invariant
bodies become their negations in the bad-state list.  Ordinary outputs are
lifted without changing their Boolean value.  The backend emits no fairness or
justice entries; those fields are empty in `exportModel`.

## Known boundary exposed by the proof

The theorem cannot cover an output-only model with no bad property.  The
AIGER writer uses the legacy five-count header in that case, unless there is
a constraint, and readers such as EBMC interpret each output as a safety
property whenever the file has no bad entry.  The abstract exporter
model treats outputs as observations, so `NotLegacyOutputOnly` (assumption 5)
excludes this round-trip ambiguity.  It is not part of `CorrectExport`, since
the denotational model does not include the header; the guarantees of
`export_correct` transfer to the written file only under this assumption.
`output_only_serialization_is_ambiguous` shows that the condition is not
vacuous.

## What is not proved

* Parsing or writing AIGER ASCII/binary syntax, symbol names, comments, or
  numeric literal ordering.
* Correctness of `make_netlist`, Boolean expression conversion, or the
  `var_map` invariants.
* The algorithmic correctness of `flatten_conjunction` or reset extraction;
  their result is captured by `InitialSplit.correct`.
* Properties rejected by the C++ exporter, including covers and non-invariant
  temporal properties.
* Correctness of an external AIGER model checker.

`Axioms.lean` checks every headline result.  The development has no external
Lean dependency and uses no `sorry`, custom axiom, opaque or partial
definition, or `native_decide`.
