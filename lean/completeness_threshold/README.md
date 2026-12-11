# Lean proof of EBMC's completeness threshold engine

A machine-checked proof of `src/ebmc/completeness_threshold.cpp`, the
`completeness threshold` engine of the engine heuristic: it computes a bound
for each property, runs `bmc` with the largest bound, and reports a property
as proved (`PROVED (CT=n)`) when `bmc` found no counterexample and the bound
reached the property's own threshold.

Audited C++ revision: `f8b282cbfcfd7cf843f371d5d3ba72cd0cb6b06a`
(the last commit that changed `src/ebmc/completeness_threshold.cpp`).

## What is proved

For every property with `ct rd φ = some c`, and every bound `B ≥ c`:

* `ct_exact`: bounded model checking with bound `B` refutes the property
  exactly when some infinite path of the system violates it.
* `ct_proved_sound`: if bounded model checking with bound `B` does not refute
  the property, it holds on every infinite path.
* `engine_sound`: the same for the engine's test `bound >= property_ct`, with
  the recurrence diameter computed from `total_bits`.
* `ctProves_of_maxCT`: with `bound = max_ct`, every property that has a
  threshold passes that test.

The property fragment is the one the C++ distinguishes: state predicates,
`X`, `G`, `F`, `always`, `s_eventually` of a state predicate, bounded
`always [a:b]` of a state predicate, `s_always [a:b]` of any supported
property, and sequences of booleans joined by constant delays (`##n`) under
`strong`, `weak`, `implicit_strong` and `implicit_weak`.  Every other operator
is `Formula.other` with an arbitrary semantics, on which `ct` is `none`.

`Sanity.lean` shows that the statements are not vacuous: the thresholds of
examples, a 2-bit counter whose recurrence diameter 3 cannot be lowered
(`counter_threshold_tight`), and a system with a dead end (below).

## Assumptions

Each one is a hypothesis of the theorems, or a boundary of the model.

1. **State bound** (`hbits : StateBound S (2 ^ bits)`).  The counted state `S`
   has at most `2 ^ bits` values, where `bits` is `total_bits` of
   `recurrence_diameter`.  The state variables are counted, and so are inputs
   that occur in the initial constraint or have a next-state constraint, so
   all other inputs are free in every timeframe.  The proof does not check that
   `recurrence_diameter` counts enough: that is the audit of that function.
   The known case where it does not is the KNOWNBUG
   `regression/ebmc/engine-heuristic/temporal_assumption1`: an assumption with
   a temporal operator adds hidden state that `total_bits` does not include.
2. **`bmc` finds the refutations of `Spec/Refutation.lean`**
   (`hbmc : ¬ Refutable sys B φ.holds`).  If a path whose first `B + 1`
   letters already violate the property, or a lasso that fits into `B + 1`
   timeframes and violates it, exists, then `bmc` must not report the property
   as proved with bound.  This is the specification of word-level BMC, not a
   property of its implementation: the KNOWNBUG tests
   `regression/verilog/SVA/lasso_eventually1` and `past_eventually1` are cases
   where the implementation misses such a counterexample.
3. **The bound comes from the model, not from the code.**  `bmc` itself, the
   solver, the translation of the design to `System`, and `has_temporal_operator`
   (`Formula.state` is exactly the non-temporal case) are outside the model.
   A state predicate is a predicate of one timeframe; whether `$past` and the
   like have been lowered into state before `ct` runs is not checked here.

### Dead ends

There is no dead-end hypothesis.  A dead end can make `bmc` report a
counterexample prefix that no infinite path extends, but that turns a PROVED
into a REFUTED, never the reverse.  What `engine_sound` concludes is about
infinite paths, so a property of a system without any infinite path is
proved, which matches the decision that REFUTED means an infinite
counterexample (`Sanity.deadEnd_not_refutable`).
Statements about REFUTED verdicts, that the counterexample `bmc` prints is a
real one, do need such a hypothesis, and are not part of this proof.  The
regression tests whose design has a reachable dead end, such as
`regression/verilog/SVA/sva_assume3`, are outside its scope for that reason.

## Not modelled

* the computation of `total_bits` from the transition system (`pointer_offset_bits`,
  the search for next-state constraints);
* `PRECONDITION(false)` branches for `sva_nexttime`, `sva_s_nexttime` and
  `sva_sequence_property`, which `normalize_property` removes;
* the check `to_int < 0` of `s_always`: bounds are `Nat`;
* the conversion of `mp_integer` to `std::size_t` for the bound.

## Layout

| Module | Role |
|---|---|
| `Spec/System.lean` | transition systems with free inputs, infinite paths, state bound |
| `Spec/Semantics.lean` | the property fragment and its semantics on infinite words |
| `Spec/Refutation.lean` | what bounded model checking at bound `k` refutes |
| `Impl/Engine.lean` | the model of the C++, quoted in the header |
| `Proof/Combinatorics.lean` | pigeonhole; short paths and short lassos in a small state space |
| `Proof/Soundness.lean` | refutations of suffixes; the covering lemmas |
| `Proof/Engine.lean` | `ct_exact`, `ct_proved_sound`, `engine_sound` |
| `Proof/Sanity.lean` | anti-vacuity |

The proof idea: a counterexample to `G p` that reaches a bad letter after `t`
transitions reaches one within `n - 1` transitions, by cutting out the loop
between two visits of one of the `n` states; a counterexample to `F p` is a
path that never has `p`, and closes a loop within `n` letters.  Operators that
shift the position (`X`, `s_always`, delays) reduce to the same statement on
the system that starts in the states reachable after the shift.

Check with `lake build` and `lake env lean Axioms.lean`, in this directory.
The project uses Lean core only.
