# Lean proof of EBMC's BTOR2 property lowering

A machine-checked proof of the safety and liveness property semantics emitted
by `src/btor/btor_ebmc_language.cpp` after the fair/justice correction in the
preceding stacked PR.

Audited C++ revision: `f4dcad17ec9fc89b8a22e53cc0b326140433dd43`.

The semantics and implementation-specific lowering are separated:

| Module | Role |
|---|---|
| `Btor2Frontend/Semantics.lean` | implementation-independent valid traces, bad signals, fair witnesses, and generalized-Buechi justice witnesses |
| `Btor2Frontend/Frontend.lean` | the temporal fragment emitted by EBMC and correctness of bad/fair/justice lowering |
| `Btor2Frontend/Sanity.lean` | anti-vacuity for polarity and per-signal recurrence |

## What is proved

* `G !bad` holds universally exactly when no valid trace reaches `bad`.
* `! G F fair` holds universally exactly when no valid trace witnesses the
  fair recurrence condition.
* `!(GF j1 && ... && GF jn)` holds universally exactly when no valid trace
  witnesses every justice signal.
* Generalized-Buechi acceptance does not require all justice signals to be
  true simultaneously.

## Trust boundary

The proof starts after BTOR2 node expressions have been elaborated into
Boolean signals.  It does not verify parsing, sort conversion, bit-vector or
array operator lowering, signed casts, division-by-zero semantics, symbol
creation, init/next equations, or constraint construction.  Instead,
`Model.isTrace` is the contract supplied by those parts of the front end.

This boundary is material: the existing `div-rem-zero` KNOWNBUG concerns the
SAT bit-vector encoding below the front end, and `array-trace1` concerns trace
extraction.  Neither is claimed by this proof.

The anti-vacuity theorem takes two individually recurring signals that never
hold together and proves the generalized justice acceptance condition while
refuting recurrence of their conjunction.

The project is dependency-free and checked by `Axioms.lean` for forbidden
trust assumptions.
