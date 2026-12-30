# Translation of SVA into LTL

Machine-checked proof that `SVA_to_LTL` (`src/temporal-logic/sva_to_ltl.cpp`)
returns an LTL formula that is equivalent to the given SVA property. It
includes the sequence matches that the translation is built on
(`src/temporal-logic/sva_sequence_match.cpp`,
`src/temporal-logic/rewrite_sva_sequence.cpp`). The style is that of
[`doc/LEAN-FOR-EBMC.md`](../../doc/LEAN-FOR-EBMC.md): technique (A),
spec-and-audit, with Lean core only (no Mathlib).

Audited C++: commit `eadcda724`. To check that a function has not changed
since, use for example

    git log --oneline -L :SVA_to_LTL:src/temporal-logic/sva_to_ltl.cpp eadcda724..HEAD

## Assumptions of the proof

Read these first.

* **The code returns a formula.** The theorem is about the properties that are
  translated. The code throws an exception for the others, e.g., those with
  an unbounded delay or repetition, or with a repetition that has more than
  10000 matches (`limit` in the model). That it returns a formula is only
  shown for the properties in `Proof/Examples.lean`.
* **The ranges `lo:hi` in sequences are not empty** (`WellFormed` in
  `Spec/WellFormed.lean`).
* **Words are infinite.** Every position has a successor. The strong and the
  weak operators that the code does not distinguish (`nexttime`,
  `always [lo:hi]`, `weak` and `strong` of a sequence) differ on finite
  words.
* **Every letter is a clock tick.** Clocking events are not modelled.
* **The semantics in `Spec/` is that of IEEE 1800-2017** (16.7–16.12, F.5).
  This is an audit by reading, not a proof.
* **Boolean expressions are state predicates.** The model inspects them only
  to compare with the constant `true`, as the code does.

## Layout

| Directory | Contents |
|---|---|
| `SvaToLtl/Spec/` | What is claimed; no code is modelled. `Sequence.lean`: sequences and tight satisfaction. `Property.lean`: SVA properties, LTL, and `Equivalent`. `WellFormed.lean`: the hypothesis on ranges. |
| `SvaToLtl/Impl/` | The models, with the C++ quoted in the module headers. `Rewrite.lean`: `admits_empty`, `non_empty_matches`, `rewrite_sva_sequence`. `Matches.lean`: `LTL_sequence_matches`. `Translate.lean`: `SVA_to_LTL`. |
| `SvaToLtl/Proof/` | `Rewrite.lean`: the rewriting keeps the matches. `Matches.lean`: the matches are exact. `Translate.lean`: the headline theorem. `Examples.lean`: the formulas for some properties. |

## What is proved

* `svaToLtl_sound`: if `SVA_to_LTL` returns a formula, then the formula and
  the property agree on every infinite word at every position.
* `sequenceMatches_exact`: if `LTL_sequence_matches` succeeds, then the
  matches it returns are exactly the matches of the sequence, including the
  empty match.
* `admitsEmpty_iff`, `tight_nonEmptyMatches`, `tight_rewrite`:
  `admits_empty` decides whether there is an empty match,
  `non_empty_matches` returns the non-empty matches, and
  `rewrite_sva_sequence` has the same matches as the given sequence.
* `nonEmptyMatches_ready`: after the rewriting, no operand of a cycle delay
  has an empty match, as `sva_sequence_matches_rec` drops these.
* `weak_iff_strong`: `weak` and `strong` agree on infinite words, as the
  matches are bounded in length. The code has one case for both.

`Proof/Examples.lean` has properties that were translated into a formula that
is not equivalent before the audited commit, e.g., `a[*0:1] |=> p`,
`(a or b)[*2]` and `a[*0:1] and b`. They were found when attempting this
proof.

## Not modelled

* The other sequence operators (`intersect`, `within`, `first_match`, `[*]`,
  `[+]`, `##[*]`, `##[+]`, goto and nonconsecutive repetition) and the other
  properties (`until`, `eventually`, the aborts, ...): `SVA_to_LTL` has no
  case for them, and throws. That it does is checked by inspection.
* `sva_sequence_property`, which violates a precondition.
* `trivial_sva` and `normalize_property`, which run before `SVA_to_LTL`.
* Expressions with LTL or CTL operators inside of the property.
* `and` and `or` have two operands in the model, and any number in the code.

## Building

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean

`Axioms.lean` must report only `propext`, `Classical.choice` and
`Quot.sound`.
