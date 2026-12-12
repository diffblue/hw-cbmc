# Lean proof: the abort rewrite is the abort

A machine-checked model of `src/temporal-logic/rewrite_abort.cpp`, the rewrite
that lets the Buechi flow accept `disable iff`, `accept_on` and `reject_on`
although Spot has no abort operator, with proofs that

* the rewritten operand of `accept_on (b) φ` holds, on every infinite path and
  at every position, exactly when the `accept_on` attempt succeeds, and
* `reject_on (b) φ` is correctly computed as the rewrite of the negated
  operand, negated.

Audited against commit `620ebb2d` (#2681, which adds `rewrite_abort`).

Lean 4.36.0, **no external dependencies** (Lean core only, so it builds
offline; Mathlib is deliberately not used).

```bash
cd lean/rewrite_abort && lake build      # a few seconds, must be warning-free
LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
```

For the methodology, and for how CBMC idioms map onto Lean, see
[`doc/LEAN-FOR-EBMC.md`](../../doc/LEAN-FOR-EBMC.md).

---

## Assumptions

Read these before the theorems. Each is a place where the development could
agree with itself and still not say anything about ebmc.

1. **The reading of the standard is an assumption, not a theorem.**
   `Spec.lean` defines what an `accept_on` and a `reject_on` attempt mean:
   the attempt is evaluated on the path *truncated* at the first cycle at or
   after its start in which the condition holds, in the weak view for
   `accept_on` and the strong view for `reject_on`. That is a reading of
   1800-2017 16.12.11, 16.12.14 and F.5.3, and the step from the English text
   to the Lean definition is an audit by inspection, like the step from the
   C++ to `Rewrite.lean`. `Sanity.lean` exercises the definitions on the
   designs of `disable_iff4.sv` to show the reading is the intended one.

2. **Infinite paths only.** A path is a total `Nat → S`, so every position has
   a successor. This is what makes the weak and the strong *ranged* operator
   coincide, and it is why `Syntax.lean` gives them one constructor. On finite
   or dead-ending traces they differ, and nothing here applies.

3. **The fragment is the fragment.** `Formula` is the set of operators
   `abort_rec` handles. Outside it the C++ throws
   `rewrite_abort_unsupportedt`, and this development says nothing — in
   particular nothing about an abort whose operand is a **sequence**, which
   `rewrite_abort` does not support either.

4. **`property_nnf` is not modelled here.** `abort_rec` is applied to
   `property_nnf(...)`, and the model reflects that by having no negation
   constructor at all: negation lives inside atoms, which are opaque state
   predicates. That `property_nnf` preserves the meaning and pushes negations
   down to the atoms is proved in `lean/temporal_logic` (`propertyNnf_sound`
   and `propertyNnf_isNNF`); the two developments are not connected in Lean.
   `Formula.neg` here is the same rewrite restricted to this fragment, and
   `sat_neg` proves it negates.

5. **Windows are given by start and length.** `rangedG lo extra` is the C++
   `[from:to]` with `extra = some (to - from)`, or `none` for `$`. A window
   given this way is never empty; an SVA range is never empty either, because
   `from ≤ to` for every range the front-end produces, but that is a fact
   about the front-end and not checked here.

6. Atoms are **arbitrary** state predicates, so in particular there need be no
   state satisfying all of them. That is why the truncated tail is modelled by
   a `none` position with a *view*, rather than by padding the path with a
   "top" state, which is the usual device and would not be available here.

---

## Layout

| File | What is in it |
|---|---|
| `Syntax.lean` | the fragment `abort_rec` handles, and `Formula.neg` |
| `Semantics.lean` | satisfaction on infinite paths; the classical helpers |
| `Truncated.lean` | **specification side**: truncated paths, the weak and the strong view |
| `Spec.lean` | **specification**: what `accept_on` and `reject_on` mean |
| `Rewrite.lean` | **implementation**: `abort_rec` and `abort_ranged` |
| `Unfold.lean` | the arms of `abort_ranged`, as rewrite rules |
| `Lemmas.lean` | windows, the cut path, `guard_sat` |
| `Collapse.lean` | what a rewritten window says; the unaborted case |
| `Correctness.lean` | the headline theorem |
| `Duality.lean` | the two views are dual; `reject_on` |
| `Sanity.lean` | anti-vacuity |

Specification, implementation and the external reading of the standard are in
separate modules on purpose: a specification that mentioned the abort condition
at every operator, as the rewrite does, would be a second copy of the rewrite
and would prove nothing.

---

## The result

```lean
theorem sat_A_iff_acceptOn (b : S → Prop) (φ : Formula S) (π : Path S) (i : Nat) :
    sat π (A b φ) i ↔ AcceptOn b φ π i

theorem not_sat_A_neg_iff_rejectOn (b : S → Prop) (φ : Formula S)
    (π : Path S) (i : Nat) :
    (¬ sat π (A b φ.neg) i) ↔ RejectOn b φ π i
```

`A` is `abort_rec`, `AcceptOn` and `RejectOn` are the specification.

### Why the rules look the way they do

Of the rules in `A`, only the one for `X` mentions the abort condition
explicitly:

```
A(p)      -->  b ∨ p         for a state predicate p
A(X φ)    -->  b ∨ X A(φ)
A(φ ∧ ψ)  -->  A(φ) ∧ A(ψ)   and likewise for ∨
A(F φ)    -->  F A(φ)
A(G φ)    -->  A(φ) W b
A(φ U ψ)  -->  A(φ) U A(ψ)   and likewise for W, R and M
```

`guard_sat` is the reason: if the condition holds now, the rewritten property
holds now, whatever it is. For every operator except `X`, its own operands
already carry the condition, so the rule does not have to repeat it. `G` is
not a special case either — `G φ` is `φ W false` and `A(false)` is `b`, so its
rule is an instance of the one for `W`.

The bounded operators are unfolded into `X`, and `ranged_char` says what the
result means: an obligation at offset `k` of the window is either met, or
excused by the condition holding at **some** cycle of `[i, i+k]`. Pushing the
condition into the operand instead, giving `always [0:n] (b ∨ ψ)`, would ask
for it at `i+k` itself and is strictly stronger;
`Sanity.ranged_unfolding_is_weaker` exhibits a path that separates them.

### How the proof goes

Split on whether the attempt is aborted at all.

* Never aborted: `A_collapse` says the rewrite changed nothing, and
  `acceptOn_of_no_abort` says the specification is the bare property.
* Aborted: let `j` be the first cycle at or after the start at which the
  condition holds. Then the truncated path is `π` cut at `j`
  (`trunc_eq_padAt`), and `cut` is an induction over the property in which
  that cut stays **fixed** — which is the point, since the truncated path of
  the specification is anchored at the start of the attempt and would
  otherwise move as the induction descends to later positions.

  Positions beyond `j` never need the induction hypothesis: there the
  specification is satisfied outright (`satT_true_padAt`) and so is the
  rewrite (`guard_sat`). Operators that quantify over a release position are
  handled by `until_transfer`, which clamps a release at or beyond the cut to
  the cut itself.

### `reject_on`

`satT_false_iff` proves that the strong view of `φ` is the negation of the
weak view of `Formula.neg φ`. This is where F.3.4.3.7 — "reject_on(b) P is not
accept_on(b) not P" — becomes precise: the two *are* related by negation, but
only once the negation has been pushed into the atoms and the view has been
flipped. Negating the weak view of `¬φ` without flipping the view is a
different property.

---

## Not modelled

* **Sequences.** An abort whose operand is a sequence is unsupported in the
  C++ and absent here. The encoding that looks right is to intersect the
  sequence with the cycles in which the condition does not hold,
  `{r} intersect {(!b)[*]}`; the existential direction (`#-#`, `strong(r)`) is
  open, because there the evaluation window is not determined until the
  property is decided.
* `sva_sync_accept_on` and `sva_sync_reject_on`. The C++ treats them exactly
  as the asynchronous forms, as `property.cpp` and `trivial_sva.cpp` do, so
  the model has one pair of operators rather than two.
* The traversal in `rewrite_abort` itself — that it visits aborts bottom-up,
  so that a nested abort is eliminated before the one above it. The theorems
  are about one abort.
* Everything after the rewrite: the formula is printed by
  `ltl_sva_to_stringt`, handed to Spot, and the automaton is producted into the
  transition system. See `lean/temporal_logic` for the negation normal form and
  the `buechi-flow` notes for the rest.
