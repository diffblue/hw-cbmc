# Lean proof of the negation normal form

A machine-checked proof that `property_nnf` in `src/temporal-logic/nnf.cpp`
preserves the meaning of a property and returns a property in negation normal
form. This includes that every rewrite `negate_property_node` performs is a
semantic equivalence — among them the four `until` rewrites, where the
operands are exchanged and two of the four drop a conjunct that the other two
keep.

Audited C++: `src/temporal-logic/nnf.cpp` at commit `d764ffb51`. To check that
a function has not changed since, use for example

    git log --oneline -L :property_nnf_rec:src/temporal-logic/nnf.cpp d764ffb51..HEAD

To build:

```bash
cd lean/temporal_logic && lake build
LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
```

## Assumptions

1. **Paths are infinite.** A path is a total function `Nat → S`, so every
   position has a successor. This is what `¬X φ ≡ X ¬φ` needs, and it is what
   makes the weak and the strong form of a *ranged* operator coincide, so that
   `rangedG`/`rangedF` can share a constructor. A semantics over finite or
   truncated traces distinguishes them; `lean/bdd_engine` shows what goes
   wrong when a transition relation has dead ends.
2. **The semantics in `Spec/Semantics.lean` is the intended one.** It is the
   standard LTL path semantics, with SVA's weak/strong `until` and
   `until_with` spelled out, and it is what `ltl_to_buechi.cpp` targets. The
   step from IEEE 1800-2017's prose to these clauses is an audit by reading,
   not a proof.
3. **Atoms are state predicates**, and no rewrite inspects them — which is
   true of `negate_property_node`, since it dispatches only on the top
   `irep_idt`.

## What is proved

| Theorem | Statement |
|---|---|
| `propertyNnf_sound` | **`property_nnf` preserves the meaning** of the property |
| `propertyNnf_isNNF` | **its result is in negation normal form** (`IsNNF`): negations are in front of atoms only, and there is no implication and no Boolean equality |
| `isPropertyNnf_iff` | `is_property_nnf` decides `IsNNF` |
| `propertyNnf_postcondition` | the `POSTCONDITION` in `property_nnf` never fails |
| `propertyNnf_of_isNNF`, `propertyNnf_idem` | a property in negation normal form is returned unchanged, so `property_nnf` is idempotent |
| `negateNode_sound` | whenever `negate_property_node` returns a property, that property is equivalent to the negation of its input |
| `negateNode_eq_none` | it gives up only on an atom, in this fragment |
| `not_W`, `not_sUntil`, `not_untilWith`, `not_sUntilWith` | the four SVA `until` rewrites, operand swap included |
| `not_U_R`, `not_R_U` | the LTL `U`/`R` duality |
| `not_G`, `not_F`, `not_X`, `not_rangedG`, `not_rangedF` | the remaining temporal rewrites |
| `not_not`, `not_and`, `not_or`, `not_implies`, `not_iff`, `not_ite` | the propositional rewrites |
| `untilWith_eq`, `sUntilWith_eq`, `sUntil_eq`, `W_eq` | the identities the C++ comments reason with, proved rather than assumed |

Soundness and normal form are separate obligations. `property_nnf` once
recursed only into the operands of what `negate_property_node` returned, so
that `¬¬¬G p` came out as `¬G p`. That is equivalent to the input, and only
`propertyNnf_isNNF` rules it out.

`property_nnf` terminates, although the result of `negate_property_node` can
be larger than its input: `weight` in `Impl/NNF.lean` is the measure, and
`weight_negateNode` shows that it decreases.

The four `until` rewrites need the most care. Their comments in
the C++ give a chain of reasoning —

```
// ¬(φ weakU ψ) ≡ (¬φ strongR ¬ψ) ≡ (¬ψ strongU (¬ψ ∧ ¬φ)) ≡ (¬ψ s_until_with ¬φ)
// Note that LHS and RHS are swapped.
```

— and two of the four end up with a right-hand side that carries the conjunct
`¬ψ ∧ ¬φ` while the other two carry only `¬φ`. That asymmetry is not an
oversight: `until_with`'s overlap pays for it, and `not_untilWith` is where
that is established. `Sanity.conjunct_matters` exhibits a path on which the
two right-hand side shapes disagree, so the sharper form really is specific to
`until_with`.

## What is *not* proved

* **The SVA operators whose semantics need sequences are absent**: the
  `abort` family (`accept_on`, `reject_on` and the `sync_` variants), the two
  `followed_by` operators and the two implications. `negate_property_node`
  rewrites all eight, and each rewrite cites IEEE 1800-2017 16.12.9 or 16.12.14;
  checking them needs the sequence-match semantics of
  `sva_sequence_match.cpp`, which is the obvious next proof in this
  directory.
* **Atoms have no operands.** `property_nnf` also descends into the operands
  of the nodes it does not know, e.g., those of a sequence or of a `!=`
  between Boolean expressions. Here, such a node is an opaque atom, so neither
  theorem covers the rewriting below it.
* **Operators with the same meaning and the same treatment share one
  constructor**: `F` with `s_eventually`, `G` with `always`, and the weak with
  the strong ranged operators. LTL's `U` and SVA's `s_until` also mean the
  same, but are separate constructors, because `negate_property_node` maps
  `U` to `R` and `s_until` to `until_with`.
* **The n-ary `and`/`or` nodes are modelled as binary.** The C++ maps an
  n-ary `and` to an n-ary `or` operand-wise; the binary case is the content.

## Layout

| File | Contents |
|---|---|
| `TemporalLogic/Spec/Syntax.lean` | the property language |
| `TemporalLogic/Spec/Semantics.lean` | satisfaction at a position on an infinite path, `Equiv`, and the `until_with` identities |
| `TemporalLogic/Spec/NNF.lean` | `IsNNF`, stated without reference to the code |
| `TemporalLogic/Impl/NNF.lean` | the models `negateNode`, `propertyNnf` and `isPropertyNnf`, with the C++ quoted |
| `TemporalLogic/Proof/Dualities.lean` | every rewrite as an equivalence; the least-witness lemma the `until` proofs need |
| `TemporalLogic/Proof/NNF.lean` | the theorems about the three models |
| `TemporalLogic/Proof/Sanity.lean` | the anti-vacuity obligations |

## Anti-vacuity

The dualities would all hold in a degenerate semantics, so `Sanity.lean`
carries the checks that the distinctions are real. Its states are *pairs*, so
that the two atoms are independent: with a single boolean state and `q = ¬p`
every check below passes for the wrong reason, which is a trap worth
recording.

* `W_not_equiv_U` and `untilWith_not_equiv_sUntilWith` — weak and strong
  genuinely differ, so the four rewrites are not interchangeable;
* `unswapped_rewrite_is_wrong` — a path on which `¬(p weakU q)` holds and the
  *un-swapped* right-hand side fails, next to `swapped_rewrite_is_right`,
  which is `not_W` on the same instance. The operand swap is therefore load
  bearing, not cosmetic;
* `conjunct_matters` — a path distinguishing `U a b` from `U a (a ∧ b)`;
* `nnf_not_G`, `nnf_triple_negation`, `nnf_double_negated_implication` — the
  model computes what `unit/temporal-logic/nnf.cpp` requires of the C++;
* `not_isNNF` — `IsNNF` rejects `¬G p` and `p → q`.
