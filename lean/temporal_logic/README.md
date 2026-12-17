# Lean proof of the temporal-logic negation rewrites

A machine-checked proof that every rewrite `negate_property_node` performs in
`src/temporal-logic/nnf.cpp` is a semantic equivalence — including the four
`until` rewrites, where the operands are exchanged and two of the four drop a
conjunct that the other two keep.

Audited C++ revision: `c4ace91ddbe284246d6f11ddd423de39013dcaf1`.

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
2. **The semantics in `Semantics.lean` is the intended one.** It is the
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
| `negateNode_sound` | **the headline**: whenever `negate_property_node` returns a property, that property is equivalent to the negation of its input |
| `negateNode_eq_none` | it gives up only on an atom, in this fragment |
| `not_W`, `not_U`, `not_untilWith`, `not_sUntilWith` | the four SVA `until` rewrites, operand swap included |
| `not_U_R`, `not_R_U` | the LTL `U`/`R` duality |
| `not_G`, `not_F`, `not_X`, `not_rangedG`, `not_rangedF` | the remaining temporal rewrites |
| `not_not`, `not_and`, `not_or`, `not_implies`, `not_iff`, `not_ite` | the propositional rewrites |
| `untilWith_eq`, `sUntilWith_eq`, `W_eq` | the identities the C++ comments reason with, proved rather than assumed |

The four `until` rewrites are the reason this proof exists. Their comments in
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

* **`property_nnf`, the recursive driver, is not modelled.** Only the per-node
  rewrite is. What the driver adds is a traversal: it rewrites the node, then
  recurses into the *operands of the result*.
* **Consequently nothing here says the output is in negation normal form**,
  and in fact a single top-down pass does not put it there.
  `Sanity.triple_negation` and `Sanity.negateNode_atom` record the mechanism:
  negating `¬¬p` yields `¬p`, so `property_nnf` continues with `¬¬p` and then
  leaves its operand `¬p` alone, because `negate_property_node` gives up on an
  atom. A property of the shape `¬¬¬¬p` therefore comes out as `¬¬p`. Whether
  any consumer of `property_nnf` requires strict NNF is a question about
  `ltl_to_buechi.cpp` and `sva_to_ltl.cpp`, not about this file, and it is not
  answered here.
* **The SVA operators whose semantics need sequences are absent**: the
  `abort` family (`accept_on`, `reject_on` and the `sync_` variants), the two
  `followed_by` operators and the two implications. `negate_property_node`
  rewrites all six, and each rewrite cites IEEE 1800-2017 16.12.9 or 16.12.14;
  checking them needs the sequence-match semantics of
  `sva_sequence_match.cpp`, which is the obvious next proof in this
  directory.
* **LTL `U` and SVA `s_until` share one constructor**, because their semantics
  coincide. The C++ keeps them apart and negates them differently — `ID_U` to
  `¬φ R ¬ψ`, `ID_sva_s_until` to `¬ψ until_with ¬φ`. Both right-hand sides
  are proved sound here (`not_U_R` and `not_U`), so the identification costs
  nothing, but it does mean `negateNode` emits only one of the two forms.
* **The n-ary `and`/`or` nodes are modelled as binary.** The C++ maps an
  n-ary `and` to an n-ary `or` operand-wise; the binary case is the content.

## Modules

| File | Contents |
|---|---|
| `TemporalLogic/Syntax.lean` | one constructor per `irep_idt` the rewrite dispatches on |
| `TemporalLogic/Semantics.lean` | satisfaction at a position on an infinite path, `Equiv`, and the `until_with` identities |
| `TemporalLogic/Dualities.lean` | every rewrite as an equivalence; the least-witness lemma the `until` proofs need |
| `TemporalLogic/NNF.lean` | `negateNode`, case for case, and its soundness |
| `TemporalLogic/Sanity.lean` | the anti-vacuity obligations |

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
* `conjunct_matters` — a path distinguishing `U a b` from `U a (a ∧ b)`.
