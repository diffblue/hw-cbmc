# Lean proof: correctness of the BDD package `hw_bdd`

A machine-checked model of the core algorithms of the BDD package
`src/ebmc/hw_bdd.h` / `src/ebmc/hw_bdd.cpp`, with proofs that

* the representation is **canonical**: two well-formed BDDs (reduced,
  ordered, high edges regular) that denote the same function are equal;
* `mk` denotes `ite(var, high, low)` and builds a well-formed node under the
  level precondition its callers establish;
* every recursive operation — `and_rec`, `xor_rec`, `ite_rec`, `exists_rec`,
  `and_exists_rec`, `rename_rec`, `restrict_rec` — and the operators built on
  them (`!`, `&`, `|`, `^`, `==`, `ite`, `forall`, `var_bdd`, `cube`)
  **terminates** and returns a **well-formed** BDD that **denotes the
  specified function**, and keeps the computed table correct;
* `swap_levels` preserves the function of **every** node, including the
  nodes it rewrites in place, and keeps every BDD well-formed for the new
  order; hence any sequence of swaps (`swap_groups`, `sift_group`,
  `reorder`) preserves all functions; `swap_groups` exchanges two adjacent
  blocks of levels, so **grouped variables stay adjacent** in their order;
* `support` is exact and `one_sat` returns a satisfying assignment.

Audited against `src/ebmc/hw_bdd.cpp` and `src/ebmc/hw_bdd.h` as in the
working tree of branch `dkr/bdd-perf` on top of commit `79f1fb329`; the
files were not yet committed, so they are pinned by content. The changes
since the first audit (Lean cross-references in comments, removal of the
unused `substitute`, the step counter and limit of assumption B and its accessor
`get_step_limit`, the step count of `swap_levels` when
`count_reorder_steps` is set, the
garbage collection that keeps the computed-table entries whose nodes all
survive, and the reordering that stops between groups once the step limit
is reached) do not touch the modelled recursions; the computed table is
modelled as transparent, and a partial sifting is a sequence of swaps:

```
4991295b432307dd4cdb4fbbfa9d37821e690eabfe6ab819dbbbe29ed48b31e4  src/ebmc/hw_bdd.cpp
b43de8b35903126e9fb7fa1b1b8faaabd81ef4f6360e71fc8a34e725ad7a7e00  src/ebmc/hw_bdd.h
```

Lean 4.36.0, **no external dependencies** (Lean core only, so it builds
offline; Mathlib is deliberately not used).

```bash
cd lean/hw_bdd && lake build      # must be warning-free
LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
```

For the methodology, see [`doc/LEAN-FOR-EBMC.md`](../../doc/LEAN-FOR-EBMC.md).

---

## What this proof does and does not claim

**It is a proof about the algorithms, not about the C++.** There is no
formal semantics of C++ here. Each `Impl/` module quotes the C++ it
models, so the step from code to model is checkable by eye. It is an audit,
not a mechanised refinement.

**A BDD is modelled as a tree, without sharing.** An `Edge` is the terminal
or a node `(var, low, high)`, each with a complement flag; the C++ edge
`(index << 1) | complement` has the node *index* where the model has the
node itself. Sharing, the node array and the unique table are therefore not
modelled; their one relevant property is assumption H below.

**Not modelled at all** (and therefore not covered by any theorem here):

| Not modelled | Consequence |
|---|---|
| reference counting (`ref`, `deref`, `hw_bddt` copy/move/destructor) | Assumption G: a node reachable from a live `hw_bddt` or from a live node is never freed. A reference-count bug (a missing `ref`, a double `deref`) is outside the proof. |
| garbage collection (`gc`, `deref_rec`, `free_node`, `free_list`) | As above. The proof needs that `gc` frees only dead nodes and that it removes every computed-table entry that mentions a freed node (it does: the entries whose `f`, `g`, `h` or `result` was freed are reset; the others refer to unchanged nodes and stay correct). |
| node allocation and index reuse (`new_node`, `free_list`) | A reused index would make a stale computed-table key refer to a different node. The C++ removes the entries that mention a freed node in `gc` and clears the table at the end of `reorder`; these are the only places that free nodes or change the order. The proof assumes this (C1/C2). |
| the unique-table layout (`subtables`, `hash_node`, `subtable_insert`, `subtable_remove`, `subtable_grow`) | Assumption H. |
| the computed-table layout and replacement (`cache`, `hash3`, `cache_lookup`, `cache_insert`, `resize_cache`) | Assumption C1: the table is an arbitrary state that may forget entries but never invents one. |
| `maintenance()` (when to collect, resize, reorder) | Heuristic; it runs *between* top-level operations (assumption R). |
| the choices of `sift_group` and `reorder` (group order, growth limit `sift_max_growth_numerator`, `max_groups`, the "best position" bookkeeping) | Heuristics. The theorems hold for every sequence of `swap_levels` calls, and `swap_groups` is modelled exactly. That `sift_group` only calls `swap_groups` at group boundaries, with both groups contiguous, is by inspection. |
| `std::sort` and `std::unique` in `cube()` | `cubeOf` takes the sorted, duplicate-free list (`Decreasing`). |
| `cubes`, `size`, `label`, `Var`, `make_group`, `enable_reordering`, statistics | Output and bookkeeping. |
| `substitute` and `exists(u, var)` (free functions) | `exists(u, var)` is `cube` + `exists`, both proved. `substitute` relies on `restrict_care(where, v)` being *exactly* the cofactor `where[v := 1]` for a literal `v`; the `restrict` specification proved here (agreement on the care set, no new variables) does not imply that, and the stronger fact is not proved. |
| integer widths (`std::uint32_t` edges, `terminal_level = 0xffffffff`, the `nil` marker) | Levels are `Nat`, the terminal level is `none`. Overflow (more than 2^31 nodes or 2^32 − 1 levels) is not considered. |

## Assumptions

* **H — Hash-consing.** `mk` returns the one node with the requested
  `(var, low, high)` if it exists (it searches the subtable of `var`, which
  contains only nodes of that variable, also after `swap_levels` moves a node
  from the subtable of `x` to that of `y`), and creates it otherwise. Hence
  two edges are equal as integers iff they are equal as trees, which is what
  lets the model compare edges with `=` (`f == g`, `f == (g ^ 1)`,
  `low == high`, `r0 == 0`, `c0 == 1`). Together with `canonicity`, this
  justifies assumption M1 of [`lean/bdd_engine`](../bdd_engine): `f == g`
  decides equality of the functions.
* **C1 — Memoisation transparency** (`CacheOps.Transparent`,
  `Spec/Cache.lean`). A lookup after an insert returns the entry just
  inserted for the same key, or an entry that was there before; in other
  words, a hit returns a result previously inserted for exactly that key.
  It holds for the C++ because `cache_lookup` compares the whole key
  `(op, f, g, h)`. Every correctness theorem has the hypothesis
  `CacheInv … c` (every entry in the table is correct for the current order)
  and concludes it for the returned table.
* **C2 — The table is correct when an operation starts.** `CacheInv` holds
  for the empty table (`CacheInv.empty`), and the operations preserve it.
  An entry is correct only for the order it was computed for, and only as
  long as no node index is reused: `gc` removes the entries that mention a
  freed node, and the C++ clears the table at the end of `reorder`; no
  operation runs during `reorder`.
* **B — Abandoned operations.** An operation may be abandoned by the
  exception `budget_exceededt`, thrown at the start of a cache lookup once
  the step limit is reached. Entries are inserted only for completed
  sub-results, so the table still satisfies `CacheInv`; the nodes created
  so far are unreferenced and are collected by the next `gc`. The abandoned
  operation returns no result, so no theorem is affected; the exception
  path itself is not modelled.
* **G — Live nodes are never freed** (see the table above).
* **O — The order arrays are consistent.** `var_level` and `level_var` are
  inverse to each other (`Order`). The model uses an infinite bijection
  `Nat ↔ Nat`; the C++ arrays cover the variables created so far.
* **R — Reordering happens between operations** (`maintenance()` is called
  before each top-level operation, never during one), so an operation sees
  one fixed order.
* **The comparison `f > g` of two edges as integers is arbitrary**
  (`Mgr.gt`). It only decides the argument order of a commutative operation
  and so the cache key; the theorems hold for every outcome.
* **`rename_maps[id]` is total** (`Mgr.maps`), as `register_rename`'s
  `PRECONDITION` ensures. No other property of the map is needed (see below).

## Modelling devices

Seven branches of the model have no C++ counterpart. Each is a fallback
that is proved never to be taken for well-formed arguments and a correct
table, and each is there so that Lean can check termination:

* in `and_rec`, `xor_rec`, `ite_rec` and `and_exists_rec`, the model matches
  on the minimum level `l`, which in the C++ is never the terminal level
  because the terminal cases have returned; the proofs show this branch is
  unreachable (`lvMin_ne_none_left`);
* in `exists_rec` and `restrict_rec`, the same for the top level of `f` (and
  of `c`);
* in `restrict_rec`, the call `restrict_rec(f, c_or)` is guarded by
  `lc < top_level(c_or)`. The C++ terminates there only because `and_rec`
  returns a correct result, and that depends on the computed table: with a
  corrupted table the C++ could recurse forever. `restrictRec_correct`
  shows that the guard always holds under C1/C2.

## Layout: specification, implementation, proof

| Directory | Contents | May refer to |
|---|---|---|
| `Spec/` | Boolean functions, independence, quantification (`exQ`, `ExSet`), renaming (`Spec/Bool.lean`); edges, their denotation `eval`, the variable order, well-formedness `WF`, cubes (`Spec/Bdd.lean`); the computed table as an abstract state, assumption C1, and what a correct entry is (`Spec/Cache.lean`) | — |
| `Impl/` | models of the C++ functions, each module quoting the C++ it models | `Spec/` |
| `Proof/` | the theorems | everything |

The only proof obligations inside `Impl/` are the termination proofs that
Lean requires with a definition (`decreasing_by`), the size lemmas they use
(end of `Impl/Mgr.lean`, `iteG_size`/`iteH_size`/`iteNorm_size` in
`Impl/Apply.lean`), and the proof that `Order.swap` is an order.

## Theorems

All in namespace `HwBdd`. `OpOK M F p` means: the result edge `p.1` is
well-formed, denotes `F`, and the table `p.2` is correct.

| Theorem | File | Statement |
|---|---|---|
| `canonicity` | `Proof/Canon.lean` | `WF O e1 → WF O e2 → (∀ a, e1.eval a = e2.eval a) → e1 = e2` |
| `eq_tt_iff`, `eq_ff_iff` | `Proof/Canon.lean` | `is_true()`/`is_false()` decide validity/unsatisfiability |
| `top_essential`, `lt_top_of_indep` | `Proof/Canon.lean` | a node depends on its variable; a function independent of all variables at level `≤ n` has its top below `n` |
| `occurs_essential`, `support_exact` | `Proof/Canon.lean` | every variable occurring in a well-formed BDD is essential |
| `mk_eval`, `mk_wf` | `Proof/Mk.lean` | `mk v lo hi` denotes `ite(v, hi, lo)`; well-formed if `lo`, `hi` are, below `v` |
| `cof_spec` | `Proof/Mk.lean` | `COFACTORS` gives the Shannon expansion, with well-formed cofactors below the level |
| `CacheInv.insert`, `CacheInv.empty` | `Proof/Mk.lean` | inserting a correct entry keeps the table correct (uses C1); the empty table is correct |
| `andRec_correct` | `Proof/Apply.lean` | `OpOK M (f ∧ g) (andRec M c f g)` |
| `xorRec_correct` | `Proof/Apply.lean` | `OpOK M (f ⊕ g) (xorRec M c f g)` |
| `iteRec_correct` | `Proof/Apply.lean` | `OpOK M (ite f g h) (iteRec M c f g h)` |
| `bddNot_correct`, `bddAnd_correct`, `bddOr_correct`, `bddXor_correct`, `bddEquiv_correct`, `bddIte_correct`, `varBdd_correct` | `Proof/Apply.lean` | the public operators; `|` via De Morgan |
| `existsRec_correct` | `Proof/Quant.lean` | `OpOK M (exQ (cubeVars cube) f) (existsRec M c f cube)` for a cube |
| `bddForall_correct` | `Proof/Quant.lean` | `forall` is `¬∃¬` |
| `andExistsRec_correct` | `Proof/Quant.lean` | `OpOK M (exQ (cubeVars cube) (f ∧ g)) (andExistsRec M c f g cube)`, including the cut `r0 == 0` |
| `cubeOf_isCube` | `Proof/Quant.lean` | `cube()` builds a cube of the given variables |
| `exQ_iff` | `Proof/Basic.lean` | `exQ vs` is quantification over the *set* of `vs` |
| `renameRec_correct`, `bddRename_correct` | `Proof/Rename.lean` | `OpOK M (f ∘ map) (renameRec M id c f)`, for **any** map |
| `restrictRec_correct` | `Proof/Restrict.lean` | the result is well-formed, agrees with `f` wherever `c` holds, depends on no variable `f` does not depend on (`SuppSub`), and the table stays correct |
| `support_correct` | `Proof/Support.lean` | `v ∈ support f ↔ f depends on v` |
| `oneSat_correct` | `Proof/Support.lean` | `one_sat` returns true iff `f` is satisfiable; it writes distinct variables, and every extension satisfies `f` |
| `swapNode_eval`, `swapLevel_eval` | `Proof/Reorder.lean` | `swap_levels` preserves the function of every node (any tree) |
| `swapLevel_wf` | `Proof/Reorder.lean` | and well-formedness for the new order, including `A ≠ B` and `B` regular (the `INVARIANT`) |
| `swapSeq_correct` | `Proof/Reorder.lean` | any sequence of swaps preserves every function and well-formedness |
| `swapGroupsSeq_lv`, `swapGroups_contig` | `Proof/Reorder.lean` | `swap_groups` exchanges the two blocks of levels, keeping each block's internal order, and moves no other variable |

Termination of every recursion is Lean's acceptance of the definitions in
`Impl/`: `and_rec`, `xor_rec`, `ite_rec`, `and_exists_rec` on the sum of the
argument sizes; `exists_rec` on the size of `f`; `rename_rec` structurally;
`restrict_rec` lexicographically on the size of `f` and the gap between the
top levels of `f` and `c`; `one_sat` on the size.

## Findings

* **`rename` needs no injectivity.** The header says the map must be
  injective on the support of `f`; `renameRec_correct` holds for every map,
  because `rename_rec` falls back to `ite_rec` whenever the new variable is
  not above both renamed children. Injectivity and order preservation only
  make the cheap `mk` branch the common case.
* **`restrict_rec` terminates only if the computed table is correct.** The
  `lc < lf` branch recurses on `(f, c_or)` with `f` unchanged; that this
  makes progress depends on `and_rec` returning a BDD without `c`'s top
  variable, so on the table (see "Modelling devices").
* **The computed table must be cleared when the order changes.** An entry is
  correct only for the order it was computed for (`EntryOK` mentions `WF O`).
  The C++ clears it with `clear_cache()` after reordering; the `gc()` before
  reordering keeps only the entries whose nodes survive, and no operation
  reads the table during reordering.
* **The swap is local, and the proof says why.** `swap_levels` rewrites only
  the `x`-nodes with a `y`-child; the proof that this preserves
  well-formedness for *all* nodes needs that no other node has `x` below it
  (the order) and that the new `y`-node is reduced, which follows from
  canonicity of the cofactors.
* **`substitute` is not covered**: see the table above.

## C++ functions and their Lean models

For comments in `src/ebmc/hw_bdd.cpp`. Paths are relative to
`lean/hw_bdd/HwBdd`.

| C++ | Lean model | Lean theorems |
|---|---|---|
| `hw_bddt` edge, `nodet`, `is_true`, `is_false`, `operator!`, `low`, `high` | `Spec/Bdd.lean`: `Edge`, `Edge.eval`, `Edge.tt`, `Edge.ff`, `Edge.neg`, `WF` | `Proof/Canon.lean`: `canonicity`, `eq_tt_iff`, `eq_ff_iff`; `Proof/Apply.lean`: `bddNot_correct` |
| `top_level`, `var_level`, `level_var` | `Spec/Bdd.lean`: `top`, `Order` | — |
| `mk` | `Impl/Mgr.lean`: `mk` | `Proof/Mk.lean`: `mk_eval`, `mk_wf` |
| `COFACTORS` | `Impl/Mgr.lean`: `cof` | `Proof/Mk.lean`: `cof_spec`, `cof_fix` |
| `cache_lookup`, `cache_insert`, `clear_cache` | `Spec/Cache.lean`: `CacheOps`, `CacheOps.Transparent`, `CacheInv` | `Proof/Mk.lean`: `CacheInv.insert`, `CacheInv.empty` |
| `and_rec` | `Impl/Apply.lean`: `andRec` | `Proof/Apply.lean`: `andRec_correct` |
| `xor_rec` | `Impl/Apply.lean`: `xorRec` | `Proof/Apply.lean`: `xorRec_correct` |
| `ite_rec` | `Impl/Apply.lean`: `iteRec`, `iteG`, `iteH`, `iteNorm` | `Proof/Apply.lean`: `iteRec_correct` |
| `operator&`, `operator|`, `operator^`, `operator==`, `ite`, `var_bdd` | `Impl/Apply.lean`: `bddAnd`, `bddOr`, `bddXor`, `bddEquiv`, `bddIte`, `varBdd` | `Proof/Apply.lean`: `bddAnd_correct`, `bddOr_correct`, `bddXor_correct`, `bddEquiv_correct`, `bddIte_correct`, `varBdd_correct` |
| `exists_rec`, `exists` | `Impl/Quant.lean`: `existsRec`, `skipCube`, `bddExists` | `Proof/Quant.lean`: `existsRec_correct`, `bddExists_correct` |
| `forall` | `Impl/Quant.lean`: `bddForall` | `Proof/Quant.lean`: `bddForall_correct` |
| `and_exists_rec`, `and_exists` | `Impl/Quant.lean`: `andExistsRec`, `bddAndExists` | `Proof/Quant.lean`: `andExistsRec_correct`, `bddAndExists_correct` |
| `cube` | `Impl/Quant.lean`: `cubeOf` | `Proof/Quant.lean`: `cubeOf_isCube` |
| `rename_rec`, `rename` | `Impl/Rename.lean`: `renameRec`, `bddRename` | `Proof/Rename.lean`: `renameRec_correct`, `bddRename_correct` |
| `restrict_rec`, `restrict_care` | `Impl/Restrict.lean`: `restrictRec`, `bddRestrict` | `Proof/Restrict.lean`: `restrictRec_correct`, `bddRestrict_correct` |
| `support` | `Impl/Support.lean`: `support` | `Proof/Support.lean`: `support_correct` |
| `one_sat` | `Impl/Support.lean`: `oneSat`, `oneSatLoop` | `Proof/Support.lean`: `oneSat_correct` |
| `swap_levels` | `Impl/Reorder.lean`: `swapNode`, `ycof`, `swapLevel`, `Order.swap` | `Proof/Reorder.lean`: `swapLevel_eval`, `swapLevel_wf`, `swapNode_eval` |
| `swap_groups` | `Impl/Reorder.lean`: `swapGroupsSeq`, `swapSeq` | `Proof/Reorder.lean`: `swapGroupsSeq_lv`, `swapGroups_contig`, `swapSeq_correct` |
| `sift_group`, `reorder` | `Impl/Reorder.lean`: `swapSeq` (any sequence of swaps) | `Proof/Reorder.lean`: `swapSeq_correct`, `swapGroups_contig` |
| `gc`, `deref_rec`, `new_node`, `free_node`, `subtable_*`, `maintenance` | not modelled (assumptions G, H, C2, R) | — |
| `substitute`, `cubes`, `size` | not modelled | — |
