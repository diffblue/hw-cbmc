/-
Module: Specification — the computed table, abstractly

The computed table (`cache_lookup`, `cache_insert`) is not modelled as a
hash table.  It is an arbitrary state type `C` with a lookup and an insert
operation (`CacheOps`), about which exactly one thing is assumed,
`Transparent`: a lookup after an insert returns either the entry just
inserted for the same key, or an entry that the lookup would already have
returned before the insert.  So the table may forget entries at any time
(the C++ overwrites a slot on a collision), but it never invents one.  This
is assumption C1 of the README: the C++ compares the whole key
`(op, f, g, h)` before returning `result`.

`EntryOK` says what a correct entry for a key is: the specification of the
operation the key names, for well-formed arguments.  `CacheInv` says that
every entry in the table is correct.  It holds for the empty table, and the
correctness theorems show that every operation preserves it.
-/

import HwBdd.Spec.Bdd

namespace HwBdd

/-- The operation codes `opt` of the computed table; `rename id` is
`OP_RENAME_BASE + id`. -/
inductive Op where
  | conj | xor | ite | exist | andExist | restrict
  | rename (id : Nat)
  deriving DecidableEq, Repr

/-- A key `(op, f, g, h)` of the computed table. -/
structure Key where
  op : Op
  f : Edge
  g : Edge
  h : Edge
  deriving DecidableEq, Repr

/-- The computed table, as an abstract state with a lookup and an insert. -/
structure CacheOps (C : Type) where
  lookup : C → Key → Option Edge
  insert : C → Key → Edge → C

/-- Assumption C1 (memoisation transparency): a lookup after an insert
returns the entry just inserted, for the same key, or one that was there
before. -/
def CacheOps.Transparent {C : Type} (K : CacheOps C) : Prop :=
  ∀ c k r k' r', K.lookup (K.insert c k r) k' = some r' →
    (k' = k ∧ r' = r) ∨ K.lookup c k' = some r'

/-- `restrict` never introduces a variable: the result depends only on
variables the argument depends on. -/
def SuppSub (f r : Edge) : Prop :=
  ∀ v, Indep f.eval v → Indep r.eval v

/-- What a correct entry `r` for key `k` is, given the variable order `O`
and the registered rename maps `maps` (`rename_maps`). -/
def EntryOK (O : Order) (maps : Nat → Nat → Nat) (k : Key) (r : Edge) :
    Prop :=
  match k.op with
  | .conj => WF O k.f → WF O k.g →
      WF O r ∧ ∀ a, r.eval a = (k.f.eval a && k.g.eval a)
  | .xor => WF O k.f → WF O k.g →
      WF O r ∧ ∀ a, r.eval a = (k.f.eval a ^^ k.g.eval a)
  | .ite => WF O k.f → WF O k.g → WF O k.h →
      WF O r ∧ ∀ a, r.eval a = (if k.f.eval a then k.g.eval a else k.h.eval a)
  | .exist => WF O k.f → IsCube O k.g →
      WF O r ∧ ∀ a, r.eval a = exQ (cubeVars k.g) k.f.eval a
  | .andExist => WF O k.f → WF O k.g → IsCube O k.h →
      WF O r ∧
        ∀ a, r.eval a = exQ (cubeVars k.h) (fun b => k.f.eval b && k.g.eval b) a
  | .restrict => WF O k.f → WF O k.g →
      WF O r ∧ (∀ a, k.g.eval a = true → r.eval a = k.f.eval a) ∧ SuppSub k.f r
  | .rename id => WF O k.f →
      WF O r ∧ ∀ a, r.eval a = renameFn (maps id) k.f.eval a

/-- Every entry of the table is correct. -/
def CacheInv {C : Type} (O : Order) (maps : Nat → Nat → Nat) (K : CacheOps C)
    (c : C) : Prop :=
  ∀ k r, K.lookup c k = some r → EntryOK O maps k r

end HwBdd
