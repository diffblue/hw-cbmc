/-
Module: Implementation — the successors of a tableau state, with a
label representation chosen by label size

`succsFast` computes `succs` (`Impl/Succs.lean`).  It first runs the
generic successor computation (`Impl/SuccsG.lean`) on `Bdd` trees, which
are fastest for small labels, checking the size of the labels of
products and kept choices (`Impl/BddFuel.lean`).  When a label reaches
`treeLimit` nodes it gives up and starts again with hash-consed labels
(`Impl/Arena.lean`), on which the cost of an operation depends on the
number of distinct subfunctions instead of the size of the trees.  Both
runs compute the choices of `succs` (`Proof/SuccsFast.lean`), so the
choice of representation only affects the running time.
-/

import Ltl2tgba.Impl.SuccsG
import Ltl2tgba.Impl.BddFuel
import Ltl2tgba.Impl.Arena

namespace Ltl2tgba

/-- The largest label, in decision nodes, kept as a tree. -/
def treeLimit : Nat := 200

/-- `Bdd` trees while no label grows beyond `treeLimit`. -/
instance : LabelAlg Fuel Bdd where
  tt := .tt
  ff := .ff
  isFF b := b matches .ff
  and s x y := if s.n = 0 then (.ff, s) else (x.and y, s)
  or s x y := if s.n = 0 then (.ff, s) else (x.or y, s)
  andNot s x y := if s.n = 0 then (.ff, s) else (x.andNot y, s)
  ofBdd s b := (b, s)
  toBdd _ b := b
  check s b := if Bdd.within treeLimit b then s else ⟨0⟩

/-- Hash-consed labels. -/
instance : LabelAlg Arena Nat where
  tt := 1
  ff := 0
  isFF x := x == 0
  check s _ := s
  and := Arena.and
  or := Arena.or
  andNot := Arena.andNot
  ofBdd := Arena.ofBdd
  toBdd := Arena.toBdd

/-- The budget, in visited decision nodes, of the tree representation for
one state. -/
def treeBudget : Nat := 10000000

/-- `succsRaw`: trees while the budget lasts, else shared labels. -/
def succsRawFast (live : NSere → Bool) (Y : List Nnf) : List IChoice :=
  match hsuccsRaw (⟨1⟩ : Fuel) live Y with
  | (r, f) => if 0 < f.n then r else (hsuccsRaw Arena.empty live Y).1

/-- As `succs`. -/
def succsFast (live : NSere → Bool) (Y : List Nnf) : List Choice :=
  let tbl := Y.flatMap cands
  mergeChoices ((succsRawFast live Y).map fun c =>
    ⟨c.label, reduceState (c.next.toList tbl), canon (c.pending.toList tbl)⟩)

end Ltl2tgba
