/-
Module: Implementation — a size limit for tree labels

`Fuel` is the state of the tree representation of labels in the generic
successor computation (`Impl/SuccsG.lean`, `Impl/SuccsFast.lean`): it is
positive while every label checked had fewer nodes than a limit, and 0
once one had not.  `within` counts the nodes of a tree, stopping at the
limit, so a check costs at most the limit.
-/

import Ltl2tgba.Impl.Bdd

namespace Ltl2tgba

/-- Positive while the labels stay small. -/
structure Fuel where
  n : Nat

namespace Bdd

/-- What is left of budget `k` after counting the nodes of a tree. -/
def left : Nat → Bdd → Nat
  | 0, _ => 0
  | k + 1, .node _ lo hi => left (left k lo) hi
  | k + 1, _ => k + 1

/-- A tree has fewer than `k` nodes. -/
def within (k : Nat) (b : Bdd) : Bool := 0 < left k b

end Bdd

end Ltl2tgba
