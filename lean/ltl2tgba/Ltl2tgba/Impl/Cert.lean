/-
Module: Implementation — certified language inclusion

A checker for language inclusion between two explicit automata `A` and
`B`, driven by an untrusted certificate.  The certificate is a delayed
simulation with owed sets and ranks: an entry relates a state `p` of `A`
to a state `q` of `B` together with the list `owed` of acceptance sets
that `A` has visited since `B` last caught up, and a rank.  Every edge of
`p` must be matched, on every letter it reads, by edges of `q` into an
entry for the two destinations and the new owed list.  While the owed
list stays non-empty the rank must not grow, and must shrink on every step
where `A` visits an acceptance set, so along an accepting run of `A` the
debt of `B` cannot be postponed forever (a fair simulation).

Nothing here computes a certificate: they come from outside, and the
proof (`Proof/Cert.lean`) relies only on `checkIncl` returning `true`.
The checker uses lists, a search tree and structural recursion only, so
that the kernel can evaluate it when a certificate is checked by
`decide +kernel` (the `Bdd` operations use well-founded recursion, so
the checker has its own label operations).  Entries are looked up in a
balanced tree built from the certificate, which must therefore be sorted
by `(p, q, owed)`; an unsorted certificate may be rejected, never wrongly
accepted.
-/

import Ltl2tgba.Impl.Explore

namespace Ltl2tgba
namespace Cert

/-- One certificate entry: state `p` of `A`, state `q` of `B`, the
acceptance sets `B` still owes (sorted, no duplicates) and a rank. -/
structure Entry where
  p : Nat
  q : Nat
  owed : List Nat
  rank : Nat
  deriving Repr, Inhabited, DecidableEq

end Cert

/-- A certificate: a list of entries. -/
abbrev InclCert := List Cert.Entry

namespace Cert

/-- Entries arranged as a search tree, ordered by `(p, q, owed)`.  The
order only makes the search fast; soundness does not depend on it. -/
inductive Tree where
  | leaf
  | node (l : Tree) (x : Entry) (r : Tree)
  deriving Repr, Inhabited

/-- The entries of a tree. -/
def Tree.toList : Tree → List Entry
  | .leaf => []
  | .node l x r => l.toList ++ x :: r.toList

/-- Lexicographic order on lists of numbers. -/
def listLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (decide (a = b) && listLt as bs)

/-- Lexicographic order on keys `(p, q, owed)`. -/
def keyLt (p q : Nat) (o : List Nat) (p' q' : Nat) (o' : List Nat) : Bool :=
  decide (p < p') || (decide (p = p') && (decide (q < q') || (decide (q = q') && listLt o o')))

/-- The rank of an entry for `(p, q, owed)` found by searching the tree. -/
def Tree.find : Tree → Nat → Nat → List Nat → Option Nat
  | .leaf, _, _, _ => none
  | .node l x r, p, q, owed =>
      if x.p = p ∧ x.q = q ∧ x.owed = owed then some x.rank
      else if keyLt p q owed x.p x.q x.owed then l.find p q owed else r.find p q owed

/-- A balanced tree of the first `n` entries of `l`, and the rest of `l`;
`fuel` bounds the depth. -/
def Tree.build : Nat → Nat → List Entry → Tree × List Entry
  | 0, _, l => (.leaf, l)
  | _ + 1, 0, l => (.leaf, l)
  | fuel + 1, n + 1, l =>
      let a := Tree.build fuel (n / 2) l
      match a.2 with
      | [] => (a.1, [])
      | x :: rest =>
          let b := Tree.build fuel (n - n / 2) rest
          (.node a.1 x b.1, b.2)

/-- The balanced tree of a list sorted by `keyLt`. -/
def Tree.ofList (C : InclCert) : Tree := (Tree.build C.length C.length C).1

/-- The owed list after a step: sets below `n` that were owed or visited
by `A` (`ma`), and that `B` does not visit (`mb`).  Sorted, no duplicates. -/
def succOwed (n : Nat) (owed ma mb : List Nat) : List Nat :=
  (List.range n).filter fun j => (owed.contains j || ma.contains j) && !mb.contains j

/-- Some set below `n` is in `m`. -/
def hasSet (n : Nat) (m : List Nat) : Bool := m.any fun j => decide (j < n)

/-- A destination entry is acceptable: it exists and, while debt is
carried over, its rank is not larger, and smaller when `A` visits a set
(`visit`). -/
def rankOk (owed owed' : List Nat) (r : Nat) (visit : Bool) : Option Nat → Bool
  | some r' => owed.isEmpty || owed'.isEmpty || (decide (r' ≤ r) && (!visit || decide (r' < r)))
  | none => false

/-! Label operations by structural recursion, so that the kernel can
evaluate them (the `Bdd` operations of `Impl/Bdd.lean` use well-founded
recursion).  They need neither ordering nor reducedness. -/

/-- The label with proposition `v` fixed to `b`. -/
def restrict (v : Nat) (b : Bool) : Bdd → Bdd
  | .tt => .tt
  | .ff => .ff
  | .node w lo hi =>
      if w = v then (if b then restrict v b hi else restrict v b lo)
      else .node w (restrict v b lo) (restrict v b hi)

/-- Disjunction, by recursion on the first argument. -/
def bor : Bdd → Bdd → Bdd
  | .tt, _ => .tt
  | .ff, g => g
  | .node v lo hi, g => .node v (bor lo (restrict v false g)) (bor hi (restrict v true g))

/-- The value given to a proposition by a partial assignment. -/
def lk : List (Nat × Bool) → Nat → Option Bool
  | [], _ => none
  | (w, b) :: asg, v => if w = v then some b else lk asg v

/-- `g` holds under every valuation extending the assignment. -/
def valid (asg : List (Nat × Bool)) : Bdd → Bool
  | .tt => true
  | .ff => false
  | .node v lo hi =>
      match lk asg v with
      | some true => valid asg hi
      | some false => valid asg lo
      | none => valid ((v, false) :: asg) lo && valid ((v, true) :: asg) hi

/-- `f` implies `g` under every valuation extending the assignment. -/
def implies (asg : List (Nat × Bool)) (g : Bdd) : Bdd → Bool
  | .tt => valid asg g
  | .ff => true
  | .node v lo hi =>
      match lk asg v with
      | some true => implies asg g hi
      | some false => implies asg g lo
      | none => implies ((v, false) :: asg) g lo && implies ((v, true) :: asg) g hi

/-- `GAut.out` through a list. -/
def outL (A : GAut) (q : Nat) : List IEdge := A.edges.toList.getD q []

/-- `GAut.marksOf` through a list. -/
def marksL (A : GAut) (q : Nat) : List Nat := A.stateMarks.toList.getD q []

/-- `outL` by array access, for compiled code (`outL_eq_fast`). -/
def outLFast (A : GAut) (q : Nat) : List IEdge := A.edges.getD q []

/-- `marksL` by array access, for compiled code (`marksL_eq_fast`). -/
def marksLFast (A : GAut) (q : Nat) : List Nat := A.stateMarks.getD q []

/-- Compiled code uses array access; the kernel keeps the list form. -/
@[csimp] theorem outL_eq_fast : @outL = @outLFast := by
  funext A q
  simp [outL, outLFast, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

@[csimp] theorem marksL_eq_fast : @marksL = @marksLFast := by
  funext A q
  simp [marksL, marksLFast, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- The labels of the edges of `x.q` in `B` that can match edge `e` of
`x.p` in `A`. -/
def matching (A B : GAut) (T : Tree) (x : Entry) (e : IEdge) : Bdd :=
  (outL B x.q).foldl (fun acc e' =>
    let ma := e.marks ++ marksL A x.p
    let o := succOwed A.numSets x.owed ma (e'.marks ++ marksL B x.q)
    if rankOk x.owed o x.rank (hasSet A.numSets ma) (T.find e.dst e'.dst o) then
      bor acc e'.label
    else acc) .ff

/-- Every edge of `x.p` is matched. -/
def entryOk (A B : GAut) (T : Tree) (x : Entry) : Bool :=
  (outL A x.p).all fun e => implies [] (matching A B T x e) e.label

end Cert

/-- The certificate tree `T` shows that every word accepted by `A` is
accepted by `B`. -/
def checkTree (A B : GAut) (T : Cert.Tree) : Bool :=
  decide (A.numSets = B.numSets) && (T.find A.start B.start []).isSome &&
    T.toList.all (Cert.entryOk A B T)

/-- The certificate `C`, sorted by `(p, q, owed)` for speed, shows that
every word accepted by `A` is accepted by `B`. -/
def checkIncl (A B : GAut) (C : InclCert) : Bool :=
  checkTree A B (Cert.Tree.ofList C)

/-- Two certificates show that `A` and `B` accept the same words. -/
def checkEquiv (A B : GAut) (C1 C2 : InclCert) : Bool :=
  checkIncl A B C1 && checkIncl B A C2

end Ltl2tgba
