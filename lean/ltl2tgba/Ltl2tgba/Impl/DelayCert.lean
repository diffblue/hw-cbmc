/-
Module: Implementation — certified language inclusion with bounded delay

A checker for language inclusion between two explicit automata `A` and
`B` in which `B` may answer the steps of `A` up to `d` steps late.  It
extends the fair-simulation checker of `Impl/Cert.lean`, whose label
operations, owed-set update (`succOwed`) and rank rule (`rankOk`) it
reuses.

A certificate entry is a game position `(p, buf, q, owed)` with a rank:
`p` is the current state of `A`, `buf` the steps of `A` that `B` has not
answered yet (oldest first), `q` the current state of `B` and `owed` the
acceptance sets `B` still owes.  A step is recorded as a pair `(s, k)`:
`A` took edge number `k` of state `s`.  In a round `A` takes any edge of
`p`, which is appended to the buffer.  While the buffer then holds at most
`d` steps nothing else happens, and the destination entry must exist.
Otherwise `B` answers the oldest step: on every letter of that step's
edge, some edge of `q` reading the letter must lead to an entry for the
new position.  The marks of `A`'s step count when the step is answered,
so the owed list and the rank rule are those of `Impl/Cert.lean`, applied
to the answered step.

`B` knows the edges of the buffered steps but not their letters, apart
from the letter of the step it answers.  When the edges of `A` are
refined so that each label lies in one class of letters that `B`'s labels
do not separate, this loses nothing; such a refinement is shown
equivalent to `A` by a plain certificate, and `InclProof` chains the two.

Nothing here computes a certificate, and the proof
(`Proof/DelayCert.lean`) relies only on `checkDelay` returning `true`.  As
in `Impl/Cert.lean` the checker uses lists, a search tree sorted by
`(p, buf, q, owed)` and structural recursion only, so that the kernel can
evaluate it.
-/

import Ltl2tgba.Impl.Cert

namespace Ltl2tgba
namespace Delay

/-- One certificate entry: state `p` of `A`, the unanswered steps `buf`
of `A` (pairs of a state and an edge index, oldest first), state `q` of
`B`, the acceptance sets `B` still owes (sorted, no duplicates) and a
rank. -/
structure Entry where
  p : Nat
  buf : List (Nat × Nat)
  q : Nat
  owed : List Nat
  rank : Nat
  deriving Repr, Inhabited, DecidableEq

end Delay

/-- A bounded-delay certificate: a list of entries. -/
abbrev DelayCert := List Delay.Entry

namespace Delay

/-- Entries arranged as a search tree, ordered by `(p, buf, q, owed)`.
The order only makes the search fast; soundness does not depend on it. -/
inductive Tree where
  | leaf
  | node (l : Tree) (x : Entry) (r : Tree)
  deriving Repr, Inhabited

/-- The entries of a tree. -/
def Tree.toList : Tree → List Entry
  | .leaf => []
  | .node l x r => l.toList ++ x :: r.toList

/-- Lexicographic order on lists of pairs of numbers. -/
def bufLt : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | (a, b) :: as, (c, d) :: bs =>
      decide (a < c) || (decide (a = c) && (decide (b < d) || (decide (b = d) && bufLt as bs)))

/-- Lexicographic order on keys `(p, buf, q, owed)`. -/
def keyLt (p : Nat) (b : List (Nat × Nat)) (q : Nat) (o : List Nat)
    (p' : Nat) (b' : List (Nat × Nat)) (q' : Nat) (o' : List Nat) : Bool :=
  decide (p < p') || (decide (p = p') && (bufLt b b' || (decide (b = b') &&
    (decide (q < q') || (decide (q = q') && Cert.listLt o o')))))

/-- The rank of an entry for `(p, buf, q, owed)` found by searching the
tree. -/
def Tree.find : Tree → Nat → List (Nat × Nat) → Nat → List Nat → Option Nat
  | .leaf, _, _, _, _ => none
  | .node l x r, p, b, q, owed =>
      if x.p = p ∧ x.buf = b ∧ x.q = q ∧ x.owed = owed then some x.rank
      else if keyLt p b q owed x.p x.buf x.q x.owed then l.find p b q owed
      else r.find p b q owed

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
def Tree.ofList (C : DelayCert) : Tree := (Tree.build C.length C.length C).1

/-- Edge number `k` of state `s` of `A`. -/
def edgeAt (A : GAut) (s k : Nat) : Option IEdge := (Cert.outL A s)[k]?

/-- `f k e` holds for every element `e` of the list, `k` counting from
the given start. -/
def allIdx (f : Nat → IEdge → Bool) : Nat → List IEdge → Bool
  | _, [] => true
  | k, e :: es => f k e && allIdx f (k + 1) es

/-- The labels of the edges of `x.q` in `B` that can answer the step of
`A` along `e0` from `s0`, leading to the position `(dst, rest, ·, ·)`. -/
def answers (A B : GAut) (T : Tree) (x : Entry) (dst : Nat) (rest : List (Nat × Nat))
    (s0 : Nat) (e0 : IEdge) : Bdd :=
  (Cert.outL B x.q).foldl (fun acc e' =>
    let ma := e0.marks ++ Cert.marksL A s0
    let o := Cert.succOwed A.numSets x.owed ma (e'.marks ++ Cert.marksL B x.q)
    if Cert.rankOk x.owed o x.rank (Cert.hasSet A.numSets ma) (T.find dst rest e'.dst o) then
      Cert.bor acc e'.label
    else acc) .ff

/-- The move of `A` along edge number `k` of `x.p`, which is `e`, is
answered. -/
def moveOk (A B : GAut) (T : Tree) (d : Nat) (x : Entry) (k : Nat) (e : IEdge) : Bool :=
  let b2 := x.buf ++ [(x.p, k)]
  if b2.length ≤ d then
    Cert.rankOk x.owed x.owed x.rank false (T.find e.dst b2 x.q x.owed)
  else
    match b2 with
    | [] => false
    | (s0, k0) :: rest =>
        match edgeAt A s0 k0 with
        | none => false
        | some e0 => Cert.implies [] (answers A B T x e.dst rest s0 e0) e0.label

/-- Every move of `A` from `x.p` is answered. -/
def entryOk (A B : GAut) (T : Tree) (d : Nat) (x : Entry) : Bool :=
  allIdx (moveOk A B T d x) 0 (Cert.outL A x.p)

end Delay

/-- The certificate tree `T` shows that every word accepted by `A` is
accepted by `B`, with `B` lagging at most `d` steps. -/
def checkDelayTree (A B : GAut) (d : Nat) (T : Delay.Tree) : Bool :=
  decide (A.numSets = B.numSets) && (T.find A.start [] B.start []).isSome &&
    T.toList.all (Delay.entryOk A B T d)

/-- The certificate `C`, sorted by `(p, buf, q, owed)` for speed, shows
that every word accepted by `A` is accepted by `B`, with `B` lagging at
most `d` steps. -/
def checkDelay (A B : GAut) (d : Nat) (C : DelayCert) : Bool :=
  checkDelayTree A B d (Delay.Tree.ofList C)

/-- Evidence for language inclusion: a plain certificate, a bounded-delay
certificate, or a chain through an intermediate automaton. -/
inductive InclProof where
  | plain (C : InclCert)
  | delay (d : Nat) (C : DelayCert)
  | trans (M : GAut) (P1 P2 : InclProof)

/-- The evidence shows that every word accepted by `A` is accepted by
`B`. -/
def checkProof : GAut → GAut → InclProof → Bool
  | A, B, .plain C => checkIncl A B C
  | A, B, .delay d C => checkDelay A B d C
  | A, B, .trans M P1 P2 => checkProof A M P1 && checkProof M B P2

/-- Evidence in both directions shows that `A` and `B` accept the same
words. -/
def checkEquivProof (A B : GAut) (P1 P2 : InclProof) : Bool :=
  checkProof A B P1 && checkProof B A P2

end Ltl2tgba
