/-
Module: Implementation — removing useless states

A state is useless when no accepting run passes through it.  `prune`
over-approximates the useful states by the greatest set `K` such that
from every state of `K` and for every acceptance set `j`, an edge carrying
`j` can be reached inside `K` (Emerson–Lei).  It iterates
`K := K ∩ ⋂_j Reach_j(K)`, and then keeps only the edges into `K`.

`Reach_j(K)` is computed by a backward search; its closure is *checked*
(`closedCheck`), and when the check fails the pass uses `K` itself, so the
proof (`Proof/Prune.lean`) relies only on the checked property.
-/

import Ltl2tgba.Impl.Explore

namespace Ltl2tgba

namespace Prune

/-- The marks an edge of state `q` counts with: its own and those of `q`. -/
def edgeMarks (A : GAut) (q : Nat) (e : IEdge) : List Nat := e.marks ++ A.marksOf q

/-- Membership in a set given as a Boolean array. -/
def mem (S : Array Bool) (q : Nat) : Bool := S.getD q false

/-- The states of `K` with an edge into `K` that satisfies `p`. -/
def base (A : GAut) (K : Array Bool) (p : Nat → IEdge → Bool) : Array Bool :=
  (List.range A.numStates).toArray.map fun q =>
    mem K q && (A.out q).any fun e => mem K e.dst && p q e

/-- Predecessors of each state. -/
def preds (A : GAut) : Array (List Nat) :=
  (List.range A.numStates).foldl (fun acc q =>
    (A.out q).foldl (fun acc e => acc.modify e.dst (q :: ·)) acc)
    (Array.replicate A.numStates [])

/-- Backward search from `R`: add the `K`-predecessors of members. -/
def search (K : Array Bool) (pr : Array (List Nat)) :
    Nat → List Nat → Array Bool → Array Bool
  | 0, _, R => R
  | _ + 1, [], R => R
  | fuel + 1, q :: todo, R =>
      let new := (pr.getD q []).filter fun p => mem K p && !(mem R p)
      search K pr fuel (new ++ todo) (new.foldl (fun R p => R.set! p true) R)

/-- The checked closure property of a candidate `R` for base `B`:
`B ⊆ R`, and a state of `K` with an edge into `K ∩ R` is in `R`. -/
def closedCheck (A : GAut) (K B R : Array Bool) : Bool :=
  (List.range A.numStates).all fun q =>
    (!(mem B q) || mem R q) &&
    (!(mem K q && (A.out q).any fun e => mem K e.dst && mem R e.dst) || mem R q)

/-- The states of `K` that reach, inside `K`, an edge satisfying `p`; `K`
itself if the search result fails the check. -/
def reach (A : GAut) (K : Array Bool) (pr : Array (List Nat)) (p : Nat → IEdge → Bool) :
    Array Bool :=
  let B := base A K p
  let start := (List.range A.numStates).filter (mem B)
  let R := search K pr (A.numStates * (A.numStates + 1) + 1) start B
  if closedCheck A K B R then R else K

/-- The conditions on edges whose reachability every useful state needs:
one per acceptance set, or just some edge when there is none. -/
def conds (A : GAut) : List (Nat → IEdge → Bool) :=
  if A.numSets = 0 then [fun _ _ => true]
  else (List.range A.numSets).map fun j => fun q e => (edgeMarks A q e).contains j

/-- One refinement step. -/
def refine (A : GAut) (pr : Array (List Nat)) (K : Array Bool) : Array Bool :=
  let Rs := (conds A).map (reach A K pr)
  (List.range A.numStates).toArray.map fun q => mem K q && Rs.all fun R => mem R q

/-- Iterate refinement. -/
def iterate (A : GAut) (pr : Array (List Nat)) : Nat → Array Bool → Array Bool
  | 0, K => K
  | fuel + 1, K =>
      let K' := refine A pr K
      if K' = K then K else iterate A pr fuel K'

/-- The useful-state over-approximation. -/
def useful (A : GAut) : Array Bool :=
  iterate A (preds A) (A.numStates + 1) (Array.replicate A.numStates true)

/-- The automaton restricted to edges into `K`, as a symbolic automaton. -/
def restrictSAut (A : GAut) (K : Array Bool) : SAut Nat where
  init := A.start
  succ q := ((A.out q).filter fun e => mem K e.dst).map fun e => (e.dst, e.label, e.marks)
  smarks q := A.marksOf q
  numSets := A.numSets

end Prune

/-- Remove useless states. -/
def prune (A : GAut) (limit : Nat) : Except String GAut := do
  let (_, B) ← explore (Prune.restrictSAut A (Prune.useful A)) limit A.stateBased
  return B

end Ltl2tgba
