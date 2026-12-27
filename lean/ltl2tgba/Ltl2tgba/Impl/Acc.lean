/-
Module: Implementation — acceptance cleanup

Marks matter only on the edges an accepting run takes infinitely often,
and those lie inside one strongly connected component that carries every
acceptance set.  `cleanAcc`

* removes the marks of edges between components and of edges inside
  components that miss some acceptance set, and
* drops acceptance sets that, inside the accepting components, are on
  every edge or are implied by a kept set, renumbering the kept ones.

Afterwards parallel edges that differed only in their marks are merged.

The components, the accepting flags and the kept sets are computed without
proof (Tarjan's algorithm, iteratively, with fuel) and then *checked*
(`check`): component numbers never increase along an edge, every
component flagged rejecting has a set missing from its internal edges, and
every dropped set is on all internal accepting edges or implied there by a
kept set.  When the check fails the pass returns its input, so the proof
(`Proof/Acc.lean`) relies only on the check.  Only transition-based
automata are cleaned.
-/

import Ltl2tgba.Impl.Post

namespace Ltl2tgba
namespace Acc

/-! ## Strongly connected components (unverified) -/

/-- The state of the iterative Tarjan search. -/
structure TState where
  index : Array Nat      -- 0: unvisited; otherwise DFS number + 1
  low : Array Nat
  onStack : Array Bool
  stack : List Nat
  comp : Array Nat
  nextIdx : Nat
  nextComp : Nat
  frames : List (Nat × List Nat)

/-- Pop the Tarjan stack down to `v`, numbering the popped states. -/
def popUntil (v c : Nat) : List Nat → Array Nat → Array Bool → List Nat × Array Nat × Array Bool
  | [], comp, on => ([], comp, on)
  | x :: rest, comp, on =>
      let comp := comp.set! x c
      let on := on.set! x false
      if x = v then (rest, comp, on) else popUntil v c rest comp on

/-- Visit a state: number it and push it. -/
def visit (A : GAut) (s : TState) (v : Nat) : TState :=
  { s with index := s.index.set! v (s.nextIdx + 1), low := s.low.set! v (s.nextIdx + 1),
           onStack := s.onStack.set! v true, stack := v :: s.stack, nextIdx := s.nextIdx + 1,
           frames := (v, (A.out v).map (·.dst)) :: s.frames }

/-- Run the search until the frame stack is empty. -/
def run (A : GAut) : Nat → TState → TState
  | 0, s => s
  | fuel + 1, s =>
      match s.frames with
      | [] => s
      | (v, w :: ws) :: fr =>
          let s := { s with frames := (v, ws) :: fr }
          if s.index.getD w 0 = 0 then run A fuel (visit A s w)
          else if s.onStack.getD w false then
            run A fuel { s with low := s.low.set! v (min (s.low.getD v 0) (s.index.getD w 0)) }
          else run A fuel s
      | (v, []) :: fr =>
          let s := { s with frames := fr }
          let s := if s.low.getD v 0 = s.index.getD v 0 then
              let (st, comp, on) := popUntil v s.nextComp s.stack s.comp s.onStack
              { s with stack := st, comp := comp, onStack := on, nextComp := s.nextComp + 1 }
            else s
          let s := match fr with
            | (u, _) :: _ => { s with low := s.low.set! u (min (s.low.getD u 0) (s.low.getD v 0)) }
            | [] => s
          run A fuel s

/-- Component numbers, in the order Tarjan's algorithm completes them, so
that a component's successors have numbers at most its own. -/
def components (A : GAut) : Array Nat :=
  let n := A.numStates
  let fuel := 2 * (n + A.edges.foldl (fun k es => k + es.length) 0) + 2
  let s0 : TState := ⟨Array.replicate n 0, Array.replicate n 0, Array.replicate n false, [],
    Array.replicate n 0, 0, 0, []⟩
  let s := (List.range n).foldl (fun s v =>
    if s.index.getD v 0 = 0 then run A fuel (visit A s v) else s) s0
  s.comp

/-! ## The checked data -/

/-- The component of a state. -/
def cls (C : Array Nat) (q : Nat) : Nat := C.getD q 0

/-- An edge of `q` stays inside the component of `q`. -/
def internal (C : Array Nat) (q : Nat) (e : IEdge) : Bool := cls C e.dst == cls C q

/-- The number of components. -/
def numComps (C : Array Nat) : Nat := C.foldl (fun m c => max m (c + 1)) 0

/-- For each component, the sets seen on its internal edges (unverified). -/
def seen (A : GAut) (C : Array Nat) : Array (List Nat) :=
  (List.range A.numStates).foldl (fun acc q =>
    (A.out q).foldl (fun acc e =>
      if internal C q e then acc.modify (cls C q) (e.marks ++ ·) else acc) acc)
    (Array.replicate (numComps C) [])

/-- For each component: `none` when it is flagged accepting, `some j` when
set `j` is claimed missing from its internal edges. -/
def flags (A : GAut) (C : Array Nat) : Array (Option Nat) :=
  (seen A C).map fun ms => (List.range A.numSets).find? (fun j => !(ms.contains j))

/-- Whether the component of `q` is flagged accepting. -/
def accOf (F : Array (Option Nat)) (C : Array Nat) (q : Nat) : Bool :=
  (F.getD (cls C q) none).isNone

/-- The marks of the internal edges of accepting components. -/
def accMarks (A : GAut) (C : Array Nat) (F : Array (Option Nat)) : List (List Nat) :=
  (List.range A.numStates).flatMap fun q =>
    ((A.out q).filter fun e => internal C q e && accOf F C q).map (·.marks)

/-- Set `j` is on every internal edge of the accepting components. -/
def everywhere (L : List (List Nat)) (j : Nat) : Bool := L.all (·.contains j)

/-- Set `k` implies set `j` on the internal edges of the accepting
components. -/
def implies (L : List (List Nat)) (k j : Nat) : Bool := L.all fun ms => !(ms.contains k) || ms.contains j

/-- The kept sets (unverified): greedily drop sets that are everywhere or
implied by a set not yet dropped. -/
def keep (A : GAut) (L : List (List Nat)) : List Nat :=
  let dropped := (List.range A.numSets).foldl (fun (D : List Nat) j =>
    if everywhere L j || (List.range A.numSets).any (fun k => k != j && !(D.contains k) && implies L k j)
    then j :: D else D) []
  let K := (List.range A.numSets).filter fun j => !(dropped.contains j)
  if K.isEmpty && A.numSets > 0 then [0] else K

/-- The checked properties. -/
def check (A : GAut) (C : Array Nat) (F : Array (Option Nat)) (K : List Nat) : Bool :=
  let L := accMarks A C F
  A.stateBased == false &&
  K.all (· < A.numSets) && K.length ≤ A.numSets && (A.numSets == 0 || !K.isEmpty) &&
  (List.range A.numStates).all (fun q => (A.out q).all fun e =>
    decide (cls C e.dst ≤ cls C q) &&
    (match F.getD (cls C q) none with
     | none => true
     | some j => decide (j < A.numSets) && (!(internal C q e) || !(e.marks.contains j)))) &&
  (List.range A.numSets).all fun j =>
    K.contains j || everywhere L j || K.any fun k => implies L k j

/-- The new marks of an internal edge of `q`. -/
def innerMarks (C : Array Nat) (F : Array (Option Nat)) (K : List Nat) (q : Nat) (e : IEdge) :
    List Nat :=
  if accOf F C q then (List.range K.length).filter fun t => e.marks.contains (K.getD t 0) else []

/-- The marks to put on edges between components entering each state
(unverified, any choice is correct): the marks that all internal edges
entering the state agree on, so that a later switch to state-based
acceptance need not split the state; none when they disagree. -/
def entryMarks (A : GAut) (C : Array Nat) (F : Array (Option Nat)) (K : List Nat) :
    Array (List Nat) :=
  let r := (List.range A.numStates).foldl (fun (acc : Array (Option (Option (List Nat)))) q =>
    (A.out q).foldl (fun acc e =>
      if internal C q e then
        let m := innerMarks C F K q e
        acc.modify e.dst fun
          | none => some (some m)
          | some (some m') => if m' = m then some (some m) else some none
          | some none => some none
      else acc) acc)
    (Array.replicate A.numStates none)
  r.map fun | some (some m) => m | _ => []

/-- The new marks of an edge of `q`.  Edges between components are taken
at most once by a run, so their marks do not matter; they get the entry
marks `T` of their destination, restricted to the kept sets. -/
def newMarks (T : Array (List Nat)) (C : Array Nat) (F : Array (Option Nat)) (K : List Nat)
    (q : Nat) (e : IEdge) : List Nat :=
  if internal C q e then innerMarks C F K q e
  else (T.getD e.dst []).filter (· < K.length)

/-- The automaton with the new marks. -/
def relabel (T : Array (List Nat)) (A : GAut) (C : Array Nat) (F : Array (Option Nat))
    (K : List Nat) : GAut :=
  { A with edges := (List.range A.numStates).toArray.map fun q =>
             (A.out q).map fun e => { e with marks := newMarks T C F K q e },
           numSets := K.length }

end Acc

/-- Acceptance cleanup. -/
def cleanAcc (A : GAut) : GAut :=
  let C := Acc.components A
  let F := Acc.flags A C
  let K := Acc.keep A (Acc.accMarks A C F)
  if Acc.check A C F K then mergeParallel (Acc.relabel (Acc.entryMarks A C F K) A C F K) else A

end Ltl2tgba
