/-
Module: Implementation — merging bisimilar states

Partition refinement: two states stay in one class while they have the
same marks and the same *signature*, the edges grouped by (class of the
destination, marks) with the labels of each group joined.  The quotient
has one state per class; a class behaves like any of its states.

The partition is computed without proof and then *checked*
(`stableCheck`): every state has the signature and marks of its class's
representative.  When the check fails the pass returns the automaton
unchanged, so the proof (`Proof/Bisim.lean`) relies only on the check.
-/

import Std.Data.HashMap
import Ltl2tgba.Impl.Post

namespace Ltl2tgba
namespace Bisim

/-- The class of a state. -/
def cls (C : Array Nat) (q : Nat) : Nat := C.getD q 0

/-- Order on (class, marks) keys, for a canonical signature. -/
def keyLe (a b : IEdge) : Bool :=
  a.dst < b.dst || (a.dst == b.dst && decide (a.marks ≤ b.marks))

/-- The signature of state `q`: its edges with destinations replaced by
classes, parallel edges merged, in a canonical order. -/
def sig (A : GAut) (C : Array Nat) (q : Nat) : List IEdge :=
  (((A.out q).map fun e => { e with dst := cls C e.dst }).foldl
    (fun acc e => insertEdge e acc) []).mergeSort keyLe

/-- Number states by a key, in order of first occurrence. -/
def number {κ : Type} [BEq κ] [Hashable κ] (keys : List κ) : Array Nat :=
  let r := keys.foldl (fun (acc : Std.HashMap κ Nat × Array Nat) k =>
    match acc.1[k]? with
    | some n => (acc.1, acc.2.push n)
    | none => (acc.1.insert k acc.1.size, acc.2.push acc.1.size)) (∅, #[])
  r.2

/-- One refinement: classes by (marks, signature). -/
def refineStep (A : GAut) (C : Array Nat) : Array Nat :=
  number ((List.range A.numStates).map fun q => (A.marksOf q, sig A C q))

/-- The number of classes. -/
def numClasses (C : Array Nat) : Nat := C.foldl (fun m c => max m (c + 1)) 0

/-- Refine until the number of classes is stable. -/
def partitionLoop (A : GAut) : Nat → Array Nat → Array Nat
  | 0, C => C
  | fuel + 1, C =>
      let C' := refineStep A C
      if numClasses C' = numClasses C then C' else partitionLoop A fuel C'

/-- The partition. -/
def partition (A : GAut) : Array Nat :=
  partitionLoop A (A.numStates + 1)
    (number ((List.range A.numStates).map fun q => A.marksOf q))

/-- A representative of each class: its first state. -/
def reps (A : GAut) (C : Array Nat) : Array Nat :=
  (List.range A.numStates).foldl (fun (R : Array Nat) q =>
    let c := cls C q
    if c < R.size then R else (R ++ Array.replicate (c + 1 - R.size) q).set! c q)
    #[]

/-- The checked stability property. -/
def stableCheck (A : GAut) (C R : Array Nat) : Bool :=
  (List.range A.numStates).all fun q =>
    let r := R.getD (cls C q) 0
    cls C r == cls C q && A.marksOf q == A.marksOf r && sig A C q == sig A C r

/-- The quotient as a symbolic automaton over classes. -/
def quotientSAut (A : GAut) (C R : Array Nat) : SAut Nat where
  init := cls C A.start
  succ c := (A.out (R.getD c 0)).map fun e => (cls C e.dst, e.label, e.marks)
  smarks c := A.marksOf (R.getD c 0)
  numSets := A.numSets

end Bisim

/-- Merge bisimilar states. -/
def bisim (A : GAut) (limit : Nat) : Except String GAut :=
  let C := Bisim.partition A
  let R := Bisim.reps A C
  if Bisim.stableCheck A C R then do
    let (_, B) ← explore (Bisim.quotientSAut A C R) limit A.stateBased
    return mergeParallel B
  else .ok A

end Ltl2tgba
