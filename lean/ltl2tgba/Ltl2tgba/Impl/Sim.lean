/-
Module: Implementation — merging states that simulate each other

Direct simulation: `q'` simulates `q` when `q'` has at least the marks of
`q`, and every edge of `q` is matched, on every letter it reads, by edges
of `q'` with at least the same marks into states that simulate the
destination.  States that simulate each other are merged: each state is
replaced by its *representative*, the first state related to it in both
directions.

The relation is computed by refinement without proof and then *checked*
(`simCheck`); when the check fails, or the automaton is large, the pass
returns the automaton unchanged, so the proof (`Proof/Sim.lean`) relies
only on the check.
-/

import Ltl2tgba.Impl.Post

namespace Ltl2tgba
namespace Sim

/-- `R[q][q']`: `q'` simulates `q`. -/
abbrev Rel := Array (Array Bool)

def rel (R : Rel) (q q' : Nat) : Bool := (R.getD q #[]).getD q' false

/-- All marks of `m` are in `m'`. -/
def subMarks (m m' : List Nat) : Bool := m.all fun x => m'.contains x

/-- The labels of the edges of `q'` that can match edge `e` of `q`. -/
def matching (A : GAut) (R : Rel) (e : IEdge) (q' : Nat) : Bdd :=
  (A.out q').foldl (fun acc e' =>
    if subMarks e.marks e'.marks && rel R e.dst e'.dst then acc.or e'.label else acc) .ff

/-- Every edge of `q` is matched by edges of `q'`. -/
def covered (A : GAut) (R : Rel) (q q' : Nat) : Bool :=
  (A.out q).all fun e => e.label.and (matching A R e q').not = .ff

/-- One refinement step on the rows of the states marked in `dirty`. -/
def refineStep (A : GAut) (R : Rel) (dirty : Array Bool) : Rel :=
  (List.range A.numStates).toArray.map fun q =>
    if dirty.getD q false then
      (List.range A.numStates).toArray.map fun q' => rel R q q' && covered A R q q'
    else R.getD q #[]

/-- Refine to a fixpoint.  The row of a state depends only on the rows of
its successors, so it is recomputed only when one of those changed in the
previous round. -/
def loop (A : GAut) : Nat → Rel → Array Bool → Rel
  | 0, R, _ => R
  | fuel + 1, R, dirty =>
      let R' := refineStep A R dirty
      let changed := (List.range A.numStates).toArray.map fun q => R'.getD q #[] != R.getD q #[]
      if changed.any id then
        loop A fuel R' ((List.range A.numStates).toArray.map fun q =>
          (A.out q).any fun e => changed.getD e.dst false)
      else R

/-- The simulation relation candidate. -/
def relation (A : GAut) : Rel :=
  let R0 : Rel := (List.range A.numStates).toArray.map fun q =>
    (List.range A.numStates).toArray.map fun q' => subMarks (A.marksOf q) (A.marksOf q')
  loop A (A.numStates * A.numStates + 1) R0 (Array.replicate A.numStates true)

/-- The checked simulation property. -/
def simCheck (A : GAut) (R : Rel) : Bool :=
  (List.range A.numStates).all fun q => (List.range A.numStates).all fun q' =>
    !(rel R q q') || (subMarks (A.marksOf q) (A.marksOf q') && covered A R q q')

/-- The representative of a state: the first state simulating it both
ways, or itself. -/
def rep (A : GAut) (R : Rel) (q : Nat) : Nat :=
  match (List.range A.numStates).find? fun q' => rel R q q' && rel R q' q with
  | some q' => q'
  | none => q

/-- The quotient: states are representatives. -/
def quotientSAut (A : GAut) (R : Rel) : SAut Nat where
  init := rep A R A.start
  succ c := (A.out c).map fun e => (rep A R e.dst, e.label, e.marks)
  smarks c := A.marksOf c
  numSets := A.numSets

end Sim

/-- The largest automaton simulation reduction is attempted on. -/
def simLimit : Nat := 400

/-- Merge states that simulate each other. -/
def simReduce (A : GAut) (limit : Nat) : Except String GAut :=
  if A.numStates ≤ simLimit then
    let R := Sim.relation A
    if Sim.simCheck A R then do
      let (_, B) ← explore (Sim.quotientSAut A R) limit A.stateBased
      return mergeParallel B
    else .ok A
  else .ok A

end Ltl2tgba
