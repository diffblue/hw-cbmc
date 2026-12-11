/-
Module: Implementation — pruning edges dominated by simulation

An edge `e'` of a state dominates an edge `e` of the same state when `e'`
has at least the marks of `e` and its destination simulates the
destination of `e` (direct simulation, `Impl/Sim.lean`).  On the letters
that `e'` reads, `e` is then not needed: a run taking `e` can take `e'`
instead and continue from a state that simulates where it would have
been.  So each edge loses the letters read by the new labels of the edges
that dominate it (computed by fixpoint iteration from the old labels),
and edges left with no letter are dropped.  Edges that dominate each
other are ordered by their position, so that only one of them is pruned.

The new edges are computed without proof and then *checked* (`check`):
every new edge reads only letters of an old edge of its state with the
same destination and marks, and every old edge is covered, letter by
letter, by new edges of its state with at least its marks into its
destination or into a state related to it.  When the check or the
simulation check fails, or the automaton is large, the pass returns the
automaton unchanged, so the proof (`Proof/SimPrune.lean`) relies only on
the checks.
-/

import Ltl2tgba.Impl.Sim

namespace Ltl2tgba
namespace SimPrune

open Sim

/-- Edge `e'` (position `j`) dominates edge `e` (position `i`) of the same
state. -/
def dom (R : Sim.Rel) (i : Nat) (e : IEdge) (j : Nat) (e' : IEdge) : Bool :=
  i != j && subMarks e.marks e'.marks && rel R e.dst e'.dst &&
    (!(subMarks e'.marks e.marks && rel R e'.dst e.dst) || j < i)

/-- One step of the label computation: an edge keeps the letters of its
old label not read by the current labels of the edges dominating it. -/
def labelStep (R : Sim.Rel) (ix : List (IEdge × Nat)) (labs : List Bdd) : List Bdd :=
  ix.map fun (e, i) =>
    let cov := (ix.zip labs).foldl (fun acc ((e', j), l) =>
      if dom R i e j e' then acc.or l else acc) Bdd.ff
    e.label.and cov.not

/-- Iterate `labelStep` to a fixpoint.  Dominance is acyclic, so this
converges from the old labels within one step per edge. -/
def labelLoop (R : Sim.Rel) (ix : List (IEdge × Nat)) : Nat → List Bdd → List Bdd
  | 0, labs => labs
  | fuel + 1, labs =>
      let labs' := labelStep R ix labs
      if labs' = labs then labs else labelLoop R ix fuel labs'

/-- The pruned edges of one state (unverified, checked by `check`): each
edge loses the letters read by the new labels of the edges dominating it,
and is dropped when no letter is left. -/
def pruneOut (R : Sim.Rel) (es : List IEdge) : List IEdge :=
  let ix := es.zipIdx
  let labs := labelLoop R ix (es.length + 1) (es.map (·.label))
  (es.zip labs).filterMap fun (e, l) =>
    if l = .ff then none else some { e with label := l }

/-- New edge `e'` may stand for old edge `e` in the matching direction:
at least the marks, into the same state or a state related to it. -/
def covers (R : Sim.Rel) (e e' : IEdge) : Bool :=
  subMarks e.marks e'.marks && (e'.dst == e.dst || rel R e.dst e'.dst)

/-- The labels of the new edges `es'` that may stand for `e`. -/
def cover (R : Sim.Rel) (es' : List IEdge) (e : IEdge) : Bdd :=
  es'.foldl (fun acc e' => if covers R e e' then acc.or e'.label else acc) .ff

/-- New edge `e'` reads only letters of the old edge `e`, with the same
destination and marks. -/
def within (e' e : IEdge) : Bool :=
  e.dst == e'.dst && e.marks == e'.marks && e'.label.and e.label.not = .ff

/-- The checked property for old edges `es` and new edges `es'` of one
state. -/
def checkOut (R : Sim.Rel) (es es' : List IEdge) : Bool :=
  (es'.all fun e' => es.any fun e => within e' e) &&
    es.all fun e => e.label.and (cover R es' e).not = .ff

/-- The checked property of the pruned automaton `B` of `A`. -/
def check (A B : GAut) (R : Sim.Rel) : Bool :=
  (List.range A.numStates).all fun q => checkOut R (A.out q) (B.out q)

end SimPrune

/-- Prune edges dominated by simulation, for automata of at most
`simLimit` states. -/
def simPrune (A : GAut) : GAut :=
  if A.numStates ≤ simLimit then
    let R := Sim.relation A
    let B := { A with edges := A.edges.map (SimPrune.pruneOut R) }
    if Sim.simCheck A R && SimPrune.check A B R then B else A
  else A

end Ltl2tgba
