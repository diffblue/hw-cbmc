/-
Module: Implementation — pruning edges dominated by reverse simulation

The reverse counterpart of `Impl/SimPrune.lean`, as in Spot's
cosimulation.  An edge `p' → q` dominates an edge `p → q` into the same
state when `p'` reverse-simulates `p` (`Impl/RevSim.lean`) and the
dominating edge has at least the marks of the other (edge marks and the
state marks of the source together).  On the letters that `p' → q`
reads, `p → q` is then not needed: every finite path to `p` has a path
to `p'` on the same letters with at least the same marks, so a run
through `p → q` has, prefix by prefix, a dominating run through
`p' → q`.  Each edge loses the letters read by the new labels of the
edges that dominate it (fixpoint iteration from the old labels, edges
that dominate each other ordered by position), and edges left with no
letter are dropped.

Nothing here is proved except through checkers.  The pruned automaton
`B` is kept only when its edges have the destinations and marks of edges
of `A` at the same state (`shapeOk`, for well-formedness) and the
reverse-simulation certificates of `Impl/RevSim.lean` check in both
directions (`RevSim.equiv`), so that `B` and `A` accept the same words.
-/

import Ltl2tgba.Impl.RevSim
import Ltl2tgba.Impl.RevWeak
import Ltl2tgba.Impl.SimPrune
import Ltl2tgba.Impl.Prune

namespace Ltl2tgba
namespace RevPrune

/-- An incoming edge: source, position among the edges of the source,
and the edge. -/
abbrev In := Nat × Nat × IEdge

/-- The incoming edges of every state, with sources and positions. -/
def preds (A : GAut) : Array (List In) :=
  (List.range A.numStates).foldl (fun acc p =>
    (A.out p).zipIdx.foldl (fun acc (e, i) =>
      if e.dst < acc.size then acc.modify e.dst ((p, i, e) :: ·) else acc) acc)
    (Array.replicate A.numStates [])

/-- Incoming edge `y` (position `j` in the list) dominates incoming edge
`x` (position `i`) of the same state. -/
def dom (A : GAut) (R : RevSim.Rel) (i : Nat) (x : In) (j : Nat) (y : In) : Bool :=
  let mx := x.2.2.marks ++ A.marksOf x.1
  let my := y.2.2.marks ++ A.marksOf y.1
  i != j && RevSim.rel R x.1 y.1 && RevSim.dom A.numSets mx my &&
    (!(RevSim.rel R y.1 x.1 && RevSim.dom A.numSets my mx) || j < i)

/-- One step of the label computation. -/
def labelStep (A : GAut) (R : RevSim.Rel) (ix : List (In × Nat)) (labs : List Bdd) : List Bdd :=
  ix.map fun (x, i) =>
    let cov := (ix.zip labs).foldl (fun acc ((y, j), l) =>
      if dom A R i x j y then acc.or l else acc) Bdd.ff
    x.2.2.label.and cov.not

/-- Iterate `labelStep` to a fixpoint. -/
def labelLoop (A : GAut) (R : RevSim.Rel) (ix : List (In × Nat)) : Nat → List Bdd → List Bdd
  | 0, labs => labs
  | fuel + 1, labs =>
      let labs' := labelStep A R ix labs
      if labs' = labs then labs else labelLoop A R ix fuel labs'

/-- The new labels of the edges into one state, by source and position. -/
def newLabels (A : GAut) (R : RevSim.Rel) (ins : List In) : List ((Nat × Nat) × Bdd) :=
  let ix := ins.zipIdx
  let labs := labelLoop A R ix (ins.length + 1) (ins.map (·.2.2.label))
  (ins.zip labs).map fun ((p, i, _), l) => ((p, i), l)

/-- The automaton pruned according to the relation `R` (unverified,
normally `RevSim.relation A A`; checked by `shapeOk` and the
certificates). -/
def pruned (R : RevSim.Rel) (A : GAut) : GAut :=
  let labs := (preds A).foldl (fun acc ins => (newLabels A R ins).foldl (fun acc ((p, i), l) =>
    acc.modify p fun row => row.set! i l) acc)
    (A.edges.map fun es => (es.map (·.label)).toArray)
  { A with edges := (Array.range A.numStates).map fun p =>
      (A.out p).zipIdx.filterMap fun (e, i) =>
        let l := (labs.getD p #[]).getD i e.label
        if l = .ff then none else some { e with label := l } }

/-- The letters read at `q`. -/
def readAt (A : GAut) (q : Nat) : Bdd := (A.out q).foldl (fun acc e => acc.or e.label) .ff

/-- Give back to every state of the pruned `B` the edges of `A` on the
letters it no longer reads at all, so that a complete automaton stays
complete (used when completion is requested, where a lost letter would
cost a sink state). -/
def restore (A B : GAut) : GAut :=
  { B with edges := (Array.range B.numStates).map fun q =>
      let lost := (readAt A q).and (readAt B q).not
      if lost = .ff then B.out q
      else B.out q ++ (A.out q).filterMap fun e =>
        let l := e.label.and lost
        if l = .ff then none else some { e with label := l } }

/-- Every edge of `B` at `q` has the destination and marks of an edge of
`A` at `q`, and `B` has the start, state marks, sets and kind of
acceptance of `A`. -/
def shapeOk (A B : GAut) : Bool :=
  decide (B.edges.size = A.edges.size) && decide (B.start = A.start) &&
    decide (B.stateMarks = A.stateMarks) && decide (B.numSets = A.numSets) &&
    decide (B.stateBased = A.stateBased) &&
    (List.range A.numStates).all fun q => (B.out q).all fun e' =>
      (A.out q).any fun e => decide (e.dst = e'.dst) && decide (e.marks = e'.marks)

end RevPrune

namespace RevPrune

/-- Every state reads every letter. -/
def isComplete (A : GAut) : Bool := (List.range A.numStates).all fun q => readAt A q = .tt

/-- The pruned automaton.  Under `keep`, when `A` is complete, lost
letters are given back: completion would otherwise add a sink state,
which an incomplete `A` needs anyway. -/
def candidate (keep : Bool) (R : RevSim.Rel) (A : GAut) : GAut :=
  if keep && isComplete A then restore A (pruned R A) else pruned R A

/-- The certificate listing each state of an `n`-state automaton for
itself. -/
def idCert (n : Nat) : List (List Nat) := (List.range n).map fun c => [c]

/-- Keep the candidate `B` when it differs from `A` and the checks pass.
The edges of `B` are edges of `A` with fewer letters, so `idCert` shows
that `B` is included in `A`; for the converse, the relation `R` of `A`
is tried as a certificate before a new one is computed. -/
def accept (A B : GAut) (R : RevSim.Rel) : GAut :=
  if decide (B.edges = A.edges) then A
  else if shapeOk A B && checkBwdF B A (idCert B.numStates) &&
      (checkBwdF A B (RevSim.certOf A B R) || checkBwdF A B (RevSim.solve A B)) then B
  else A

/-- Reverse pruning with relation `R`; when it changes `A`, useless states
are removed.  Returns the automaton and whether it changed. -/
def step (limit : Nat) (keep : Bool) (R : RevSim.Rel) (A : GAut) : Except String (GAut × Bool) :=
  let P := accept A (candidate keep R A) R
  if decide (P.edges = A.edges) then .ok (A, false)
  else match prune P limit with
    | .ok B => .ok (B, true)
    | .error e => .error e

end RevPrune

/-- The relation of `B`, a reduction of `A`: `R` (that of `A`) when
nothing was merged. -/
def relAfter (A B : GAut) (R : RevSim.Rel) : RevSim.Rel :=
  if B.numStates < A.numStates then RevSim.relation B B else R

/-- Merge by reverse simulation with relation `R`, and when that merged
states, by direct simulation (as `revIter` does). -/
def revMergeStep (limit : Nat) (R : RevSim.Rel) (A : GAut) : Except String GAut :=
  let B := revRedWith R A
  if B.numStates < A.numStates then simReduce B limit else .ok B

/-- The reverse half of a round of iterated simulation on automata of the
sizes of `revSimOk`: states merged by reverse simulation (then by direct
simulation, `revMergeStep`), edges pruned by reverse simulation, transient
states merged (`revWeak`).  Merging comes before pruning, as in Spot's
cosimulation, since pruning first can hide equivalent states.  With
`keep`, no state of a complete automaton loses a letter entirely.
Returns the result and whether anything changed. -/
def revHalf (limit : Nat) (keep : Bool) (A : GAut) : Except String (GAut × Bool) :=
  if revSimOk A then
    let R := RevSim.relation A A
    match revMergeStep limit R A with
    | .ok B =>
        match RevPrune.step limit keep (relAfter A B R) B with
        | .ok (C, ch) =>
            let D := revWeak C
            .ok (D, decide (B.numStates < A.numStates) || ch || decide (D.numStates < C.numStates))
        | .error e => .error e
    | .error e => .error e
  else .ok (A, false)

/-- `B` has fewer states than `A`, or as many and fewer edges. -/
def smaller (B A : GAut) : Bool :=
  decide (B.numStates < A.numStates) ||
    (decide (B.numStates = A.numStates) && decide (B.numEdges < A.numEdges))

/-- One round of Spot-style iterated simulation: the reverse half, then,
when it changed something, states merged and edges pruned by direct
simulation, useless states removed.  `none` when the reverse half changed
nothing. -/
def simRound (limit : Nat) (keep : Bool) (A : GAut) : Except String (Option GAut) :=
  match revHalf limit keep A with
  | .ok (_, false) => .ok none
  | .ok (B, true) =>
      match simReduce B limit with
      | .ok C =>
          match prune (simPrune C) limit with
          | .ok D => .ok (some D)
          | .error e => .error e
      | .error e => .error e
  | .error e => .error e

/-- Repeat `simRound` at most `k` times, while it makes the automaton
smaller. -/
def simIter (limit : Nat) (keep : Bool) : Nat → GAut → GAut
  | 0, A => A
  | k + 1, A =>
      match simRound limit keep A with
      | .ok (some B) => if smaller B A then simIter limit keep k B else A
      | _ => A

/-- How often `simIter` may repeat in the pipeline. -/
def simIterFuel : Nat := 8

end Ltl2tgba
