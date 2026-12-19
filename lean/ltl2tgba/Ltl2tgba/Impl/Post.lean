/-
Module: Implementation — the automaton constructions

* `tableauSAut`: the generalized Büchi automaton of an NNF formula
  (`Impl/Tableau.lean`), one acceptance set per until;
* `mergeParallel`: edges with the same destination and marks become one
  edge labelled with the disjunction;
* `toBuchi`: one acceptance set.  With no set every edge is marked; with
  two or more sets the automaton is degeneralized, with a level counter
  that skips every level whose set the edge carries (as Spot's `degen.cc`
  does, without its further heuristics).  The result depends on the order
  in which the levels wait for the sets; the order of the sets and its
  reversal are tried, and the smaller result is kept;
* `toStateBased`: acceptance on states, by remembering the marks of the
  incoming edge;
* `complete`: a non-accepting sink state takes every letter that a state
  has no edge for (an automaton whose start state has no edge becomes a
  single rejecting state);
* `toAut`: HOA labels from the `Bdd`s, as a disjunction of the paths to
  `tt`.
-/

import Ltl2tgba.Impl.SuccsFast
import Ltl2tgba.Impl.Explore
import Ltl2tgba.Spec.Omega

namespace Ltl2tgba

/-- The marks of a choice: the sets of the untils it does not postpone, and
with `bp` the breakpoint set `accs.length` when the next state has no
marked formula. -/
def choiceMarks (accs : List Nnf) (bp : Bool) (c : Choice) : List Nat :=
  marksOf accs c.pending ++ (if bp && !(hasMarked c.next) then [accs.length] else [])

/-- The generalized Büchi automaton of `ψ`, with acceptance sets `accs`
and, with `bp`, a breakpoint set. -/
def tableauSAut (live : NSere → Bool) (ψ : Nnf) (accs : List Nnf) (bp : Bool) :
    SAut (List Nnf) where
  init := reduceState [ψ]
  succ Y := (succsFast live Y).map fun c => (c.next, c.label, choiceMarks accs bp c)
  smarks _ := []
  numSets := accs.length + (if bp then 1 else 0)

/-- Add an edge, merging it with an edge of the same destination and
marks. -/
def insertEdge (e : IEdge) : List IEdge → List IEdge
  | [] => [e]
  | d :: ds =>
      if d.dst = e.dst ∧ d.marks = e.marks then
        ⟨d.dst, d.label.or e.label, d.marks⟩ :: ds
      else d :: insertEdge e ds

/-- Merge parallel edges with equal marks. -/
def mergeParallel (A : GAut) : GAut :=
  { A with edges := A.edges.map fun es => es.foldl (fun acc e => insertEdge e acc) [] }

/-- Advance a degeneralization level past every set the edge carries: level
`l` waits for set `ord[l]`. -/
def advance (ord : List Nat) (marks : List Nat) (l : Nat) : Nat :=
  if l < ord.length ∧ ord.getD l 0 ∈ marks then advance ord marks (l + 1) else l
termination_by ord.length - l

/-- Degeneralization of an automaton with `k ≥ 2` sets along the order
`ord` of the sets: states are pairs of a state and a level; an edge is
accepting when the level wraps around. -/
def degenSAut (A : GAut) (ord : List Nat) : SAut (Nat × Nat) where
  init := (A.start, 0)
  succ s := (A.out s.1).map fun e =>
    let l := advance ord (e.marks ++ A.marksOf s.1) s.2
    if l = ord.length then ((e.dst, 0), e.label, [0])
    else ((e.dst, l), e.label, [])
  smarks _ := []
  numSets := 1

/-- `ord` lists every set below `k`, and only those. -/
def validOrder (k : Nat) (ord : List Nat) : Bool :=
  ord.all (· < k) && (List.range k).all (ord.contains ·)

/-- The orders tried after `0, …, k-1`: its reversal, which Spot uses. -/
def degenOrders (k : Nat) : List (List Nat) := [(List.range k).reverse]

/-- Other orders are tried only when the first degeneralization has at most
this many states. -/
def degenTryMax : Nat := 1000

/-- The size by which degeneralizations are compared: states, then edges. -/
def autSize (G : GAut) : Nat × Nat :=
  (G.edges.size, G.edges.foldl (fun n es => n + es.length) 0)

/-- The smaller of two automata, the first on a tie. -/
def degenSmaller (G H : GAut) : GAut :=
  let (a, b) := autSize G
  let (c, d) := autSize H
  if c < a ∨ (c = a ∧ d < b) then H else G

/-- Degeneralize along each valid order of `ords`, keeping the smallest
result (`best` so far). -/
def degenBest (A : GAut) (limit : Nat) (best : GAut) : List (List Nat) → Except String GAut
  | [] => .ok best
  | ord :: ords =>
      if validOrder A.numSets ord then do
        let (_, B) ← explore (degenSAut A ord) limit false
        degenBest A limit (degenSmaller best B) ords
      else degenBest A limit best ords

/-- The other orders, when the first degeneralization `B` is small. -/
def degenTry (A : GAut) (limit : Nat) (B : GAut) : Except String GAut :=
  if B.numStates ≤ degenTryMax then degenBest A limit B (degenOrders A.numSets) else .ok B

/-- An automaton with exactly one acceptance set. -/
def toBuchi (A : GAut) (limit : Nat) : Except String GAut :=
  if A.numSets = 0 then
    .ok { A with edges := A.edges.map (·.map fun e => { e with marks := [0] }),
                 numSets := 1 }
  else if A.numSets = 1 then .ok A
  else do
    let ord := List.range A.numSets
    let (_, B) ← explore (degenSAut A ord) limit false
    let B ← degenTry A limit B
    return mergeParallel B

/-- Acceptance on states: a state remembers the marks of the edge that
entered it. -/
def stateBasedSAut (A : GAut) : SAut (Nat × List Nat) where
  init := (A.start, [])
  succ s := (A.out s.1).map fun e => ((e.dst, e.marks), e.label, [])
  -- marks beyond the acceptance sets never occur; filtering them out keeps
  -- well-formedness evident
  smarks s := s.2.filter (· < A.numSets)
  numSets := A.numSets

/-- State-based acceptance. -/
def toStateBased (A : GAut) (limit : Nat) : Except String GAut := do
  let (_, B) ← explore (stateBasedSAut A) limit true
  return B

/-- The letters for which no edge leaves a state. -/
def missing (es : List IEdge) : Bdd :=
  (es.foldl (fun (acc : Bdd) e => acc.or e.label) Bdd.ff).not

/-- An automaton without acceptance sets gets one set that marks
everything, so that a sink can be non-accepting. -/
def bump (A : GAut) : GAut :=
  if A.numSets = 0 then
    if A.stateBased then
      { A with stateMarks := A.stateMarks.map fun _ => [0], numSets := 1 }
    else
      { A with edges := A.edges.map (·.map fun e => { e with marks := [0] }), numSets := 1 }
  else A

/-- Add a non-accepting sink state, numbered after all others, that takes
every letter a state has no edge for. -/
def addSink (B : GAut) : GAut :=
  let sink := B.edges.size
  let edges := B.edges.map fun es =>
    let m := missing es
    if m = .ff then es else es ++ [⟨sink, m, []⟩]
  { B with edges := edges.push [⟨sink, .tt, []⟩], stateMarks := B.stateMarks.push [] }

/-- The complete automaton of the empty language: one state with a loop on
every letter and no marks, and at least one acceptance set. -/
def rejecting (A : GAut) : GAut where
  start := 0
  edges := #[[⟨0, .tt, []⟩]]
  stateMarks := #[[]]
  numSets := if A.numSets = 0 then 1 else A.numSets
  stateBased := A.stateBased

/-- Complete the automaton with a non-accepting sink, when some state lacks
an edge.  When the start state has no edge the language is empty, and the
start state itself becomes the sink, as in Spot. -/
def complete (A : GAut) : GAut :=
  if A.edges.all (fun es => missing es = .ff) then A
  else if A.out A.start = [] then rejecting A
  else addSink (bump A)

/-- A HOA label for a cube. -/
def cubeLabel : List (Nat × Bool) → Label
  | [] => .tt
  | [(p, b)] => if b then .ap p else .not (.ap p)
  | (p, b) :: c => .and (if b then .ap p else .not (.ap p)) (cubeLabel c)

/-- A HOA label for a disjunction of cubes. -/
def cubesLabel : List (List (Nat × Bool)) → Label
  | [] => .ff
  | [c] => cubeLabel c
  | c :: cs => .or (cubeLabel c) (cubesLabel cs)

/-- The HOA label of a `Bdd`. -/
def bddLabel (b : Bdd) : Label := cubesLabel b.cubes

/-- The HOA automaton. -/
def toAut (aps : List String) (A : GAut) : Aut where
  aps := aps
  start := A.start
  edges := A.edges.toList.map (·.map fun e => ⟨e.dst, bddLabel e.label, e.marks⟩)
  stateMarks := A.stateMarks.toList
  numSets := A.numSets
  stateBased := A.stateBased
  acc := .genBuchi A.numSets

end Ltl2tgba
