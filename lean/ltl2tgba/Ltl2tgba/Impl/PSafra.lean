/-
Module: Implementation — proved determinization to parity automata

Safra's construction in Piterman's form (Safra trees whose nodes are
numbered in the order of their creation, "From nondeterministic Büchi and
Streett automata to deterministic parity automata", LMCS 2007), for a
Büchi automaton with transition-based acceptance, written so that its
correctness can be proved (`Proof/PSafra.lean`); it is the fallback of
`-D` with parity acceptance when the smaller port of Spot's
determinization (`Impl/Safra.lean`) gives no automaton that passes its
validation.

A tree is a list of (state, path) pairs sorted by state: the path lists
the nodes ("braces") that contain the state, outermost first, so that
the label of node `b` is the set of states whose path contains `b`.
States outside every brace have the empty path.  As in Spot, braces are
only used inside the strongly connected components that have accepting
edges (`compsOf`: the numbers of `Acc.components`, checked never to
increase along an edge; one component when the check fails).  The
successor for a set of enabled edges (the indices `sel` of `items`):

* every edge gives a candidate path for its destination (`candOf`):
  inside a component, the path of its source, followed by a new brace
  `top + j` when the edge (number `j`) is accepting and the component has
  accepting edges (`top` is above every brace of the tree); into another
  component, the empty path, or the new brace alone when that component
  has accepting edges;
* each destination keeps its best candidate (`build`): at the first
  difference the smaller brace wins (the older sibling), and a path
  wins over its own prefixes (the deeper node);
* a brace that occurs in some path but ends none is green: every path
  through it is cut after it (`cut`), which removes the braces below it;
* the braces are renumbered by their rank among those that remain
  (`rank`).

The edge gets the least colour of: `2b` for a brace `b < top` that no
longer occurs (red), `2b + 1` for a green brace `b < top` that remains;
none when there is none.  The acceptance is `parity min odd` over an even
number of colours: a word is accepted when the least colour seen
infinitely often is that of a green brace.  The letters are split into
classes on which every edge label is constant (`Monitor.split`); the
letters that enable no edge lead to the empty tree, which loops without
colour.
-/

import Ltl2tgba.Impl.Safra
import Ltl2tgba.Impl.Monitor

namespace Ltl2tgba
namespace PSafra

/-- A tree: (state, path) pairs, sorted by state. -/
abbrev Tree := List (Nat × List Nat)

/-- `a` is a better path than `b`: smaller at the first difference, or
`b` is a proper prefix of `a`. -/
def better : List Nat → List Nat → Bool
  | [], _ => false
  | _ :: _, [] => true
  | a :: as, b :: bs => a < b || (a == b && better as bs)

/-- Insert candidate path `p` for state `d`, keeping the better path. -/
def insertMin (d : Nat) (p : List Nat) : Tree → Tree
  | [] => [(d, p)]
  | (q, r) :: ts =>
      if d < q then (d, p) :: (q, r) :: ts
      else if d = q then (q, if better p r then p else r) :: ts
      else (q, r) :: insertMin d p ts

/-- The best candidate path of every destination. -/
def build (cs : List (Nat × List Nat)) : Tree :=
  cs.foldl (fun t c => insertMin c.1 c.2 t) []

/-- One more than the largest brace of a path (`0` for none). -/
def pmax : List Nat → Nat
  | [] => 0
  | b :: bs => max (b + 1) (pmax bs)

/-- One more than the largest brace of a tree (`0` for none). -/
def topOf : Tree → Nat
  | [] => 0
  | x :: ts => max (pmax x.2) (topOf ts)

/-- The edges leaving the states of a tree: (source, its path, edge). -/
def items (B : GAut) (T : Tree) : List (Nat × List Nat × IEdge) :=
  T.flatMap fun x => (B.out x.1).map fun e => (x.1, x.2, e)

/-- Components of the Büchi automaton: a number per state, which never
increases along an edge, and for each number whether an accepting edge
stays inside it. -/
structure Comps where
  comp : Array Nat
  acc : Array Bool

/-- The component of state `q`. -/
def Comps.of (K : Comps) (q : Nat) : Nat := K.comp.getD q 0

/-- Component `c` has an accepting edge inside it. -/
def Comps.accOf (K : Comps) (c : Nat) : Bool := K.acc.getD c false

/-- The candidate of item `j`, `x`: its destination with, inside a
component, the path of its source, followed by the new brace `top + j`
when the edge is accepting and the component has accepting edges; into
another component, no brace, or the new brace when that component has
accepting edges (Spot's use of components). -/
def candOf (B : GAut) (K : Comps) (top j : Nat) (x : Nat × List Nat × IEdge) : Nat × List Nat :=
  if K.of x.1 = K.of x.2.2.dst then
    (x.2.2.dst, if Safra.accEdge B x.1 x.2.2 && K.accOf (K.of x.1) then x.2.1 ++ [top + j]
      else x.2.1)
  else (x.2.2.dst, if K.accOf (K.of x.2.2.dst) then [top + j] else [])

/-- The candidates of the edges `sel` (indices into `its`). -/
def cands (B : GAut) (K : Comps) (top : Nat) (its : List (Nat × List Nat × IEdge))
    (sel : List Nat) :
    List (Nat × List Nat) :=
  sel.filterMap fun j => its[j]?.map (candOf B K top j)

/-- The braces of a tree. -/
def used (S : Tree) : List Nat := S.flatMap (·.2)

/-- Brace `b` occurs in a path of `S` but ends none. -/
def green (S : Tree) (b : Nat) : Bool :=
  (used S).contains b && !(S.any fun x => x.2.getLast? == some b)

/-- A path cut after its first brace that satisfies `g`. -/
def cut (g : Nat → Bool) : List Nat → List Nat
  | [] => []
  | b :: bs => if g b then [b] else b :: cut g bs

/-- The number of braces of `us` below `b`. -/
def rank (us : List Nat) (b : Nat) : Nat := ((List.range b).filter us.contains).length

/-- The colour of a step: `top` braces before, `g` the green ones, `us`
the braces that remain. -/
def colour (top : Nat) (g : Nat → Bool) (us : List Nat) : Option Nat :=
  ((List.range top).find? fun b => !us.contains b || g b).map fun b =>
    if us.contains b then 2 * b + 1 else 2 * b

/-- The successor of `T` along the edges `sel` of `its`, and its colour. -/
def step (B : GAut) (K : Comps) (T : Tree) (its : List (Nat × List Nat × IEdge))
    (sel : List Nat) : Tree × Option Nat :=
  let top := topOf T
  let S := build (cands B K top its sel)
  let S' := S.map fun x => (x.1, cut (green S) x.2)
  let us := used S'
  (S'.map fun x => (x.1, x.2.map (rank us)), colour top (green S) us)

/-- One edge per item, with the index of the item as destination, for the
letter splitting. -/
def fake (its : List (Nat × List Nat × IEdge)) : List IEdge :=
  (List.range its.length).filterMap fun j => its[j]?.map fun x => ⟨j, x.2.2.label, []⟩

/-- The deterministic automaton of trees. -/
def saut (B : GAut) (K : Comps) : SAut Tree where
  init := [(B.start, if K.accOf (K.of B.start) then [0] else [])]
  succ T :=
    let its := items B T
    (Monitor.split (fake its)).map fun x =>
      let r := step B K T its x.2
      (r.1, x.1, r.2.toList)
  smarks _ := []
  numSets := 0

/-- The number of colours: twice the largest `topOf`. -/
def numColours (sts : Array Tree) : Nat := 2 * sts.foldl (fun m T => max m (topOf T)) 0

/-- The numbers never increase along an edge (a check). -/
def monoOk (B : GAut) (C : Array Nat) : Bool :=
  (List.range B.numStates).all fun q => (B.out q).all fun e => decide (C.getD e.dst 0 ≤ C.getD q 0)

/-- An accepting edge stays inside component `c`. -/
def innerAcc (B : GAut) (C : Array Nat) (c : Nat) : Bool :=
  (List.range B.numStates).any fun q =>
    C.getD q 0 == c && (B.out q).any fun e => C.getD e.dst 0 == c && Safra.accEdge B q e

/-- The components of `B` (`Acc.components`, checked; one component when
the check fails). -/
def compsOf (B : GAut) : Comps :=
  let C0 := Acc.components B
  let C := if monoOk B C0 then C0 else Array.replicate B.numStates 0
  let n := C.foldl (fun m c => max m (c + 1)) 0 + 1
  ⟨C, (List.range n).toArray.map (innerAcc B C)⟩

/-- The deterministic parity automaton (`parity min odd`) of the Büchi
automaton `B` (transition-based, at most one set), with at most `limit`
states. -/
def determinize (B : GAut) (limit : Nat) : Except String EAut := do
  let (sts, G) ← explore (saut B (compsOf B)) limit false
  let k := numColours sts
  return ⟨{ G with numSets := k }, AccCond.parity false true k⟩

end PSafra
end Ltl2tgba
