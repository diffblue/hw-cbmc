/-
Module: Implementation — automata and state-space exploration

Two automaton representations:

* `SAut σ`, a *symbolic* automaton: states of an arbitrary type, edges
  computed on demand by a successor function;
* `GAut`, an *explicit* automaton: states numbered from 0, edges stored per
  state, labels still `Bdd`s.

Every construction of the translator (the tableau, degeneralization, the
switch to state-based acceptance) is written as a symbolic automaton and
made explicit by `explore`, a breadth-first search that numbers the
reachable states.  `Proof/Explore.lean` proves once that exploration keeps
the language, so each construction is proved correct at the symbolic level
only.
-/

import Std.Data.HashMap
import Ltl2tgba.Impl.Bdd

namespace Ltl2tgba

/-- An edge with a `Bdd` label. -/
structure IEdge where
  dst : Nat
  label : Bdd
  marks : List Nat
  deriving Repr, Inhabited, DecidableEq, Hashable

/-- A symbolic automaton.  `succ s` lists the edges leaving `s` as
(destination, label, marks); `smarks s` are the marks of state `s`. -/
structure SAut (σ : Type) where
  init : σ
  succ : σ → List (σ × Bdd × List Nat)
  smarks : σ → List Nat
  numSets : Nat

/-- An explicit automaton with `Bdd` labels. -/
structure GAut where
  start : Nat
  edges : Array (List IEdge)
  stateMarks : Array (List Nat)
  numSets : Nat
  stateBased : Bool
  deriving Inhabited

namespace GAut

/-- The edges leaving state `q`. -/
def out (A : GAut) (q : Nat) : List IEdge := A.edges.getD q []

/-- The marks of state `q`. -/
def marksOf (A : GAut) (q : Nat) : List Nat := A.stateMarks.getD q []

/-- The number of states. -/
def numStates (A : GAut) : Nat := A.edges.size

end GAut

/-- One exploration step: number the destinations of the edges `cs` of the
current state, adding new states at the end.  Returns the updated state
array and index, and the numbered edges in order. -/
def numberEdges {σ : Type} [BEq σ] [Hashable σ]
    (cs : List (σ × Bdd × List Nat)) (sts : Array σ)
    (idx : Std.HashMap σ Nat) :
    Array σ × Std.HashMap σ Nat × List IEdge :=
  match cs with
  | [] => (sts, idx, [])
  | (s, lab, m) :: rest =>
      match idx[s]? with
      | some n =>
          let r := numberEdges rest sts idx
          (r.1, r.2.1, ⟨n, lab, m⟩ :: r.2.2)
      | none =>
          -- `n` is read before the push, so that `sts` stays unshared and
          -- the push does not copy it
          let n := sts.size
          let r := numberEdges rest (sts.push s) (idx.insert s n)
          (r.1, r.2.1, ⟨n, lab, m⟩ :: r.2.2)

/-- Breadth-first exploration: `out` holds the numbered edges of the first
`out.size` states of `sts`.  Gives up after `fuel` states. -/
def exploreLoop {σ : Type} [BEq σ] [Hashable σ] (A : SAut σ) :
    Nat → Array σ → Std.HashMap σ Nat → Array (List IEdge) →
    Except String (Array σ × Array (List IEdge))
  | 0, _, _, _ => .error "too many states"
  | fuel + 1, sts, idx, out =>
      if h : out.size < sts.size then
        let r := numberEdges (A.succ sts[out.size]) sts idx
        exploreLoop A fuel r.1 r.2.1 (out.push r.2.2)
      else .ok (sts, out)

/-- The explicit automaton of the reachable part of `A`, with at most
`limit` states. -/
def explore {σ : Type} [BEq σ] [Hashable σ] (A : SAut σ) (limit : Nat)
    (stateBased : Bool) : Except String (Array σ × GAut) := do
  let (sts, out) ← exploreLoop A limit #[A.init]
    ((∅ : Std.HashMap σ Nat).insert A.init 0) #[]
  return (sts, { start := 0, edges := out,
                 stateMarks := sts.map A.smarks,
                 numSets := A.numSets, stateBased := stateBased })

end Ltl2tgba
