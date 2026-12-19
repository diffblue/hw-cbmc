/-
Module: Specification — HOA automata and their languages

An explicit automaton with generalized Büchi acceptance, in the shape that
the HOA format (https://adl.github.io/hoaf/) prints: states numbered from
0, one start state, edges listed per source state, labels that are Boolean
expressions over numbered atomic propositions, and acceptance marks on
edges or on states.  The acceptance condition is always
`Inf(0) & … & Inf(k-1)`; with `k = 0` this is HOA's `t`, with `k = 1`
Büchi acceptance.

A run reads one letter per edge.  A state mark counts as a mark on every
edge leaving that state, which is the HOA meaning of state-based
acceptance: the run visits the state exactly when it takes one of its
outgoing edges.
-/

import Ltl2tgba.Spec.Basic

namespace Ltl2tgba

/-- HOA label expressions; `ap i` refers to the `i`-th proposition of the
`AP:` header. -/
inductive Label where
  | tt
  | ff
  | ap (i : Nat)
  | not (a : Label)
  | and (a b : Label)
  | or (a b : Label)
  deriving Repr, Inhabited, DecidableEq

/-- The truth value of a label under a valuation, given the `AP:` list.
An index beyond the list denotes `false`; well-formed automata never use
one. -/
def Label.eval (aps : List String) (v : Valuation) : Label → Bool
  | .tt => true
  | .ff => false
  | .ap i => match aps[i]? with
    | some p => v p
    | none => false
  | .not a => !(a.eval aps v)
  | .and a b => a.eval aps v && b.eval aps v
  | .or a b => a.eval aps v || b.eval aps v

/-- An edge: destination, label and acceptance marks. -/
structure Edge where
  dst : Nat
  label : Label
  marks : List Nat
  deriving Repr, Inhabited, DecidableEq

/-- An automaton as printed in HOA.  `edges[q]` lists the edges leaving
state `q`, `stateMarks[q]` the marks of state `q`. -/
structure Aut where
  aps : List String
  start : Nat
  edges : List (List Edge)
  stateMarks : List (List Nat)
  numSets : Nat
  /-- Acceptance is printed on states (`state-acc`); then every edge has
  no marks. -/
  stateBased : Bool
  deriving Repr, Inhabited

namespace Aut

/-- The number of states. -/
def numStates (A : Aut) : Nat := A.edges.length

/-- The edges leaving state `q`. -/
def out (A : Aut) (q : Nat) : List Edge := A.edges.getD q []

/-- The marks of state `q`. -/
def marksOf (A : Aut) (q : Nat) : List Nat := A.stateMarks.getD q []

/-- `q` and `e` form a run of `A` on `w`: `q i` is the state before
reading letter `i` and `e i` the edge taken. -/
def IsRun (A : Aut) (w : Word) (q : Nat → Nat) (e : Nat → Edge) : Prop :=
  q 0 = A.start ∧
    ∀ i, e i ∈ A.out (q i) ∧ (e i).dst = q (i + 1) ∧
      (e i).label.eval A.aps (w i) = true

/-- Every acceptance set is visited infinitely often. -/
def AcceptingRun (A : Aut) (q : Nat → Nat) (e : Nat → Edge) : Prop :=
  ∀ j, j < A.numSets →
    InfinitelyOften (fun i => j ∈ (e i).marks ∨ j ∈ A.marksOf (q i))

/-- The language of `A`. -/
def Accepts (A : Aut) (w : Word) : Prop :=
  ∃ q e, A.IsRun w q e ∧ A.AcceptingRun q e

/-- Structural well-formedness, i.e. what makes the printed HOA text valid
and its meaning the one above: the start state and every destination exist,
the mark lists cover exactly the states, marks name existing sets, labels
name existing propositions, and state-based automata put no marks on edges. -/
def WellFormed (A : Aut) : Prop :=
  A.start < A.numStates ∧
  A.stateMarks.length = A.numStates ∧
  (∀ q, q < A.numStates → ∀ e, e ∈ A.out q →
     e.dst < A.numStates ∧ (∀ m, m ∈ e.marks → m < A.numSets) ∧
     (A.stateBased = true → e.marks = [])) ∧
  (∀ q, q < A.numStates → ∀ m, m ∈ A.marksOf q → m < A.numSets) ∧
  (A.stateBased = false → ∀ q, A.marksOf q = [])

/-- Every state has an enabled edge for every letter (HOA `complete`). -/
def Complete (A : Aut) : Prop :=
  ∀ q, q < A.numStates → ∀ v, ∃ e, e ∈ A.out q ∧ e.label.eval A.aps v = true

/-- No state has two edges that read a common letter (HOA
`deterministic`, with the single start state of `Aut`). -/
def Deterministic (A : Aut) : Prop :=
  ∀ q, (A.out q).Pairwise fun e e' =>
    ∀ v, ¬ (e.label.eval A.aps v = true ∧ e'.label.eval A.aps v = true)

end Aut

end Ltl2tgba
