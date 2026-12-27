/-
Module: Specification — HOA automata and their languages

An explicit automaton in the shape that the HOA format
(https://adl.github.io/hoaf/) prints: states numbered from 0, one start
state, edges listed per source state, labels that are Boolean expressions
over numbered atomic propositions, acceptance marks on edges or on states,
and an Emerson-Lei acceptance condition: a positive Boolean combination of
`Inf(i)` (set `i` is visited infinitely often) and `Fin(i)` (it is visited
finitely often).  Generalized Büchi acceptance is the condition
`Inf(0) & … & Inf(k-1)` (`AccCond.genBuchi k`); with `k = 0` this is HOA's
`t`, with `k = 1` Büchi acceptance.  Parity acceptance is
`AccCond.parity`.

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

/-- Emerson-Lei acceptance conditions, as in HOA's `Acceptance:` line. -/
inductive AccCond where
  | t
  | f
  | inf (i : Nat)
  | fin (i : Nat)
  | and (a b : AccCond)
  | or (a b : AccCond)
  deriving Repr, Inhabited, DecidableEq

namespace AccCond

/-- The condition holds when `inf i` says which sets are visited
infinitely often. -/
def Holds (inf : Nat → Prop) : AccCond → Prop
  | .t => True
  | .f => False
  | .inf i => inf i
  | .fin i => ¬ inf i
  | .and a b => a.Holds inf ∧ b.Holds inf
  | .or a b => a.Holds inf ∨ b.Holds inf

/-- The acceptance sets the condition names. -/
def sets : AccCond → List Nat
  | .t | .f => []
  | .inf i | .fin i => [i]
  | .and a b | .or a b => a.sets ++ b.sets

/-- The conjunction of a list, `t` when empty. -/
def conj : List AccCond → AccCond
  | [] => .t
  | [a] => a
  | a :: as => .and a (conj as)

/-- The disjunction of a list, `f` when empty. -/
def disj : List AccCond → AccCond
  | [] => .f
  | [a] => a
  | a :: as => .or a (disj as)

/-- Generalized Büchi acceptance with `k` sets: `Inf(0) & … & Inf(k-1)`. -/
def genBuchi (k : Nat) : AccCond := conj ((List.range k).map .inf)

/-- Generalized co-Büchi acceptance with `k` sets: `Fin(0) | … | Fin(k-1)`. -/
def genCoBuchi (k : Nat) : AccCond := disj ((List.range k).map .fin)

/-- One step of building a parity condition (Spot's `acc_code::parity`):
colour `i` accepts when its parity is the accepting one (`odd`), and is
then added as `Inf(i) | res`, otherwise as `Fin(i) & res`; `f | x` and
`t & x` are written `x`. -/
def parityStep (odd : Bool) (res : AccCond) (i : Nat) : AccCond :=
  if (i % 2 == 1) == odd then
    match res with
    | .f => .inf i
    | r => .or (.inf i) r
  else
    match res with
    | .t => .fin i
    | r => .and (.fin i) r

/-- Parity acceptance over the colours `0 … k-1`, HOA's
`parity min|max odd|even k`, as Spot writes it (`acc_code::parity`):
`parity min even 3` is `Inf(0) | (Fin(1) & Inf(2))`.  With `min` the
least colour visited infinitely often decides, with `max` the greatest;
it accepts when its parity is odd (`odd`) or even.  When no colour is
visited infinitely often, `max odd` accepts, `max even` rejects, and
`min` behaves as if colour `k` were the least one
(`AccCond.holds_parity_min`, `AccCond.holds_parity_max` in
`Proof/Parity.lean`). -/
def parity (max odd : Bool) (k : Nat) : AccCond :=
  if max then (List.range k).foldl (parityStep odd) (if odd then .t else .f)
  else (List.range k).reverse.foldl (parityStep odd) (if (k % 2 == 1) == odd then .t else .f)

end AccCond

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
  /-- The acceptance condition over the sets `0 … numSets-1`. -/
  acc : AccCond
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

/-- The acceptance condition holds, where set `j` counts as visited
infinitely often when infinitely many edges of the run carry mark `j` or
leave a state marked `j`.  For generalized Büchi acceptance this says that
every set is visited infinitely often (`Aut.acceptingRun_genBuchi` in
`Proof/AccCond.lean`). -/
def AcceptingRun (A : Aut) (q : Nat → Nat) (e : Nat → Edge) : Prop :=
  A.acc.Holds fun j => InfinitelyOften (fun i => j ∈ (e i).marks ∨ j ∈ A.marksOf (q i))

/-- The language of `A`. -/
def Accepts (A : Aut) (w : Word) : Prop :=
  ∃ q e, A.IsRun w q e ∧ A.AcceptingRun q e

/-- Structural well-formedness, i.e. what makes the printed HOA text valid
and its meaning the one above: the start state and every destination exist,
the mark lists cover exactly the states, marks name existing sets, labels
name existing propositions, state-based automata put no marks on edges, and
the acceptance condition names existing sets. -/
def WellFormed (A : Aut) : Prop :=
  A.start < A.numStates ∧
  A.stateMarks.length = A.numStates ∧
  (∀ q, q < A.numStates → ∀ e, e ∈ A.out q →
     e.dst < A.numStates ∧ (∀ m, m ∈ e.marks → m < A.numSets) ∧
     (A.stateBased = true → e.marks = [])) ∧
  (∀ q, q < A.numStates → ∀ m, m ∈ A.marksOf q → m < A.numSets) ∧
  (A.stateBased = false → ∀ q, A.marksOf q = []) ∧
  (∀ i, i ∈ A.acc.sets → i < A.numSets)

/-- Every state has an enabled edge for every letter (HOA `complete`). -/
def Complete (A : Aut) : Prop :=
  ∀ q, q < A.numStates → ∀ v, ∃ e, e ∈ A.out q ∧ e.label.eval A.aps v = true

/-- Every edge, or with state-based acceptance every state, belongs to
exactly one acceptance set (HOA `colored`). -/
def Colored (A : Aut) : Prop :=
  ∀ q, q < A.numStates →
    (A.stateBased = true → ∃ c, ∀ m, m ∈ A.marksOf q ↔ m = c) ∧
    (A.stateBased = false → ∀ e, e ∈ A.out q → ∃ c, ∀ m, m ∈ e.marks ↔ m = c)

/-- No state has two edges that read a common letter (HOA
`deterministic`, with the single start state of `Aut`). -/
def Deterministic (A : Aut) : Prop :=
  ∀ q, (A.out q).Pairwise fun e e' =>
    ∀ v, ¬ (e.label.eval A.aps v = true ∧ e'.label.eval A.aps v = true)

end Aut

end Ltl2tgba
