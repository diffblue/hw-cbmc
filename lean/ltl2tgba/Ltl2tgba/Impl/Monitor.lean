/-
Module: Implementation — monitors (`-M`)

The monitor of a generalized Büchi automaton `A` is `A` restricted to its
useful states (those from which an accepting run starts), with every mark
removed and acceptance `t`: it accepts a word when it has a run on it.
`Proof/Monitor.lean` proves that it accepts exactly the safety closure of
the language of `A`, the words all of whose finite prefixes some accepted
word extends.

The useful states are `Prune.useful`, which contains every state of every
accepting run.  That each of them does start an accepting run is checked
(`liveCheck`): every useful state has an edge into the useful states, and,
for each acceptance set `j`, an edge into them that carries `j` or leads
to a state of smaller rank (`ranks`, computed by a backward search without
proof).  The edges of these runs must read letters of the formula's
propositions: `wit` builds a valuation from the first cube of a label, and
`realizable` checks that the label holds for it.  When the check fails the
translation stops with an error.

`powSAut` is the powerset automaton of an automaton without acceptance
sets: a state is a sorted list of states, and the letters of the edges
leaving its members are split into classes on which every edge label is
constant (`split`).  It is deterministic when the classes are disjoint,
which the pipeline checks; `Proof/Monitor.lean` proves that it has a run
on exactly the words the automaton has one on (König's lemma).
-/

import Ltl2tgba.Impl.Prune
import Ltl2tgba.Impl.Bisim
import Ltl2tgba.Spec.Basic

namespace Ltl2tgba

namespace Monitor

/-- The letter of a valuation, for the propositions `aps`. -/
def letterOf (aps : List String) (v : Valuation) : Nat → Bool :=
  fun j => match aps[j]? with
    | some s => v s
    | none => false

/-- A valuation for the first cube of a label: proposition `s` gets the
value its first index in `aps` has in the cube, and `false` otherwise. -/
def wit (aps : List String) (b : Bdd) : Valuation :=
  let c := b.cubes.headD []
  fun s => match c.find? (fun t => aps[t.1]? == some s) with
    | some t => t.2
    | none => false

/-- The label holds for the letter of `wit`. -/
def realizable (aps : List String) (b : Bdd) : Bool := b.eval (letterOf aps (wit aps b))

/-- The edges of `q` into `K` that read a letter of `aps`. -/
def liveEdges (aps : List String) (A : GAut) (K : Array Bool) (q : Nat) : List IEdge :=
  (A.out q).filter fun e => Prune.mem K e.dst && realizable aps e.label

/-- The rank of `q` for set `j`. -/
def rank (rk : Array (Array Nat)) (j q : Nat) : Nat := (rk.getD j #[]).getD q 0

/-- One round of the backward search for set `j`: the states of `K` not
ranked yet (rank `inf`) with a live edge into a state of rank below `r`
get rank `r`. -/
def rankRound (aps : List String) (A : GAut) (K : Array Bool) (inf r : Nat)
    (R : Array Nat) : Array Nat × Bool :=
  (List.range A.numStates).foldl (fun (acc : Array Nat × Bool) q =>
    if Prune.mem K q && acc.1.getD q 0 == inf &&
        (liveEdges aps A K q).any (fun e => R.getD e.dst inf < r) then
      (acc.1.set! q r, true)
    else acc) (R, false)

/-- Ranks for set `j`: 0 for states of `K` with a live edge carrying `j`,
then rounds of the backward search; `inf` for states never ranked. -/
def ranksFor (aps : List String) (A : GAut) (K : Array Bool) (j : Nat) : Array Nat :=
  let inf := A.numStates + 1
  let R0 := (List.range A.numStates).toArray.map fun q =>
    if Prune.mem K q && (liveEdges aps A K q).any (fun e => (Prune.edgeMarks A q e).contains j)
    then 0 else inf
  let rec go : Nat → Nat → Array Nat → Array Nat
    | 0, _, R => R
    | fuel + 1, r, R =>
        let (R', ch) := rankRound aps A K inf r R
        if ch then go fuel (r + 1) R' else R'
  go A.numStates 1 R0

/-- The ranks of every acceptance set. -/
def ranks (aps : List String) (A : GAut) (K : Array Bool) : Array (Array Nat) :=
  (List.range A.numSets).toArray.map (ranksFor aps A K)

/-- The checked liveness of `K`: every state of `K` has a live edge, and
for each set `j` a live edge that carries `j` or decreases the rank. -/
def liveCheck (aps : List String) (A : GAut) (K : Array Bool) (rk : Array (Array Nat)) : Bool :=
  (List.range K.size).all fun q =>
    !(Prune.mem K q) ||
      (!(liveEdges aps A K q).isEmpty &&
        (List.range A.numSets).all fun j =>
          (liveEdges aps A K q).any fun e =>
            (Prune.edgeMarks A q e).contains j || decide (rank rk j e.dst < rank rk j q))

/-- `A` restricted to `K`, without marks. -/
def restrictSAut (A : GAut) (K : Array Bool) : SAut Nat where
  init := A.start
  succ q := if Prune.mem K q then
      ((A.out q).filter fun e => Prune.mem K e.dst).map fun e => (e.dst, e.label, [])
    else []
  smarks _ := []
  numSets := 0

/-- The monitor of `G`: restricted to its useful states, whose liveness is
checked, without marks, with state-based acceptance `t`; at most `limit`
states. -/
def monitorOf (aps : List String) (G : GAut) (limit : Nat) : Except String GAut := do
  let K := Prune.useful G
  if liveCheck aps G K (ranks aps G K) then
    let (_, M) ← explore (restrictSAut G K) limit true
    return mergeParallel M
  else .error "internal error: the liveness check of the monitor failed"

/-- Split every class by the label of `e`; the part where it holds also
gets the destination of `e`. -/
def splitStep (cls : List (Bdd × List Nat)) (e : IEdge) : List (Bdd × List Nat) :=
  cls.flatMap fun x =>
    let a := x.1.and e.label
    let b := x.1.andNot e.label
    (if a = .ff then [] else [(a, e.dst :: x.2)]) ++ (if b = .ff then [] else [(b, x.2)])

/-- The classes of letters for a list of edges: each class is paired with
the destinations of the edges whose label holds on it. -/
def split (es : List IEdge) : List (Bdd × List Nat) :=
  es.foldl splitStep [(.tt, [])]

/-- A set of states, sorted and without duplicates. -/
def norm (ds : List Nat) : List Nat := (ds.mergeSort (· ≤ ·)).eraseDups

/-- The powerset automaton of `A` (acceptance `t`). -/
def powSAut (A : GAut) : SAut (List Nat) where
  init := [A.start]
  succ S := ((split (S.flatMap A.out)).filter fun x => !x.2.isEmpty).map
    fun x => (norm x.2, x.1, [])
  smarks _ := []
  numSets := 0

/-- The minimal deterministic monitor of a monitor `M`: its powerset with
bisimilar states merged (Moore's minimisation, as the powerset is
deterministic), with at most `limit` states. -/
def detMonitor (M : GAut) (limit : Nat) : Except String GAut := do
  let (_, P) ← explore (powSAut M) limit true
  bisim (mergeParallel P) limit

end Monitor

end Ltl2tgba
