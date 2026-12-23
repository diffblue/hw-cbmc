/-
Module: LTL by the product with a Büchi automaton

An LTL property is decided on the explicit graph (`Impl/Explicit.lean`) as
the textbook model checker does: the negation of the formula is translated
into a state-based Büchi automaton by the verified translator of
`../ltl2tgba` (`Ltl2tgba.translate`), the automaton is run in lockstep with
the graph (`productGraph`), and the property is `PROVED` exactly when no path of
the product from an initial state visits an accepting state infinitely
often.

* The atoms of the formula become the atomic propositions `p`, `pp`,
  `ppp`, … (`apName`), one per occurrence (`toSpot`).
* `fair` is the set of product states from which such a path starts, a
  greatest fixed point of a least one (`reach`).
* `REFUTED` needs a lasso of the product (`findLasso`), which is checked
  (`checkLasso`) before it is believed.

`Proof/Product.lean` proves that both verdicts are sound.  Past operators
are not supported.
-/

import SmvFrontend.Impl.Explicit
import Ltl2tgba.Impl.Pipeline

namespace Smv

namespace Explicit

/-- The name of atomic proposition `j`: `j + 1` letters `p`, so that
distinct numbers give distinct names. -/
def apName (j : Nat) : String := String.ofList (List.replicate (j + 1) 'p')

/-- The formula for the translator.  Atoms are numbered from `acc.length`
in the order in which they occur, and appended to `acc`. -/
def toSpot (acc : List TExpr) : LTL → Option (Ltl2tgba.LTL × List TExpr)
  | .atom e => some (.ap (apName acc.length), acc ++ [e])
  | .not a => do
    let (x, acc) ← toSpot acc a
    some (.not x, acc)
  | .and a b => do
    let (x, acc) ← toSpot acc a
    let (y, acc) ← toSpot acc b
    some (.and x y, acc)
  | .or a b => do
    let (x, acc) ← toSpot acc a
    let (y, acc) ← toSpot acc b
    some (.or x y, acc)
  | .X a => do
    let (x, acc) ← toSpot acc a
    some (.next x, acc)
  | .U a b => do
    let (x, acc) ← toSpot acc a
    let (y, acc) ← toSpot acc b
    some (.U x y, acc)
  | .R a b => do
    let (x, acc) ← toSpot acc a
    let (y, acc) ← toSpot acc b
    some (.R x y, acc)
  | _ => none

/-- The valuation that gives atomic proposition `j` the value `bits[j]`,
for the names from `apName j` on -/
def valOf (bits : List Bool) (j : Nat) (x : String) : Bool :=
  match bits with
  | [] => false
  | b :: bs => (apName j == x && b) || valOf bs (j + 1) x

/-- the options for the translator: a state-based Büchi automaton for the
negation -/
def ltlOptions : Ltl2tgba.Options :=
  { buchi := true, stateBased := true, negate := true }

/-- The product of the graph with the automaton `A`, whose propositions
are the atoms `L`.  State `k * m + q` is state `k` of the graph with state
`q` of the automaton, where `m` is the number of states of `A`.  It steps
along an edge of the graph and an edge of the automaton whose label holds
in the graph state it leaves. -/
def productGraph (g : Graph) (L : List TExpr) (A : Ltl2tgba.Aut) : Graph :=
  let n := g.states.size
  let m := A.numStates
  let N := n * m
  let bits : Array (List Bool) := Array.ofFn (n := n) fun k => L.map (g.atomAt k.val)
  let succ : Array (Array Nat) := Array.ofFn (n := N) fun i =>
    let k := i.val / m
    let q := i.val % m
    let v := valOf bits[k]! 0
    ((g.succ[k]!).toList.flatMap fun t =>
      (A.out q).filterMap fun e =>
        if e.label.eval A.aps v then some (t * m + e.dst) else none).toArray
  let live := iterate
    (fun z => Array.ofFn (n := N) fun i => (succ[i.val]!).any (z[·]!))
    (Array.replicate N true) (N + 1)
  { names := #[]
    states := Array.replicate N #[]
    initial := Array.ofFn (n := N) fun i => g.initial[i.val / m]! && i.val % m == A.start
    succ, live
    cls := Array.ofFn (n := N) fun i => #[i.val] }

/-- the accepting states of the product -/
def accepting (P : Graph) (A : Ltl2tgba.Aut) : Sat :=
  P.set fun i => (A.marksOf (i % A.numStates)).contains 0

/-- the states with a path of at least one step to `T` -/
def reach (g : Graph) (T : Sat) : Sat :=
  lfp g fun y => ex g (zipWith g (· || ·) T y)

/-- the states with a path that visits `acc` infinitely often -/
def fair (g : Graph) (acc : Sat) : Sat :=
  gfp g fun z => reach g (zipWith g (· && ·) z acc)

/-- One breadth-first level: the successors of `frontier` not seen yet,
with the parent of each. -/
def bfsStep (g : Graph) (frontier : List Nat) (seen : Array Bool) (parent : Array Nat) :
    List Nat × Array Bool × Array Nat :=
  frontier.foldl (fun (next, seen, parent) u =>
    (g.succ[u]!).foldl (fun (next, seen, parent) t =>
      if seen[t]! then (next, seen, parent)
      else (t :: next, seen.set! t true, parent.set! t u)) (next, seen, parent))
    ([], seen, parent)

/-- the path from `s` to `u` that `parent` records -/
def pathTo (parent : Array Nat) (s : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, u, acc => if u == s then s :: acc else pathTo parent s fuel parent[u]! (u :: acc)

/-- A path of at least one step from `s` to a state of which `T` holds,
found breadth first. -/
def bfs (g : Graph) (T : Nat → Bool) (s : Nat) : Option (List Nat) :=
  let N := g.states.size
  let rec go : Nat → List Nat → Array Bool → Array Nat → Option (List Nat)
    | 0, _, _, _ => none
    | fuel + 1, frontier, seen, parent =>
      match frontier.findSome? (fun u => ((g.succ[u]!).toList.find? T).map (u, ·)) with
      | some (u, t) => some (pathTo parent s (N + 1) u [] ++ [t])
      | none =>
        let (next, seen, parent) := bfsStep g frontier seen parent
        if next.isEmpty then none else go fuel next seen parent
  go (N + 1) [s] ((Array.replicate N false).set! s true) (Array.replicate N s)

/-- A lasso `(path, l)` from `s`: the last state of `path` is `path[l]`, and
`good` holds of it.  Each round extends the path to a `good` state; the
search stops when that state occurs earlier on the path. -/
def findLasso (g : Graph) (good : Nat → Bool) (s : Nat) : Option (List Nat × Nat) :=
  let rec go : Nat → List Nat → Nat → Option (List Nat × Nat)
    | 0, _, _ => none
    | fuel + 1, path, cur => do
      let seg ← bfs g good cur
      let t ← seg.getLast?
      let path := path ++ seg.tail
      let l := path.idxOf t
      if l + 1 < path.length then some (path, l) else go fuel path t
  go (g.states.size + 1) [s] s

/-- Is `(path, l)` a lasso of `g` from an initial state, whose loop
`path[l] … path[last - 1]` contains a state of `acc`? -/
def checkLasso (g : Graph) (acc : Sat) (path : List Nat) (l : Nat) : Bool :=
  decide (l + 1 < path.length) &&
  path[l]! == path.getLast! &&
  g.initial[path[0]!]! &&
  (List.range (path.length - 1)).all (fun i => (g.succ[path[i]!]!).contains path[i + 1]!) &&
  (List.range (path.length - 1)).any (fun i => decide (l ≤ i) && acc[path[i]!]!)

/-- The verdict for an LTL property -/
def ltlVerdict (g : Graph) (p : Property) : Verdict :=
  match toLTL p.formula with
  | none => .unsupported "LTL formula"
  | some φ =>
  match toSpot [] φ with
  | none => .unsupported "LTL formula"
  | some (ψ, L) =>
    match Ltl2tgba.translate ltlOptions ψ with
    | .error e => .unsupported e
    | .ok A =>
      let P := productGraph g L A
      let acc := accepting P A
      let F := fair P acc
      let starts := (List.range P.states.size).filter fun i => P.initial[i]! && F[i]!
      match starts with
      | [] => .proved
      | s :: _ =>
        match findLasso P (fun i => F[i]! && acc[i]!) s with
        | some (path, l) => if checkLasso P acc path l then .refuted else .unsupported "lasso"
        | none => .unsupported "lasso"

/-- The verdict: LTL properties by the product, CTL properties by `verdict` -/
def verdictOf (g : Graph) (p : Property) : Verdict :=
  if p.ltl then ltlVerdict g p else verdict g p

end Explicit

end Smv
