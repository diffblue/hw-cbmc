/-
Module: counterexample traces

For a refuted invariant, `AG e` or `G e` with a state formula `e`, compute
a counterexample in the explicit graph of `Impl/Explicit.lean`, and print
it as ebmc does with `--trace` and `--numbered-trace`.

The counterexample is a shortest path, by breadth-first search, from an
initial state to a state that violates `e`, through states from which an
infinite path starts (`Graph.live`); ebmc's BDD engine also computes a
shortest one.  It is extended to a lasso by following live successors
until a state repeats, so that it is infinite as `Refutes`
(`Spec/Trace.lean`) requires, and then checked with `checkRefutes`, which
`Proof/Trace.lean` proves sound.  A trace that fails the check is not
printed.  As in ebmc, only the states up to the violation are printed.

Differences from ebmc's output: the variables are printed in the order of
the model, which is the order of the declarations, as ebmc's BMC engine
does (the BDD engine sorts them by name); `DEFINE`s are not printed, as
they are not part of the state here; arrays are printed as `[v0, v1, …]`,
where `expr2smv` prints an irep dump.
-/

import SmvFrontend.Spec.Trace
import SmvFrontend.Impl.Explicit
import SmvFrontend.Impl.Print

namespace Smv

/-! ## Checking a counterexample -/

/-- `Model.Valid` -/
def checkValid (M : Model) (s : State) : Bool :=
  M.vars.all fun (x, t) =>
    match s x with
    | some v => t.has v
    | none => false

/-- `Model.Invar` -/
def checkInvar (M : Model) (s : State) : Bool :=
  M.invar.all (holds (Env.at1 s))

/-- `Model.Initial` -/
def checkInitial (M : Model) (s : State) : Bool :=
  checkValid M s && checkInvar M s && M.init.all (holds (Env.at1 s))

/-- `Model.Trans` -/
def checkTrans (M : Model) (s s' : State) : Bool :=
  checkValid M s && checkValid M s' && checkInvar M s && checkInvar M s' &&
    M.trans.all (holds ⟨s, s'⟩)

/-- `Refutes` -/
def checkRefutes (M : Model) (l : Lasso) (e : TExpr) (k : Nat) : Bool :=
  decide (l.loop < l.states.length) &&
    (List.range l.states.length).all
      (fun j => checkTrans M (l.get j) (l.get (l.next j))) &&
    checkInitial M (l.path 0) &&
    !holds (Env.at1 (l.path k)) e

/-! ## Computing a counterexample -/

namespace Trace

/-- The state formula `e` of a property `AG e` or `G e`, in the form that
`refutes_AG` and `refutes_G` expect. -/
def invariant (p : Property) : Option TExpr :=
  if p.ltl then
    match toLTL p.formula with
    | some (.R (.atom (.const (.bool false) _)) (.atom e)) => some e
    | _ => none
  else
    match toCTL p.formula with
    | some (.not (.EU (.atom (.const (.bool true) _)) (.not (.atom e)))) =>
      some e
    | _ => none

/-- the path to `k` in the breadth-first search tree -/
def pathTo (parent : Array (Option Nat)) (k : Nat) : Nat → List Nat
  | 0 => [k]
  | fuel + 1 =>
    match parent[k]?.join with
    | some j => pathTo parent j fuel ++ [k]
    | none => [k]

/-- A shortest path through live states from a live initial state to a
state with `bad`, as indices of `g.states`. -/
def shortest (g : Graph) (bad : Nat → Bool) : Option (List Nat) := Id.run do
  let n := g.states.size
  let mut parent : Array (Option Nat) := Array.replicate n none
  let mut visited := Array.replicate n false
  let mut frontier : Array Nat := #[]
  for k in [0:n] do
    if g.initial[k]! && g.live[k]! then
      visited := visited.set! k true
      frontier := frontier.push k
  for _ in [0:n + 1] do
    if let some k := frontier.find? bad then
      return some (pathTo parent k n)
    let mut next := #[]
    for k in frontier do
      for t in g.succ[k]! do
        if g.live[t]! && !visited[t]! then
          visited := visited.set! t true
          parent := parent.set! t (some k)
          next := next.push t
    frontier := next
  return none

/-- Extend a path that ends in a live state by live successors until a
state repeats: the states of a lasso, and the index its loop returns to. -/
def lasso (g : Graph) (path : List Nat) : Option (List Nat × Nat) := Id.run do
  let n := g.states.size
  let mut pos : Array (Option Nat) := Array.replicate n none
  let mut seq := path.toArray
  for i in [0:seq.size] do
    pos := pos.set! seq[i]! (some i)
  let some last := path.getLast? | return none
  let mut cur := last
  for _ in [0:n + 1] do
    let some t := g.succ[cur]!.find? (g.live[·]!) | return none
    if let some p := pos[t]!.join then
      return some (seq.toList, p)
    pos := pos.set! t (some seq.size)
    seq := seq.push t
    cur := t
  return none

/-- the state of the model that a state of the graph stands for -/
def state (g : Graph) (s : Array Value) : State :=
  let index : Std.HashMap String Nat :=
    g.names.foldl (init := {}) fun m x => m.insert x m.size
  (Explicit.env index s none).cur

/-- A counterexample for the refuted invariant `e`, checked: the states up
to the violation, as valuations of `g.names`. -/
def counterexample (M : Model) (g : Graph) (e : TExpr) :
    Except String (List (Array Value)) := do
  let bad := fun k => !holds (Env.at1 (state g g.states[k]!)) e
  let some path := shortest g bad
    | throw "no path to a violation found"
  let some (seq, loop) := lasso g path
    | throw "the path does not extend to an infinite one"
  let l : Lasso := ⟨seq.map (state g g.states[·]!), loop⟩
  let k := path.length - 1
  if !checkRefutes M l e k then
    throw "the counterexample fails the check"
  return (path.map (g.states[·]!))

/-! ## Printing -/

/-- the bits of a word, most significant first -/
def bits (w b : Nat) : String :=
  String.ofList ((List.range w).reverse.map fun i =>
    if b.testBit i then '1' else '0')

/-- `--numbered-trace` -/
def numbered (g : Graph) (states : List (Array Value)) : List String :=
  s!"Counterexample with {states.length} state{if states.length == 1 then "" else "s"}:" ::
    (states.zipIdx.flatMap fun (s, i) =>
      (g.names.zip s).toList.map fun (x, v) => s!"{x}@{i} = {v}")

/-- `--trace` -/
def full (g : Graph) (states : List (Array Value)) : List String :=
  "Counterexample:" ::
    (states.zipIdx.flatMap fun (s, i) =>
      ["", s!"Transition system state {i}",
       "----------------------------------------------------"] ++
      (g.names.zip s).toList.map fun (x, v) =>
        match v with
        | .word _ w b => s!"  {x} = {v} ({bits w b})"
        | _ => s!"  {x} = {v}")

end Trace

end Smv
