/-
Module: explicit-state model checker

An executable decision procedure for `Property.Proved`
(`Spec/Logic.lean`) on models with small, finite state spaces, for
differential testing against ebmc.  It is not proved correct; it is
written to follow the specification as directly as possible:

* the states are all valuations of the variables that satisfy the
  `INVAR` constraints, enumerated explicitly;
* `live` are the states from which an infinite path starts (a greatest
  fixed point), so that the path quantifiers range over infinite paths
  even when there are dead ends;
* CTL is computed by the usual fixed points, restricted to live states;
* LTL is decided only for the formulas that `universal` translates into an
  equivalent CTL formula (with `A φ` for an LTL formula `φ`); others are
  reported as unsupported.
-/

import Std.Data.HashMap
import SmvFrontend.Spec.Logic

namespace Smv

structure Graph where
  names : Array String
  states : Array (Array Value)
  initial : Array Bool
  succ : Array (Array Nat)
  live : Array Bool
  /-- `cls[k]`: the states that differ from state `k` at most in the inputs -/
  cls : Array (Array Nat)

namespace Explicit

def product : List (List Value) → List (List Value)
  | [] => [[]]
  | d :: ds => (product ds).flatMap fun vs => d.map (· :: vs)

def env (index : Std.HashMap String Nat) (s : Array Value)
    (s' : Option (Array Value)) : Env :=
  { cur := fun x => index[x]? >>= (s[·]?)
    nxt := fun x => s' >>= fun s' => index[x]? >>= (s'[·]?) }

/-- Build the explicit graph, or explain why not. -/
def build (M : Model) (limit : Nat) : Except String Graph := do
  let mut domains := #[]
  let mut size := 1
  for (x, t) in M.vars do
    let some d := t.domain limit
      | throw s!"variable {x} of type {t} has too many values"
    size := size * d.length
    if size > limit then throw s!"more than {limit} states"
    domains := domains.push d
  let names := (M.vars.map (·.1)).toArray
  let index : Std.HashMap String Nat :=
    names.foldl (init := {}) fun m x => m.insert x m.size
  let all := (product domains.toList).map (·.toArray)
  let states := all.toArray.filter fun s =>
    M.invar.all (holds (env index s none) ·)
  let initial := states.map fun s => M.init.all (holds (env index s none) ·)
  let succ := states.map fun s =>
    (List.range states.size).toArray.filter fun j =>
      M.trans.all (holds (env index s (some states[j]!)) ·)
  -- greatest fixed point: states with a successor that is live
  let mut live := states.map fun _ => true
  let mut changed := true
  while changed do
    let live' := succ.map fun ts => ts.any (live[·]!)
    changed := live' != live
    live := live'
  -- states with the same VARs, grouped
  let isInput := fun x => M.inputs.contains x
  let key := fun (s : Array Value) =>
    (names.zip s).foldl (init := "") fun acc (x, v) =>
      if isInput x then acc else acc ++ s!"{repr v};"
  let mut groups : Std.HashMap String (Array Nat) := {}
  for k in List.range states.size do
    let kk := key states[k]!
    groups := groups.insert kk ((groups.getD kk #[]).push k)
  let cls := states.map fun s => groups.getD (key s) #[]
  return { names, states, initial, succ, live, cls }

abbrev Sat := Array Bool

/-- a state satisfies `cl z` if some state with the same VARs satisfies
`z`: the path quantifiers choose the inputs of the state they start in -/
def cl (g : Graph) (z : Sat) : Sat :=
  g.cls.map fun ks => ks.any (z[·]!)

def ex (g : Graph) (z : Sat) : Sat :=
  g.succ.map fun ts => ts.any fun t => g.live[t]! && z[t]!

/-- Iterate `f` from `z` until nothing changes.  A monotone `f` on subsets
of the `n` states reaches its fixed point within `n + 1` steps, so that is
the fuel; with a non-monotone `f` the result is the last iterate. -/
def iterate (f : Sat → Sat) (z : Sat) : Nat → Sat
  | 0 => z
  | fuel + 1 =>
    let z' := f z
    if z' == z then z else iterate f z' fuel

/-- Least fixed point of the monotone `f`, from the empty set -/
def lfp (g : Graph) (f : Sat → Sat) : Sat :=
  iterate f (g.states.map fun _ => false) (g.states.size + 1)

/-- Greatest fixed point of the monotone `f`, from the full set -/
def gfp (g : Graph) (f : Sat → Sat) : Sat :=
  iterate f (g.states.map fun _ => true) (g.states.size + 1)

def zipWith (f : Bool → Bool → Bool) (a b : Sat) : Sat :=
  (a.zip b).map fun (x, y) => f x y

def check (M : Model) (g : Graph) : CTL → Sat
  | .atom e =>
    let index : Std.HashMap String Nat :=
      g.names.foldl (init := {}) fun m x => m.insert x m.size
    g.states.map fun s => holds (env index s none) e
  | .not φ => (check M g φ).map (!·)
  | .and φ ψ => zipWith (· && ·) (check M g φ) (check M g ψ)
  | .or φ ψ => zipWith (· || ·) (check M g φ) (check M g ψ)
  | .EX φ => cl g (ex g (check M g φ))
  | .EU φ ψ =>
    let a := check M g φ
    let b := zipWith (· && ·) (check M g ψ) g.live
    cl g (lfp g fun z => zipWith (· || ·) b (zipWith (· && ·) a (ex g z)))
  | .EG φ =>
    let a := zipWith (· && ·) (check M g φ) g.live
    cl g (gfp g fun z => zipWith (· && ·) a (ex g z))
  | .EBF lo hi φ =>
    let a := zipWith (· && ·) (check M g φ) g.live
    let lo := lo.toNat
    if hi < lo then g.states.map fun _ => false else cl g <|
    -- e k: φ is reached in exactly k steps
    let (_, acc) := (List.range (hi.toNat + 1)).foldl
      (fun (e, acc) k =>
        let acc := if k ≥ lo then zipWith (· || ·) acc e else acc
        (ex g e, acc))
      (a, g.states.map fun _ => false)
    acc
  | .EBG lo hi φ =>
    let a := check M g φ
    cl g <| if hi < 0 || hi < lo then g.live else
    (List.range (hi.toNat + 1)).reverse.foldl
      (fun w (j : Nat) =>
        let c := if (j : Int) ≥ lo then a else g.states.map fun _ => true
        zipWith (· && ·) c (ex g w))
      g.live

  | .EBU lo hi φ ψ =>
    let a := check M g φ
    let b := zipWith (· && ·) (check M g ψ) g.live
    cl g <| if hi < 0 then g.states.map fun _ => false else
    (List.range (hi.toNat + 1)).reverse.foldl
      (fun v (j : Nat) =>
        let here := if (j : Int) ≥ lo then b else g.states.map fun _ => false
        zipWith (· || ·) here (zipWith (· && ·) a (ex g v)))
      (g.states.map fun _ => false)

/-! ## LTL -/

/-- negation normal form; past operators are not handled -/
def nnf : Bool → LTL → Option LTL
  | false, .atom e => some (.atom e)
  | true, .atom e => some (.not (.atom e))
  | n, .not φ => nnf (!n) φ
  | false, .and φ ψ => do some (.and (← nnf false φ) (← nnf false ψ))
  | true, .and φ ψ => do some (.or (← nnf true φ) (← nnf true ψ))
  | false, .or φ ψ => do some (.or (← nnf false φ) (← nnf false ψ))
  | true, .or φ ψ => do some (.and (← nnf true φ) (← nnf true ψ))
  | n, .X φ => do some (.X (← nnf n φ))
  | false, .U φ ψ => do some (.U (← nnf false φ) (← nnf false ψ))
  | true, .U φ ψ => do some (.R (← nnf true φ) (← nnf true ψ))
  | false, .R φ ψ => do some (.R (← nnf false φ) (← nnf false ψ))
  | true, .R φ ψ => do some (.U (← nnf true φ) (← nnf true ψ))
  | _, _ => none

/-- a formula without temporal operators -/
def stateFormula : LTL → Option CTL
  | .atom e => some (.atom e)
  | .not φ => (stateFormula φ).map .not
  | .and φ ψ => do some (.and (← stateFormula φ) (← stateFormula ψ))
  | .or φ ψ => do some (.or (← stateFormula φ) (← stateFormula ψ))
  | _ => none

def isFalse : LTL → Bool
  | .atom (.const (.bool false) _) => true
  | _ => false

/-- A CTL formula equivalent to `A φ`, for an LTL formula `φ` in negation
normal form.  Uses `A G φ = AG (A φ)`, `A X φ = AX (A φ)`,
`A (φ ∧ ψ) = A φ ∧ A ψ`, `A (s ∨ φ) = s ∨ A φ` for a state formula `s`,
and `A[s U t]`, `A[s R t]` for state formulas `s`, `t`. -/
def universal (φ : LTL) : Option CTL :=
  match stateFormula φ with
  | some s => some s
  | none =>
    match φ with
    | .and a b => do some (.and (← universal a) (← universal b))
    | .or a b =>
      match stateFormula a, stateFormula b with
      | some s, _ => do some (.or s (← universal b))
      | _, some s => do some (.or (← universal a) s)
      | _, _ => none
    | .X a => (universal a).map CTL.AX
    | .R a b =>
      if isFalse a then (universal b).map CTL.AG else do
      some (CTL.AR (← stateFormula a) (← stateFormula b))
    | .U a b => do some (CTL.AU (← stateFormula a) (← stateFormula b))
    | _ => none

inductive Verdict where
  | proved
  | refuted
  | unsupported (why : String)

def verdict (M : Model) (g : Graph) (p : Property) : Verdict :=
  let ctl? : Option CTL :=
    if p.ltl then (toLTL p.formula) >>= nnf false >>= universal
    else toCTL p.formula
  match ctl? with
  | none => .unsupported (if p.ltl then "LTL formula" else "formula")
  | some φ =>
    let sat := check M g φ
    let live := cl g g.live
    let ok := (List.range g.states.size).all fun k =>
      !(g.initial[k]! && live[k]!) || sat[k]!
    if ok then .proved else .refuted

end Explicit

end Smv
