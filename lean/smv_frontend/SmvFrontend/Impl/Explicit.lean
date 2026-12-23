/-
Module: explicit-state model checker

An executable decision procedure for `Property.Proved`
(`Spec/Logic.lean`) on models with small, finite state spaces, for
differential testing against ebmc.  `Proof/Verdict.lean` proves that
`PROVED` implies `Property.Proved`, and `REFUTED` its negation for CTL.
It is written to follow the specification as directly as possible:

* the states are all valuations of the variables that satisfy the
  `INVAR` constraints, enumerated explicitly;
* `live` are the states from which an infinite path starts (a greatest
  fixed point), so that the path quantifiers range over infinite paths
  even when there are dead ends;
* CTL is computed by the usual fixed points, restricted to live states;
* in `verdict`, LTL is decided only for the formulas that `universal`
  translates into a CTL formula (with `A φ` for an LTL formula `φ`); others
  are reported as unsupported.  `smv-lean` decides LTL with the product of
  `Impl/Product.lean` instead.  The CTL formula implies the LTL one (`universal_sound`); it
  is stronger when `INIT` or `TRANS` constrain the inputs, because CTL's
  path quantifiers also choose the inputs of the state they start in.
-/

import SmvFrontend.Spec.Logic

namespace Smv

-- Equality of values, with `Value.eqb_iff` in `Proof/Explicit.lean`: the
-- derived `BEq` of a nested inductive type is not known to be lawful.
mutual
def Value.eqb : Value → Value → Bool
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .enum a, .enum b => a == b
  | .word s w b, .word s' w' b' => s == s' && w == w' && b == b'
  | .array lo vs, .array lo' vs' => lo == lo' && Value.eqbList vs vs'
  | _, _ => false
def Value.eqbList : List Value → List Value → Bool
  | [], [] => true
  | a :: as, b :: bs => Value.eqb a b && Value.eqbList as bs
  | _, _ => false
end

structure Graph where
  names : Array String
  states : Array (Array Value)
  initial : Array Bool
  succ : Array (Array Nat)
  live : Array Bool
  /-- `cls[k]`: the states that differ from state `k` at most in the inputs -/
  cls : Array (Array Nat)

namespace Explicit

/-- the value of `x` in the state `s`, whose values are listed in the order
of `names` -/
def lookupVal (names : Array String) (s : Array Value) (x : String) :
    Option Value :=
  List.lookup x (names.toList.zip s.toList)

def env (names : Array String) (s : Array Value)
    (s' : Option (Array Value)) : Env :=
  { cur := lookupVal names s
    nxt := fun x => s' >>= fun s' => lookupVal names s' x }

def product : List (List Value) → List (List Value)
  | [] => [[]]
  | d :: ds => (product ds).flatMap fun vs => d.map (· :: vs)

/-- the domains of the variables, or why the state space is too large;
`size` is the number of states so far -/
def domains (limit : Nat) :
    List (String × Ty) → Nat → Except String (List (List Value))
  | [], _ => .ok []
  | (x, t) :: rest, size =>
    match t.domain limit with
    | none => .error s!"variable {x} of type {t} has too many values"
    | some d =>
      if size * d.length > limit then .error s!"more than {limit} states"
      else do
        let ds ← domains limit rest (size * d.length)
        return d :: ds

abbrev Sat := Array Bool

/-- Iterate `f` from `z` until nothing changes.  A monotone `f` on subsets
of the `n` states reaches its fixed point within `n + 1` steps, so that is
the fuel. -/
def iterate (f : Sat → Sat) (z : Sat) : Nat → Sat
  | 0 => z
  | fuel + 1 =>
    let z' := f z
    if z' == z then z else iterate f z' fuel

/-- do two states agree on the variables that are not inputs? -/
def sameVars (isInput : Array Bool) (s t : Array Value) : Bool :=
  (List.range isInput.size).all fun i => isInput[i]! || Value.eqb s[i]! t[i]!

/-- The explicit graph of the model, for the domains `ds` of its
variables -/
def graphOf (M : Model) (ds : List (List Value)) : Graph :=
  let names := (M.vars.map (·.1)).toArray
  let all := (product ds).map (·.toArray)
  let states := all.toArray.filter fun s =>
    M.invar.all (holds (env names s none) ·)
  let n := states.size
  let initial := states.map fun s => M.init.all (holds (env names s none) ·)
  let succ := states.map fun s =>
    (List.range n).toArray.filter fun j =>
      M.trans.all (holds (env names s (some states[j]!)) ·)
  -- greatest fixed point: states with a successor that is live
  let live := iterate
    (fun z => Array.ofFn (n := n) fun k => (succ[k.val]!).any (z[·]!))
    (Array.replicate n true) (n + 1)
  let isInput := names.map fun x => M.inputs.contains x
  let cls := states.map fun s =>
    (List.range n).toArray.filter fun j => sameVars isInput s states[j]!
  { names, states, initial, succ, live, cls }

/-- Build the explicit graph, or explain why not. -/
def build (M : Model) (limit : Nat) : Except String Graph := do
  let ds ← domains limit M.vars 1
  return graphOf M ds

end Explicit

/-- state `k` of the graph, as a state in the sense of `Spec/Logic.lean` -/
def Graph.stateOf (g : Graph) (k : Nat) : State :=
  Explicit.lookupVal g.names g.states[k]!

/-- does the state formula `e` hold in state `k`? -/
def Graph.atomAt (g : Graph) (k : Nat) (e : TExpr) : Bool :=
  holds (Env.at1 (g.stateOf k)) e

/-- the set of states of which `f` holds -/
def Graph.set (g : Graph) (f : Nat → Bool) : Explicit.Sat :=
  Array.ofFn (n := g.states.size) fun k => f k.val

namespace Explicit

/-- a state satisfies `cl z` if some state with the same VARs satisfies
`z`: the path quantifiers choose the inputs of the state they start in -/
def cl (g : Graph) (z : Sat) : Sat :=
  g.set fun k => (g.cls[k]!).any (z[·]!)

def ex (g : Graph) (z : Sat) : Sat :=
  g.set fun k => (g.succ[k]!).any fun t => g.live[t]! && z[t]!

/-- Least fixed point of the monotone `f`, from the empty set -/
def lfp (g : Graph) (f : Sat → Sat) : Sat :=
  iterate f (g.set fun _ => false) (g.states.size + 1)

/-- Greatest fixed point of the monotone `f`, from the full set -/
def gfp (g : Graph) (f : Sat → Sat) : Sat :=
  iterate f (g.set fun _ => true) (g.states.size + 1)

def zipWith (g : Graph) (f : Bool → Bool → Bool) (a b : Sat) : Sat :=
  g.set fun k => f a[k]! b[k]!

def check (g : Graph) : CTL → Sat
  | .atom e => g.set fun k => g.atomAt k e
  | .not φ => let a := check g φ; g.set fun k => !a[k]!
  | .and φ ψ => zipWith g (· && ·) (check g φ) (check g ψ)
  | .or φ ψ => zipWith g (· || ·) (check g φ) (check g ψ)
  | .EX φ => cl g (ex g (check g φ))
  | .EU φ ψ =>
    let a := check g φ
    let b := zipWith g (· && ·) (check g ψ) g.live
    cl g (lfp g fun z => zipWith g (· || ·) b (zipWith g (· && ·) a (ex g z)))
  | .EG φ =>
    let a := zipWith g (· && ·) (check g φ) g.live
    cl g (gfp g fun z => zipWith g (· && ·) a (ex g z))
  | .EBF lo hi φ =>
    let a := zipWith g (· && ·) (check g φ) g.live
    let lo := lo.toNat
    if hi < 0 || hi < lo then g.set fun _ => false else cl g <|
    -- e k: φ is reached in exactly k steps
    let (_, acc) := (List.range (hi.toNat + 1)).foldl
      (fun (e, acc) k =>
        let acc := if k ≥ lo then zipWith g (· || ·) acc e else acc
        (ex g e, acc))
      (a, g.set fun _ => false)
    acc
  | .EBG lo hi φ =>
    let a := check g φ
    cl g <| if hi < 0 || hi < lo then g.live else
    (List.range (hi.toNat + 1)).reverse.foldl
      (fun w (j : Nat) =>
        let c := if (j : Int) ≥ lo then a else g.set fun _ => true
        zipWith g (· && ·) c (ex g w))
      g.live
  | .EBU lo hi φ ψ =>
    let a := check g φ
    let b := zipWith g (· && ·) (check g ψ) g.live
    cl g <| if hi < 0 then g.set fun _ => false else
    (List.range (hi.toNat + 1)).reverse.foldl
      (fun v (j : Nat) =>
        let here := if (j : Int) ≥ lo then b else g.set fun _ => false
        zipWith g (· || ·) here (zipWith g (· && ·) a (ex g v)))
      (g.set fun _ => false)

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

def verdict (g : Graph) (p : Property) : Verdict :=
  let ctl? : Option CTL :=
    if p.ltl then (toLTL p.formula) >>= nnf false >>= universal
    else toCTL p.formula
  match ctl? with
  | none => .unsupported (if p.ltl then "LTL formula" else "formula")
  | some φ =>
    let sat := check g φ
    let live := cl g g.live
    let ok := (List.range g.states.size).all fun k =>
      !(g.initial[k]! && live[k]!) || sat[k]!
    if ok then .proved else .refuted

end Explicit

end Smv
