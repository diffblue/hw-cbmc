/-
Module: counterexamples for the explicit-state checker

Finds a counterexample to a property that `Explicit.verdict` refutes, as
ebmc's bounded model checker would: the shortest path `s0 … sk` of live
states from an initial state such that

* the formula is violated by every infinite extension of the path (a bad
  prefix), decided with the weak finite-trace semantics, in which every
  obligation still open at the end is fulfilled; or
* `sk = sl` for some `l < k`, and the formula is false on the infinite
  path `s0 … s(l-1) (sl … s(k-1))^ω`.

The search enumerates paths, so it is bounded: by the length `maxLength`
and by the number of paths `budget`.  Nothing here is proved; a path is
only printed, and the verdict does not depend on it.
-/

import SmvFrontend.Impl.Explicit

namespace Smv

namespace Explicit

/-- a state formula's truth in every state of the path -/
def atomOn (g : Graph) (path : Array Nat) (e : TExpr) : Array Bool :=
  let index : Std.HashMap String Nat :=
    g.names.foldl (init := {}) fun m x => m.insert x m.size
  path.map fun k => holds (env index g.states[k]! none) e

/-- The truth of a formula in negation normal form at every position of a
finite path, in the weak semantics: at the end of the path, `X`, `U` and
`R` are fulfilled. -/
def weakOn (g : Graph) (path : Array Nat) : LTL → Array Bool
  | .atom e => atomOn g path e
  | .not (.atom e) => (atomOn g path e).map (!·)
  | .not φ => (weakOn g path φ).map (!·)
  | .and φ ψ => zipWith (· && ·) (weakOn g path φ) (weakOn g path ψ)
  | .or φ ψ => zipWith (· || ·) (weakOn g path φ) (weakOn g path ψ)
  | .X φ =>
    let a := weakOn g path φ
    (List.range path.size).toArray.map fun i => i + 1 ≥ path.size || a[i + 1]!
  | .U φ ψ =>
    let a := weakOn g path φ
    let b := weakOn g path ψ
    Id.run do
      let mut r := Array.replicate path.size false
      let mut next := true
      for j in (List.range path.size).reverse do
        let v := b[j]! || (a[j]! && next)
        r := r.set! j v
        next := v
      return r
  | .R φ ψ =>
    let a := weakOn g path φ
    let b := weakOn g path ψ
    Id.run do
      let mut r := Array.replicate path.size false
      let mut next := true
      for j in (List.range path.size).reverse do
        let v := b[j]! && (a[j]! || next)
        r := r.set! j v
        next := v
      return r
  | _ => Array.replicate path.size false

/-- The truth of a formula in negation normal form at every position of the
lasso `path[0..k-1]`, whose last position is followed by position `l`. -/
def lassoOn (g : Graph) (path : Array Nat) (l : Nat) : LTL → Array Bool
  | .atom e => atomOn g path e
  | .not (.atom e) => (atomOn g path e).map (!·)
  | .not φ => (lassoOn g path l φ).map (!·)
  | .and φ ψ => zipWith (· && ·) (lassoOn g path l φ) (lassoOn g path l ψ)
  | .or φ ψ => zipWith (· || ·) (lassoOn g path l φ) (lassoOn g path l ψ)
  | .X φ =>
    let a := lassoOn g path l φ
    (List.range path.size).toArray.map fun i =>
      a[if i + 1 < path.size then i + 1 else l]!
  | .U φ ψ =>
    let a := lassoOn g path l φ
    let b := lassoOn g path l ψ
    let step := fun (r : Array Bool) =>
      (List.range path.size).toArray.map fun i =>
        b[i]! || (a[i]! && r[if i + 1 < path.size then i + 1 else l]!)
    iterate step (Array.replicate path.size false) (path.size + 1)
  | .R φ ψ =>
    let a := lassoOn g path l φ
    let b := lassoOn g path l ψ
    let step := fun (r : Array Bool) =>
      (List.range path.size).toArray.map fun i =>
        b[i]! && (a[i]! || r[if i + 1 < path.size then i + 1 else l]!)
    iterate step (Array.replicate path.size true) (path.size + 1)
  | _ => Array.replicate path.size false

/-- Depth-first enumeration of the live paths of `fuel` more steps; `check`
is applied to the paths that are complete. -/
def paths (g : Graph) (check : Array Nat → Option α) :
    Nat → Array Nat → Nat → Option α × Nat
  | 0, path, budget =>
    if budget == 0 then (none, 0) else (check path, budget - 1)
  | fuel + 1, path, budget => Id.run do
    let mut budget := budget
    for t in g.succ[path.back!]! do
      if g.live[t]! then
        let (res, b) := paths g check fuel (path.push t) budget
        budget := b
        if res.isSome then return (res, budget)
        if budget == 0 then return (none, 0)
    return (none, budget)

/-- The state formulas of the CTL formulas `AG a`, `AF a`, `AX a`, `A[a U b]`
and `A[a R b]`, as the LTL formulas `G a` and so on -/
def pathFormula : TExpr → TExpr
  | .app .AG [a] t => .app .G [a] t
  | .app .AF [a] t => .app .F [a] t
  | .app .AX [a] t => .app .X [a] t
  | .app .AU [a, b] t => .app .U [a, b] t
  | .app .AR [a, b] t => .app .R [a, b] t
  | e => e

def maxLength : Nat := 30
def budget : Nat := 200000

/-- The states of a counterexample to `p`, as indices into the graph -/
def counterexample (g : Graph) (p : Property) : Option (Array Nat) := do
  let e := if p.ltl then p.formula else pathFormula p.formula
  -- a CTL formula that is not of the above forms has no such path
  if !p.ltl && e.isTemporal && e == p.formula then none
  let φ ← toLTL e
  let bad ← nnf false φ
  let neg ← nnf true φ
  let starts := (List.range g.states.size).filter fun k =>
    g.initial[k]! && g.live[k]!
  let top := min maxLength (g.states.size + 1)
  for k in List.range (top + 1) do
    for s in starts do
      let check := fun (path : Array Nat) =>
        if !(weakOn g path bad)[0]! then some path
        else if (List.range path.size).any fun l =>
            l + 1 < path.size && path[l]! == path.back! &&
            (lassoOn g (path.pop) l neg)[0]! then some path
        else none
      match (paths g check k #[s] budget).1 with
      | some path => return path
      | none => pure ()
  none

end Explicit

end Smv
