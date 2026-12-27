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
and by the number of paths `budget`.  `Proof/Trace.lean` proves that what
it returns is a path of the graph that violates the formula in one of these
two ways.  Everything is written with explicit recursion, to be provable.
-/

import SmvFrontend.Impl.Explicit

namespace Smv

namespace Explicit

/-! ## Bad prefixes -/

/-- `a U b` at `j` in the weak semantics: the end of the path fulfils it
if `a` holds up to there; `n` is the length of the path -/
def weakU (a b : Nat → Bool) (n j : Nat) : Bool :=
  if j + 1 < n then b j || (a j && weakU a b n (j + 1)) else b j || a j
termination_by n - j

/-- `a R b` at `j` in the weak semantics -/
def weakR (a b : Nat → Bool) (n j : Nat) : Bool :=
  if j + 1 < n then b j && (a j || weakR a b n (j + 1)) else b j
termination_by n - j

/-- The truth of a formula at position `j` of a finite path, in the weak
semantics.  Operators that are not handled (past operators, negation of a
formula that is not an atom) count as true, so that false is reliable. -/
def weakAt (g : Graph) (π : Array Nat) : LTL → Nat → Bool
  | .atom e, j => g.atomAt π[j]! e
  | .not (.atom e), j => !g.atomAt π[j]! e
  | .and φ ψ, j => weakAt g π φ j && weakAt g π ψ j
  | .or φ ψ, j => weakAt g π φ j || weakAt g π ψ j
  | .X φ, j => decide (π.size ≤ j + 1) || weakAt g π φ (j + 1)
  | .U φ ψ, j =>
    weakU (fun i => weakAt g π φ i) (fun i => weakAt g π ψ i) π.size j
  | .R φ ψ, j =>
    weakR (fun i => weakAt g π φ i) (fun i => weakAt g π ψ i) π.size j
  | _, _ => true

/-! ## Lassos -/

/-- The position in `q` of position `m` of the infinite path that runs
through `q` and then returns to position `l`: `q[0] … q[n-1] q[l] … -/
def lpos (n l m : Nat) : Nat :=
  if m < l then m else l + (m - l) % (n - l)

/-- The truth of a formula at position `j` of the lasso `q`, whose last
position is followed by position `l`.  Operators that are not handled count
as false, so that true is reliable.  `a U b` has a witness within `n`
steps, and `a R b` is checked for `n` steps. -/
def lassoAt (g : Graph) (q : Array Nat) (l : Nat) : LTL → Nat → Bool
  | .atom e, j => g.atomAt q[j]! e
  | .not (.atom e), j => !g.atomAt q[j]! e
  | .and φ ψ, j => lassoAt g q l φ j && lassoAt g q l ψ j
  | .or φ ψ, j => lassoAt g q l φ j || lassoAt g q l ψ j
  | .X φ, j => lassoAt g q l φ (lpos q.size l (j + 1))
  | .U φ ψ, j =>
    (List.range (q.size + 1)).any fun t =>
      lassoAt g q l ψ (lpos q.size l (j + t)) &&
      (List.range t).all fun s => lassoAt g q l φ (lpos q.size l (j + s))
  | .R φ ψ, j =>
    (List.range (q.size + 1)).all fun t =>
      lassoAt g q l ψ (lpos q.size l (j + t)) ||
      (List.range t).any fun s => lassoAt g q l φ (lpos q.size l (j + s))
  | _, _ => false

/-! ## Search -/

mutual

/-- Depth-first enumeration of the live paths that extend `path` by `fuel`
steps; `check` is applied to the complete ones.  `budget` is the number of
paths still to be tried; the result is the answer and the budget left. -/
def paths (g : Graph) (check : Array Nat → Option α) :
    Nat → Array Nat → Nat → Option α × Nat
  | 0, path, budget =>
    if budget == 0 then (none, 0) else (check path, budget - 1)
  | fuel + 1, path, budget =>
    pathsFrom g check fuel path (g.succ[path.back!]!).toList budget
termination_by fuel => (fuel, 0)

def pathsFrom (g : Graph) (check : Array Nat → Option α) :
    Nat → Array Nat → List Nat → Nat → Option α × Nat
  | _, _, [], budget => (none, budget)
  | fuel, path, t :: ts, budget =>
    if g.live[t]! then
      match paths g check fuel (path.push t) budget with
      | (some r, b) => (some r, b)
      | (none, b) =>
        if b == 0 then (none, 0) else pathsFrom g check fuel path ts b
    else pathsFrom g check fuel path ts budget
termination_by fuel _ ts => (fuel, ts.length + 1)

end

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

/-- the formula whose violation `counterexample` looks for -/
def counterexampleFormula (p : Property) : TExpr :=
  if p.ltl then p.formula else pathFormula p.formula

/-- Is `path` a bad prefix of `bad`, or a lasso on which `neg` holds?  `bad`
and `neg` are the formula and its negation, in negation normal form. -/
def isCounterexample (g : Graph) (bad neg : LTL) (path : Array Nat) : Bool :=
  !(weakAt g path bad 0) ||
  (List.range path.size).any fun l =>
    decide (l + 1 < path.size) && path[l]! == path.back! &&
    lassoAt g path.pop l neg 0

/-- the path, if it is a counterexample -/
def checkPath (g : Graph) (bad neg : LTL) (path : Array Nat) :
    Option (Array Nat) :=
  if isCounterexample g bad neg path then some path else none

/-- the first counterexample for the starting states `ss` -/
def searchFrom (g : Graph) (bad neg : LTL) (k : Nat) :
    List Nat → Option (Array Nat)
  | [] => none
  | s :: ss =>
    match (paths g (checkPath g bad neg) k #[s] budget).1 with
    | some path => some path
    | none => searchFrom g bad neg k ss

/-- the shortest counterexample among those of the lengths `ks` -/
def searchLengths (g : Graph) (bad neg : LTL) (starts : List Nat) :
    List Nat → Option (Array Nat)
  | [] => none
  | k :: ks =>
    match searchFrom g bad neg k starts with
    | some path => some path
    | none => searchLengths g bad neg starts ks

/-- The states of a counterexample to `p`, as indices into the graph -/
def counterexample (g : Graph) (p : Property) : Option (Array Nat) :=
  match toLTL (counterexampleFormula p) with
  | none => none
  | some φ =>
    -- a CTL formula that is not of the above forms has no such path
    if !p.ltl && (counterexampleFormula p).isTemporal &&
        counterexampleFormula p == p.formula then none
    else
      match nnf false φ, nnf true φ with
      | some bad, some neg =>
        let starts := (List.range g.states.size).filter fun k =>
          g.initial[k]! && g.live[k]!
        searchLengths g bad neg starts
          (List.range (min maxLength (g.states.size + 1) + 1))
      | _, _ => none

end Explicit

end Smv
