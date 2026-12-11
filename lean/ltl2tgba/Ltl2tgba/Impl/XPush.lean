/-
Module: Implementation — moving `X` outwards

A rewriter on NNF formulas that runs between `toNnf` and the tableau.  The
tableau of `Impl/Tableau.lean` turns every `X a` into an obligation on the
next state, so a formula such as `G F X c` makes the automaton commit to
`c` one step before it reads it, while `G F c` has a smaller automaton
with the same language.  The rules pull `X` out of other operators, and
drop it where the meaning does not depend on the position.

A formula `e` is *eventual* when `F e = e`: whenever it holds at a
position it holds at every earlier one.  A formula `u` is *universal*
when `G u = u`: whenever it holds it holds at every later position.  A
formula that is both is *suspendable*: it holds everywhere or nowhere on a
word (Babiak et al., SPIN 2013; Spot's `spot/tl/simplify.cc`).  `isEv` and
`isUn` recognise these classes syntactically, as Spot does.

The rules, applied bottom-up (`X tt = tt` and `X ff = ff` let a constant
stand for an `X` formula in the `U` and `R` rules):

* `X a & X b = X (a & b)`, `X a | X b = X (a | b)`,
  `X a U X b = X (a U b)`, `X a R X b = X (a R b)`; with the constants
  this includes `F X a = X F a` and `G X a = X G a`;
* `X q = q` for a suspendable `q`, so `G F X a = G F a`;
* `a U e = e` for an eventual `e`, `a R u = u` for a universal `u`;
* `q U X f = X (q U f)` and `q R X f = X (q R f)` for a suspendable `q`;
* `F (a U b) = F b` and `G (a R b) = G b`, which expose more `F X` and
  `G X`; `e M b = e & b` and `u W b = u | b` for an eventual `e` and a
  universal `u`.

The last group is not about `X`; it is kept because it reduces the
automata on the random formulas as much as the `X q = q` and `q U X f`
groups together.

One pass (`pass`) rewrites every node once; `xpush` repeats passes until
nothing changes, at most `xpushFuel` times.  `Proof/XPush.lean` proves
that every rule keeps the meaning.  A rule may drop a proposition (`a U e =
e`); the proposition list of `translate` is computed before the rewrite,
so the labels and the HOA header do not change.
-/

import Ltl2tgba.Impl.Nnf

namespace Ltl2tgba
namespace Nnf

/-- Whether a formula is an `X` formula. -/
def isNext : Nnf → Bool
  | .next _ => true
  | _ => false

/-- The operand of an `X` formula; the constants are their own operand. -/
def unX : Nnf → Option Nnf
  | .next a => some a
  | .tt => some .tt
  | .ff => some .ff
  | _ => none

/-- A syntactic test for eventual formulas (`F e = e`). -/
def isEv : Nnf → Bool
  | .tt | .ff => true
  | .and a b | .or a b | .R a b => isEv a && isEv b
  | .next a => isEv a
  | .U a b => a == .tt || isEv b
  | _ => false

/-- A syntactic test for universal formulas (`G u = u`). -/
def isUn : Nnf → Bool
  | .tt | .ff => true
  | .and a b | .or a b | .U a b => isUn a && isUn b
  | .next a => isUn a
  | .R a b => a == .ff || isUn b
  | _ => false

/-- A syntactic test for suspendable formulas. -/
def isSusp (f : Nnf) : Bool := isEv f && isUn f

/-- Conjunction, with `X a & X b = X (a & b)`. -/
def xAnd (a b : Nnf) : Nnf :=
  match a, b with
  | .next a, .next b => mkNext (mkAnd a b)
  | a, b => mkAnd a b

/-- Disjunction, with `X a | X b = X (a | b)`. -/
def xOr (a b : Nnf) : Nnf :=
  match a, b with
  | .next a, .next b => mkNext (mkOr a b)
  | a, b => mkOr a b

/-- Next, with `X q = q` for suspendable `q`. -/
def xNext (a : Nnf) : Nnf := if isSusp a then a else mkNext a

/-- The `X` rules for until: `X a U X b = X (a U b)` and
`q U X f = X (q U f)`. -/
def untilX (a b : Nnf) : Nnf :=
  if isNext a || isNext b then
    match unX a, unX b with
    | some a', some b' => mkNext (mkUntil a' b')
    | _, _ =>
      match b with
      | .next b' => if isSusp a then mkNext (mkUntil a b') else mkUntil a b
      | _ => mkUntil a b
  else mkUntil a b

/-- Until, with `a U e = e`, `F (a U b) = F b`, `e M b = e & b` (in NNF
`b U (e & b)`) and the `X` rules. -/
def xUntil (a b : Nnf) : Nnf :=
  if isEv b then b
  else
    match a, b with
    | .tt, .U _ c => mkUntil .tt c
    | a, .and e c => if c = a ∧ isEv e = true then mkAnd e c else untilX a (.and e c)
    | a, b => untilX a b

/-- The `X` rules for release: `X a R X b = X (a R b)` and
`q R X f = X (q R f)`. -/
def releaseX (a b : Nnf) : Nnf :=
  if isNext a || isNext b then
    match unX a, unX b with
    | some a', some b' => mkNext (mkRelease a' b')
    | _, _ =>
      match b with
      | .next b' => if isSusp a then mkNext (mkRelease a b') else mkRelease a b
      | _ => mkRelease a b
  else mkRelease a b

/-- Release, with `a R u = u`, `G (a R b) = G b`, `u W b = u | b` (in NNF
`b R (u | b)`) and the `X` rules. -/
def xRelease (a b : Nnf) : Nnf :=
  if isUn b then b
  else
    match a, b with
    | .ff, .R _ c => mkRelease .ff c
    | a, .or u c => if c = a ∧ isUn u = true then mkOr u c else releaseX a (.or u c)
    | a, b => releaseX a b

/-- One bottom-up pass of the rules. -/
def pass : Nnf → Nnf
  | .and a b => xAnd (pass a) (pass b)
  | .or a b => xOr (pass a) (pass b)
  | .next a => xNext (pass a)
  | .U a b => xUntil (pass a) (pass b)
  | .R a b => xRelease (pass a) (pass b)
  | .econcat m r f => .econcat m r (pass f)
  | .uconcat r f => .uconcat r (pass f)
  | f => f

/-- Passes until nothing changes, at most `n` of them. -/
def passIter : Nat → Nnf → Nnf
  | 0, f => f
  | n + 1, f => let g := pass f; if g = f then f else passIter n g

end Nnf

/-- The most passes `xpush` makes. -/
def xpushFuel : Nat := 16

/-- `X` moved outwards and dropped where the meaning allows. -/
def xpush (f : Nnf) : Nnf := Nnf.passIter xpushFuel f

end Ltl2tgba
