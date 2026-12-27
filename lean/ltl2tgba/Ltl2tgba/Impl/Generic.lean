/-
Module: Implementation — automata with Emerson-Lei acceptance (`-G`)

With `-G` a Boolean combination of formulas can be translated part by part
and the automata of the parts combined by a synchronous product whose
acceptance condition is the same Boolean combination of theirs (Spot's
`product`, `product_or`, `product_xor`, `product_xnor` in
`spot/twaalgos/product.cc`).  An automaton with a condition is a `GAut`
with an `AccCond` over its sets (`EAut`).

The product (`product`) runs both automata in step; its sets are those of
the left automaton followed by those of the right one, shifted
(`AccCond.shift`).  A run of the product is a pair of runs, so the product
with the conjunction of the conditions accepts the intersection.  When
both automata are complete, each has a run on every word and the
disjunction gives the union.  When both are moreover deterministic, each
has exactly one run, which accepts a word exactly when the word is in the
language, so the negated condition (`AccCond.neg`, `Inf` and `Fin`
swapped) accepts the complement and every Boolean combination is
available.  `Proof/Generic.lean` proves these facts.
-/

import Ltl2tgba.Impl.Explore
import Ltl2tgba.Spec.Omega

namespace Ltl2tgba

namespace AccCond

/-- The condition on sets shifted by `n`. -/
def shift (n : Nat) : AccCond → AccCond
  | .t => .t
  | .f => .f
  | .inf i => .inf (i + n)
  | .fin i => .fin (i + n)
  | .and a b => .and (a.shift n) (b.shift n)
  | .or a b => .or (a.shift n) (b.shift n)

/-- The dual condition: it holds exactly when the condition does not. -/
def neg : AccCond → AccCond
  | .t => .f
  | .f => .t
  | .inf i => .fin i
  | .fin i => .inf i
  | .and a b => .or a.neg b.neg
  | .or a b => .and a.neg b.neg

/-- Conjunction, without `t` operands. -/
def mkAnd (a b : AccCond) : AccCond :=
  if a == .t then b else if b == .t then a else .and a b

/-- Disjunction, without `f` operands. -/
def mkOr (a b : AccCond) : AccCond :=
  if a == .f then b else if b == .f then a else .or a b

end AccCond

/-- An explicit automaton with an acceptance condition over its sets. -/
structure EAut where
  aut : GAut
  acc : AccCond
  deriving Inhabited

namespace Generic

/-- The synchronous product of `A` and `B`; the sets of `B` come after
those of `A`. -/
def prodSAut (A B : GAut) : SAut (Nat × Nat) where
  init := (A.start, B.start)
  succ s := (A.out s.1).flatMap fun ea => (B.out s.2).filterMap fun eb =>
    let l := ea.label.and eb.label
    if l = .ff then none
    else some ((ea.dst, eb.dst), l, ea.marks ++ eb.marks.map (· + A.numSets))
  smarks s := A.marksOf s.1 ++ (B.marksOf s.2).map (· + A.numSets)
  numSets := A.numSets + B.numSets

/-- The product of `A` and `B`, when both have the same kind of
acceptance. -/
def product (A B : GAut) (limit : Nat) : Except String GAut :=
  if A.stateBased == B.stateBased then do
    let (_, P) ← explore (prodSAut A B) limit A.stateBased
    return P
  else .error "internal error: product of transition- and state-based automata"

/-- The Boolean connectives that products combine. -/
inductive Op where
  | and | or | xor | equiv | implies
  deriving DecidableEq, Repr

/-- The condition of the product for the connective `op`, from the
conditions `a` of the left and `b` of the right automaton (with `n` sets
on the left). -/
def combine (op : Op) (n : Nat) (a b : AccCond) : AccCond :=
  let b := b.shift n
  match op with
  | .and => AccCond.mkAnd a b
  | .or => AccCond.mkOr a b
  | .xor => AccCond.mkOr (AccCond.mkAnd a b.neg) (AccCond.mkAnd a.neg b)
  | .equiv => AccCond.mkOr (AccCond.mkAnd a b) (AccCond.mkAnd a.neg b.neg)
  | .implies => AccCond.mkOr a.neg b

/-- What the parts must be for the connective `op`: complete (all but
`and`), and the left (`implies`) or both (`xor`, `equiv`) deterministic. -/
def needs (op : Op) : Bool × Bool × Bool :=
  match op with
  | .and => (false, false, false)
  | .or => (true, false, false)
  | .xor | .equiv => (true, true, true)
  | .implies => (true, true, false)

end Generic
end Ltl2tgba
