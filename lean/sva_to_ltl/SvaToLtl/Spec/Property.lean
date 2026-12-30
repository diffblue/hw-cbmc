/-
Module: Specification — SVA properties and LTL

The path semantics of the SVA properties (IEEE 1800-2017 16.12, F.5.3) that
`SVA_to_LTL` has a case for, and of the LTL formulas that it produces.
Nothing here models code.  Words are infinite and every letter is a clock
tick.
-/

import SvaToLtl.Spec.Sequence

namespace SvaToLtl

inductive Sva (S : Type) where
  /-- a Boolean expression -/
  | state (c : Cond S)
  | not (p : Sva S)
  | and (p q : Sva S)
  | or (p q : Sva S)
  | implies (p q : Sva S)
  /-- `=` of Booleans -/
  | iff (p q : Sva S)
  | sNot (p : Sva S)
  | sAnd (p q : Sva S)
  | sOr (p q : Sva S)
  | sImplies (p q : Sva S)
  | sIff (p q : Sva S)
  | always (p : Sva S)
  /-- `always [lo:hi]`; `none` is `$` -/
  | rangedAlways (lo : Nat) (hi : Option Nat) (p : Sva S)
  | sAlways (lo hi : Nat) (p : Sva S)
  | sEventually (p : Sva S)
  | nexttime (p : Sva S)
  | sNexttime (p : Sva S)
  | sUntil (p q : Sva S)
  | sUntilWith (p q : Sva S)
  /-- `s |-> p` (`overlapped`) and `s |=> p` -/
  | implication (overlapped : Bool) (s : Seq S) (p : Sva S)
  /-- `s #-# p` (`overlapped`) and `s #=# p` -/
  | followedBy (overlapped : Bool) (s : Seq S) (p : Sva S)
  | weak (s : Seq S)
  | strong (s : Seq S)

/-- A non-empty prefix of `u` from position `i` matches `s`. -/
def StrongSat (u : XWord S) (s : Seq S) (i : Nat) : Prop :=
  ∃ n, 1 ≤ n ∧ Tight u s i n

/-- The property after a match of length `n` that begins at `i`.  `|->`
starts it at the last letter of a non-empty match.  `s |=> p` is
`s ##1 1 |-> p`: it starts at the letter after the match, and for an empty
match this is `i`. -/
def After (overlapped : Bool) (i n : Nat) (P : Nat → Prop) : Prop :=
  if overlapped then P (i + n - 1) else P (i + n)

/-- The match lengths that `|->`, `#-#` (non-empty) and `|=>`, `#=#` (any)
consider. -/
def Counts (overlapped : Bool) (n : Nat) : Prop :=
  overlapped = true → 1 ≤ n

def Sva.Sat (w : Word S) : Sva S → Nat → Prop
  | .state c, i => c.Sat (some (w i))
  | .not p, i | .sNot p, i => ¬ p.Sat w i
  | .and p q, i | .sAnd p q, i => p.Sat w i ∧ q.Sat w i
  | .or p q, i | .sOr p q, i => p.Sat w i ∨ q.Sat w i
  | .implies p q, i | .sImplies p q, i => p.Sat w i → q.Sat w i
  | .iff p q, i | .sIff p q, i => p.Sat w i ↔ q.Sat w i
  | .always p, i => ∀ j, i ≤ j → p.Sat w j
  | .rangedAlways lo hi p, i =>
      ∀ k, lo ≤ k → (∀ h, hi = some h → k ≤ h) → p.Sat w (i + k)
  | .sAlways lo hi p, i => ∀ k, lo ≤ k → k ≤ hi → p.Sat w (i + k)
  | .sEventually p, i => ∃ j, i ≤ j ∧ p.Sat w j
  | .nexttime p, i | .sNexttime p, i => p.Sat w (i + 1)
  | .sUntil p q, i =>
      ∃ j, i ≤ j ∧ q.Sat w j ∧ ∀ k, i ≤ k → k < j → p.Sat w k
  | .sUntilWith p q, i =>
      ∃ j, i ≤ j ∧ q.Sat w j ∧ ∀ k, i ≤ k → k ≤ j → p.Sat w k
  | .implication o s p, i =>
      ∀ n, Counts o n → Tight (lift w) s i n → After o i n (p.Sat w)
  | .followedBy o s p, i =>
      ∃ n, Counts o n ∧ Tight (lift w) s i n ∧ After o i n (p.Sat w)
  -- F.5.3: every finite prefix can be extended to a match
  | .weak s, i => ∀ k, StrongSat (trunc w k) s i
  | .strong s, i => StrongSat (lift w) s i

inductive Ltl (S : Type) where
  | state (c : Cond S)
  | ff
  | not (p : Ltl S)
  | and (p q : Ltl S)
  | or (p q : Ltl S)
  | implies (p q : Ltl S)
  | iff (p q : Ltl S)
  | X (p : Ltl S)
  | G (p : Ltl S)
  | F (p : Ltl S)
  | U (p q : Ltl S)
  /-- strong release -/
  | strongR (p q : Ltl S)

def Ltl.Sat (w : Word S) : Ltl S → Nat → Prop
  | .state c, i => c.Sat (some (w i))
  | .ff, _ => False
  | .not p, i => ¬ p.Sat w i
  | .and p q, i => p.Sat w i ∧ q.Sat w i
  | .or p q, i => p.Sat w i ∨ q.Sat w i
  | .implies p q, i => p.Sat w i → q.Sat w i
  | .iff p q, i => p.Sat w i ↔ q.Sat w i
  | .X p, i => p.Sat w (i + 1)
  | .G p, i => ∀ j, i ≤ j → p.Sat w j
  | .F p, i => ∃ j, i ≤ j ∧ p.Sat w j
  | .U p q, i => ∃ j, i ≤ j ∧ q.Sat w j ∧ ∀ k, i ≤ k → k < j → p.Sat w k
  | .strongR p q, i =>
      ∃ j, i ≤ j ∧ p.Sat w j ∧ ∀ k, i ≤ k → k ≤ j → q.Sat w k

/-- The formula and the property agree on every word, at every position. -/
def Equivalent (φ : Ltl S) (p : Sva S) : Prop :=
  ∀ w i, φ.Sat w i ↔ p.Sat w i

end SvaToLtl
