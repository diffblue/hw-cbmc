/-
Module: Specification — LTL syntax and semantics

The LTL operators of Spot's input language (Spot's `doc/tl/tl.pdf`,
section "LTL operators"), with their semantics over infinite words.  The
abbreviations `X[n]`, `F[n:m]` and `G[n:m]` are expanded by Spot's parser
into nested `X`, `|` and `&`, so they need no constructor here.  PSL/SERE
operators and quantifiers are not part of this language.

The semantics follows Spot's definitions:
* `a U b`: `b` eventually holds, and `a` holds at every earlier position;
* `a R b`: `b` holds up to and including the first position where `a`
  holds, or forever if `a` never holds;
* `a W b`: `a U b` or `G a`;
* `a M b`: `b` holds up to and including the first position where `a`
  holds, and that position exists;
* `X[!] a`, the strong next, coincides with `X a` on infinite words;
* `{r}<>-> f`: some non-empty prefix matches `r` and `f` holds at its last
  position; `{r}[]-> f`: `f` holds at the last position of every non-empty
  prefix that matches `r`.
-/

import Ltl2tgba.Spec.Sere

namespace Ltl2tgba

/-- LTL formulas as accepted by Spot, before any simplification. -/
inductive LTL where
  | tt
  | ff
  | ap (name : String)
  | not (a : LTL)
  | and (a b : LTL)
  | or (a b : LTL)
  | xor (a b : LTL)
  | implies (a b : LTL)
  | equiv (a b : LTL)
  | next (a : LTL)
  | strongNext (a : LTL)
  | eventually (a : LTL)
  | always (a : LTL)
  | U (a b : LTL)
  | R (a b : LTL)
  | W (a b : LTL)
  | M (a b : LTL)
  | closure (r : Sere)
  | econcat (r : Sere) (f : LTL)
  | uconcat (r : Sere) (f : LTL)
  deriving Repr, Inhabited, DecidableEq

/-- `Sat w i φ`: the suffix of `w` starting at position `i` satisfies `φ`. -/
def Sat (w : Word) : Nat → LTL → Prop
  | _, .tt => True
  | _, .ff => False
  | i, .ap p => w i p = true
  | i, .not a => ¬ Sat w i a
  | i, .and a b => Sat w i a ∧ Sat w i b
  | i, .or a b => Sat w i a ∨ Sat w i b
  | i, .xor a b => ¬ (Sat w i a ↔ Sat w i b)
  | i, .implies a b => Sat w i a → Sat w i b
  | i, .equiv a b => (Sat w i a ↔ Sat w i b)
  | i, .next a => Sat w (i + 1) a
  | i, .strongNext a => Sat w (i + 1) a
  | i, .eventually a => ∃ j, i ≤ j ∧ Sat w j a
  | i, .always a => ∀ j, i ≤ j → Sat w j a
  | i, .U a b =>
      ∃ j, i ≤ j ∧ Sat w j b ∧ ∀ k, i ≤ k → k < j → Sat w k a
  | i, .R a b =>
      ∀ j, i ≤ j → Sat w j b ∨ ∃ k, i ≤ k ∧ k < j ∧ Sat w k a
  | i, .W a b =>
      (∃ j, i ≤ j ∧ Sat w j b ∧ ∀ k, i ≤ k → k < j → Sat w k a) ∨
        ∀ j, i ≤ j → Sat w j a
  | i, .M a b =>
      ∃ j, i ≤ j ∧ Sat w j a ∧ Sat w j b ∧ ∀ k, i ≤ k → k < j → Sat w k b
  | i, .closure r => ClosureSat w i r
  | i, .econcat r f => ∃ k, i ≤ k ∧ SSat w i (k + 1) r ∧ Sat w k f
  | i, .uconcat r f => ∀ k, i ≤ k → SSat w i (k + 1) r → Sat w k f

/-- The models of a formula: the words satisfying it at position 0. -/
def Models (φ : LTL) (w : Word) : Prop := Sat w 0 φ

end Ltl2tgba
