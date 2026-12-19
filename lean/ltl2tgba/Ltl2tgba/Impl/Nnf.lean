/-
Module: Implementation — negation normal form

The translator works on formulas in negation normal form over numbered
atomic propositions: negation only on propositions, and only the
operators `&`, `|`, `X`, `U` and `R`.  `F`, `G`, `W` and `M` become `U`/`R`
formulas, so the tableau needs one rule per operator of this small set.

SERE operators become `econcat m r f` (`{r}<>-> f`), `uconcat r f`
(`{r}[]-> f`), `closure r` (`{r}`) and `nclosure m r` (`!{r}`), with `r`
an `NSere`.  The flag `m` of the two eventualities is the *mark* of the
breakpoint construction in `Impl/Tableau.lean`; it does not affect the
meaning.

The smart constructors `mkAnd` … `mkRelease` fold constants and a few
idempotent nestings (`F F a = F a`, `G G a = G a`); each is proved to keep
the meaning in `Proof/Nnf.lean`.
-/

import Ltl2tgba.Spec.LTL
import Ltl2tgba.Impl.Sere

namespace Ltl2tgba

/-- Words over numbered propositions, as used by the implementation. -/
abbrev IWord := Nat → Nat → Bool

/-- Formulas in negation normal form.  `lit p true` is proposition `p`,
`lit p false` its negation. -/
inductive Nnf where
  | tt
  | ff
  | lit (p : Nat) (pos : Bool)
  | and (a b : Nnf)
  | or (a b : Nnf)
  | next (a : Nnf)
  | U (a b : Nnf)
  | R (a b : Nnf)
  | econcat (m : Bool) (r : NSere) (f : Nnf)
  | uconcat (r : NSere) (f : Nnf)
  | closure (r : NSere)
  | nclosure (m : Bool) (r : NSere)
  deriving Repr, Inhabited, DecidableEq, Hashable

/-- `w'` agrees with `w` on positions `i` to `k`, both included. -/
def IAgreeOn (w w' : IWord) (i k : Nat) : Prop :=
  ∀ m, i ≤ m → m ≤ k → w' m = w m

/-- The weak closure `{r}` at position `i`, as in `Spec/Sere.lean`. -/
def NClosureSat (w : IWord) (i : Nat) (r : NSere) : Prop :=
  (∃ k, i ≤ k ∧ NSSat w i (k + 1) r) ∨
    ∀ k, i ≤ k → ∃ w' j, IAgreeOn w w' i k ∧ k < j ∧ NSSat w' i j r

namespace Nnf

/-- Semantics of NNF formulas over a word of numbered propositions. -/
def Sat (w : IWord) : Nat → Nnf → Prop
  | _, .tt => True
  | _, .ff => False
  | i, .lit p pos => w i p = pos
  | i, .and a b => Sat w i a ∧ Sat w i b
  | i, .or a b => Sat w i a ∨ Sat w i b
  | i, .next a => Sat w (i + 1) a
  | i, .U a b =>
      ∃ j, i ≤ j ∧ Sat w j b ∧ ∀ k, i ≤ k → k < j → Sat w k a
  | i, .R a b =>
      ∀ j, i ≤ j → Sat w j b ∨ ∃ k, i ≤ k ∧ k < j ∧ Sat w k a
  | i, .econcat _ r f => ∃ k, i ≤ k ∧ NSSat w i (k + 1) r ∧ Sat w k f
  | i, .uconcat r f => ∀ k, i ≤ k → NSSat w i (k + 1) r → Sat w k f
  | i, .closure r => NClosureSat w i r
  | i, .nclosure _ r => ¬ NClosureSat w i r

/-- Conjunction with constant folding. -/
def mkAnd (a b : Nnf) : Nnf :=
  match a, b with
  | .tt, b => b
  | a, .tt => a
  | .ff, _ => .ff
  | _, .ff => .ff
  | a, b => if a = b then a else .and a b

/-- Disjunction with constant folding. -/
def mkOr (a b : Nnf) : Nnf :=
  match a, b with
  | .ff, b => b
  | a, .ff => a
  | .tt, _ => .tt
  | _, .tt => .tt
  | a, b => if a = b then a else .or a b

/-- Next with constant folding (`X 1 = 1` and `X 0 = 0` on infinite
words). -/
def mkNext (a : Nnf) : Nnf :=
  match a with
  | .tt => .tt
  | .ff => .ff
  | a => .next a

/-- Until with constant folding and `F F b = F b`. -/
def mkUntil (a b : Nnf) : Nnf :=
  match a, b with
  | _, .tt => .tt
  | _, .ff => .ff
  | .ff, b => b
  | .tt, .U .tt b => .U .tt b
  | a, b => .U a b

/-- Release with constant folding and `G G b = G b`. -/
def mkRelease (a b : Nnf) : Nnf :=
  match a, b with
  | _, .tt => .tt
  | _, .ff => .ff
  | .tt, b => b
  | .ff, .R .ff b => .R .ff b
  | a, b => .R a b

/-- The subformulas of a formula, the formula itself included. -/
def subs : Nnf → List Nnf
  | .tt => [.tt]
  | .ff => [.ff]
  | .lit p b => [.lit p b]
  | .and a b => .and a b :: (subs a ++ subs b)
  | .or a b => .or a b :: (subs a ++ subs b)
  | .next a => .next a :: subs a
  | .U a b => .U a b :: (subs a ++ subs b)
  | .R a b => .R a b :: (subs a ++ subs b)
  | .econcat m r f => .econcat m r f :: subs f
  | .uconcat r f => .uconcat r f :: subs f
  | .closure r => [.closure r]
  | .nclosure m r => [.nclosure m r]

/-- Whether a formula is an until; these are the formulas that get an
acceptance set. -/
def isUntil : Nnf → Bool
  | .U _ _ => true
  | _ => false

/-- Whether a formula is a marked eventuality of the breakpoint
construction. -/
def isMarked : Nnf → Bool
  | .econcat true _ _ | .nclosure true _ => true
  | _ => false

/-- Whether a formula is an eventuality over a SERE, which needs the
breakpoint acceptance set. -/
def isSereEv : Nnf → Bool
  | .econcat _ _ _ | .nclosure _ _ => true
  | _ => false

end Nnf

/-- Position of the first occurrence of `s` in `l`, or `l.length`. -/
def indexOf (l : List String) (s : String) : Nat :=
  match l with
  | [] => 0
  | x :: xs => if x = s then 0 else indexOf xs s + 1

/-- Append the propositions of a Boolean formula to `acc`, in order of
first occurrence, without duplicates. -/
def collectApsB (acc : List String) : BoolF → List String
  | .tt | .ff => acc
  | .ap p => if p ∈ acc then acc else acc ++ [p]
  | .not a => collectApsB acc a
  | .and a b | .or a b | .xor a b | .implies a b | .equiv a b =>
      collectApsB (collectApsB acc a) b

/-- Append the propositions of a SERE to `acc`. -/
def collectApsS (acc : List String) : Sere → List String
  | .bool b => collectApsB acc b
  | .or r s | .andLM r s | .andNLM r s | .concat r s | .fusion r s =>
      collectApsS (collectApsS acc r) s
  | .star r _ _ | .firstMatch r | .fplus r => collectApsS acc r

/-- Append the propositions of a formula to `acc`, in order of first
occurrence, without duplicates. -/
def collectAps (acc : List String) : LTL → List String
  | .tt | .ff => acc
  | .ap p => if p ∈ acc then acc else acc ++ [p]
  | .not a | .next a | .strongNext a | .eventually a | .always a =>
      collectAps acc a
  | .and a b | .or a b | .xor a b | .implies a b | .equiv a b
  | .U a b | .R a b | .W a b | .M a b =>
      collectAps (collectAps acc a) b
  | .closure r => collectApsS acc r
  | .econcat r f | .uconcat r f => collectAps (collectApsS acc r) f

/-- The index word of a word, for a list of proposition names: proposition
`p` is the `p`-th name. -/
def indexWord (aps : List String) (w : Word) : IWord :=
  fun i p => match aps[p]? with
    | some s => w i s
    | none => false

/-- The label of a Boolean formula. -/
def toBdd (aps : List String) : BoolF → Bdd
  | .tt => .tt
  | .ff => .ff
  | .ap p => Bdd.lit (indexOf aps p) true
  | .not a => (toBdd aps a).not
  | .and a b => (toBdd aps a).and (toBdd aps b)
  | .or a b => (toBdd aps a).or (toBdd aps b)
  | .xor a b =>
      ((toBdd aps a).and (toBdd aps b).not).or ((toBdd aps a).not.and (toBdd aps b))
  | .implies a b => (toBdd aps a).not.or (toBdd aps b)
  | .equiv a b =>
      ((toBdd aps a).and (toBdd aps b)).or ((toBdd aps a).not.and (toBdd aps b).not)

/-- A SERE over numbered propositions. -/
def toNSere (aps : List String) : Sere → NSere
  | .bool b => .atom (toBdd aps b)
  | .or r s => .or (toNSere aps r) (toNSere aps s)
  | .andLM r s => .andLM (toNSere aps r) (toNSere aps s)
  | .andNLM r s => .andNLM (toNSere aps r) (toNSere aps s)
  | .concat r s => .concat (toNSere aps r) (toNSere aps s)
  | .fusion r s => .fusion (toNSere aps r) (toNSere aps s)
  | .star r lo hi => .star (toNSere aps r) lo hi
  | .firstMatch r => .fm (toNSere aps r)
  | .fplus r => .fplus (toNSere aps r)

open Nnf in
/-- Negation normal form of `φ` (when `pos`) or of `¬φ` (when `!pos`), with
propositions numbered by their position in `aps`. -/
def toNnf (aps : List String) (pos : Bool) : LTL → Nnf
  | .tt => if pos then .tt else .ff
  | .ff => if pos then .ff else .tt
  | .ap p => .lit (indexOf aps p) pos
  | .not a => toNnf aps (!pos) a
  | .and a b =>
      if pos then mkAnd (toNnf aps true a) (toNnf aps true b)
      else mkOr (toNnf aps false a) (toNnf aps false b)
  | .or a b =>
      if pos then mkOr (toNnf aps true a) (toNnf aps true b)
      else mkAnd (toNnf aps false a) (toNnf aps false b)
  | .xor a b =>
      if pos then
        mkOr (mkAnd (toNnf aps true a) (toNnf aps false b))
          (mkAnd (toNnf aps false a) (toNnf aps true b))
      else
        mkOr (mkAnd (toNnf aps true a) (toNnf aps true b))
          (mkAnd (toNnf aps false a) (toNnf aps false b))
  | .implies a b =>
      if pos then mkOr (toNnf aps false a) (toNnf aps true b)
      else mkAnd (toNnf aps true a) (toNnf aps false b)
  | .equiv a b =>
      if pos then
        mkOr (mkAnd (toNnf aps true a) (toNnf aps true b))
          (mkAnd (toNnf aps false a) (toNnf aps false b))
      else
        mkOr (mkAnd (toNnf aps true a) (toNnf aps false b))
          (mkAnd (toNnf aps false a) (toNnf aps true b))
  | .next a => mkNext (toNnf aps pos a)
  | .strongNext a => mkNext (toNnf aps pos a)
  | .eventually a =>
      if pos then mkUntil .tt (toNnf aps true a)
      else mkRelease .ff (toNnf aps false a)
  | .always a =>
      if pos then mkRelease .ff (toNnf aps true a)
      else mkUntil .tt (toNnf aps false a)
  | .U a b =>
      if pos then mkUntil (toNnf aps true a) (toNnf aps true b)
      else mkRelease (toNnf aps false a) (toNnf aps false b)
  | .R a b =>
      if pos then mkRelease (toNnf aps true a) (toNnf aps true b)
      else mkUntil (toNnf aps false a) (toNnf aps false b)
  -- a W b = b R (a | b);  !(a W b) = !b U (!a & !b)
  | .W a b =>
      if pos then mkRelease (toNnf aps true b) (mkOr (toNnf aps true a) (toNnf aps true b))
      else mkUntil (toNnf aps false b) (mkAnd (toNnf aps false a) (toNnf aps false b))
  -- a M b = b U (a & b);  !(a M b) = !b R (!a | !b)
  | .M a b =>
      if pos then mkUntil (toNnf aps true b) (mkAnd (toNnf aps true a) (toNnf aps true b))
      else mkRelease (toNnf aps false b) (mkOr (toNnf aps false a) (toNnf aps false b))
  | .closure r => if pos then .closure (toNSere aps r) else .nclosure false (toNSere aps r)
  -- !({r}<>-> f) = {r}[]-> !f
  | .econcat r f =>
      if pos then .econcat false (toNSere aps r) (toNnf aps true f)
      else .uconcat (toNSere aps r) (toNnf aps false f)
  | .uconcat r f =>
      if pos then .uconcat (toNSere aps r) (toNnf aps true f)
      else .econcat false (toNSere aps r) (toNnf aps false f)

end Ltl2tgba
