/-
Module: Implementation — SEREs and their derivatives

SEREs over numbered propositions, with `Bdd` letters, and Antimirov-style
partial derivatives: `pd r` lists pairs `(b, r')` such that a non-empty
segment matches `r` exactly when its first letter satisfies some `b` and
the rest matches the corresponding `r'` (`Proof/Sere.lean`).

For `r[:+]` the derivatives are those of `r` (this copy is the last one)
and, for each, the residual fused with `r[:+]` (more copies follow).  No
fixpoint is needed although `r` may match a single letter: such a copy
ends on the letter it starts on, so the next copy starts on the same
letter and the copy can be dropped from the match.  The residual `eps`
is not fused, since `eps : s` matches nothing.  The tableau
uses derivatives to unroll `{r}<>-> f`, `{r}[]-> f` and the closures one
letter at a time.

`isLive r` decides, within a bound on the number of derivatives it
explores, whether some finite word matches `r`; `none` means it gave up.
-/

import Ltl2tgba.Impl.Bdd

namespace Ltl2tgba

/-- SEREs over numbered propositions.  `atom b` is one letter satisfying
`b`; `eps` is the empty word. -/
inductive NSere where
  | atom (b : Bdd)
  | eps
  | or (r s : NSere)
  | andLM (r s : NSere)
  | andNLM (r s : NSere)
  | concat (r s : NSere)
  | fusion (r s : NSere)
  | star (r : NSere) (lo : Nat) (hi : Option Nat)
  | fm (r : NSere)
  | fplus (r : NSere)
  deriving Repr, Inhabited, DecidableEq, Hashable

/-- `n` consecutive segments, each satisfying `P`, from `i` to `j`. -/
def NIter (P : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | 0, i, j => i = j
  | n + 1, i, j => ∃ k, i ≤ k ∧ k ≤ j ∧ P i k ∧ NIter P n k j

/-- `n` segments satisfying `P` fused, then one letter, from `i` to `j`. -/
def NFIter (P : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | 0, i, j => j = i + 1
  | n + 1, i, j => ∃ k, i ≤ k ∧ k < j ∧ P i (k + 1) ∧ NFIter P n k j

/-- `n` is within the bounds `lo` and `hi` of a repetition. -/
def NInRange (lo : Nat) (hi : Option Nat) (n : Nat) : Prop :=
  lo ≤ n ∧ ∀ h, hi = some h → n ≤ h

/-- The segment of `w` from `i` (inclusive) to `j` (exclusive) matches
`r`. -/
def NSSat (w : Nat → Nat → Bool) : Nat → Nat → NSere → Prop
  | i, j, .atom b => j = i + 1 ∧ b.eval (w i) = true
  | i, j, .eps => j = i
  | i, j, .or r s => NSSat w i j r ∨ NSSat w i j s
  | i, j, .andLM r s => NSSat w i j r ∧ NSSat w i j s
  | i, j, .andNLM r s =>
      ∃ k, i ≤ k ∧ k ≤ j ∧ ((NSSat w i j r ∧ NSSat w i k s) ∨ (NSSat w i k r ∧ NSSat w i j s))
  | i, j, .concat r s => ∃ k, i ≤ k ∧ k ≤ j ∧ NSSat w i k r ∧ NSSat w k j s
  | i, j, .fusion r s => ∃ k, i ≤ k ∧ k < j ∧ NSSat w i (k + 1) r ∧ NSSat w k j s
  | i, j, .star r lo hi => ∃ n, NInRange lo hi n ∧ NIter (fun a b => NSSat w a b r) n i j
  | i, j, .fm r => NSSat w i j r ∧ ∀ k, i ≤ k → k < j → ¬ NSSat w i k r
  | i, j, .fplus r => ∃ n, NFIter (fun a b => NSSat w a b r) (n + 1) i j

namespace NSere

/-- Whether `r` matches the empty word. -/
def nullable : NSere → Bool
  | .atom _ => false
  | .eps => true
  | .or r s => r.nullable || s.nullable
  | .andLM r s => r.nullable && s.nullable
  | .andNLM r s => r.nullable && s.nullable
  | .concat r s => r.nullable && s.nullable
  | .fusion _ _ => false
  | .star r lo hi => hi.all (lo ≤ ·) && (lo == 0 || r.nullable)
  | .fm r => r.nullable
  | .fplus _ => false

/-- Concatenation, simplifying an empty left side. -/
def mkConcat (r s : NSere) : NSere :=
  match r with
  | .eps => s
  | r => .concat r s

/-- The disjunction of a list of SEREs (`atom ff` for none). -/
def orList : List NSere → NSere
  | [] => .atom .ff
  | [r] => r
  | r :: rs => .or r (orList rs)

/-- Remove duplicates, keeping first occurrences. -/
def dedup : List NSere → List NSere
  | [] => []
  | r :: rs => if r ∈ rs then dedup rs else r :: dedup rs

/-- Pairwise conjunctions of labels, dropping syntactically false ones. -/
def pairs (l1 l2 : List (Bdd × NSere)) (k : NSere → NSere → NSere) : List (Bdd × NSere) :=
  l1.flatMap fun x => l2.filterMap fun y =>
    let l := x.1.and y.1
    if l = .ff then none else some (l, k x.2 y.2)

/-- For a list of derivatives, the letter classes: each entry is the label
of the letters that enable exactly the listed residuals. -/
def partitions : List (Bdd × NSere) → List (Bdd × List NSere)
  | [] => [(.tt, [])]
  | x :: xs => (partitions xs).flatMap fun (l, S) =>
      [(l.and x.1, x.2 :: S), (l.and x.1.not, S)].filter fun y => y.1 ≠ .ff

/-- Partial derivatives. -/
def pd : NSere → List (Bdd × NSere)
  | .atom b => if b = .ff then [] else [(b, .eps)]
  | .eps => []
  | .or r s => r.pd ++ s.pd
  | .andLM r s => pairs r.pd s.pd .andLM
  | .andNLM r s =>
      pairs r.pd s.pd .andNLM ++ (if s.nullable then r.pd else []) ++
        (if r.nullable then s.pd else [])
  | .concat r s =>
      r.pd.map (fun x => (x.1, mkConcat x.2 s)) ++ (if r.nullable then s.pd else [])
  | .fusion r s =>
      r.pd.map (fun x => (x.1, .fusion x.2 s)) ++
        pairs (r.pd.filter fun x => x.2.nullable) s.pd (fun _ s' => s')
  | .star r lo hi =>
      if hi.any (fun h => h == 0 || h < lo) then []
      else r.pd.map fun x =>
        (x.1, mkConcat x.2 (.star r (if r.nullable then 0 else lo - 1) (hi.map (· - 1))))
  | .fm r =>
      if r.nullable then []
      else (partitions r.pd).filterMap fun (l, S) =>
        if S = [] then none else some (l, .fm (orList (dedup S)))
  | .fplus r =>
      r.pd.flatMap fun x =>
        if x.2 = .eps then [x] else [x, (x.1, .fusion x.2 (.fplus r))]

/-- A cube (list of literals) is consistent. -/
def consistent (c : List (Nat × Bool)) : Bool :=
  c.all fun x => c.all fun y => x.1 != y.1 || x.2 == y.2

/-- Some letter satisfies the label. -/
def satB (b : Bdd) : Bool := b.cubes.any consistent

/-- Breadth-first search for a nullable derivative, exploring at most
`fuel` SEREs. -/
def liveSearch : Nat → List NSere → List NSere → Option Bool
  | 0, _, _ => none
  | _ + 1, [], _ => some false
  | fuel + 1, r :: todo, seen =>
      if r.nullable then some true
      else
        let succ := ((r.pd.filter fun x => satB x.1).map Prod.snd)
        let new := dedup (succ.filter fun x => !(seen.contains x))
        liveSearch fuel (todo ++ new) (seen ++ new)

/-- Whether some finite word matches `r`; `none` when the search gives
up. -/
def isLive (r : NSere) : Option Bool := liveSearch 200000 [r] [r]

end NSere

end Ltl2tgba
