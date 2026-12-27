/-
Module: Specification — SEREs

Spot's Sequential Extended Regular Expressions (`doc/tl/tl.pdf`, section
"SERE Operators"), over finite segments of a word.  `SSat w i j r` means
that the segment `w i, …, w (j-1)` (empty when `i = j`) matches `r`.

| constructor | Spot syntax | meaning |
|---|---|---|
| `bool b` | `b` | one letter satisfying the Boolean formula `b` |
| `or r s` | `r \| s` | union |
| `andLM r s` | `r && s` | both match the same segment |
| `andNLM r s` | `r & s` | one matches the segment, the other a prefix of it |
| `concat r s` | `r ; s` | concatenation |
| `fusion r s` | `r : s` | concatenation overlapping on one letter |
| `star r lo hi` | `r[*lo..hi]` | between `lo` and `hi` (`none`: unbounded) copies concatenated |
| `fplus r` | `r[:+]` | one or more copies fused, i.e. `r : r : … : r : 1` |
| `firstMatch r` | `first_match(r)` | a match of `r` with no shorter match |

Spot's other SERE syntax (`[+]`, `[->]`, `[=]`, `##`, `[:*]`, `[:*i..j]`,
`[:*i..]`, `[*0]` for the empty word, ...) is syntactic sugar for these,
expanded by the parser as in `tl.pdf`.

`tl.pdf` defines `r[:*i..]` by `r[:*0..] = 1 | r[:*1..]` and
`r[:*(i+1)..] = r : r[:*i..]`, the least solution of these equations, so
`r[:+] = r[:*1..]` holds on a segment when it splits into `n + 1` copies of
`r` (`n ≥ 0`), each copy starting on the last letter of the previous one,
followed by the one letter of `1` on the last letter of the last copy.
Each copy is therefore non-empty, and the whole segment is the union of
the copies.
-/

import Ltl2tgba.Spec.Basic

namespace Ltl2tgba

/-- Boolean formulas, the letters of SEREs. -/
inductive BoolF where
  | tt
  | ff
  | ap (name : String)
  | not (a : BoolF)
  | and (a b : BoolF)
  | or (a b : BoolF)
  | xor (a b : BoolF)
  | implies (a b : BoolF)
  | equiv (a b : BoolF)
  deriving Repr, Inhabited, DecidableEq

/-- The truth value of a Boolean formula under a valuation. -/
def BoolF.eval (v : Valuation) : BoolF → Bool
  | .tt => true
  | .ff => false
  | .ap p => v p
  | .not a => !(a.eval v)
  | .and a b => a.eval v && b.eval v
  | .or a b => a.eval v || b.eval v
  | .xor a b => a.eval v != b.eval v
  | .implies a b => !(a.eval v) || b.eval v
  | .equiv a b => a.eval v == b.eval v

/-- SEREs. -/
inductive Sere where
  | bool (b : BoolF)
  | or (r s : Sere)
  | andLM (r s : Sere)
  | andNLM (r s : Sere)
  | concat (r s : Sere)
  | fusion (r s : Sere)
  | star (r : Sere) (lo : Nat) (hi : Option Nat)
  | firstMatch (r : Sere)
  | fplus (r : Sere)
  deriving Repr, Inhabited, DecidableEq

/-- `n` consecutive segments, each satisfying `P`, from `i` to `j`. -/
def Iter (P : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | 0, i, j => i = j
  | n + 1, i, j => ∃ k, i ≤ k ∧ k ≤ j ∧ P i k ∧ Iter P n k j

/-- `n` segments satisfying `P` fused, then one letter, from `i` to `j`:
each segment starts on the last letter of the previous one, and the final
letter is the last letter of the last segment (`r[:*n]` with
`r[:*0] = 1`). -/
def FIter (P : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | 0, i, j => j = i + 1
  | n + 1, i, j => ∃ k, i ≤ k ∧ k < j ∧ P i (k + 1) ∧ FIter P n k j

/-- `n` is within the bounds `lo` and `hi` of a repetition. -/
def InRange (lo : Nat) (hi : Option Nat) (n : Nat) : Prop :=
  lo ≤ n ∧ ∀ h, hi = some h → n ≤ h

/-- `SSat w i j r`: the segment of `w` from `i` (inclusive) to `j`
(exclusive) matches `r`. -/
def SSat (w : Word) : Nat → Nat → Sere → Prop
  | i, j, .bool b => j = i + 1 ∧ b.eval (w i) = true
  | i, j, .or r s => SSat w i j r ∨ SSat w i j s
  | i, j, .andLM r s => SSat w i j r ∧ SSat w i j s
  | i, j, .andNLM r s =>
      ∃ k, i ≤ k ∧ k ≤ j ∧ ((SSat w i j r ∧ SSat w i k s) ∨ (SSat w i k r ∧ SSat w i j s))
  | i, j, .concat r s => ∃ k, i ≤ k ∧ k ≤ j ∧ SSat w i k r ∧ SSat w k j s
  | i, j, .fusion r s => ∃ k, i ≤ k ∧ k < j ∧ SSat w i (k + 1) r ∧ SSat w k j s
  | i, j, .star r lo hi => ∃ n, InRange lo hi n ∧ Iter (fun a b => SSat w a b r) n i j
  | i, j, .firstMatch r => SSat w i j r ∧ ∀ k, i ≤ k → k < j → ¬ SSat w i k r
  | i, j, .fplus r => ∃ n, FIter (fun a b => SSat w a b r) (n + 1) i j

/-- `w'` agrees with `w` on positions `i` to `k`, both included. -/
def AgreeOn (w w' : Word) (i k : Nat) : Prop :=
  ∀ m, i ≤ m → m ≤ k → w' m = w m

/-- Spot's weak closure `{r}` at position `i`: either a non-empty prefix of
the suffix matches `r`, or every non-empty prefix can be extended to a
finite word matching `r`. -/
def ClosureSat (w : Word) (i : Nat) (r : Sere) : Prop :=
  (∃ k, i ≤ k ∧ SSat w i (k + 1) r) ∨
    ∀ k, i ≤ k → ∃ w' j, AgreeOn w w' i k ∧ k < j ∧ SSat w' i j r

end Ltl2tgba
