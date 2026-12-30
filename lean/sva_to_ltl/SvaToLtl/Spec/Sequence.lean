/-
Module: Specification — sequences and their tight satisfaction

Sequences of IEEE 1800-2017 16.7–16.9, restricted to the operators that
`LTL_sequence_matches` (src/temporal-logic/sva_sequence_match.cpp) accepts.
Nothing here models code.

`Tight u s i n` says that `s` matches the `n` letters of `u` that start at
position `i`; `n = 0` is an empty match.  It follows 1800-2017 F.5.2
(tight satisfaction) with the delays of 16.9.2.  A word has letters
`Option S`: `none` is the letter `⊤` of F.5, which satisfies every Boolean
expression.  It is only needed for `weak`.
-/

namespace SvaToLtl

/-- An infinite word of states. -/
abbrev Word (S : Type) := Nat → S

/-- An infinite word of states and the letter `⊤` (`none`). -/
abbrev XWord (S : Type) := Nat → Option S

/-- A word of states, without `⊤`. -/
def lift (w : Word S) : XWord S := fun n => some (w n)

/-- The first `k` letters of `w`, followed by `⊤` forever. -/
def trunc (w : Word S) (k : Nat) : XWord S :=
  fun n => if n < k then some (w n) else none

/-- Boolean expressions.  `tt` is syntactic, as the code tests conditions
for being the constant `true`; `pred` is any other state predicate. -/
inductive Cond (S : Type) where
  | tt
  | pred (p : S → Prop)
  | and (c d : Cond S)

/-- A letter satisfies a Boolean expression. -/
def Cond.Sat : Cond S → Option S → Prop
  | .tt, _ => True
  | .pred p, x => ∀ s, x = some s → p s
  | .and c d, x => c.Sat x ∧ d.Sat x

/-- The number of cycles of a delay or of repetitions: `n`, `lo:hi` or
`lo:$`. -/
inductive Range where
  | single (n : Nat)
  | bounded (lo hi : Nat)
  | unbounded (lo : Nat)

def Range.Mem : Range → Nat → Prop
  | .single n, k => k = n
  | .bounded lo hi, k => lo ≤ k ∧ k ≤ hi
  | .unbounded lo, k => lo ≤ k

inductive Seq (S : Type) where
  | bool (c : Cond S)
  /-- `##r b`, without a left-hand side -/
  | delay1 (r : Range) (b : Seq S)
  /-- `a ##r b` -/
  | delay (a : Seq S) (r : Range) (b : Seq S)
  /-- `s [*r]` -/
  | rep (s : Seq S) (r : Range)
  | or (a b : Seq S)
  | and (a b : Seq S)
  /-- `c throughout s` -/
  | throughout (c : Cond S) (s : Seq S)

/-- `k` consecutive matches of `T`. -/
def Iter (T : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | 0, _, n => n = 0
  | k + 1, i, n => ∃ a b, n = a + b ∧ T i a ∧ Iter T k (i + a) b

/-- `s` matches the `n` letters of `u` from position `i`.

In `a ##d b`, for `d > 0`, the match of `b` begins `d` cycles after the last
letter of the match of `a`; if `a` has the empty match, this is `d - 1`
cycles after `i` (16.9.2.1).  For `d = 0` the last letter of `a` is the first
one of `b`, and neither may be empty.  `##d b` is `1 ##d b`. -/
def Tight (u : XWord S) : Seq S → Nat → Nat → Prop
  | .bool c, i, n => n = 1 ∧ c.Sat (u i)
  | .delay1 r b, i, n => ∃ d nb, r.Mem d ∧ (d = 0 → 1 ≤ nb) ∧
      n = d + nb ∧ Tight u b (i + d) nb
  | .delay a r b, i, n => ∃ d na nb, r.Mem d ∧ (d = 0 → 1 ≤ na ∧ 1 ≤ nb) ∧
      n + 1 = na + d + nb ∧ Tight u a i na ∧ Tight u b (i + na + d - 1) nb
  | .rep s r, i, n => ∃ k, r.Mem k ∧ Iter (Tight u s) k i n
  | .or a b, i, n => Tight u a i n ∨ Tight u b i n
  | .and a b, i, n => ∃ na nb, n = max na nb ∧ Tight u a i na ∧ Tight u b i nb
  | .throughout c s, i, n => Tight u s i n ∧ ∀ j, j < n → c.Sat (u (i + j))

end SvaToLtl
