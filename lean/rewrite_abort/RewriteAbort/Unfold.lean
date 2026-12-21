/-
Module: Unfolding `ranged`

Author: generated for diffblue/hw-cbmc, src/temporal-logic/rewrite_abort.cpp

`ranged` recurses on the start of the window and then on its length, so Lean
compiles it by well-founded recursion and `rw [ranged]` is the only way to
unfold it.  These are its arms, one per arm of the C++ `abort_ranged` and with
the `conjunctive` flag already resolved, so that no proof below has to reason
under an `if`.  With them every such proof is an ordinary induction on `Nat`.
-/

import RewriteAbort.Rewrite

namespace RewriteAbort

variable {S : Type}
variable {b : S → Prop} {op : Formula S} {conj : Bool}

/-- Shifting a window: `always [m:n] φ` is `X always [m-1:n-1] φ`, and
likewise for `s_eventually`. -/
@[simp] theorem ranged_succ (lo : Nat) (extra : Option Nat) :
    ranged b (lo + 1) extra op conj
      = guard b (.X (ranged b lo extra op conj)) := by
  rw [ranged]

/-- An unbounded window of `always` is `G`. -/
@[simp] theorem ranged_none_true : ranged b 0 none op true = .W op (.atom b) := by
  rw [ranged]; rfl

/-- An unbounded window of `s_eventually` is `F`. -/
@[simp] theorem ranged_none_false : ranged b 0 none op false = .F op := by
  rw [ranged]; rfl

/-- A window of one cycle is the operand. -/
@[simp] theorem ranged_zero : ranged b 0 (some 0) op conj = op := by
  rw [ranged]

/-- A longer window of `always`. -/
@[simp] theorem ranged_succ_true (e : Nat) :
    ranged b 0 (some (e + 1)) op true
      = .and op (guard b (.X (ranged b 0 (some e) op true))) := by
  rw [ranged]; rfl

/-- A longer window of `s_eventually`. -/
@[simp] theorem ranged_succ_false (e : Nat) :
    ranged b 0 (some (e + 1)) op false
      = .or op (guard b (.X (ranged b 0 (some e) op false))) := by
  rw [ranged]; rfl

end RewriteAbort
