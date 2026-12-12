/-
Module: The definitions are not degenerate

Author: generated for diffblue/hw-cbmc, src/temporal-logic/rewrite_abort.cpp

The theorems in `Correctness.lean` and `Duality.lean` are equivalences, so a
specification that was accidentally trivial would make them cheap.  The facts
below are the evidence that it is not, on the designs of the regression tests:
a four-bit counter, where the abort condition and the property are predicates
on the count and so are independent of each other.

The last two are the interesting ones.  `acceptOn_but_not_sat` is
`disable_iff4` p0: an attempt the abort rescues.  `not_acceptOn_too_late` is
p1: the abort arrives after the property has already failed, and F.5.3.1 does
not let it rescue the attempt.  `ranged_unfolding_is_weaker` is the reason
`abort_ranged` unfolds a window into `X` instead of pushing the condition into
the operand: the two differ on this path.
-/

import RewriteAbort.Duality

namespace RewriteAbort

/-- The counter of `disable_iff4.sv` and `sva_abort4.sv`, as a path. -/
def count : Path Nat := fun k => k

/-- `c == m`, an abort condition. -/
def isVal (m : Nat) : Nat → Prop := fun c => c = m

/-- Beyond cycle `m` the attempt aborted by `c == m` sees nothing. -/
theorem trunc_count_none {m k : Nat} (h : m ≤ k) :
    trunc (isVal m) count 0 k = none :=
  (trunc_eq_none_iff _ _ _ _).mpr ⟨m, Nat.zero_le m, h, rfl⟩

/-- Before cycle `m` it sees the counter. -/
theorem trunc_count_some {m k : Nat} (h : k < m) :
    trunc (isVal m) count 0 k = some (count k) :=
  trunc_eq_some (fun j _ hjk hj => by
    have : j = m := hj
    omega)

/-- `always c != 3` fails on the counter, at cycle 3. -/
theorem not_sat_counter : ¬ sat count (.G (.atom (fun c => c ≠ 3))) 0 := by
  intro h
  exact h 3 (Nat.zero_le 3) rfl

/-- But `disable iff (c == 2) (always c != 3)` succeeds: the attempt is
aborted at cycle 2, while it is still undecided.  This is `disable_iff4` p0. -/
theorem acceptOn_counter :
    AcceptOn (isVal 2) (.G (.atom (fun c => c ≠ 3))) count 0 := by
  show satT True (trunc (isVal 2) count 0) (.G (.atom (fun c => c ≠ 3))) 0
  intro k _
  by_cases hk : 2 ≤ k
  · simp only [satT, trunc_count_none hk]
  · simp only [satT, trunc_count_some (Nat.lt_of_not_le hk), count]
    omega

/-- The two together: the rewrite genuinely weakens the property, and the
headline theorem relates the two sides. -/
theorem acceptOn_but_not_sat :
    sat count (A (isVal 2) (.G (.atom (fun c => c ≠ 3)))) 0 ∧
    ¬ sat count (.G (.atom (fun c => c ≠ 3))) 0 :=
  ⟨(sat_A_iff_acceptOn _ _ _ _).mpr acceptOn_counter, not_sat_counter⟩

/-- An abort that arrives too late does not rescue the attempt: `always c != 1`
has already failed at cycle 1 when `c == 2` holds at cycle 2.  This is
`disable_iff4` p1, and it is the content of F.5.3.1. -/
theorem not_acceptOn_too_late :
    ¬ AcceptOn (isVal 2) (.G (.atom (fun c => c ≠ 1))) count 0 := by
  intro h
  have h1 := h 1 (Nat.zero_le 1)
  simp only [satT, trunc_count_some (by omega : (1 : Nat) < 2), count] at h1
  exact h1 rfl

/-- `reject_on` is not `accept_on`: the same attempt that `accept_on` rescues
is rejected, because a safety property is never decided true on a prefix. -/
theorem not_rejectOn_counter :
    ¬ RejectOn (isVal 2) (.G (.atom (fun c => c ≠ 3))) count 0 := by
  intro h
  have h2 := h 2 (Nat.zero_le 2)
  simp only [satT, trunc_count_none (Nat.le_refl 2)] at h2

/-- **Why `abort_ranged` unfolds a window into `X`.**

Pushing the abort condition into the operand of the window, which would give
`always [0:1] (b ∨ ψ)`, asks for the condition in the cycle of the obligation.
The rewrite instead excuses an obligation as soon as the condition held at
*some* earlier cycle of the window, which is what 1800-2017 16.12.11 says.  On
the counter with `b` the condition `c == 0` and `ψ` the property `c != 1`, the
abort happens at cycle 0 and the obligation that fails is at cycle 1, so the
two differ. -/
theorem ranged_unfolding_is_weaker :
    sat count
        (A (isVal 0) (.rangedG 0 (some 1) (.atom (fun c => c ≠ 1)))) 0 ∧
    ¬ sat count
        (.rangedG 0 (some 1)
          (.or (.atom (isVal 0)) (.atom (fun c => c ≠ 1)))) 0 := by
  constructor
  · show sat count
      (ranged (isVal 0) 0 (some 1) (A (isVal 0) (.atom (fun c => c ≠ 1))) true) 0
    rw [ranged_succ_true, ranged_zero]
    exact ⟨Or.inl rfl, Or.inl rfl⟩
  · intro h
    have h1 := h 1 ((inRange_zero_some 1 1).mpr (Nat.le_refl 1))
    rcases h1 with h1 | h1
    · exact Nat.succ_ne_zero 0 h1
    · exact h1 rfl

end RewriteAbort
