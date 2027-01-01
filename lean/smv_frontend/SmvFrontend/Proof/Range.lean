/-
Module: soundness of the range arithmetic

The type of an integer expression is a range, and the type checker
computes the range of `a + b`, `a - b`, `a * b`, `-a` and `abs(a)` from
those of the operands (`Impl/Range.lean`).  The type is sound if the value
lies in the range whenever the operands lie in theirs.  This is proved for
the rules used here, connected to the evaluator (`Spec/Eval.lean`), and
refuted for the rules for `-` and `abs` that `smv_range.h` and
`smv_typecheck.cpp` used before https://github.com/diffblue/hw-cbmc/pull/2566.
-/

import SmvFrontend.Impl.Range
import SmvFrontend.Spec.Eval

namespace Smv
namespace Range

theorem add_sound {a b : Int} {r s : Range} (ha : Mem a r) (hb : Mem b s) :
    Mem (a + b) (add r s) := by
  simp only [Mem, add] at *; omega

theorem sub_sound {a b : Int} {r s : Range} (ha : Mem a r) (hb : Mem b s) :
    Mem (a - b) (sub r s) := by
  simp only [Mem, sub] at *; omega

/-- The old C++ `smv_ranget::operator-` is unsound: `0 - 5` with `0 ∈ 0..3`
and `5 ∈ 0..5` is not in `0..-2`. -/
theorem cppSub_unsound :
    ∃ a b r s, Mem a r ∧ Mem b s ∧ ¬ Mem (a - b) (cppSub r s) :=
  ⟨0, 5, ⟨0, 3⟩, ⟨0, 5⟩, by simp only [Mem, cppSub]; omega⟩

theorem neg_sound {a : Int} {r : Range} (ha : Mem a r) : Mem (-a) (neg r) := by
  simp only [Mem, neg] at *; omega

/-- `c` lies between `x` and `y` -/
private def Between (x y c : Int) : Prop := min x y ≤ c ∧ c ≤ max x y

/-- multiplication is monotone or antitone in each argument -/
private theorem between_mul_right {l h a : Int} (c : Int) (hl : l ≤ a) (hh : a ≤ h) :
    Between (l * c) (h * c) (a * c) := by
  unfold Between
  rcases Int.le_total 0 c with hc | hc
  · have h1 := Int.mul_le_mul_of_nonneg_right hl hc
    have h2 := Int.mul_le_mul_of_nonneg_right hh hc
    omega
  · have h1 := Int.mul_le_mul_of_nonpos_right hl hc
    have h2 := Int.mul_le_mul_of_nonpos_right hh hc
    omega

private theorem between_mul_left {l h b : Int} (c : Int) (hl : l ≤ b) (hh : b ≤ h) :
    Between (c * l) (c * h) (c * b) := by
  have := between_mul_right c hl hh
  rw [Int.mul_comm c l, Int.mul_comm c h, Int.mul_comm c b]
  exact this

theorem mul_sound {a b : Int} {r s : Range} (ha : Mem a r) (hb : Mem b s) :
    Mem (a * b) (mul r s) := by
  unfold Mem at *
  unfold mul
  simp only
  have h0 := between_mul_right b ha.1 ha.2
  have h1 := between_mul_left r.lo hb.1 hb.2
  have h2 := between_mul_left r.hi hb.1 hb.2
  unfold Between at *
  generalize a * b = ab at *
  generalize r.lo * b = lb at *
  generalize r.hi * b = hb' at *
  generalize r.lo * s.lo = p1 at *
  generalize r.lo * s.hi = p2 at *
  generalize r.hi * s.lo = p3 at *
  generalize r.hi * s.hi = p4 at *
  omega

theorem abs_sound {a : Int} {r : Range} (ha : Mem a r) :
    Mem (a.natAbs : Int) (abs r) := by
  have e1 : 0 ≤ a → (a.natAbs : Int) = a := Int.natAbs_of_nonneg
  have e2 : a ≤ 0 → (a.natAbs : Int) = -a := Int.ofNat_natAbs_of_nonpos
  simp only [Mem] at *
  unfold abs
  by_cases h1 : 0 ≤ r.lo
  · simp only [h1, ite_true]; omega
  · by_cases h2 : r.hi < 0
    · simp only [h1, h2, ite_true, ite_false]; omega
    · simp only [h1, h2, ite_false]; omega

/-- The old C++ type of `abs` is unsound: `abs(-3)` with `-3 ∈ -3..1` is not
in `3..1`. -/
theorem cppAbs_unsound : ∃ a r, Mem a r ∧ ¬ Mem (a.natAbs : Int) (cppAbs r) :=
  ⟨-3, ⟨-3, 1⟩, by unfold Mem cppAbs; decide⟩

/-! ## The precondition of `smv_ranget`

The constructor `smv_ranget(from, to)` requires `from <= to` (`Valid`),
and checks it since https://github.com/diffblue/hw-cbmc/pull/2745.  A
range that contains a value is valid, so the soundness theorems above give
that the rules produce valid ranges from valid operands: the check cannot
fail for them.  The old rule for `-` produces an empty range from valid
operands, which the check would have reported. -/

theorem valid_of_mem {a : Int} {r : Range} (h : Mem a r) : Valid r := by
  unfold Mem at h; unfold Valid; omega

theorem mem_lo {r : Range} (h : Valid r) : Mem r.lo r := by
  unfold Valid at h; unfold Mem; omega

theorem add_valid {r s : Range} (hr : Valid r) (hs : Valid s) :
    Valid (add r s) :=
  valid_of_mem (add_sound (mem_lo hr) (mem_lo hs))

theorem sub_valid {r s : Range} (hr : Valid r) (hs : Valid s) :
    Valid (sub r s) :=
  valid_of_mem (sub_sound (mem_lo hr) (mem_lo hs))

theorem neg_valid {r : Range} (hr : Valid r) : Valid (neg r) :=
  valid_of_mem (neg_sound (mem_lo hr))

theorem mul_valid {r s : Range} (hr : Valid r) (hs : Valid s) :
    Valid (mul r s) :=
  valid_of_mem (mul_sound (mem_lo hr) (mem_lo hs))

theorem abs_valid {r : Range} (hr : Valid r) : Valid (abs r) :=
  valid_of_mem (abs_sound (mem_lo hr))

/-- With the old `smv_ranget::operator-`, `0..3 - 0..5` is `0..-2`, which
violates the precondition. -/
theorem cppSub_invalid :
    ∃ r s, Valid r ∧ Valid s ∧ ¬ Valid (cppSub r s) :=
  ⟨⟨0, 3⟩, ⟨0, 5⟩, by simp only [Valid, cppSub]; omega⟩

end Range

/-! ## Connection to the evaluator

The rules above are about integers; the evaluator computes the value of a
typed expression.  For an expression of range type, `eval` produces
exactly the integer the rules are about, so the type of the result is
sound whenever those of the operands are. -/

theorem eval_add {ρ : Env} {a b : TExpr} {x y : Int} {lo hi : Int}
    (ha : eval ρ a = some (.int x)) (hb : eval ρ b = some (.int y)) :
    eval ρ (.app .add [a, b] (.range lo hi)) = some (.int (x + y)) := by
  simp [eval, evalList, ha, hb, Eval.applyOp, Eval.applyOp.arith, Eval.toInt]

theorem eval_sub {ρ : Env} {a b : TExpr} {x y : Int} {lo hi : Int}
    (ha : eval ρ a = some (.int x)) (hb : eval ρ b = some (.int y)) :
    eval ρ (.app .sub [a, b] (.range lo hi)) = some (.int (x - y)) := by
  simp [eval, evalList, ha, hb, Eval.applyOp, Eval.applyOp.arith, Eval.toInt]

theorem eval_mul {ρ : Env} {a b : TExpr} {x y : Int} {lo hi : Int}
    (ha : eval ρ a = some (.int x)) (hb : eval ρ b = some (.int y)) :
    eval ρ (.app .mul [a, b] (.range lo hi)) = some (.int (x * y)) := by
  simp [eval, evalList, ha, hb, Eval.applyOp, Eval.applyOp.arith, Eval.toInt]

theorem eval_abs {ρ : Env} {a : TExpr} {x : Int} {t : Ty}
    (ha : eval ρ a = some (.int x)) :
    eval ρ (.app .abs [a] t) = some (.int x.natAbs) := by
  simp [eval, evalList, ha, Eval.applyOp]

/-- The type the type checker gives to `a + b` (before the union with the
operand types, which only widens it) contains its value. -/
theorem add_typed_sound {ρ : Env} {a b : TExpr} {x y : Int} {r s : Range}
    (ha : eval ρ a = some (.int x)) (hb : eval ρ b = some (.int y))
    (hx : Range.Mem x r) (hy : Range.Mem y s) :
    ∃ z, eval ρ (.app .add [a, b] (.range (r.add s).lo (r.add s).hi)) = some (.int z) ∧
      Range.Mem z (r.add s) :=
  ⟨x + y, eval_add ha hb, Range.add_sound hx hy⟩

theorem sub_typed_sound {ρ : Env} {a b : TExpr} {x y : Int} {r s : Range}
    (ha : eval ρ a = some (.int x)) (hb : eval ρ b = some (.int y))
    (hx : Range.Mem x r) (hy : Range.Mem y s) :
    ∃ z, eval ρ (.app .sub [a, b] (.range (r.sub s).lo (r.sub s).hi)) = some (.int z) ∧
      Range.Mem z (r.sub s) :=
  ⟨x - y, eval_sub ha hb, Range.sub_sound hx hy⟩

theorem mul_typed_sound {ρ : Env} {a b : TExpr} {x y : Int} {r s : Range}
    (ha : eval ρ a = some (.int x)) (hb : eval ρ b = some (.int y))
    (hx : Range.Mem x r) (hy : Range.Mem y s) :
    ∃ z, eval ρ (.app .mul [a, b] (.range (r.mul s).lo (r.mul s).hi)) = some (.int z) ∧
      Range.Mem z (r.mul s) :=
  ⟨x * y, eval_mul ha hb, Range.mul_sound hx hy⟩

theorem abs_typed_sound {ρ : Env} {a : TExpr} {x : Int} {r : Range}
    (ha : eval ρ a = some (.int x)) (hx : Range.Mem x r) :
    ∃ z, eval ρ (.app .abs [a] (.range (r.abs).lo (r.abs).hi)) = some (.int z) ∧
      Range.Mem z r.abs :=
  ⟨x.natAbs, eval_abs ha, Range.abs_sound hx⟩

end Smv
