/-
Module: Implementation — `rewrite_sva_sequence`

Models `admits_empty`, `shift_delay`, `sequence_union`, `non_empty_matches`
and `rewrite_sva_sequence` (src/temporal-logic/rewrite_sva_sequence.cpp) for
the operators of `Seq`.  `none` is the empty optional: there are no (non-empty)
matches.  For a cycle delay, `non_empty_matches` is

    const auto lhs =
      has_lhs ? non_empty_matches(cycle_delay.lhs()) : nil_exprt{};
    const auto rhs = non_empty_matches(cycle_delay.rhs());

    if(rhs_admits_empty && lhs.has_value())
      // (seq ##n empty) is (seq ##(n-1) `true)
      if(auto shifted = shift_delay(cycle_delay, 1))
        alternatives.push_back(lhs ##shifted true);

    if(lhs_admits_empty && rhs.has_value())
      // (empty ##n seq) is (##(n-1) seq)
      if(auto shifted = shift_delay(cycle_delay, 1))
        alternatives.push_back(##shifted rhs);

    if(lhs_admits_empty && rhs_admits_empty)
      // (empty ##n empty) is (##(n-2) `true) for n > 1
      if(auto shifted = shift_delay(cycle_delay, 2))
        alternatives.push_back(##shifted true);

    if(lhs.has_value() && rhs.has_value())
      alternatives.push_back(lhs ##n rhs);

    return sequence_union(std::move(alternatives), expr.type());

and the top level adds the empty match:

    if(admits_empty(expr))
      alternatives.push_back(1[*0]);
    if(auto non_empty = non_empty_matches(std::move(expr)))
      alternatives.push_back(std::move(*non_empty));
    // no match at all is the same as 'false'
    return sequence_union(std::move(alternatives), type)
      .value_or(sva_boolean_exprt{false_exprt{}, type});
-/

import SvaToLtl.Spec.Sequence

namespace SvaToLtl

/-- `includes_one` in `admits_empty` -/
def Range.hasOne : Range → Bool
  | .single n => n == 1
  | .bounded lo hi => decide (lo ≤ 1) && decide (1 ≤ hi)
  | .unbounded lo => decide (lo ≤ 1)

/-- `admits_empty`.  A missing left-hand side (`delay1`) is never empty. -/
def admitsEmpty : Seq S → Bool
  | .bool _ => false
  | .delay1 _ _ => false
  | .delay a r b => r.hasOne && (admitsEmpty a && admitsEmpty b)
  | .rep s (.single n) => n == 0 || admitsEmpty s
  | .rep s (.bounded lo _) => lo == 0 || admitsEmpty s
  | .rep s (.unbounded lo) => lo == 0 || admitsEmpty s
  | .or a b => admitsEmpty a || admitsEmpty b
  | .and a b => admitsEmpty a && admitsEmpty b
  | .throughout _ s => admitsEmpty s

/-- `shift_delay` -/
def shiftDelay (k : Nat) : Range → Option Range
  | .single n => if n < k then none else some (.single (n - k))
  | .bounded lo hi =>
    if hi < k then none
    else some (.bounded (if lo < k then 0 else lo - k) (hi - k))
  | .unbounded lo => some (.unbounded (if lo < k then 0 else lo - k))

/-- `sequence_union` -/
def sequenceUnion : List (Seq S) → Option (Seq S)
  | [] => none
  | s :: ss => some (ss.foldl .or s)

/-- An alternative that is added under a condition, and if it exists. -/
def alternative (c : Bool) (s : Option (Seq S)) : List (Seq S) :=
  if c then s.toList else []

/-- `[*0]` and `[*0:0]` -/
def Range.isZero : Range → Bool
  | .single n => n == 0
  | .bounded _ hi => hi == 0
  | .unbounded _ => false

/-- The new range of a repetition; `e` is `op_admits_empty`. -/
def rewriteReps (e : Bool) : Range → Range
  | .single n => if e && n != 1 then .bounded 1 n else .single n
  | .bounded lo hi => if lo == 0 || e then .bounded 1 hi else .bounded lo hi
  | .unbounded lo => if lo == 0 || e then .unbounded 1 else .unbounded lo

/-- `non_empty_matches` -/
def nonEmptyMatches : Seq S → Option (Seq S)
  | .bool c => some (.bool c)
  | .delay1 r b => sequenceUnion
      (alternative (admitsEmpty b)
        ((shiftDelay 1 r).map fun r => .delay1 r (.bool .tt)) ++
      alternative true ((nonEmptyMatches b).map fun b => .delay1 r b))
  | .delay a r b => sequenceUnion
      (alternative (admitsEmpty b)
        ((nonEmptyMatches a).bind fun a =>
          (shiftDelay 1 r).map fun r => .delay a r (.bool .tt)) ++
      alternative (admitsEmpty a)
        ((nonEmptyMatches b).bind fun b =>
          (shiftDelay 1 r).map fun r => .delay1 r b) ++
      alternative (admitsEmpty a && admitsEmpty b)
        ((shiftDelay 2 r).map fun r => .delay1 r (.bool .tt)) ++
      alternative true
        ((nonEmptyMatches a).bind fun a =>
          (nonEmptyMatches b).map fun b => .delay a r b))
  | .rep s r =>
    if r.isZero then none
    else (nonEmptyMatches s).map fun t => .rep t (rewriteReps (admitsEmpty s) r)
  | .or a b => sequenceUnion
      (alternative true (nonEmptyMatches a) ++
      alternative true (nonEmptyMatches b))
  | .and a b => sequenceUnion
      (alternative (admitsEmpty a) (nonEmptyMatches b) ++
      alternative (admitsEmpty b) (nonEmptyMatches a) ++
      alternative true
        ((nonEmptyMatches a).bind fun a =>
          (nonEmptyMatches b).map fun b => .and a b))
  | .throughout c s => (nonEmptyMatches s).map fun s => .throughout c s

/-- The constant `false` -/
def Cond.ff : Cond S := .pred fun _ => False

/-- `1[*0]` -/
def emptySequence : Seq S := .rep (.bool .tt) (.single 0)

/-- `rewrite_sva_sequence` -/
def rewrite (s : Seq S) : Seq S :=
  (sequenceUnion (alternative (admitsEmpty s) (some emptySequence) ++
    alternative true (nonEmptyMatches s))).getD (.bool .ff)

end SvaToLtl
