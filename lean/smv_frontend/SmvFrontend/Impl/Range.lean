/-
Module: range arithmetic of the type checker

Models `src/smvlang/smv_range.h` (`smv_ranget`) and the computation of
the type of `abs` in `smv_typecheckt::typecheck_expr_node`.  The type of an
integer expression is a range `lo..hi`; these functions compute the range
of the result of an operator from the ranges of its operands.

    smv_ranget operator+(const smv_ranget &other) const
    { return {from + other.from, to + other.to}; }

    smv_ranget operator-(const smv_ranget &other) const
    { return {from - other.to, to - other.from}; }

    smv_ranget operator-() const { return {-to, -from}; }

    smv_ranget operator*(const smv_ranget &other) const
    { … the minimum and maximum of the four products … }

and, for `abs`, `from..to` if `from >= 0`, `-to..-from` if `to < 0`, and
`0..max(-from, to)` otherwise.  These are `add`, `sub`, `neg`, `mul` and
`abs` below.

Before https://github.com/diffblue/hw-cbmc/pull/2566, `operator-` returned
`{from - other.from, to - other.to}` and the type of `abs` was
`abs(from)..abs(to)`.  Both are wrong: the smallest difference is
`from - other.to`, and `abs` of `-3..1` is not `3..1`.  `cppSub` and
`cppAbs` are these old rules; `Proof/Range.lean` refutes them.  The tests
are `regression/smv/range-type/range_subtraction1` and
`regression/smv/expressions/abs_negative_range1`.

The constructor `smv_ranget(from, to)` has the precondition
`from <= to`, which is `Valid` below.  Until
https://github.com/diffblue/hw-cbmc/pull/2745 it was checked on the
moved-from arguments, which are zero, and could not fail.
`Proof/Range.lean` shows that the rules above give valid ranges for valid
operands, so the check does not fire, and that `cppSub` does not.
-/

namespace Smv

structure Range where
  lo : Int
  hi : Int
deriving Repr, BEq, DecidableEq

namespace Range

def Mem (i : Int) (r : Range) : Prop := r.lo ≤ i ∧ i ≤ r.hi

/-- `PRECONDITION(from <= to)` of the constructor `smv_ranget(from, to)` -/
def Valid (r : Range) : Prop := r.lo ≤ r.hi

def add (a b : Range) : Range := ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- `smv_ranget::operator-` before https://github.com/diffblue/hw-cbmc/pull/2566 -/
def cppSub (a b : Range) : Range := ⟨a.lo - b.lo, a.hi - b.hi⟩

def sub (a b : Range) : Range := ⟨a.lo - b.hi, a.hi - b.lo⟩

def neg (a : Range) : Range := ⟨-a.hi, -a.lo⟩

def mul (a b : Range) : Range :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min p1 (min p2 (min p3 p4)), max p1 (max p2 (max p3 p4))⟩

/-- the type of `abs` before https://github.com/diffblue/hw-cbmc/pull/2566 -/
def cppAbs (a : Range) : Range := ⟨a.lo.natAbs, a.hi.natAbs⟩

def abs (a : Range) : Range :=
  if 0 ≤ a.lo then a
  else if a.hi < 0 then ⟨-a.hi, -a.lo⟩
  else ⟨0, max (-a.lo) a.hi⟩

end Range

end Smv
