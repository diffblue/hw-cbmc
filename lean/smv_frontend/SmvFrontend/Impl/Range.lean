/-
Module: range arithmetic of the type checker

Models `src/smvlang/smv_range.h` (`smv_ranget`) and the computation of
the type of `abs` in `smv_typecheckt::typecheck_expr_node`.  The type of an
integer expression is a range `lo..hi`; these functions compute the range
of the result of an operator from the ranges of its operands.

    smv_ranget operator+(const smv_ranget &other) const
    { return {from + other.from, to + other.to}; }

    smv_ranget operator-(const smv_ranget &other) const
    { return {from - other.from, to - other.to}; }

`operator-` is wrong: the smallest difference is `from - other.to`.  This
is KNOWNBUG `regression/smv/soundness/range_subtraction1`.  `sub` below is
the correct rule, `cppSub` the C++ one; `Proof/Range.lean` proves the
former sound and refutes the latter.

    smv_ranget operator-() const { return {-to, -from}; }

    smv_ranget operator*(const smv_ranget &other) const
    { … the minimum and maximum of the four products … }

and, for `abs`,

    expr.type() =
      integer_range_typet{abs(range_type.from()), abs(range_type.to())};

which is wrong if `from < 0` (KNOWNBUG
`regression/smv/soundness/abs_negative_range1`).
-/

namespace Smv

structure Range where
  lo : Int
  hi : Int
deriving Repr, BEq, DecidableEq

namespace Range

def Mem (i : Int) (r : Range) : Prop := r.lo ≤ i ∧ i ≤ r.hi

def add (a b : Range) : Range := ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- `smv_ranget::operator-` as in the C++ -/
def cppSub (a b : Range) : Range := ⟨a.lo - b.lo, a.hi - b.hi⟩

def sub (a b : Range) : Range := ⟨a.lo - b.hi, a.hi - b.lo⟩

def neg (a : Range) : Range := ⟨-a.hi, -a.lo⟩

def mul (a b : Range) : Range :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min p1 (min p2 (min p3 p4)), max p1 (max p2 (max p3 p4))⟩

/-- the type of `abs` in the C++ -/
def cppAbs (a : Range) : Range := ⟨a.lo.natAbs, a.hi.natAbs⟩

def abs (a : Range) : Range :=
  if 0 ≤ a.lo then a
  else if a.hi < 0 then ⟨-a.hi, -a.lo⟩
  else ⟨0, max (-a.lo) a.hi⟩

end Range

end Smv
