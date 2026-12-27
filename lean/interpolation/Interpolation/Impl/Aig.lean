/-
Module: Model of the interpolant AIG

Models `itp_aigt` (src/interpolation/itp_aig.{h,cpp}).  A literal of the
AIG (`2 * node + sign`) is modelled by the formula it denotes; structural
hashing makes equal structure the same literal, which `Formula`'s equality
models.

```cpp
static litt neg(litt l) { return l ^ 1; }

litt itp_aigt::land(litt a, litt b)
{
  if(a == const_false || b == const_false) return const_false;
  if(a == const_true) return b;
  if(b == const_true) return a;
  if(a == b) return a;
  if(a == neg(b)) return const_false;
  if(a > b) std::swap(a, b);
  ... // structural hashing
  auto l = new_node({a, b, leaf_none});
  ...
}

litt lor(litt a, litt b) { return neg(land(neg(a), neg(b))); }
```

The swap only orders the key of the hash table; it is not modelled, so that
`land a b` and `land b a` may be different formulas with the same value.
-/

namespace Interpolation

/-- A literal of the interpolant AIG.  `leaf v` is the leaf for the solver
variable `v` (`itp_aigt::leaf`). -/
inductive Formula where
  | const (b : Bool)
  | leaf (v : Nat)
  | neg (f : Formula)
  | and (f g : Formula)
  deriving DecidableEq, Repr

namespace Formula

/-- The value of the formula. -/
def eval (σ : Nat → Bool) : Formula → Bool
  | const b => b
  | leaf v => σ v
  | neg f => !eval σ f
  | and f g => eval σ f && eval σ g

/-- The variables of the leaves. -/
def leaves : Formula → List Nat
  | const _ => []
  | leaf v => [v]
  | neg f => leaves f
  | and f g => leaves f ++ leaves g

/-- `itp_aigt::neg`: flipping the sign bit is an involution, and the sign
of the constant node gives the two constants. -/
def not : Formula → Formula
  | const b => const (!b)
  | neg f => f
  | f => neg f

/-- `itp_aigt::land`. -/
def land (a b : Formula) : Formula :=
  if a = const false ∨ b = const false then const false
  else if a = const true then b
  else if b = const true then a
  else if a = b then a
  else if a = not b then const false
  else and a b

/-- `itp_aigt::lor`. -/
def lor (a b : Formula) : Formula := not (land (not a) (not b))

end Formula

end Interpolation
