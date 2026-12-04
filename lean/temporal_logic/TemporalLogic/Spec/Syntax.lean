/-
Module: Syntax of the property language

Author: generated for diffblue/hw-cbmc, src/temporal-logic/nnf.cpp

The fragment of ebmc's property language that `negate_property_node` rewrites:
the propositional operators, LTL's `X`/`F`/`G`/`U`/`R`, and the SVA property
operators that are not sequences.

One constructor per node the C++ treats differently, so that the rewrite in
`Impl/NNF.lean` can be read next to the `else if` chain it transcribes.  SVA
operators whose semantics need the sequence machinery — the `abort` family,
`followed_by` and the implications — are deliberately absent; see README.md.
-/

namespace TemporalLogic

/-- A property over states of type `S`.

Atoms are state predicates rather than symbols: ebmc's atoms are arbitrary
Verilog expressions over the current state, and nothing in the negation
rewrites inspects them. -/
inductive Formula (S : Type) where
  /-- A state predicate. -/
  | atom (p : S → Prop)
  /-- `¬ φ`, `ID_not`. -/
  | not (φ : Formula S)
  /-- `φ ∧ ψ`, `ID_and`.  The C++ node is n-ary; the binary form below is
  enough, since `negate_property_node` maps `and` to `or` operand-wise. -/
  | and (φ ψ : Formula S)
  /-- `φ ∨ ψ`, `ID_or`. -/
  | or (φ ψ : Formula S)
  /-- `φ → ψ`, `ID_implies`. -/
  | implies (φ ψ : Formula S)
  /-- `φ ↔ ψ`, `ID_equal` at boolean type. -/
  | iff (φ ψ : Formula S)
  /-- `c ? φ : ψ`, `ID_if`. -/
  | ite (c φ ψ : Formula S)
  /-- `X φ`, `ID_X`. -/
  | X (φ : Formula S)
  /-- `F φ`, `ID_F`; also SVA's `s_eventually φ`. -/
  | F (φ : Formula S)
  /-- `G φ`, `ID_G`; also SVA's `always φ`. -/
  | G (φ : Formula S)
  /-- `φ U ψ`, `ID_U`.  Strong: `ψ` must happen. -/
  | U (φ ψ : Formula S)
  /-- `φ s_until ψ`, `ID_sva_s_until`.  It means the same as `U`, but
  `negate_property_node` negates it differently, so it is a separate node. -/
  | sUntil (φ ψ : Formula S)
  /-- `φ R ψ`, `ID_R`.  Weak release, the LTL dual of `U`. -/
  | R (φ ψ : Formula S)
  /-- `φ until ψ`, `ID_sva_until`.  Weak: `ψ` need never happen. -/
  | W (φ ψ : Formula S)
  /-- `φ until_with ψ`, `ID_sva_until_with`.  Weak, and `φ` must still hold in
  the cycle where `ψ` does. -/
  | untilWith (φ ψ : Formula S)
  /-- `φ s_until_with ψ`, `ID_sva_s_until_with`.  Strong `until_with`. -/
  | sUntilWith (φ ψ : Formula S)
  /-- `always [from:to] φ` and `s_always [from:to] φ`.  `to = none` is SVA's
  `$`, an unbounded upper end.

  The weak and the strong ranged operator share this constructor: on an
  infinite path they denote the same set of paths, and this model has only
  infinite paths.  See README.md. -/
  | rangedG (lo : Nat) (hi : Option Nat) (φ : Formula S)
  /-- `s_eventually [from:to] φ` and `eventually [from:to] φ`, dual to
  `rangedG` and sharing a constructor for the same reason. -/
  | rangedF (lo : Nat) (hi : Option Nat) (φ : Formula S)

end TemporalLogic
