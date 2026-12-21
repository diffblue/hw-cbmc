/-
Module: Syntax of the fragment the abort rewrite supports

Author: generated for diffblue/hw-cbmc, src/temporal-logic/rewrite_abort.cpp

`rewrite_abort` rewrites the operand of an abort operator, and that operand has
been put into negation normal form by `property_nnf` first:

    if(id == ID_sva_accept_on || id == ID_sva_sync_accept_on)
      return abort_rec(property_nnf(abort_expr.property()), abort_expr.condition());

So the formulas below have **no negation constructor**.  Negation survives only
inside an atom, which in ebmc is an arbitrary state predicate: `abort_rec`
treats every operand with `!has_temporal_operator(...)` as an atom, and throws
`rewrite_abort_unsupportedt` on anything outside this fragment -- in particular
on a `not` that `property_nnf` could not push inwards, and on sequences.  The
constructors here are exactly the `else if` arms of `abort_rec`.

`sva_until_with` and `sva_s_until_with` have no constructor of their own:
`abort_rec` rewrites them to `R` and `M` with the operands **swapped**, which is
also how `ltl_sva_to_string` prints them, so they are covered by `R` and `M`.
-/

namespace RewriteAbort

/-- A property over states of type `S`, in negation normal form.

Atoms are state predicates rather than symbols, because ebmc's atoms are
arbitrary Verilog expressions over the current state and the rewrite does not
inspect them. -/
inductive Formula (S : Type) where
  /-- A state predicate; anything with `!has_temporal_operator(...)`. -/
  | atom (p : S → Prop)
  /-- `φ ∧ ψ`, `ID_and`.  The C++ node is n-ary and the rewrite maps over its
  operands; the binary form is enough, since the rule is the same for each. -/
  | and (φ ψ : Formula S)
  /-- `φ ∨ ψ`, `ID_or`. -/
  | or (φ ψ : Formula S)
  /-- `X φ`, `ID_X`. -/
  | X (φ : Formula S)
  /-- `F φ`, `ID_F`; also SVA's `s_eventually φ`, `ID_sva_s_eventually`. -/
  | F (φ : Formula S)
  /-- `G φ`, `ID_G`; also SVA's `always φ`, `ID_sva_always`. -/
  | G (φ : Formula S)
  /-- `φ U ψ`, `ID_U`; also `ID_sva_s_until`.  Strong: `ψ` must happen. -/
  | U (φ ψ : Formula S)
  /-- `φ R ψ`, `ID_R`.  Weak release, the dual of `U`; also
  `ID_sva_until_with` with its operands swapped. -/
  | R (φ ψ : Formula S)
  /-- `φ W ψ`, `ID_weak_U`; also `ID_sva_until`.  Weak: `ψ` need never
  happen. -/
  | W (φ ψ : Formula S)
  /-- `φ M ψ`, `ID_strong_R`.  Strong release, the dual of `W`; also
  `ID_sva_s_until_with` with its operands swapped. -/
  | M (φ ψ : Formula S)
  /-- `always [lo:hi] φ`, `ID_sva_ranged_always`, and `s_always [lo:hi] φ`,
  `ID_sva_s_always`.

  The window is given by its start and its **length**: `extra = some e` is the
  C++ `[lo:lo+e]`, and `extra = none` is `[lo:$]`.  A window given this way is
  never empty, which an SVA range `[from:to]` is only because `from ≤ to`
  holds for every range the front-end produces.  `abort_ranged` shifts a window
  by recursing on `from-1, to-1`, which in this encoding leaves `extra`
  unchanged.

  The weak and the strong ranged operator share this constructor because on an
  infinite path they denote the same set of paths; `ltl_sva_to_string` prints
  both as `G[from:to]` for the same reason.  See README.md. -/
  | rangedG (lo : Nat) (extra : Option Nat) (φ : Formula S)
  /-- `s_eventually [lo:hi] φ`, `ID_sva_ranged_s_eventually`, and
  `eventually [lo:hi] φ`, `ID_sva_eventually`; dual to `rangedG`, with the same
  window encoding and sharing a constructor for the same reason. -/
  | rangedF (lo : Nat) (extra : Option Nat) (φ : Formula S)

namespace Formula

variable {S : Type}

/-- Negation normal form of `¬ φ`, staying inside the fragment.

`rewrite_abort` needs this for `reject_on`, which it handles as

    return not_exprt{abort_rec(
      property_nnf(not_exprt{abort_expr.property()}), abort_expr.condition())};

The clauses are the ones `negate_property_node` (`src/temporal-logic/nnf.cpp`)
applies: `U`/`R`, `F`/`G`, `X`/`X`, `and`/`or`, and `ranged_always` with
`ranged_s_eventually`.  `W` and `M` are each other's dual, which is the
composition of the two `until_with` rewrites with the operand swap. -/
def neg : Formula S → Formula S
  | atom p => atom (fun s => ¬ p s)
  | and φ ψ => or (neg φ) (neg ψ)
  | or φ ψ => and (neg φ) (neg ψ)
  | X φ => X (neg φ)
  | F φ => G (neg φ)
  | G φ => F (neg φ)
  | U φ ψ => R (neg φ) (neg ψ)
  | R φ ψ => U (neg φ) (neg ψ)
  | W φ ψ => M (neg φ) (neg ψ)
  | M φ ψ => W (neg φ) (neg ψ)
  | rangedG lo e φ => rangedF lo e (neg φ)
  | rangedF lo e φ => rangedG lo e (neg φ)

end Formula

end RewriteAbort
