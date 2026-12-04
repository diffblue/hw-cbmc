/-
Module: The negation rewrite

Author: generated for diffblue/hw-cbmc, src/temporal-logic/nnf.cpp

`negate_property_node(expr)` returns a property equivalent to `¬expr` whose
top operator is the dual of `expr`'s, or nothing when it does not know how.
`negateNode` below is that function, case for case, and `negateNode_sound` is
the theorem that it earns its name: whenever it answers, the answer is
equivalent to the negation.

That is the whole of the correctness obligation for `negate_property_node`.
`property_nnf`, the recursive driver, is not modelled here — see README.md for
what that leaves open.
-/

import TemporalLogic.Dualities

namespace TemporalLogic

variable {S : Type}

/-- `negate_property_node`.  `none` is the C++'s empty `std::optional`, which
makes `property_nnf` give up and leave the negation in place. -/
def negateNode : Formula S → Option (Formula S)
  -- ¬(φ U ψ) ≡ (¬φ R ¬ψ)
  | .U φ ψ => some (.R (.not φ) (.not ψ))
  -- ¬(φ R ψ) ≡ (¬φ U ¬ψ)
  | .R φ ψ => some (.U (.not φ) (.not ψ))
  -- ¬G φ ≡ F ¬φ, and `not always p --> s_eventually not p`
  | .G φ => some (.F (.not φ))
  -- ¬F φ ≡ G ¬φ, and `not s_eventually p --> always not p`
  | .F φ => some (.G (.not φ))
  -- ¬X φ ≡ X ¬φ
  | .X φ => some (.X (.not φ))
  -- ¬(a->b) ≡ a && ¬b
  | .implies φ ψ => some (.and φ (.not ψ))
  -- de Morgan, operand-wise
  | .and φ ψ => some (.or (.not φ) (.not ψ))
  | .or φ ψ => some (.and (.not φ) (.not ψ))
  -- ¬¬φ ≡ φ
  | .not φ => some φ
  -- ¬(c ? a : b) ≡ (c ? ¬a : ¬b)
  | .ite c φ ψ => some (.ite c (.not φ) (.not ψ))
  -- ¬(a ↔ b) ≡ (a ∧ ¬b) ∨ (¬a ∧ b)
  | .iff φ ψ => some (.or (.and φ (.not ψ)) (.and (.not φ) ψ))
  -- not always [x:y] p --> s_eventually [x:y] not p
  | .rangedG lo hi φ => some (.rangedF lo hi (.not φ))
  -- not s_eventually [x:y] p --> always [x:y] not p
  | .rangedF lo hi φ => some (.rangedG lo hi (.not φ))
  -- ¬(φ weakU ψ) ≡ (¬ψ s_until_with ¬φ); note the swap
  | .W φ ψ => some (.sUntilWith (.not ψ) (.not φ))
  -- ¬(φ until_with ψ) ≡ (¬ψ strongU ¬φ)
  | .untilWith φ ψ => some (.U (.not ψ) (.not φ))
  -- ¬(φ s_until_with ψ) ≡ (¬ψ weakU ¬φ)
  | .sUntilWith φ ψ => some (.W (.not ψ) (.not φ))
  -- An atom has no dual operator: `return {}`.
  | .atom _ => none

/-- **`negate_property_node` is sound.**  Whenever it produces a property, that
property is equivalent to the negation of its input.

The `U` case deserves a note.  The C++ keeps LTL's `U` and SVA's `s_until` as
separate nodes and negates them differently — `ID_U` to `¬φ R ¬ψ`, and
`ID_sva_s_until` to `¬ψ until_with ¬φ`.  Their semantics coincide, so this
model has one constructor for both, and `negateNode` emits the LTL form.  The
SVA form is equally sound: that is `not_U` in `Dualities.lean`, proved
separately and used by nothing here. -/
theorem negateNode_sound (φ χ : Formula S) (h : negateNode φ = some χ) :
    Equiv (.not φ) χ := by
  cases φ with
  | atom p => exact absurd h (by simp [negateNode])
  | U a b => simp [negateNode] at h; subst h; exact not_U_R a b
  | R a b => simp [negateNode] at h; subst h; exact not_R_U a b
  | G a => simp [negateNode] at h; subst h; exact not_G a
  | F a => simp [negateNode] at h; subst h; exact not_F a
  | X a => simp [negateNode] at h; subst h; exact not_X a
  | implies a b => simp [negateNode] at h; subst h; exact not_implies a b
  | and a b => simp [negateNode] at h; subst h; exact not_and a b
  | or a b => simp [negateNode] at h; subst h; exact not_or a b
  | not a => simp [negateNode] at h; subst h; exact not_not a
  | ite c a b => simp [negateNode] at h; subst h; exact not_ite c a b
  | iff a b => simp [negateNode] at h; subst h; exact not_iff a b
  | rangedG lo hi a => simp [negateNode] at h; subst h; exact not_rangedG lo hi a
  | rangedF lo hi a => simp [negateNode] at h; subst h; exact not_rangedF lo hi a
  | W a b => simp [negateNode] at h; subst h; exact not_W a b
  | untilWith a b => simp [negateNode] at h; subst h; exact not_untilWith a b
  | sUntilWith a b => simp [negateNode] at h; subst h; exact not_sUntilWith a b

/-- The only node `negate_property_node` gives up on, in this fragment, is an
atom.  Everything else it rewrites — so a `property_nnf` pass over this
fragment leaves a negation only in front of an atom, or in front of a
negation it has already rewritten (see README.md). -/
theorem negateNode_eq_none (φ : Formula S) (h : negateNode φ = none) :
    ∃ p, φ = .atom p := by
  cases φ with
  | atom p => exact ⟨p, rfl⟩
  | U a b => exact absurd h (by simp [negateNode])
  | R a b => exact absurd h (by simp [negateNode])
  | G a => exact absurd h (by simp [negateNode])
  | F a => exact absurd h (by simp [negateNode])
  | X a => exact absurd h (by simp [negateNode])
  | implies a b => exact absurd h (by simp [negateNode])
  | and a b => exact absurd h (by simp [negateNode])
  | or a b => exact absurd h (by simp [negateNode])
  | not a => exact absurd h (by simp [negateNode])
  | ite c a b => exact absurd h (by simp [negateNode])
  | iff a b => exact absurd h (by simp [negateNode])
  | rangedG lo hi a => exact absurd h (by simp [negateNode])
  | rangedF lo hi a => exact absurd h (by simp [negateNode])
  | W a b => exact absurd h (by simp [negateNode])
  | untilWith a b => exact absurd h (by simp [negateNode])
  | sUntilWith a b => exact absurd h (by simp [negateNode])

end TemporalLogic
