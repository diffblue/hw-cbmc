/-
Module: Correctness of the negation normal form

Author: generated for diffblue/hw-cbmc, src/temporal-logic/nnf.cpp

`negateNode_sound`: whenever `negate_property_node` answers, the answer is
equivalent to the negation of its input.  `propertyNnf_sound`: `property_nnf`
preserves the meaning of the property.  `propertyNnf_isNNF`: its result is in
negation normal form.  The last two are independent: returning the property
unchanged would satisfy the first, and returning an atom the second.
-/

import TemporalLogic.Impl.NNF
import TemporalLogic.Spec.NNF
import TemporalLogic.Proof.Dualities

namespace TemporalLogic

variable {S : Type}

/-! ## The per-node rewrite -/

/-- **`negate_property_node` is sound.**  Whenever it produces a property, that
property is equivalent to the negation of its input. -/
theorem negateNode_sound (φ χ : Formula S) (h : negateNode φ = some χ) :
    Equiv (.not φ) χ := by
  cases φ <;> simp only [negateNode, Option.some.injEq, reduceCtorEq] at h <;> subst h
  case U a b => exact not_U_R a b
  case sUntil a b => exact not_sUntil a b
  case R a b => exact not_R_U a b
  case G a => exact not_G a
  case F a => exact not_F a
  case X a => exact not_X a
  case implies a b => exact not_implies a b
  case and a b => exact not_and a b
  case or a b => exact not_or a b
  case not a => exact not_not a
  case ite c a b => exact not_ite c a b
  case iff a b => exact not_iff a b
  case rangedG lo hi a => exact not_rangedG lo hi a
  case rangedF lo hi a => exact not_rangedF lo hi a
  case W a b => exact not_W a b
  case untilWith a b => exact not_untilWith a b
  case sUntilWith a b => exact not_sUntilWith a b

/-- The only node `negate_property_node` gives up on, in this fragment, is an
atom. -/
theorem negateNode_eq_none (φ : Formula S) (h : negateNode φ = none) :
    ∃ p, φ = .atom p := by
  cases φ <;> simp only [negateNode, reduceCtorEq] at h
  case atom p => exact ⟨p, rfl⟩

/-! ## The driver -/

/-- **`property_nnf` is sound**: the result is equivalent to the input. -/
theorem propertyNnf_sound (φ : Formula S) : Equiv (propertyNnf φ) φ := by
  induction φ using propertyNnf.induct with
  | case1 φ χ h ih =>
    rw [propertyNnf]
    split
    · next χ' h' =>
      obtain rfl : χ = χ' := Option.some.inj (h.symm.trans h')
      exact ih.trans (negateNode_sound φ χ h).symm
    · next h' => exact absurd (h.symm.trans h') (by simp)
  | case2 φ h =>
    rw [propertyNnf]
    split
    · next h' => exact absurd (h.symm.trans h') (by simp)
    · exact Equiv.refl _
  | case3 φ ψ ih₁ ih₂ =>
    intro π i
    have h₁ := ih₁ π i
    have h₂ := ih₂ π i
    simp only [propertyNnf, sat] at h₁ h₂ ⊢
    rw [h₁, h₂]
    exact (@Decidable.imp_iff_not_or _ _ (Classical.propDecidable _)).symm
  | case4 φ ψ ih₁ ih₂ =>
    intro π i
    have h₁ := ih₁ π i
    have h₂ := ih₂ π i
    rw [propertyNnf]
    simp only [sat] at h₁ h₂ ⊢
    rw [h₁, h₂]
    exact iff_iff_implies_and_implies.symm
  | _ =>
    intro π i
    simp_all only [propertyNnf, Equiv, sat]

/-- **`property_nnf` computes a negation normal form.** -/
theorem propertyNnf_isNNF (φ : Formula S) : IsNNF (propertyNnf φ) := by
  induction φ using propertyNnf.induct with
  | case1 φ χ h ih =>
    rw [propertyNnf]
    split
    · next χ' h' =>
      obtain rfl : χ = χ' := Option.some.inj (h.symm.trans h')
      exact ih
    · next h' => exact absurd (h.symm.trans h') (by simp)
  | case2 φ h =>
    obtain ⟨p, rfl⟩ := negateNode_eq_none φ h
    rw [propertyNnf]
    exact .notAtom p
  | _ =>
    rw [propertyNnf]
    constructor <;> assumption

/-- `is_property_nnf` decides negation normal form. -/
theorem isPropertyNnf_iff (φ : Formula S) : isPropertyNnf φ = true ↔ IsNNF φ := by
  constructor
  · intro h
    induction φ with
    | not φ =>
      simp only [isPropertyNnf, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      obtain ⟨p, rfl⟩ := negateNode_eq_none φ h.1
      exact .notAtom p
    | implies | iff => simp [isPropertyNnf] at h
    | _ =>
      simp only [isPropertyNnf, Bool.and_eq_true] at h
      constructor <;> simp_all only [true_implies]
  · intro h
    induction h <;> simp_all [isPropertyNnf, negateNode]

/-- The `POSTCONDITION` in `property_nnf` never fails. -/
theorem propertyNnf_postcondition (φ : Formula S) :
    isPropertyNnf (propertyNnf φ) = true :=
  (isPropertyNnf_iff _).2 (propertyNnf_isNNF φ)

/-- A property that is in negation normal form already is left alone. -/
theorem propertyNnf_of_isNNF {φ : Formula S} (h : IsNNF φ) : propertyNnf φ = φ := by
  induction h with
  | notAtom p => simp [propertyNnf, negateNode]
  | _ => simp_all only [propertyNnf]

/-- `property_nnf` is idempotent. -/
theorem propertyNnf_idem (φ : Formula S) :
    propertyNnf (propertyNnf φ) = propertyNnf φ :=
  propertyNnf_of_isNNF (propertyNnf_isNNF φ)

end TemporalLogic
