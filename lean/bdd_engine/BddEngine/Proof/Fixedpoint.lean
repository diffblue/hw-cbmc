/-
Module: Proofs — fixed-point iteration

`lfpFrom` returns the least fixed point of `τ` above its argument, and
`gfpFrom` the greatest post-fixed point below it.
-/

import BddEngine.Impl.Fixedpoint

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type}

section Increasing

variable [Enumerated S]

variable (τ : StateSet S → StateSet S) (hτ : Inflationary τ)

theorem lfpFrom_eq_self {x : StateSet S} (h : τ x = x) : lfpFrom τ hτ x = x := by
  rw [lfpFrom.eq_def, dite_pos h]

theorem lfpFrom_step {x : StateSet S} (h : ¬ τ x = x) :
    lfpFrom τ hτ x = lfpFrom τ hτ (τ x) := by
  rw [lfpFrom.eq_def, dite_neg h]

/-- The loop returns a fixed point of `τ`. -/
theorem lfpFrom_isFixed (x : StateSet S) :
    τ (lfpFrom τ hτ x) = lfpFrom τ hτ x := by
  refine lfpFrom.induct τ hτ (motive := fun x => τ (lfpFrom τ hτ x) = lfpFrom τ hτ x)
    ?_ ?_ x
  · intro x h
    rw [lfpFrom_eq_self τ hτ h]
    exact h
  · intro x h ih
    rw [lfpFrom_step τ hτ h]
    exact ih

/-- The loop returns a superset of its starting point. -/
theorem subset_lfpFrom (x : StateSet S) : x ⊆ lfpFrom τ hτ x := by
  refine lfpFrom.induct τ hτ (motive := fun x => x ⊆ lfpFrom τ hτ x) ?_ ?_ x
  · intro x h
    rw [lfpFrom_eq_self τ hτ h]
    exact StateSet.subset_refl x
  · intro x h ih
    rw [lfpFrom_step τ hτ h]
    exact StateSet.subset_trans (hτ x) ih

/-- The loop returns the *least* fixed point of `τ` that contains `x`. -/
theorem lfpFrom_least (hmono : Monotone τ) (y : StateSet S) (hy : τ y = y) :
    ∀ x : StateSet S, x ⊆ y → lfpFrom τ hτ x ⊆ y := by
  refine lfpFrom.induct τ hτ (motive := fun x => x ⊆ y → lfpFrom τ hτ x ⊆ y) ?_ ?_
  · intro x h hxy
    rw [lfpFrom_eq_self τ hτ h]
    exact hxy
  · intro x h ih hxy
    rw [lfpFrom_step τ hτ h]
    refine ih ?_
    intro s hs
    have hmo : τ x ⊆ τ y := hmono x y hxy
    rw [hy] at hmo
    exact hmo s hs

end Increasing

section Decreasing

variable [Enumerated S]

variable (τ : StateSet S → StateSet S) (hτ : Deflationary τ)

theorem gfpFrom_eq_self {x : StateSet S} (h : τ x = x) : gfpFrom τ hτ x = x := by
  rw [gfpFrom.eq_def, dite_pos h]

theorem gfpFrom_step {x : StateSet S} (h : ¬ τ x = x) :
    gfpFrom τ hτ x = gfpFrom τ hτ (τ x) := by
  rw [gfpFrom.eq_def, dite_neg h]

theorem gfpFrom_isFixed (x : StateSet S) :
    τ (gfpFrom τ hτ x) = gfpFrom τ hτ x := by
  refine gfpFrom.induct τ hτ (motive := fun x => τ (gfpFrom τ hτ x) = gfpFrom τ hτ x)
    ?_ ?_ x
  · intro x h
    rw [gfpFrom_eq_self τ hτ h]
    exact h
  · intro x h ih
    rw [gfpFrom_step τ hτ h]
    exact ih

theorem gfpFrom_subset (x : StateSet S) : gfpFrom τ hτ x ⊆ x := by
  refine gfpFrom.induct τ hτ (motive := fun x => gfpFrom τ hτ x ⊆ x) ?_ ?_ x
  · intro x h
    rw [gfpFrom_eq_self τ hτ h]
    exact StateSet.subset_refl x
  · intro x h ih
    rw [gfpFrom_step τ hτ h]
    exact StateSet.subset_trans ih (hτ x)

/-- The loop returns the *greatest* post-fixed point of `τ` below `x`:
any `y ⊆ x` with `y ⊆ τ y` is contained in the result. -/
theorem gfpFrom_greatest (hmono : Monotone τ) (y : StateSet S) (hy : y ⊆ τ y) :
    ∀ x : StateSet S, y ⊆ x → y ⊆ gfpFrom τ hτ x := by
  refine gfpFrom.induct τ hτ (motive := fun x => y ⊆ x → y ⊆ gfpFrom τ hτ x) ?_ ?_
  · intro x h hyx
    rw [gfpFrom_eq_self τ hτ h]
    exact hyx
  · intro x h ih hyx
    rw [gfpFrom_step τ hτ h]
    exact ih (StateSet.subset_trans hy (hmono y x hyx))

end Decreasing

section Post

variable [Enumerated S] (τ : StateSet S → StateSet S)

theorem gfpPost_eq_self {x : StateSet S} (h : τ x ⊆ x) (h' : τ x = x) :
    gfpPost τ x = x := by
  rw [gfpPost.eq_def, dite_pos h, dite_pos h']

theorem gfpPost_step {x : StateSet S} (h : τ x ⊆ x) (h' : ¬ τ x = x) :
    gfpPost τ x = gfpPost τ (τ x) := by
  rw [gfpPost.eq_def, dite_pos h, dite_neg h']

variable {τ}

/-- The loop returns a fixed point of `τ`. -/
theorem gfpPost_isFixed (hmono : Monotone τ) (x : StateSet S) (hx : τ x ⊆ x) :
    τ (gfpPost τ x) = gfpPost τ x := by
  refine gfpPost.induct τ
    (motive := fun x => τ x ⊆ x → τ (gfpPost τ x) = gfpPost τ x) ?_ ?_ ?_ x hx
  · intro x h h' _
    rw [gfpPost_eq_self τ h h']
    exact h'
  · intro x h h' ih _
    rw [gfpPost_step τ h h']
    exact ih (hmono _ _ h)
  · intro x h hx
    exact absurd hx h

/-- The loop returns a subset of its starting point. -/
theorem gfpPost_subset (hmono : Monotone τ) (x : StateSet S) (hx : τ x ⊆ x) :
    gfpPost τ x ⊆ x := by
  refine gfpPost.induct τ
    (motive := fun x => τ x ⊆ x → gfpPost τ x ⊆ x) ?_ ?_ ?_ x hx
  · intro x h h' _
    rw [gfpPost_eq_self τ h h']
    exact StateSet.subset_refl x
  · intro x h h' ih _
    rw [gfpPost_step τ h h']
    exact StateSet.subset_trans (ih (hmono _ _ h)) h
  · intro x h hx
    exact absurd hx h

/-- The loop returns the *greatest* post-fixed point of `τ` below `x`. -/
theorem gfpPost_greatest (hmono : Monotone τ) (y : StateSet S) (hy : y ⊆ τ y)
    (x : StateSet S) (hx : τ x ⊆ x) : y ⊆ x → y ⊆ gfpPost τ x := by
  refine gfpPost.induct τ
    (motive := fun x => τ x ⊆ x → y ⊆ x → y ⊆ gfpPost τ x) ?_ ?_ ?_ x hx
  · intro x h h' _ hyx
    rw [gfpPost_eq_self τ h h']
    exact hyx
  · intro x h h' ih _ hyx
    rw [gfpPost_step τ h h']
    exact ih (hmono _ _ h) (StateSet.subset_trans hy (hmono y x hyx))
  · intro x h hx
    exact absurd hx h

/-- A property that the starting point has and that `τ` preserves holds of
the result. -/
theorem gfpPost_inv (P : StateSet S → Prop) (hP : ∀ z, P z → P (τ z)) (x : StateSet S)
    (hx : P x) : P (gfpPost τ x) := by
  refine gfpPost.induct τ (motive := fun x => P x → P (gfpPost τ x)) ?_ ?_ ?_ x hx
  · intro x h h' hx
    rw [gfpPost_eq_self τ h h']
    exact hx
  · intro x h h' ih hx
    rw [gfpPost_step τ h h']
    exact ih (hP x hx)
  · intro x h hx
    rw [gfpPost.eq_def, dite_neg h]
    exact hx

end Post

end BddEngine
