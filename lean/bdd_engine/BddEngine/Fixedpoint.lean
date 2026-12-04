/-
Module: Fixed-point iteration

Models `bdd_model_checkert::fixedpoint`:

    mini_bddt bdd_model_checkert::fixedpoint(
      std::function<mini_bddt(mini_bddt)> tau, mini_bddt x)
    {
      while(true)
      {
        mini_bddt image = tau(x);
        if((image == x).is_true())
          return x;
        x = image;
      }
    }

The C++ function is partial: whether it terminates depends on the `tau`
supplied by the caller.  All four callers (EF, EG, EU, AU) pass a `tau` that
is either inflationary (`x ⊆ tau x`) or deflationary (`tau x ⊆ x`), and that
is what makes the loop terminate on a finite state space.  We therefore
provide two total Lean functions, `lfpFrom` (inflationary callers: EF, EU, AU)
and `gfpFrom` (deflationary caller: EG); Lean discharges their termination
from the cardinality measure of `Cardinality.lean`.
-/

import BddEngine.Cardinality

namespace BddEngine

-- The loop's test `(image == x).is_true()` is decided by the BDD package;
-- in the model it is an arbitrary proposition, decided classically.
attribute [local instance] Classical.propDecidable

-- The `h` bound by `if h : ...` in the two loop definitions below is used by
-- the termination proof, not by the branches.
set_option linter.unusedVariables false

variable {S : Type}

theorem dite_pos {c : Prop} [Decidable c] {α : Sort u}
    {a : c → α} {b : ¬ c → α} (h : c) : (if h' : c then a h' else b h') = a h := by
  simp [h]

theorem ite_yes {c : Prop} [Decidable c] {α : Sort u} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_no {c : Prop} [Decidable c] {α : Sort u} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem dite_neg {c : Prop} [Decidable c] {α : Sort u}
    {a : c → α} {b : ¬ c → α} (h : ¬ c) : (if h' : c then a h' else b h') = b h := by
  simp [h]

/-- `τ` is monotone with respect to set inclusion. -/
def Monotone (τ : StateSet S → StateSet S) : Prop :=
  ∀ p q : StateSet S, p ⊆ q → τ p ⊆ τ q

/-- Each application of `τ` only adds states. -/
def Inflationary (τ : StateSet S → StateSet S) : Prop :=
  ∀ p : StateSet S, p ⊆ τ p

/-- Each application of `τ` only removes states. -/
def Deflationary (τ : StateSet S → StateSet S) : Prop :=
  ∀ p : StateSet S, τ p ⊆ p

section Increasing

variable [Enumerated S]

/-- The engine's `fixedpoint` loop, for an inflationary `τ`.

Termination is discharged by Lean: the number of states *not* in `x` strictly
decreases with every iteration that does not return. -/
noncomputable def lfpFrom [Enumerated S]
    (τ : StateSet S → StateSet S) (hτ : Inflationary τ) (x : StateSet S) :
    StateSet S :=
  if h : τ x = x then x else lfpFrom τ hτ (τ x)
termination_by card x.compl
decreasing_by
  have hsub : (τ x).compl ⊆ x.compl := StateSet.compl_subset_compl (hτ x)
  obtain ⟨s, hs, hns⟩ := StateSet.exists_mem_diff (hτ x) h
  exact card_lt_card hsub hns (fun hc => hc hs)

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

/-- The engine's `fixedpoint` loop, for a deflationary `τ` (the `EG` caller).

Termination is discharged by Lean: the number of states in `x` strictly
decreases with every iteration that does not return. -/
noncomputable def gfpFrom [Enumerated S]
    (τ : StateSet S → StateSet S) (hτ : Deflationary τ) (x : StateSet S) :
    StateSet S :=
  if h : τ x = x then x else gfpFrom τ hτ (τ x)
termination_by card x
decreasing_by
  obtain ⟨s, hs, hns⟩ := StateSet.exists_mem_diff (hτ x) (fun he => h he.symm)
  exact card_lt_card (hτ x) hs hns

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

end BddEngine
