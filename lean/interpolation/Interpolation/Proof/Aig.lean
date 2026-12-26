/-
Module: The interpolant AIG is correct

The simplifications of `itp_aigt::land` preserve the value, and no
operation introduces a leaf.
-/

import Interpolation.Impl.Aig

namespace Interpolation.Formula

@[simp] theorem eval_not (σ : Nat → Bool) (f : Formula) :
    (not f).eval σ = !f.eval σ := by
  cases f <;> simp [not, eval]

@[simp] theorem eval_land (σ : Nat → Bool) (a b : Formula) :
    (land a b).eval σ = (a.eval σ && b.eval σ) := by
  unfold land
  split
  · rename_i h
    rcases h with h | h <;> subst h <;> simp [eval]
  split
  · rename_i h; subst h; simp [eval]
  split
  · rename_i h; subst h; simp [eval]
  split
  · rename_i h; subst h; simp
  split
  · rename_i h; subst h; simp [eval]
  · rfl

@[simp] theorem eval_lor (σ : Nat → Bool) (a b : Formula) :
    (lor a b).eval σ = (a.eval σ || b.eval σ) := by
  simp [lor]

theorem leaves_not (f : Formula) : ∀ v ∈ (not f).leaves, v ∈ f.leaves := by
  cases f <;> simp [not, leaves]

theorem leaves_land (a b : Formula) :
    ∀ v ∈ (land a b).leaves, v ∈ a.leaves ∨ v ∈ b.leaves := by
  intro v hv
  unfold land at hv
  split at hv
  · simp [leaves] at hv
  split at hv
  · exact Or.inr hv
  split at hv
  · exact Or.inl hv
  split at hv
  · exact Or.inl hv
  split at hv
  · simp [leaves] at hv
  · simpa [leaves] using hv

theorem leaves_lor (a b : Formula) :
    ∀ v ∈ (lor a b).leaves, v ∈ a.leaves ∨ v ∈ b.leaves := by
  intro v hv
  rcases leaves_land _ _ v (leaves_not _ v hv) with h | h
  · exact Or.inl (leaves_not _ v h)
  · exact Or.inr (leaves_not _ v h)

/-- The value of a formula depends only on its leaves. -/
theorem eval_congr {σ τ : Nat → Bool} :
    ∀ f : Formula, (∀ v ∈ f.leaves, σ v = τ v) → f.eval σ = f.eval τ
  | const _, _ => rfl
  | leaf v, h => by simpa [eval, leaves] using h
  | neg f, h => by simp [eval, eval_congr f (by simpa [leaves] using h)]
  | and f g, h => by
    simp only [leaves, List.mem_append] at h
    simp [eval, eval_congr f (fun v hv => h v (Or.inl hv)),
      eval_congr g (fun v hv => h v (Or.inr hv))]

end Interpolation.Formula
