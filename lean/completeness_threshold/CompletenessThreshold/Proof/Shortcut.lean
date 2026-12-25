/-
Module: Proof — a path that visits a state twice can be shortened
-/

import CompletenessThreshold.Spec.System

namespace CompletenessThreshold

variable {S : Type}

/-- If the path `σ 0, ..., σ n` visits the same state in timeframes `i < j`,
then the last state is reachable with `n - (j - i)` transitions. -/
theorem shortcut {M : System S} {n : Nat} {s : S} {σ : Nat → S}
    (h0 : M.init (σ 0)) (ht : ∀ j, j < n → M.trans (σ j) (σ (j + 1)))
    (hn : σ n = s) {i j : Nat} (hij : i < j) (hj : j ≤ n) (heq : σ i = σ j) :
    PathTo M (n - (j - i)) s := by
  refine ⟨fun m => if m ≤ i then σ m else σ (m + (j - i)), ?_, ?_, ?_⟩
  · simpa using h0
  · intro m hm
    by_cases h1 : m + 1 ≤ i
    · have h2 : m ≤ i := by omega
      simp only [h1, h2, ↓reduceIte]
      exact ht m (by omega)
    · by_cases h2 : m ≤ i
      · have hmi : m = i := by omega
        subst hmi
        simp only [h1, h2, ↓reduceIte]
        rw [heq, show m + 1 + (j - m) = j + 1 by omega]
        exact ht j (by omega)
      · simp only [h1, h2, ↓reduceIte]
        rw [show m + 1 + (j - i) = m + (j - i) + 1 by omega]
        exact ht _ (by omega)
  · show (if n - (j - i) ≤ i then σ (n - (j - i)) else σ (n - (j - i) + (j - i))) = s
    by_cases h : n - (j - i) ≤ i
    · simp only [h, ↓reduceIte]
      rw [show n - (j - i) = i by omega, heq, show j = n by omega, hn]
    · simp only [h, ↓reduceIte]
      rw [show n - (j - i) + (j - i) = n by omega, hn]

end CompletenessThreshold
