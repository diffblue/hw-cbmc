/-
Module: Proof — a satisfiable predicate on `Nat` has a least witness
-/

namespace Cegar

theorem exists_min (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ j, j < m → ¬ P j := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hc : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, hpj⟩ := hc
      exact ih j hj hpj
    · exact ⟨n, hn, fun j hj hpj => hc ⟨j, hj, hpj⟩⟩

end Cegar
