/-
Module: Proof — no infinite descent

A sequence of integers that is bounded from below, never increases from
some point on, and decreases infinitely often, does not exist.
-/

namespace RankingFunction

theorem no_infinite_descent (f : Nat → Int) (lo : Int) (hlo : ∀ t, lo ≤ f t)
    (T : Nat) (hmono : ∀ t, T ≤ t → f (t + 1) ≤ f t)
    (hdec : ∀ t, ∃ u, t ≤ u ∧ f (u + 1) < f u) : False := by
  have hle : ∀ a d, T ≤ a → f (a + d) ≤ f a := by
    intro a d ha
    induction d with
    | zero => exact Int.le_refl _
    | succ d ih =>
      have := hmono (a + d) (by omega)
      rw [← Nat.add_assoc]
      omega
  have key : ∀ n : Nat, ∃ t, T ≤ t ∧ f t + n ≤ f T := by
    intro n
    induction n with
    | zero => exact ⟨T, Nat.le_refl _, by omega⟩
    | succ n ih =>
      obtain ⟨t, ht, hft⟩ := ih
      obtain ⟨u, hu, hfu⟩ := hdec t
      have h1 := hle t (u - t) ht
      rw [Nat.add_sub_of_le hu] at h1
      exact ⟨u + 1, by omega, by omega⟩
  obtain ⟨t, _, ht⟩ := key (f T - lo + 1).toNat
  have := hlo t
  omega

end RankingFunction
