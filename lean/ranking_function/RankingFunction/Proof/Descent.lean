/-
Module: Proof — no infinite descent

A sequence of integers that is bounded from below, never increases from
some point on, and decreases infinitely often, does not exist.  Hence, a
sequence that never increases from some point on is eventually constant.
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

theorem eventually_constant (f : Nat → Int) (lo : Int) (hlo : ∀ t, lo ≤ f t)
    (T : Nat) (hmono : ∀ t, T ≤ t → f (t + 1) ≤ f t) :
    ∃ U, T ≤ U ∧ ∀ t, U ≤ t → f t = f U := by
  apply Classical.byContradiction
  intro hno
  apply no_infinite_descent f lo hlo T hmono
  intro t
  apply Classical.byContradiction
  intro hnd
  refine hno ⟨t + T, by omega, ?_⟩
  intro u hu
  obtain ⟨d, rfl⟩ := Nat.le.dest hu
  clear hu
  induction d with
  | zero => rfl
  | succ d ih =>
    have h1 := hmono (t + T + d) (by omega)
    have h2 : ¬ f (t + T + d + 1) < f (t + T + d) :=
      fun h => hnd ⟨t + T + d, by omega, h⟩
    rw [← Nat.add_assoc]
    omega

end RankingFunction
