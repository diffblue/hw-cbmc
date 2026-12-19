/-
Module: Proofs — parity acceptance conditions

The meaning of `AccCond.parity` (`Spec/Omega.lean`), Spot's text of
HOA's `parity min|max odd|even k`, in terms of the colours visited
infinitely often (`P j`):

* `holds_parity_min`: `parity min` holds exactly when the least colour
  `c` visited infinitely often, or `c = k` when there is none, has the
  accepting parity;
* `holds_parity_max`: `parity max` holds exactly when the greatest colour
  visited infinitely often plus one, `c`, or `c = 0` when there is none,
  has the parity opposite to the accepting one;
* `holds_parity_min_flip`: `parity min` with the other style holds
  exactly when the condition does not (the complement of a deterministic
  parity automaton);
* the colours the condition names are below `k` (`sets_parity`).
-/

import Ltl2tgba.Spec.Omega

namespace Ltl2tgba
namespace AccCond

theorem holds_parityStep (P : Nat → Prop) (odd : Bool) (r : AccCond) (i : Nat) :
    (parityStep odd r i).Holds P ↔
      (((i % 2 == 1) == odd) = true → P i ∨ r.Holds P) ∧
      (((i % 2 == 1) == odd) = false → ¬ P i ∧ r.Holds P) := by
  unfold parityStep
  by_cases h : ((i % 2 == 1) == odd) = true
  · have h' : ((i % 2 == 1) == odd) ≠ false := by rw [h]; decide
    simp only [h, ite_true, true_implies]
    cases r <;> simp [Holds]
  · have h' : ((i % 2 == 1) == odd) = false := by simpa using h
    simp only [h', Bool.false_eq_true, ite_false, false_implies, true_and, true_implies]
    cases r <;> simp [Holds]

theorem sets_parityStep (odd : Bool) (r : AccCond) (i j : Nat) (h : j ∈ (parityStep odd r i).sets) :
    j = i ∨ j ∈ r.sets := by
  unfold parityStep at h
  split at h
  · cases r <;> simp_all [sets]
  · cases r <;> simp_all [sets]

/-- The `min` condition, built from colour `j` up to `j + n - 1`. -/
theorem holds_minFrom (P : Nat → Prop) (odd : Bool) :
    ∀ (n j : Nat), ((List.range' j n).foldr (fun i r => parityStep odd r i)
        (if ((j + n) % 2 == 1) == odd then .t else .f)).Holds P ↔
      ∃ c, j ≤ c ∧ c ≤ j + n ∧ (∀ i, j ≤ i → i < c → ¬ P i) ∧ (c < j + n → P c) ∧
        (c % 2 == 1) = odd
  | 0, j => by
      simp only [List.range'_zero, List.foldr_nil, Nat.add_zero]
      constructor
      · intro h
        refine ⟨j, Nat.le_refl _, Nat.le_refl _, fun i h1 h2 => absurd h2 (by omega),
          fun h => absurd h (by omega), ?_⟩
        by_cases hb : ((j % 2 == 1) == odd) = true
        · exact beq_iff_eq.mp hb
        · simp only [hb, Bool.false_eq_true, ite_false, Holds] at h
      · rintro ⟨c, h1, h2, -, -, hp⟩
        have : c = j := by omega
        subst this
        simp [hp, Holds]
  | n + 1, j => by
      rw [List.range'_succ, List.foldr_cons]
      have ih := holds_minFrom P odd n (j + 1)
      rw [show j + 1 + n = j + (n + 1) by omega] at ih
      rw [holds_parityStep, ih]
      constructor
      · rintro ⟨ha, hr⟩
        by_cases hb : ((j % 2 == 1) == odd) = true
        · by_cases hj : P j
          · exact ⟨j, Nat.le_refl _, by omega, fun i h1 h2 => absurd h2 (by omega), fun _ => hj,
              beq_iff_eq.mp hb⟩
          · obtain ⟨c, h1, h2, h3, h4, h5⟩ := (ha hb).resolve_left hj
            exact ⟨c, by omega, h2, fun i hi1 hi2 => by
              rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
              · exact hj
              · exact h3 i hi1 hi2, h4, h5⟩
        · have hb' : ((j % 2 == 1) == odd) = false := by simpa using hb
          obtain ⟨hj, c, h1, h2, h3, h4, h5⟩ := hr hb'
          exact ⟨c, by omega, h2, fun i hi1 hi2 => by
            rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
            · exact hj
            · exact h3 i hi1 hi2, h4, h5⟩
      · rintro ⟨c, h1, h2, h3, h4, h5⟩
        rcases Nat.eq_or_lt_of_le h1 with rfl | hc
        · have hb : ((j % 2 == 1) == odd) = true := by simp [h5]
          refine ⟨fun _ => Or.inl (h4 (by omega)), fun hf => ?_⟩
          rw [hb] at hf; cases hf
        · have hj : ¬ P j := h3 j (Nat.le_refl _) hc
          have w : ∃ c, j + 1 ≤ c ∧ c ≤ j + (n + 1) ∧ (∀ i, j + 1 ≤ i → i < c → ¬ P i) ∧
              (c < j + (n + 1) → P c) ∧ (c % 2 == 1) = odd :=
            ⟨c, hc, h2, fun i hi1 hi2 => h3 i (by omega) hi2, h4, h5⟩
          exact ⟨fun _ => Or.inr w, fun _ => ⟨hj, w⟩⟩

/-- `parity min`: the least colour visited infinitely often, or `k`,
has the accepting parity. -/
theorem holds_parity_min (P : Nat → Prop) (odd : Bool) (k : Nat) :
    (parity false odd k).Holds P ↔
      ∃ c, c ≤ k ∧ (∀ j, j < c → ¬ P j) ∧ (c < k → P c) ∧ (c % 2 == 1) = odd := by
  have h := holds_minFrom P odd k 0
  simp only [Nat.zero_add, ← List.range_eq_range'] at h
  simp only [parity, Bool.false_eq_true, ite_false, List.foldl_reverse]
  rw [h]
  constructor
  · rintro ⟨c, -, h2, h3, h4, h5⟩
    exact ⟨c, h2, fun j hj => h3 j (Nat.zero_le _) hj, h4, h5⟩
  · rintro ⟨c, h2, h3, h4, h5⟩
    exact ⟨c, Nat.zero_le _, h2, fun j _ hj => h3 j hj, h4, h5⟩

/-- `parity max`: the greatest colour visited infinitely often plus one,
or `0`, has the parity opposite to the accepting one. -/
theorem holds_parity_max (P : Nat → Prop) (odd : Bool) :
    ∀ k : Nat, (parity true odd k).Holds P ↔
      ∃ c, c ≤ k ∧ (∀ j, c ≤ j → j < k → ¬ P j) ∧ (0 < c → P (c - 1)) ∧
        (c % 2 == 1) = !odd
  | 0 => by
      simp only [parity, ite_true, List.range_zero, List.foldl_nil]
      constructor
      · intro h
        refine ⟨0, Nat.le_refl _, fun j _ h2 => absurd h2 (by omega), fun h => absurd h (by omega), ?_⟩
        cases odd
        · simp [Holds] at h
        · rfl
      · rintro ⟨c, h1, -, -, h5⟩
        have : c = 0 := by omega
        subst this
        cases odd
        · simp at h5
        · simp [Holds]
  | k + 1 => by
      have ih := holds_parity_max P odd k
      simp only [parity, ite_true] at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, holds_parityStep, ih]
      constructor
      · rintro ⟨ha, hr⟩
        by_cases hb : ((k % 2 == 1) == odd) = true
        · by_cases hk : P k
          · refine ⟨k + 1, Nat.le_refl _, fun j h1 h2 => absurd h2 (by omega), fun _ => hk, ?_⟩
            have := beq_iff_eq.mp hb
            cases odd <;> simp_all <;> omega
          · obtain ⟨c, h1, h2, h3, h4⟩ := (ha hb).resolve_left hk
            exact ⟨c, by omega, fun j hj1 hj2 => by
              rcases Nat.lt_or_ge j k with hjk | hjk
              · exact h2 j hj1 hjk
              · have : j = k := by omega
                subst this; exact hk, h3, h4⟩
        · have hb' : ((k % 2 == 1) == odd) = false := by simpa using hb
          obtain ⟨hk, c, h1, h2, h3, h4⟩ := hr hb'
          exact ⟨c, by omega, fun j hj1 hj2 => by
            rcases Nat.lt_or_ge j k with hjk | hjk
            · exact h2 j hj1 hjk
            · have : j = k := by omega
              subst this; exact hk, h3, h4⟩
      · rintro ⟨c, h1, h2, h3, h4⟩
        rcases Nat.lt_or_ge c (k + 1) with hc | hc
        · have hk : ¬ P k := h2 k (by omega) (by omega)
          have w : ∃ c, c ≤ k ∧ (∀ j, c ≤ j → j < k → ¬ P j) ∧ (0 < c → P (c - 1)) ∧
              (c % 2 == 1) = !odd := ⟨c, by omega, fun j hj1 hj2 => h2 j hj1 (by omega), h3, h4⟩
          exact ⟨fun _ => Or.inr w, fun _ => ⟨hk, w⟩⟩
        · have : c = k + 1 := by omega
          subst this
          have hb : ((k % 2 == 1) == odd) = true := by
            cases odd <;> simp_all <;> omega
          refine ⟨fun _ => Or.inl (h3 (by omega)), fun hf => ?_⟩
          rw [hb] at hf; cases hf

/-- The colours a parity condition names are below `k`. -/
theorem sets_parity (max odd : Bool) (k i : Nat) (h : i ∈ (parity max odd k).sets) : i < k := by
  have gen : ∀ (l : List Nat) (r : AccCond), (∀ j, j ∈ r.sets → j < k) → (∀ j, j ∈ l → j < k) →
      ∀ j, j ∈ (l.foldl (parityStep odd) r).sets → j < k := by
    intro l
    induction l with
    | nil => intro r hr _ j hj; exact hr j hj
    | cons x l ih =>
        intro r hr hl j hj
        refine ih _ (fun j' hj' => ?_) (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj')) j hj
        rcases sets_parityStep odd r x j' hj' with rfl | h'
        · exact hl _ List.mem_cons_self
        · exact hr j' h'
  have base : ∀ (b : Bool), ∀ j, j ∈ (if b then AccCond.t else AccCond.f).sets → j < k := by
    intro b j hj; cases b <;> simp [sets] at hj
  unfold parity at h
  split at h
  · exact gen _ _ (base _) (fun j hj => List.mem_range.mp hj) i h
  · exact gen _ _ (base _) (fun j hj => List.mem_range.mp (List.mem_reverse.mp hj)) i h

/-- `parity min` with the other style holds exactly when the condition
does not: the least colour visited infinitely often (or `k`) has one
parity or the other. -/
theorem holds_parity_min_flip (P : Nat → Prop) (odd : Bool) (k : Nat) :
    (parity false (!odd) k).Holds P ↔ ¬ (parity false odd k).Holds P := by
  classical
  rw [holds_parity_min, holds_parity_min]
  -- the least colour visited infinitely often, or `k`
  have hex : ∃ c, c ≤ k ∧ (∀ j, j < c → ¬ P j) ∧ (c < k → P c) := by
    by_cases hp : ∃ j, j < k ∧ P j
    · obtain ⟨j, hj, hpj⟩ := hp
      obtain ⟨c, ⟨hck, hpc⟩, hmin⟩ := exists_least (fun c => c < k ∧ P c) j ⟨hj, hpj⟩
      exact ⟨c, Nat.le_of_lt hck, fun j hj hpj => hmin j hj ⟨by omega, hpj⟩, fun _ => hpc⟩
    · exact ⟨k, Nat.le_refl _, fun j hj hpj => hp ⟨j, hj, hpj⟩, fun h => absurd h (by omega)⟩
  obtain ⟨c, hc, hlt, hat⟩ := hex
  -- any witness is `c`
  have uniq : ∀ d, d ≤ k → (∀ j, j < d → ¬ P j) → (d < k → P d) → d = c := by
    intro d hd hl ha
    rcases Nat.lt_trichotomy d c with h | h | h
    · exact absurd (ha (by omega)) (hlt d h)
    · exact h
    · exact absurd (hat (by omega)) (hl c h)
  constructor
  · rintro ⟨d, hd, hl, ha, hp⟩ ⟨d', hd', hl', ha', hp'⟩
    have e1 := uniq d hd hl ha
    have e2 := uniq d' hd' hl' ha'
    subst e1; subst e2
    rw [hp] at hp'
    cases odd <;> simp at hp'
  · intro hn
    refine ⟨c, hc, hlt, hat, ?_⟩
    cases h : (c % 2 == 1) <;> cases odd <;> simp_all

end AccCond
end Ltl2tgba
