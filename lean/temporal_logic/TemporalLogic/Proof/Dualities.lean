/-
Module: Negation dualities

Author: generated for diffblue/hw-cbmc, src/temporal-logic/nnf.cpp

Each rewrite of `negate_property_node`, as a semantic equivalence.  The hard
ones are the four `until` rewrites, where the operands are *swapped* and the
overlap of `until_with` has to be accounted for:

    // ¬(φ weakU ψ) ≡ (¬ψ s_until_with ¬φ)
    // ¬(φ strongU ψ) ≡ (¬ψ until_with ¬φ)
    // ¬(φ until_with ψ) ≡ (¬ψ strongU ¬φ)
    // ¬(φ s_until_with ψ) ≡ (¬ψ weakU ¬φ)

Note that the last two lose a conjunct that the first two keep.  That is not
an oversight in the C++: `until_with`'s overlap makes it sound, and the proofs
below are where that is established rather than asserted.
-/

import TemporalLogic.Spec.Semantics

namespace TemporalLogic

variable {S : Type}

/-! ## A least witness

Every `until` duality needs the *first* position at which something happens;
Lean core has no `Nat.find`, so here it is, by well-founded recursion.
-/

attribute [local instance] Classical.propDecidable

private theorem exists_least (p : Nat → Prop) (n : Nat) (hn : p n) :
    ∃ m, p m ∧ ∀ k, k < m → ¬ p k := by
  by_cases h : ∃ k, k < n ∧ p k
  · obtain ⟨k, hkn, hpk⟩ := h
    exact exists_least p k hpk
  · exact ⟨n, hn, fun k hk hpk => h ⟨k, hk, hpk⟩⟩
termination_by n
decreasing_by exact hkn

/-- The first position at or after `i` at which `p` holds. -/
theorem exists_least_ge {p : Nat → Prop} {i n : Nat} (hin : i ≤ n) (hn : p n) :
    ∃ k, i ≤ k ∧ p k ∧ ∀ j, i ≤ j → j < k → ¬ p j := by
  obtain ⟨m, ⟨him, hpm⟩, hmin⟩ := exists_least (fun k => i ≤ k ∧ p k) n ⟨hin, hn⟩
  exact ⟨m, him, hpm, fun j hij hjm hpj => hmin j hjm ⟨hij, hpj⟩⟩

/-! ## The propositional rewrites -/

theorem not_not (φ : Formula S) : Equiv (.not (.not φ)) φ :=
  fun _ _ => ⟨fun h => Classical.byContradiction h, fun h hn => hn h⟩

theorem not_and (φ ψ : Formula S) :
    Equiv (.not (.and φ ψ)) (.or (.not φ) (.not ψ)) := by
  intro π i
  constructor
  · intro h
    by_cases hφ : sat π φ i
    · exact Or.inr fun hψ => h ⟨hφ, hψ⟩
    · exact Or.inl hφ
  · intro h ⟨hφ, hψ⟩
    rcases h with h | h
    · exact h hφ
    · exact h hψ

theorem not_or (φ ψ : Formula S) :
    Equiv (.not (.or φ ψ)) (.and (.not φ) (.not ψ)) :=
  fun _ _ =>
    ⟨fun h => ⟨fun hφ => h (Or.inl hφ), fun hψ => h (Or.inr hψ)⟩,
     fun ⟨h₁, h₂⟩ h => h.elim h₁ h₂⟩

/-- `¬(a->b) ≡ a && ¬b` -/
theorem not_implies (φ ψ : Formula S) :
    Equiv (.not (.implies φ ψ)) (.and φ (.not ψ)) := by
  intro π i
  constructor
  · intro h
    refine ⟨Classical.byContradiction fun hφ => h fun hφ' => absurd hφ' hφ, ?_⟩
    exact fun hψ => h fun _ => hψ
  · exact fun ⟨hφ, hψ⟩ h => hψ (h hφ)

/-- `¬(a ↔ b) ≡ (a ∧ ¬b) ∨ (¬a ∧ b)` -/
theorem not_iff (φ ψ : Formula S) :
    Equiv (.not (.iff φ ψ)) (.or (.and φ (.not ψ)) (.and (.not φ) ψ)) := by
  intro π i
  constructor
  · intro h
    by_cases hφ : sat π φ i
    · exact Or.inl ⟨hφ, fun hψ => h ⟨fun _ => hψ, fun _ => hφ⟩⟩
    · refine Or.inr ⟨hφ, Classical.byContradiction fun hψ => h ⟨?_, ?_⟩⟩
      · exact fun hφ' => absurd hφ' hφ
      · exact fun hψ' => absurd hψ' hψ
  · intro h hiff
    rcases h with ⟨hφ, hψ⟩ | ⟨hφ, hψ⟩
    · exact hψ (hiff.1 hφ)
    · exact hφ (hiff.2 hψ)

/-- `¬(c ? a : b) ≡ (c ? ¬a : ¬b)` -/
theorem not_ite (c φ ψ : Formula S) :
    Equiv (.not (.ite c φ ψ)) (.ite c (.not φ) (.not ψ)) := by
  intro π i
  constructor
  · intro h
    by_cases hc : sat π c i
    · exact ⟨fun _ hφ => h ⟨fun _ => hφ, fun hc' => absurd hc hc'⟩, fun hc' => absurd hc hc'⟩
    · exact ⟨fun hc' => absurd hc' hc, fun _ hψ => h ⟨fun hc' => absurd hc' hc, fun _ => hψ⟩⟩
  · intro ⟨h₁, h₂⟩ ⟨g₁, g₂⟩
    by_cases hc : sat π c i
    · exact h₁ hc (g₁ hc)
    · exact h₂ hc (g₂ hc)

/-! ## The temporal rewrites -/

/-- `¬X φ ≡ X ¬φ` — the step that needs every position to have a successor. -/
theorem not_X (φ : Formula S) : Equiv (.not (.X φ)) (.X (.not φ)) :=
  fun _ _ => Iff.rfl

/-- `¬G φ ≡ F ¬φ`; also `not always p --> s_eventually not p`. -/
theorem not_G (φ : Formula S) : Equiv (.not (.G φ)) (.F (.not φ)) := by
  intro π i
  constructor
  · intro h
    by_cases hex : ∃ k, i ≤ k ∧ ¬ sat π φ k
    · exact hex
    · exact absurd (fun k hk => Classical.byContradiction fun hn => hex ⟨k, hk, hn⟩) h
  · intro ⟨k, hik, hnk⟩ h
    exact hnk (h k hik)

/-- `¬F φ ≡ G ¬φ`; also `not s_eventually p --> always not p`. -/
theorem not_F (φ : Formula S) : Equiv (.not (.F φ)) (.G (.not φ)) :=
  fun _ _ =>
    ⟨fun h k hik hk => h ⟨k, hik, hk⟩, fun h ⟨k, hik, hk⟩ => h k hik hk⟩

/-- `not always [x:y] p --> s_eventually [x:y] not p`, and the same for the
strong/weak pair `s_always [x:y]` / `eventually [x:y]`. -/
theorem not_rangedG (lo : Nat) (hi : Option Nat) (φ : Formula S) :
    Equiv (.not (.rangedG lo hi φ)) (.rangedF lo hi (.not φ)) := by
  intro π i
  constructor
  · intro h
    by_cases hex : ∃ k, inRange lo hi k ∧ ¬ sat π φ (i + k)
    · exact hex
    · exact absurd (fun k hk => Classical.byContradiction fun hn => hex ⟨k, hk, hn⟩) h
  · intro ⟨k, hk, hnk⟩ h
    exact hnk (h k hk)

/-- `not s_eventually [x:y] p --> always [x:y] not p`, and the same for the
other strong/weak pairing. -/
theorem not_rangedF (lo : Nat) (hi : Option Nat) (φ : Formula S) :
    Equiv (.not (.rangedF lo hi φ)) (.rangedG lo hi (.not φ)) :=
  fun _ _ =>
    ⟨fun h k hk hsat => h ⟨k, hk, hsat⟩, fun h ⟨k, hk, hsat⟩ => h k hk hsat⟩

/-- `¬(φ U ψ) ≡ (¬φ R ¬ψ)` — the LTL duality. -/
theorem not_U_R (φ ψ : Formula S) :
    Equiv (.not (.U φ ψ)) (.R (.not φ) (.not ψ)) := by
  intro π i
  constructor
  · intro h k hik
    by_cases hψ : sat π ψ k
    · -- `ψ` holds at `k`, so `φ` must fail somewhere before it.
      refine Or.inr ?_
      by_cases hall : ∀ j, i ≤ j → j < k → sat π φ j
      · exact absurd ⟨k, hik, hψ, hall⟩ h
      · obtain ⟨j, hj⟩ : ∃ j, ¬ (i ≤ j → j < k → sat π φ j) := by
          by_cases hex : ∃ j, ¬ (i ≤ j → j < k → sat π φ j)
          · exact hex
          · exact absurd (fun j hij hjk =>
              Classical.byContradiction fun hn => hex ⟨j, fun g => hn (g hij hjk)⟩) hall
        refine ⟨j, ?_, ?_, ?_⟩
        · exact Classical.byContradiction fun hn => hj fun g => absurd g hn
        · exact Classical.byContradiction fun hn => hj fun _ g => absurd g hn
        · exact fun hφ => hj fun _ _ => hφ
    · exact Or.inl hψ
  · intro h ⟨k, hik, hψ, hall⟩
    rcases h k hik with hnψ | ⟨j, hij, hjk, hnφ⟩
    · exact hnψ hψ
    · exact hnφ (hall j hij hjk)

/-- `¬(φ R ψ) ≡ (¬φ U ¬ψ)`. -/
theorem not_R_U (φ ψ : Formula S) :
    Equiv (.not (.R φ ψ)) (.U (.not φ) (.not ψ)) := by
  intro π i
  constructor
  · intro h
    -- Some position fails `ψ` without an earlier `φ`; take the first of them.
    by_cases hex : ∃ k, i ≤ k ∧ ¬ (sat π ψ k ∨ ∃ j, i ≤ j ∧ j < k ∧ sat π φ j)
    · obtain ⟨k, hik, hk⟩ := hex
      obtain ⟨m, him, hm, hmin⟩ :=
        exists_least_ge (p := fun k => ¬ (sat π ψ k ∨ ∃ j, i ≤ j ∧ j < k ∧ sat π φ j)) hik hk
      refine ⟨m, him, fun hψ => hm (Or.inl hψ), ?_⟩
      intro j hij hjm hφ
      exact hm (Or.inr ⟨j, hij, hjm, hφ⟩)
    · exact absurd (fun k hk => Classical.byContradiction fun hn => hex ⟨k, hk, hn⟩) h
  · intro ⟨k, hik, hnψ, hall⟩ h
    rcases h k hik with hψ | ⟨j, hij, hjk, hφ⟩
    · exact hnψ hψ
    · exact hall j hij hjk hφ

/-! ## The four SVA `until` rewrites

Each is stated in exactly the shape `negate_property_node` produces, operand
swap included.
-/

/-- `¬(φ weakU ψ) ≡ (¬ψ s_until_with ¬φ)`, i.e. `ID_sva_until`. -/
theorem not_W (φ ψ : Formula S) :
    Equiv (.not (.W φ ψ)) (.sUntilWith (.not ψ) (.not φ)) := by
  intro π i
  constructor
  · intro h
    -- `φ` does not hold forever; take the first position where it fails.
    have hnall : ¬ ∀ k, i ≤ k → sat π φ k := fun g => h (Or.inr g)
    obtain ⟨n, hn⟩ : ∃ n, ¬ (i ≤ n → sat π φ n) := by
      by_cases hex : ∃ n, ¬ (i ≤ n → sat π φ n)
      · exact hex
      · exact absurd (fun k hk =>
          Classical.byContradiction fun hnk => hex ⟨k, fun g => hnk (g hk)⟩) hnall
    have hin : i ≤ n := Classical.byContradiction fun g => hn fun h' => absurd h' g
    have hnφ : ¬ sat π φ n := fun g => hn fun _ => g
    obtain ⟨k, hik, hnk, hmin⟩ :=
      exists_least_ge (p := fun k => ¬ sat π φ k) hin hnφ
    refine ⟨k, hik, ⟨?_, hnk⟩, ?_⟩
    · -- `ψ` cannot hold at `k`: `φ` holds strictly before `k`, so `φ U ψ`.
      intro hψ
      exact h (Or.inl ⟨k, hik, hψ, fun j hij hjk =>
        Classical.byContradiction fun hn' => hmin j hij hjk hn'⟩)
    · -- Nor anywhere before `k`, for the same reason.
      intro j hij hjk hψ
      refine h (Or.inl ⟨j, hij, hψ, fun l hil hlj => ?_⟩)
      exact Classical.byContradiction fun hn' => hmin l hil (by omega) hn'
  · intro ⟨k, hik, ⟨hnψ, hnφ⟩, hbefore⟩ h
    rcases h with ⟨m, him, hψ, hall⟩ | hforever
    · -- The witness `m` of `φ U ψ` can be neither before nor after `k`.
      rcases Nat.lt_or_ge m k with hmk | hkm
      · exact hbefore m him hmk hψ
      · rcases Nat.eq_or_lt_of_le hkm with rfl | hkm
        · exact hnψ hψ
        · exact hnφ (hall k hik hkm)
    · exact hnφ (hforever k hik)

/-- `¬(φ strongU ψ) ≡ (¬ψ until_with ¬φ)`, i.e. `ID_sva_s_until`. -/
theorem not_sUntil (φ ψ : Formula S) :
    Equiv (.not (.sUntil φ ψ)) (.untilWith (.not ψ) (.not φ)) := by
  intro π i
  constructor
  · intro h
    by_cases hex : ∃ k, i ≤ k ∧ sat π ψ k
    · -- Take the first position satisfying `ψ`; `φ` must fail before it.
      obtain ⟨n, hin, hψn⟩ := hex
      obtain ⟨k, hik, hψk, hmin⟩ := exists_least_ge (p := fun k => sat π ψ k) hin hψn
      have hnall : ¬ ∀ j, i ≤ j → j < k → sat π φ j := fun g => h ⟨k, hik, hψk, g⟩
      obtain ⟨m, hm⟩ : ∃ m, ¬ (i ≤ m → m < k → sat π φ m) := by
        by_cases hex' : ∃ m, ¬ (i ≤ m → m < k → sat π φ m)
        · exact hex'
        · exact absurd (fun j hij hjk =>
            Classical.byContradiction fun hn => hex' ⟨j, fun g => hn (g hij hjk)⟩) hnall
      have him : i ≤ m := Classical.byContradiction fun g => hm fun h' => absurd h' g
      have hmk : m < k := Classical.byContradiction fun g => hm fun _ h' => absurd h' g
      refine Or.inl ⟨m, him, ⟨hmin m him hmk, fun hφ => hm fun _ _ => hφ⟩, ?_⟩
      exact fun j hij hjm => hmin j hij (by omega)
    · -- `ψ` never holds, which is the weak disjunct.
      exact Or.inr fun k hik hψ => hex ⟨k, hik, hψ⟩
  · intro hor ⟨k, hik, hψ, hall⟩
    rcases hor with ⟨m, him, ⟨hnψ, hnφ⟩, hbefore⟩ | hforever
    · rcases Nat.lt_or_ge m k with hmk | hkm
      · exact hnφ (hall m him hmk)
      · rcases Nat.eq_or_lt_of_le hkm with rfl | hkm
        · exact hnψ hψ
        · exact hbefore k hik hkm hψ
    · exact hforever k hik hψ

/-- `¬(φ until_with ψ) ≡ (¬ψ strongU ¬φ)`, i.e. `ID_sva_until_with`.

Sharper than `not_W`: no conjunct survives on the right.  The overlap of
`until_with` is what pays for it — below the first failure of `φ`, `φ` holds,
so a `ψ` there would already have matched `until_with`. -/
theorem not_untilWith (φ ψ : Formula S) :
    Equiv (.not (.untilWith φ ψ)) (.sUntil (.not ψ) (.not φ)) := by
  intro π i
  constructor
  · intro h
    have hnall : ¬ ∀ k, i ≤ k → sat π φ k := fun g => h (Or.inr g)
    obtain ⟨n, hn⟩ : ∃ n, ¬ (i ≤ n → sat π φ n) := by
      by_cases hex : ∃ n, ¬ (i ≤ n → sat π φ n)
      · exact hex
      · exact absurd (fun k hk =>
          Classical.byContradiction fun hnk => hex ⟨k, fun g => hnk (g hk)⟩) hnall
    have hin : i ≤ n := Classical.byContradiction fun g => hn fun h' => absurd h' g
    have hnφ : ¬ sat π φ n := fun g => hn fun _ => g
    obtain ⟨k, hik, hnk, hmin⟩ := exists_least_ge (p := fun k => ¬ sat π φ k) hin hnφ
    refine ⟨k, hik, hnk, ?_⟩
    intro j hij hjk hψ
    -- `φ` holds at and before `j`, so `until_with` would have matched there.
    have hφj : sat π φ j := Classical.byContradiction fun g => hmin j hij hjk g
    refine h (Or.inl ⟨j, hij, ⟨hφj, hψ⟩, fun l hil hlj => ?_⟩)
    exact Classical.byContradiction fun g => hmin l hil (by omega) g
  · intro ⟨k, hik, hnφ, hbefore⟩ h
    rcases h with ⟨m, him, ⟨hφm, hψm⟩, hall⟩ | hforever
    · rcases Nat.lt_or_ge m k with hmk | hkm
      · exact hbefore m him hmk hψm
      · rcases Nat.eq_or_lt_of_le hkm with rfl | hkm
        · exact hnφ hφm
        · exact hnφ (hall k hik hkm)
    · exact hnφ (hforever k hik)

/-- `¬(φ s_until_with ψ) ≡ (¬ψ weakU ¬φ)`, i.e. `ID_sva_s_until_with`. -/
theorem not_sUntilWith (φ ψ : Formula S) :
    Equiv (.not (.sUntilWith φ ψ)) (.W (.not ψ) (.not φ)) := by
  intro π i
  constructor
  · intro h
    by_cases hex : ∃ k, i ≤ k ∧ ¬ sat π φ k
    · -- Take the first failure of `φ`; no `ψ` can hold strictly before it.
      obtain ⟨n, hin, hnφ⟩ := hex
      obtain ⟨k, hik, hnk, hmin⟩ := exists_least_ge (p := fun k => ¬ sat π φ k) hin hnφ
      refine Or.inl ⟨k, hik, hnk, ?_⟩
      intro j hij hjk hψ
      have hφj : sat π φ j := Classical.byContradiction fun g => hmin j hij hjk g
      refine h ⟨j, hij, ⟨hφj, hψ⟩, fun l hil hlj => ?_⟩
      exact Classical.byContradiction fun g => hmin l hil (by omega) g
    · -- `φ` holds forever, so `ψ` never does, which is the weak disjunct.
      refine Or.inr fun k hik hψ => ?_
      have hφ : ∀ m, i ≤ m → sat π φ m :=
        fun m him => Classical.byContradiction fun g => hex ⟨m, him, g⟩
      exact h ⟨k, hik, ⟨hφ k hik, hψ⟩, fun j hij _ => hφ j hij⟩
  · intro hor ⟨k, hik, ⟨hφ, hψ⟩, hall⟩
    rcases hor with ⟨m, him, hnφ, hbefore⟩ | hforever
    · rcases Nat.lt_or_ge m k with hmk | hkm
      · exact hnφ (hall m him hmk)
      · rcases Nat.eq_or_lt_of_le hkm with rfl | hkm
        · exact hnφ hφ
        · exact hbefore k hik hkm hψ
    · exact hforever k hik hψ

end TemporalLogic
