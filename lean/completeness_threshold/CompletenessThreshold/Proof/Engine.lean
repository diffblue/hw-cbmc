/-
Module: Proof, correctness of the completeness threshold engine

`ct_exact` is the central statement: a property whose threshold is `c` has a
counterexample on some infinite path exactly when bounded model checking with
any bound `B ≥ c` refutes it.  `engine_sound` is the engine's own claim: after
`bmc` with bound `max_ct`, a property that `bmc` did not refute and whose own
threshold is at most `max_ct` holds on every infinite path.

The state-space hypothesis is `StateBound S (2 ^ bits)`, where `bits` is the
`total_bits` that `recurrence_diameter` computes.  Whether the C++ counts
enough bits is the audit of that function, see README.md.
-/

import CompletenessThreshold.Proof.Soundness

namespace CompletenessThreshold

variable {S I : Type}

/-- `rd` is a recurrence diameter of the state space: `S` has at most `rd + 1`
states. -/
def IsRecurrenceBound (S : Type) (rd : Option Nat) : Prop :=
  ∀ r, rd = some r → StateBound S (r + 1)

theorem recurrenceDiameter_isBound {bits : Nat}
    (h : StateBound S (2 ^ bits)) : IsRecurrenceBound S (recurrenceDiameter bits) := by
  intro r hr
  have hpos := Nat.two_pow_pos bits
  unfold recurrenceDiameter at hr
  split at hr
  · simp at hr
  · simp at hr
    have : r + 1 = 2 ^ bits := by omega
    rw [this]
    exact h

theorem covers_formula {rd : Option Nat} (hrd : IsRecurrenceBound S rd) :
    ∀ (φ : Formula (S × I)) c, ct rd φ = some c →
      ∀ sys : System S I, Covers sys c φ.holds := by
  intro φ
  induction φ with
  | state p =>
    intro c h sys
    simp [ct] at h
    subst h
    exact covers_state p sys
  | X φ ih =>
    intro c h sys
    simp only [ct] at h
    split at h
    · rename_i cp hcp
      simp at h
      subst h
      have := covers_shift (ih cp hcp (sys.after 1))
      rw [Nat.add_comm]
      exact this
    · simp at h
  | G φ ih =>
    intro c h sys
    cases φ with
    | state p =>
      simp [ct, Formula.isState] at h
      exact covers_G_state (hrd c h) p sys
    | _ => simp [ct, Formula.isState] at h
  | F φ ih =>
    intro c h sys
    cases φ with
    | state p =>
      simp [ct, Formula.isState] at h
      exact covers_F_state (hrd c h) p sys
    | _ => simp [ct, Formula.isState] at h
  | always φ ih =>
    intro c h sys
    cases φ with
    | state p =>
      simp [ct, Formula.isState] at h
      exact covers_G_state (hrd c h) p sys
    | _ => simp [ct, Formula.isState] at h
  | sEventually φ ih =>
    intro c h sys
    cases φ with
    | state p =>
      simp [ct, Formula.isState] at h
      exact covers_F_state (hrd c h) p sys
    | _ => simp [ct, Formula.isState] at h
  | rangedAlways a b φ ih =>
    intro c h sys
    cases φ with
    | state p =>
      simp [ct, Formula.isState] at h
      subst h
      have := covers_range a b (.state p) (fun sys' => covers_state p sys') sys
      rw [Nat.zero_add] at this
      exact this
    | _ => simp [ct, Formula.isState] at h
  | rangedAlwaysUnbounded a φ ih => intro c h; simp [ct] at h
  | sAlways a b φ ih =>
    intro c h sys
    simp only [ct] at h
    split at h
    · rename_i cp hcp
      simp at h
      subst h
      exact covers_range a b φ (ih cp hcp) sys
    · simp at h
  | seqProp s =>
    intro c h sys
    exact covers_seq s c h sys
  | other sem => intro c h; simp [ct] at h

/-- Bounded model checking with a bound at or above the threshold decides the
property on all infinite paths. -/
theorem ct_exact {rd : Option Nat} (hrd : IsRecurrenceBound S rd)
    {φ : Formula (S × I)} {c B : Nat} (hct : ct rd φ = some c) (hB : c ≤ B)
    (sys : System S I) :
    Refutable sys B φ.holds ↔ HasCounterexample sys φ.holds := by
  constructor
  · exact Refutable.sound
  · rintro ⟨π, hπ, hq⟩
    exact (covers_formula hrd φ c hct sys π hπ hq).mono hB

/-- A property that bounded model checking does not refute at a bound at or
above its threshold holds on every infinite path. -/
theorem ct_proved_sound {rd : Option Nat} (hrd : IsRecurrenceBound S rd)
    {φ : Formula (S × I)} {c B : Nat} (hct : ct rd φ = some c) (hB : c ≤ B)
    (sys : System S I) (hbmc : ¬ Refutable sys B φ.holds) :
    ∀ π, IsPath sys π → φ.holds π := by
  intro π hπ
  apply Classical.byContradiction
  intro hq
  exact hbmc ((ct_exact hrd hct hB sys).2 ⟨π, hπ, hq⟩)

/-! ### The loop over the properties -/

theorem maxCT_ge : ∀ (cts : List (Option Nat)) (acc : Option Nat),
    acc.getD 0 ≤ (maxCT acc cts).getD 0 ∧
    ∀ v, some v ∈ cts → v ≤ (maxCT acc cts).getD 0 := by
  intro cts
  induction cts with
  | nil => intro acc; exact ⟨Nat.le_refl _, fun v hv => by simp at hv⟩
  | cons c cts ih =>
    intro acc
    cases c with
    | none =>
      obtain ⟨h1, h2⟩ := ih acc
      refine ⟨by simpa [maxCT] using h1, fun v hv => ?_⟩
      simp only [List.mem_cons] at hv
      rcases hv with hv | hv
      · simp at hv
      · simpa [maxCT] using h2 v hv
    | some w =>
      obtain ⟨h1, h2⟩ := ih (some (max (acc.getD 0) w))
      refine ⟨?_, fun v hv => ?_⟩
      · simp only [maxCT]
        simp at h1
        omega
      · simp only [List.mem_cons] at hv
        simp only [maxCT]
        rcases hv with hv | hv
        · have : v = w := by simpa using hv
          subst this
          simp at h1
          omega
        · exact h2 v hv

/-- `max_completeness_threshold` is at least every threshold in the list, so
the bound `bmc` runs with reaches the threshold of each property that has
one. -/
theorem ctProves_of_maxCT (rd : Option Nat) (props : List (Formula (S × I)))
    {B : Nat} (hB : maxCT none (props.map (ct rd)) = some B)
    {φ : Formula (S × I)} (hφ : φ ∈ props) {c : Nat} (hc : ct rd φ = some c) :
    ctProves rd B φ := by
  refine ⟨c, hc, ?_⟩
  have := (maxCT_ge (props.map (ct rd)) none).2 c
    (List.mem_map.2 ⟨φ, hφ, hc⟩)
  rw [hB] at this
  simpa using this

/-- The engine: `bmc` ran with bound `B` (in the C++, `max_ct`), did not
refute `φ`, and `φ` passes the test `bound >= property_ct`; then `φ` holds on
every infinite path of the system.  The proof does not use that `B` is the
maximum: that only makes the test succeed for every property that has a
threshold (`ctProves_of_maxCT`). -/
theorem engine_sound (sys : System S I) {bits : Nat}
    (hbits : StateBound S (2 ^ bits)) {B : Nat}
    {φ : Formula (S × I)} (hct : ctProves (recurrenceDiameter bits) B φ)
    (hbmc : ¬ Refutable sys B φ.holds) :
    ∀ π, IsPath sys π → φ.holds π := by
  obtain ⟨c, hc, hcB⟩ := hct
  exact ct_proved_sound (recurrenceDiameter_isBound hbits) hc hcB sys hbmc

end CompletenessThreshold
