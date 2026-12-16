/-
Module: Proof — the incremental step is the non-incremental step

* `incCex_iff`: for a cluster inside the original one, the incremental
  query is satisfiable exactly when the non-incremental query is.
* `Oracle.ofInc` turns the incremental solver into an `Oracle` for
  `inductionStep`.  It is only defined by the solver on subsets of `S0`;
  `inductionStep_congr` shows that the loop asks about subsets of `S0`
  only, so the result does not depend on what `ofInc` does elsewhere.
* `incremental_step_sound`: the headline theorem for the incremental
  engine.
-/

import JointInduction.Impl.Incremental
import JointInduction.Proof.Soundness

namespace JointInduction

attribute [local instance] Classical.propDecidable

variable {S ι : Type} {M : System S} {inv : ι → Pred S}
  {As : List (Pred S)} {k : Nat}

theorem stepCex_to_incCex {S0 cluster : List ι} {σ : Nat → S}
    (h : StepCex M inv As k cluster σ) :
    ∃ γ, IncCex M inv As k S0 cluster γ σ := by
  obtain ⟨hp, ha, hs, hv⟩ := h
  exact ⟨fun i => i ∈ cluster, hp, ha,
    fun i _ hg j hj => hs j hj i hg, fun i hi => hi, hv⟩

theorem incCex_to_stepCex {S0 cluster : List ι} {γ : ι → Prop}
    {σ : Nat → S} (hsub : ∀ i ∈ cluster, i ∈ S0)
    (h : IncCex M inv As k S0 cluster γ σ) : StepCex M inv As k cluster σ := by
  obtain ⟨hp, ha, hs, hg, hv⟩ := h
  exact ⟨hp, ha, fun j hj i hi => hs i (hsub i hi) (hg i hi) j hj, hv⟩

/-- The incremental query for a cluster inside `S0` is satisfiable iff the
query of the non-incremental engine is. -/
theorem incCex_iff {S0 cluster : List ι} (hsub : ∀ i ∈ cluster, i ∈ S0) :
    (∃ γ σ, IncCex M inv As k S0 cluster γ σ) ↔
      ∃ σ, StepCex M inv As k cluster σ := by
  constructor
  · rintro ⟨γ, σ, h⟩
    exact ⟨σ, incCex_to_stepCex hsub h⟩
  · rintro ⟨σ, h⟩
    obtain ⟨γ, hγ⟩ := stepCex_to_incCex (S0 := S0) h
    exact ⟨γ, σ, hγ⟩

/-- An answer for any cluster, used outside the domain of the solver. -/
noncomputable def stepAnswer (M : System S) (inv : ι → Pred S)
    (As : List (Pred S)) (k : Nat) (cluster : List ι) :
    StepResult M inv As k cluster :=
  if h : ∃ σ, StepCex M inv As k cluster σ then
    .sat h.choose h.choose_spec (fun i => decide (¬ inv i (h.choose k)))
  else
    .unsat h

/-- The incremental solver as an oracle for `inductionStep`. -/
noncomputable def Oracle.ofInc {S0 : List ι}
    (O : IncOracle M inv As k S0) : Oracle M inv As k :=
  fun cluster =>
    if hsub : ∀ i ∈ cluster, i ∈ S0 then
      match O cluster hsub with
      | .unsat h => .unsat (fun hc => h ((incCex_iff hsub).mpr hc))
      | .sat _ σ h handleFalse =>
        .sat σ (incCex_to_stepCex hsub h) handleFalse
    else
      stepAnswer M inv As k cluster

theorem remaining_subset (handleFalse : ι → Bool) (cluster : List ι) :
    ∀ i ∈ remaining handleFalse cluster, i ∈ cluster := by
  intro i hi
  exact ((mem_dropped_or_remaining handleFalse cluster i).mpr (Or.inl hi))

/-- The loop only depends on the oracle's answers for sub-clusters of its
argument. -/
theorem inductionStep_congr (O O' : Oracle M inv As k) :
    ∀ (n : Nat) (cluster : List ι), cluster.length = n →
      (∀ c, (∀ i ∈ c, i ∈ cluster) → O c = O' c) →
      inductionStep O cluster = inductionStep O' cluster := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro cluster hlen hagree
    have hO : O cluster = O' cluster := hagree cluster (fun i hi => hi)
    rw [inductionStep.eq_def, inductionStep.eq_def]
    by_cases hc : cluster = []
    · simp only [hc, ite_true]
    · simp only [hc, ite_false]
      rw [hO]
      cases hO' : O' cluster with
      | unsat h => rfl
      | sat σ h handleFalse =>
        simp only
        by_cases hd : dropped handleFalse cluster = []
        · rw [dite_pos' hd, dite_pos' hd]
        · rw [dite_neg' hd, dite_neg' hd]
          have hlt := remaining_length_lt hd
          have := ih _ (hlen ▸ hlt) (remaining handleFalse cluster) rfl
            (fun c hc' => hagree c
              (fun i hi => remaining_subset handleFalse cluster i (hc' i hi)))
          simp only [this]

/-- The result of the loop does not depend on how `ofInc` answers outside
the solver's domain: the loop never asks there. -/
theorem inductionStep_ofInc_eq {S0 : List ι} (O : IncOracle M inv As k S0)
    (O' : Oracle M inv As k)
    (h : ∀ c, (∀ i ∈ c, i ∈ S0) → O' c = Oracle.ofInc O c) :
    inductionStep O' S0 = inductionStep (Oracle.ofInc O) S0 :=
  inductionStep_congr O' (Oracle.ofInc O) _ S0 rfl h

/-- Soundness of the incremental step: every property marked `proved`
holds, whatever the solver answers, provided it answers according to its
specification for the clusters the loop asks about. -/
theorem incremental_step_sound
    (M : System S) (inv : ι → Pred S) (userAs Qs : List (Pred S)) (k : Nat)
    (cluster : List ι)
    (hbase : ∀ i ∈ cluster, BaseHolds M userAs k (inv i))
    (hQ : ∀ q ∈ Qs, Holds M userAs q)
    (O : IncOracle M inv (userAs ++ Qs) k cluster) :
    ∀ i ∈ (inductionStep (Oracle.ofInc O) cluster).1,
      Holds M userAs (inv i) :=
  induction_step_sound M inv userAs Qs k cluster hbase hQ (Oracle.ofInc O)

end JointInduction
