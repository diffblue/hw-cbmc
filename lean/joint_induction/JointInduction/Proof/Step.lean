/-
Module: Proof — `induction_step` returns a jointly inductive set

What the loop establishes, whatever the decision procedure does (as long as
it answers according to its specification):

* the properties marked `proved` all come from the cluster, and the step
  query is unsatisfiable for exactly that set (`inductionStep_unsat`);
* every property of the cluster is marked `proved` or `inconclusive`
  (`inductionStep_partition`).

Neither statement depends on which properties the loop drops: the model of
`solver.get(handles[i]).is_false()` is an arbitrary function.

Termination is not a theorem here: Lean accepted `inductionStep` as a total
function.  `dropped_ne_nil` shows that the `dropped == 0` branch of the C++
is not taken when every property that is violated in timeframe `k` of the
witness has a handle that reads false; the branch is there for a decision
procedure that does not give these values.
-/

import JointInduction.Impl.Step

namespace JointInduction

variable {S ι : Type} {M : System S} {inv : ι → Pred S}
  {As : List (Pred S)} {k : Nat}

/-- Every property of the cluster is either dropped or remains. -/
theorem mem_dropped_or_remaining (handleFalse : ι → Bool) (cluster : List ι)
    (i : ι) :
    i ∈ cluster ↔
      i ∈ remaining handleFalse cluster ∨ i ∈ dropped handleFalse cluster := by
  simp only [remaining, dropped, List.mem_filter]
  constructor
  · intro h
    cases hv : handleFalse i
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩
  · intro h
    cases h with
    | inl h => exact h.1
    | inr h => exact h.1

/-- A witness of the step formula violates some property of the cluster in
timeframe `k`.  If the handles of the violated properties read false, then
`dropped == 0` is not taken. -/
theorem dropped_ne_nil {σ : Nat → S} {cluster : List ι} {handleFalse : ι → Bool}
    (h : StepCex M inv As k cluster σ)
    (hget : ∀ i ∈ cluster, ¬ inv i (σ k) → handleFalse i = true) :
    dropped handleFalse cluster ≠ [] := by
  obtain ⟨_, _, _, i, hi, hv⟩ := h
  intro hnil
  have : i ∈ dropped handleFalse cluster := by
    simp [dropped, hi, hget i hi hv]
  rw [hnil] at this
  cases this

theorem dite_pos' {c : Prop} [Decidable c] {α : Sort _} {t : c → α}
    {e : ¬c → α} (h : c) : dite c t e = t h := by
  simp [h]

theorem dite_neg' {c : Prop} [Decidable c] {α : Sort _} {t : c → α}
    {e : ¬c → α} (h : ¬c) : dite c t e = e h := by
  simp [h]

/-- The two facts about the result, proved together by induction on the
length of the cluster. -/
theorem inductionStep_spec (O : Oracle M inv As k) :
    ∀ (n : Nat) (cluster : List ι), cluster.length = n →
      (∀ i ∈ (inductionStep O cluster).1, i ∈ cluster) ∧
      StepUnsat M inv As k (inductionStep O cluster).1 ∧
      (∀ i, i ∈ cluster ↔
        i ∈ (inductionStep O cluster).1 ∨ i ∈ (inductionStep O cluster).2) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro cluster hlen
    rw [inductionStep.eq_def]
    by_cases hc : cluster = []
    · subst hc
      simp only [ite_true]
      refine ⟨fun i hi => hi, ?_, fun i => ?_⟩
      · rintro ⟨σ, _, _, _, i, hi, _⟩
        cases hi
      · simp
    · simp only [hc, ite_false]
      cases hO : O cluster with
      | unsat h =>
        simp only
        exact ⟨fun i hi => hi, h, fun i => by simp⟩
      | sat σ h handleFalse =>
        simp only
        by_cases hd : dropped handleFalse cluster = []
        · rw [dite_pos' hd]
          refine ⟨fun i hi => (by cases hi), ?_, fun i => ?_⟩
          · rintro ⟨σ', _, _, _, i, hi, _⟩
            cases hi
          · simp
        · rw [dite_neg' hd]
          have hlt := remaining_length_lt hd
          obtain ⟨h1, h2, h3⟩ :=
            ih _ (hlen ▸ hlt) (remaining handleFalse cluster) rfl
          refine ⟨fun i hi => ?_, h2, fun i => ?_⟩
          · exact ((mem_dropped_or_remaining handleFalse cluster i).mpr
              (Or.inl (h1 i hi)))
          · rw [mem_dropped_or_remaining handleFalse cluster i]
            have := h3 i
            simp only [List.mem_append]
            constructor
            · rintro (h | h)
              · rcases this.mp h with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
              · exact Or.inr (Or.inl h)
            · rintro (h | h | h)
              · exact Or.inl (this.mpr (Or.inl h))
              · exact Or.inr h
              · exact Or.inl (this.mpr (Or.inr h))

theorem inductionStep_subset (O : Oracle M inv As k) (cluster : List ι) :
    ∀ i ∈ (inductionStep O cluster).1, i ∈ cluster :=
  (inductionStep_spec O _ cluster rfl).1

/-- The step query is unsatisfiable for the properties marked `proved`. -/
theorem inductionStep_unsat (O : Oracle M inv As k) (cluster : List ι) :
    StepUnsat M inv As k (inductionStep O cluster).1 :=
  (inductionStep_spec O _ cluster rfl).2.1

/-- Every property of the cluster is marked `proved` or `inconclusive`. -/
theorem inductionStep_partition (O : Oracle M inv As k) (cluster : List ι)
    (i : ι) :
    i ∈ cluster ↔
      i ∈ (inductionStep O cluster).1 ∨ i ∈ (inductionStep O cluster).2 :=
  (inductionStep_spec O _ cluster rfl).2.2 i

end JointInduction
