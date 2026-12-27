/-
Module: Proof — the verdict of `do_ranking_function`

`engine_sound`: if `do_ranking_function` reports PROVED for
`always s_eventually p`, then the property holds under the assumptions,
whatever the assumptions that the engine ignores say.
`engine_sound_AF`: the same for `AF p`.
`rankingCheck_inconclusive_iff`: INCONCLUSIVE is reported exactly when the
solver reports SAT for every choice.
-/

import RankingFunction.Impl.Engine
import RankingFunction.Proof.Ranking

namespace RankingFunction

variable {S : Type}

theorem mem_invariants {As : List (Assumption S)} {q : Pred S} :
    q ∈ invariants As → Assumption.invariant q ∈ As := by
  induction As with
  | nil => intro h; cases h
  | cons a As ih =>
    cases a with
    | invariant q' =>
      intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    | fairness _ => intro h; exact List.mem_cons_of_mem _ (ih h)
    | other _ => intro h; exact List.mem_cons_of_mem _ (ih h)

theorem mem_fairnessConditions {As : List (Assumption S)} {q : Pred S} :
    q ∈ fairnessConditions As → Assumption.fairness q ∈ As := by
  induction As with
  | nil => intro h; cases h
  | cons a As ih =>
    cases a with
    | fairness q' =>
      intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    | invariant _ => intro h; exact List.mem_cons_of_mem _ (ih h)
    | other _ => intro h; exact List.mem_cons_of_mem _ (ih h)

theorem mem_choices {Fs : List (Pred S)} {c : Option (Pred S)} :
    c ∈ choices Fs → c = none ∨ ∃ q ∈ Fs, c = some q := by
  cases Fs with
  | nil =>
    intro h
    exact Or.inl (List.mem_singleton.mp h)
  | cons q Fs =>
    intro h
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨q', hq', rfl⟩

theorem rankingCheck_proved {solve : Option (Pred S) → Bool} :
    ∀ {cs : List (Option (Pred S))},
    rankingCheck solve cs = .proved → ∃ c ∈ cs, solve c = true
  | [], h => by simp [rankingCheck] at h
  | c :: cs, h => by
    unfold rankingCheck at h
    cases hc : solve c
    · rw [hc] at h
      obtain ⟨c', hc', h'⟩ := rankingCheck_proved h
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩
    · exact ⟨c, List.mem_cons_self, hc⟩

theorem rankingCheck_inconclusive_iff {solve : Option (Pred S) → Bool} :
    ∀ {cs : List (Option (Pred S))},
    rankingCheck solve cs = .inconclusive ↔ ∀ c ∈ cs, solve c = false
  | [] => by simp [rankingCheck]
  | c :: cs => by
    unfold rankingCheck
    cases hc : solve c
    · simp only [Bool.false_eq_true, ite_false, List.mem_cons,
        forall_eq_or_imp, hc, true_and]
      exact rankingCheck_inconclusive_iff
    · simp [hc]

/-- The paths that count satisfy the invariant and fairness assumptions
that the engine uses. -/
theorem fairPath_used {M : System S} {As : List (Assumption S)}
    {σ : Nat → S} (h : FairPath M As σ) :
    (∀ q ∈ invariants As, ∀ t, q (σ t)) ∧
    (∀ q ∈ fairnessConditions As, InfOften q σ) :=
  ⟨fun _ hq => h.2.2 _ (mem_invariants hq),
   fun _ hq => h.2.2 _ (mem_fairnessConditions hq)⟩

theorem engine_sound {M : System S} {As : List (Assumption S)}
    {r : S → Int} {lo : Int} (hlo : ∀ s, lo ≤ r s) {p : Pred S}
    {solve : Option (Pred S) → Bool}
    (hsolve : SolverSound M (invariants As) r p solve)
    (h : engine As solve = .proved) : HoldsGF M As p := by
  intro σ hσ
  obtain ⟨c, hc, hsc⟩ := rankingCheck_proved h
  obtain ⟨hinv, hfair⟩ := fairPath_used hσ
  exact ranking_sound hlo (mem_choices hc) (hsolve c hsc) hσ.2.1 hinv hfair

theorem engine_sound_AF {M : System S} {As : List (Assumption S)}
    {r : S → Int} {lo : Int} (hlo : ∀ s, lo ≤ r s) {p : Pred S}
    {solve : Option (Pred S) → Bool}
    (hsolve : SolverSound M (invariants As) r p solve)
    (h : engine As solve = .proved) : HoldsAF M As p := by
  intro σ hσ
  obtain ⟨u, _, hu⟩ := engine_sound hlo hsolve h σ hσ 0
  exact ⟨u, hu⟩

end RankingFunction
