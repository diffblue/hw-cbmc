/-
Module: Proof — an UNSAT answer to the query proves the property

`ranking_sound`: if the query of `is_ranking_function` is unsatisfiable for
the choice `none`, or for one of the fairness conditions, then `p` holds
infinitely often along every infinite path that satisfies the invariant
and fairness assumptions.  No initial state is needed: the query has none.

The ranking function `r` is bounded from below (`hlo`); bitvectors are.
-/

import RankingFunction.Impl.Query
import RankingFunction.Proof.Descent

namespace RankingFunction

variable {S : Type}

/-- From some point on, `p` never holds.  The query then constrains every
step from that point on. -/
theorem step_of_unsat {M : System S} {Inv : List (Pred S)} {r : S → Int}
    {p : Pred S} {c : Option (Pred S)} (hunsat : QueryUnsat M Inv r p c)
    {σ : Nat → S} (hpath : IsInfPath M σ) (hinv : ∀ q ∈ Inv, ∀ t, q (σ t))
    {T : Nat} (hnp : ∀ u, T ≤ u → ¬ p (σ u)) :
    ∀ u, T ≤ u → ¬ Violates r c (σ u) (σ (u + 1)) := by
  intro u hu hv
  exact hunsat (σ u) (σ (u + 1)) (σ (u + 2))
    ⟨(hpath u).1, (hpath (u + 1)).1, (hpath u).2, (hpath (u + 1)).2,
     fun q hq => ⟨hinv q hq u, hinv q hq (u + 1)⟩, hv, hnp u hu,
     hnp (u + 1) (by omega)⟩

theorem ranking_sound {M : System S} {Inv Fs : List (Pred S)} {r : S → Int}
    {lo : Int} (hlo : ∀ s, lo ≤ r s) {p : Pred S} {c : Option (Pred S)}
    (hc : c = none ∨ ∃ q ∈ Fs, c = some q)
    (hunsat : QueryUnsat M Inv r p c)
    {σ : Nat → S} (hpath : IsInfPath M σ) (hinv : ∀ q ∈ Inv, ∀ t, q (σ t))
    (hfair : ∀ q ∈ Fs, InfOften q σ) : InfOften p σ := by
  intro T
  apply Classical.byContradiction
  intro hno
  have hstep := step_of_unsat hunsat hpath hinv
    (T := T) (fun u hu hp => hno ⟨u, hu, hp⟩)
  rcases hc with rfl | ⟨q, hq, rfl⟩
  · -- no fairness condition: the ranking function decreases on every step
    have hdec : ∀ u, T ≤ u → r (σ (u + 1)) < r (σ u) :=
      fun u hu => Decidable.byContradiction (hstep u hu)
    exact no_infinite_descent (fun u => r (σ u)) lo (fun u => hlo _) T
      (fun u hu => Int.le_of_lt (hdec u hu))
      (fun u => ⟨u + T, by omega, hdec (u + T) (by omega)⟩)
  · -- fairness condition q: no increase, and a decrease whenever q holds
    exact no_infinite_descent (fun u => r (σ u)) lo (fun u => hlo _) T
      (fun u hu => Int.not_lt.mp (fun h => hstep u hu (Or.inl h)))
      (fun u => by
        obtain ⟨v, hv, hqv⟩ := hfair q hq (u + T)
        exact ⟨v, by omega, Decidable.byContradiction
          (fun h => hstep v (by omega) (Or.inr ⟨hqv, h⟩))⟩)

/-- `AF p`: the C++ also accepts `AF p`, and checks it in the same way. -/
theorem ranking_sound_AF {M : System S} {Inv Fs : List (Pred S)}
    {r : S → Int} {lo : Int} (hlo : ∀ s, lo ≤ r s) {p : Pred S}
    {c : Option (Pred S)} (hc : c = none ∨ ∃ q ∈ Fs, c = some q)
    (hunsat : QueryUnsat M Inv r p c)
    {σ : Nat → S} (hpath : IsInfPath M σ) (hinv : ∀ q ∈ Inv, ∀ t, q (σ t))
    (hfair : ∀ q ∈ Fs, InfOften q σ) : ∃ u, p (σ u) := by
  obtain ⟨u, _, hu⟩ := ranking_sound hlo hc hunsat hpath hinv hfair 0
  exact ⟨u, hu⟩

/-- A ranking function that decreases on every step passes the check with
any fairness condition: adding a fairness assumption loses no proof. -/
theorem queryUnsat_some_of_none {M : System S} {Inv : List (Pred S)}
    {r : S → Int} {p : Pred S} (q : Pred S)
    (h : QueryUnsat M Inv r p none) : QueryUnsat M Inv r p (some q) := by
  intro s₀ s₁ s₂ ⟨h0, h1, h2, h3, h4, hv, h5, h6⟩
  refine h s₀ s₁ s₂ ⟨h0, h1, h2, h3, h4, ?_, h5, h6⟩
  show ¬ r s₁ < r s₀
  rcases hv with hv | ⟨_, hv⟩
  · omega
  · exact hv

end RankingFunction
