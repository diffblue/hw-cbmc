/-
Module: Proof — an UNSAT answer to the query proves the property

`ranking_sound`: if the query of `is_ranking_function` is unsatisfiable for
the fairness conditions `Fs`, then `p` holds infinitely often along every
infinite path that satisfies the invariant and fairness assumptions.  No
initial state is needed: the query has none.

The ranking function `r` is bounded from below (`hlo`); bitvectors are.
-/

import RankingFunction.Impl.Query
import RankingFunction.Proof.Descent

namespace RankingFunction

variable {S : Type}

theorem copyConditions_pos (Fs : List (Pred S)) :
    0 < (copyConditions Fs).length := by
  cases Fs <;> simp [copyConditions]

/-- The conditions of the copies hold infinitely often. -/
theorem infOften_copyConditions {Fs : List (Pred S)} {σ : Nat → S}
    (hfair : ∀ q ∈ Fs, InfOften q σ) :
    ∀ q ∈ copyConditions Fs, InfOften q σ := by
  cases Fs with
  | nil =>
    intro q hq t
    rw [List.mem_singleton.mp hq]
    exact ⟨t, Nat.le_refl _, trivial⟩
  | cons _ _ => exact hfair

/-- The ranking function does not increase on a valid step: all copies can
do this step. -/
theorem not_increasing_of_unsat {M : System S} {Inv Fs : List (Pred S)}
    {r : S → Int} {p : Pred S} (hunsat : QueryUnsat M Inv r p Fs)
    {x : Step S} (hx : x.Valid M Inv p) : r x.s₁ ≤ r x.s₀ :=
  Int.not_lt.mp (fun h => hunsat (fun _ => x) ⟨fun _ _ => hx, Or.inl h⟩)

theorem ranking_sound {M : System S} {Inv Fs : List (Pred S)} {r : S → Int}
    {lo : Int} (hlo : ∀ s, lo ≤ r s) {p : Pred S}
    (hunsat : QueryUnsat M Inv r p Fs)
    {σ : Nat → S} (hpath : IsInfPath M σ) (hinv : ∀ q ∈ Inv, ∀ t, q (σ t))
    (hfair : ∀ q ∈ Fs, InfOften q σ) : InfOften p σ := by
  intro T
  apply Classical.byContradiction
  intro hno
  -- from T on, p never holds, and every step of the path is valid
  have hnp : ∀ u, T ≤ u → ¬ p (σ u) := fun u hu hp => hno ⟨u, hu, hp⟩
  have hvalid : ∀ u, T ≤ u →
      (Step.mk (σ u) (σ (u + 1)) (σ (u + 2))).Valid M Inv p :=
    fun u hu => ⟨(hpath u).1, (hpath (u + 1)).1, (hpath u).2,
      (hpath (u + 1)).2, fun q hq => ⟨hinv q hq u, hinv q hq (u + 1)⟩,
      hnp u hu, hnp (u + 1) (by omega)⟩
  -- the ranking function is eventually constant
  obtain ⟨U, hTU, hconst⟩ := eventually_constant (fun u => r (σ u)) lo
    (fun u => hlo _) T
    (fun u hu => not_increasing_of_unsat hunsat (hvalid u hu))
  -- each condition holds at some point after that; these steps are the
  -- copies of a satisfying assignment
  have hcond := infOften_copyConditions hfair
  have hex : ∀ i : Nat, ∃ u : Nat, U ≤ u ∧
      ∀ q : Pred S, (copyConditions Fs)[i]? = some q → q (σ u) := by
    intro i
    cases hi : (copyConditions Fs)[i]? with
    | none => exact ⟨U, Nat.le_refl _, fun q h => by cases h⟩
    | some q =>
      obtain ⟨u, hu, hq⟩ := hcond q (List.mem_of_getElem? hi) U
      exact ⟨u, hu, fun q' h => by cases h; exact hq⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice hex
  refine hunsat (fun i => ⟨σ (g i), σ (g i + 1), σ (g i + 2)⟩)
    ⟨fun i _ => hvalid (g i) (Nat.le_trans hTU (hg i).1), Or.inr ?_⟩
  intro i q hi
  have h0 := hconst (g 0) (hg 0).1
  have h1 := hconst (g i) (hg i).1
  have h2 := hconst (g i + 1) (Nat.le_succ_of_le (hg i).1)
  dsimp only at h0 h1 h2 ⊢
  exact ⟨by omega, (hg i).2 q hi, by omega⟩

/-- `AF p`: the C++ also accepts `AF p`, and checks it in the same way. -/
theorem ranking_sound_AF {M : System S} {Inv Fs : List (Pred S)}
    {r : S → Int} {lo : Int} (hlo : ∀ s, lo ≤ r s) {p : Pred S}
    (hunsat : QueryUnsat M Inv r p Fs)
    {σ : Nat → S} (hpath : IsInfPath M σ) (hinv : ∀ q ∈ Inv, ∀ t, q (σ t))
    (hfair : ∀ q ∈ Fs, InfOften q σ) : ∃ u, p (σ u) := by
  obtain ⟨u, _, hu⟩ := ranking_sound hlo hunsat hpath hinv hfair 0
  exact ⟨u, hu⟩

/-- A ranking function that passes the check with one of the fairness
conditions passes the check with all of them. -/
theorem queryUnsat_of_mem {M : System S} {Inv Fs : List (Pred S)}
    {r : S → Int} {p : Pred S} {q : Pred S} (hq : q ∈ Fs)
    (h : QueryUnsat M Inv r p [q]) : QueryUnsat M Inv r p Fs := by
  intro x ⟨hvalid, hv⟩
  have hFs : copyConditions Fs = Fs := by
    cases Fs with
    | nil => cases hq
    | cons _ _ => rfl
  rcases hv with hv | hv
  · have := not_increasing_of_unsat h (hvalid 0 (copyConditions_pos Fs))
    omega
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
    rw [hFs] at hvalid hv
    obtain ⟨_, hqi, hd⟩ := hv i q hi
    have hlt : i < Fs.length := (List.getElem?_eq_some_iff.mp hi).1
    refine h (fun _ => x i) ⟨fun _ _ => hvalid i hlt, Or.inr ?_⟩
    intro j q' hj
    have : q' = q := List.mem_singleton.mp (List.mem_of_getElem? hj)
    subst this
    exact ⟨rfl, hqi, hd⟩

/-- A ranking function that decreases on every step passes the check with
any fairness conditions: adding fairness assumptions loses no proof. -/
theorem queryUnsat_of_nil {M : System S} {Inv : List (Pred S)}
    {r : S → Int} {p : Pred S} (Fs : List (Pred S))
    (h : QueryUnsat M Inv r p []) : QueryUnsat M Inv r p Fs := by
  intro x ⟨hvalid, hv⟩
  have h0 := hvalid 0 (copyConditions_pos Fs)
  refine h (fun _ => x 0) ⟨fun _ _ => h0, Or.inr ?_⟩
  intro j q' hj
  have hq' : q' = fun _ => True :=
    List.mem_singleton.mp (List.mem_of_getElem? hj)
  subst hq'
  refine ⟨rfl, trivial, ?_⟩
  show ¬ r (x 0).s₁ < r (x 0).s₀
  rcases hv with hv | hv
  · omega
  · exact (hv 0 _ (List.getElem?_eq_getElem (copyConditions_pos Fs))).2.2

end RankingFunction
