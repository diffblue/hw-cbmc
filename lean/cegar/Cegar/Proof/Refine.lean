/-
Module: Proof — refinement grows the visible latches, terminates, and
stops only once the visible latches are closed under dependency
-/

import Cegar.Spec.Queries
import Cegar.Impl.Refine

namespace Cegar

variable {L : Type} [DecidableEq L]

theorem refine_none_closed {deps : L → List L} {V : List L}
    (h : refine deps V = none) : ∀ l ∈ V, ∀ l' ∈ deps l, l' ∈ V := by
  intro l hl l' hl'
  apply Classical.byContradiction
  intro hn
  have hmem : l' ∈ newLatches deps V := by
    simp only [newLatches, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
    exact ⟨⟨l, hl, hl'⟩, hn⟩
  cases hnew : newLatches deps V with
  | nil => rw [hnew] at hmem; simp at hmem
  | cons x xs => simp [refine, hnew] at h

theorem refine_some {deps : L → List L} {V V' : List L}
    (h : refine deps V = some V') :
    (∀ l ∈ V, l ∈ V') ∧ (∀ l ∈ V', l ∈ V ∨ ∃ l0 ∈ V, l ∈ deps l0) ∧
    ∃ l ∈ V', l ∉ V := by
  have hsub : ∀ x ∈ newLatches deps V, x ∉ V ∧ ∃ l0 ∈ V, x ∈ deps l0 := by
    intro x hx
    simp only [newLatches, List.mem_filter, List.mem_flatMap,
      decide_eq_true_eq] at hx
    exact ⟨hx.2, hx.1⟩
  cases hnew : newLatches deps V with
  | nil => simp [refine, hnew] at h
  | cons x xs =>
    simp only [refine, hnew, Option.some.injEq] at h
    subst h
    rw [hnew] at hsub
    refine ⟨fun l hl => List.mem_append_left _ hl, ?_, ?_⟩
    · intro l hl
      rcases List.mem_append.mp hl with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (hsub l h1).2
    · exact ⟨x, List.mem_append_right _ (List.mem_cons_self ..),
        (hsub x (List.mem_cons_self ..)).1⟩

omit [DecidableEq L] in
theorem filter_length_le (U : List L) (p q : L → Bool)
    (h : ∀ x ∈ U, q x = true → p x = true) :
    (U.filter q).length ≤ (U.filter p).length := by
  induction U with
  | nil => simp
  | cons x U ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    cases hq : q x <;> cases hp : p x <;>
      simp_all <;> omega

omit [DecidableEq L] in
theorem filter_length_lt (U : List L) (p q : L → Bool)
    (h : ∀ x ∈ U, q x = true → p x = true)
    (hx : ∃ x ∈ U, p x = true ∧ q x = false) :
    (U.filter q).length < (U.filter p).length := by
  induction U with
  | nil => obtain ⟨x, hx, _⟩ := hx; simp at hx
  | cons y U ih =>
    have hle := filter_length_le U p q
      (fun z hz => h z (List.mem_cons_of_mem _ hz))
    obtain ⟨x, hxU, hpx, hqx⟩ := hx
    rcases List.mem_cons.mp hxU with rfl | hxU'
    · simp [hpx, hqx]
      omega
    · have ih' := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
        ⟨x, hxU', hpx, hqx⟩
      have hy := h y (List.mem_cons_self ..)
      cases hq : q y <;> cases hp : p y <;>
        simp_all <;> omega

/-- Termination: when the next-state functions of the visible latches
read only latches in the finite list `U`, refinement decreases the number
of latches in `U` that are not visible. -/
theorem refine_decreases {deps : L → List L} {V V' : List L} (U : List L)
    (hU : ∀ l ∈ V, ∀ l' ∈ deps l, l' ∈ U) (h : refine deps V = some V') :
    (U.filter (fun l => decide (l ∉ V'))).length <
      (U.filter (fun l => decide (l ∉ V))).length := by
  obtain ⟨hgrow, hfrom, x, hx, hxV⟩ := refine_some h
  apply filter_length_lt
  · intro y _ hy
    simp only [decide_eq_true_eq] at hy ⊢
    exact fun hyV => hy (hgrow y hyV)
  · refine ⟨x, ?_, by simpa using hxV, by simpa using hx⟩
    rcases hfrom x hx with h1 | ⟨l0, hl0, hdep⟩
    · exact absurd h1 hxV
    · exact hU l0 hl0 x hdep

/-- When refinement stops, the visible latches are closed. -/
theorem closed_of_refine_none {deps : L → List L} {supp V : List L}
    (hsupp : ∀ l ∈ supp, l ∈ V) (h : refine deps V = none) :
    Closed (fun l l' => l' ∈ deps l) (fun l => l ∈ supp) (fun l => l ∈ V) :=
  ⟨hsupp, fun l l' hl hdep => refine_none_closed h l hl l' hdep⟩

end Cegar
