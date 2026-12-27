/-
Module: Proofs — acceptance cleanup

`cleanAcc_spec`: `cleanAcc` keeps the language and well-formedness, keeps
transition-based acceptance, and keeps a single acceptance set single.
Along a run the (checked) component numbers never increase, so they settle
(`settle`); from then on every edge is internal to one component.  An
accepting run of either automaton forces that component to be flagged
accepting, and there the new marks are the kept old ones; a dropped set is
on every such edge or implied by a kept set (`core`).
-/

import Ltl2tgba.Impl.Acc
import Ltl2tgba.Proof.Bisim

namespace Ltl2tgba
namespace Acc

/-- A non-increasing sequence of numbers is eventually constant. -/
theorem settle (f : Nat → Nat) (hf : ∀ i, f (i + 1) ≤ f i) :
    ∃ N, ∀ i, N ≤ i → f i = f N := by
  have mono : ∀ a b, a ≤ b → f b ≤ f a := by
    intro a b hab
    induction b with
    | zero => rw [Nat.le_zero.mp hab]; exact Nat.le_refl _
    | succ b ih =>
        rcases Nat.lt_or_ge a (b + 1) with h | h
        · exact Nat.le_trans (hf b) (ih (by omega))
        · rw [show a = b + 1 by omega]; exact Nat.le_refl _
  have key : ∀ v n, f n = v → ∃ N, ∀ i, N ≤ i → f i = f N := by
    intro v
    induction v using Nat.strongRecOn with
    | _ v ih =>
        intro n hn
        by_cases hall : ∀ i, n ≤ i → f i = f n
        · exact ⟨n, hall⟩
        · have : ∃ i, n ≤ i ∧ f i ≠ f n :=
            Classical.byContradiction fun hne => hall fun i hi =>
              Classical.byContradiction fun h => hne ⟨i, hi, h⟩
          obtain ⟨i, hi, hne⟩ := this
          have hlt : f i < v := by have := mono n i hi; omega
          exact ih (f i) hlt i rfl
  exact key _ 0 rfl

/-- What `check` guarantees. -/
structure Checked (A : GAut) (C : Array Nat) (F : Array (Option Nat)) (K : List Nat) : Prop where
  trans : A.stateBased = false
  kLt : ∀ k, k ∈ K → k < A.numSets
  kLen : K.length ≤ A.numSets
  kNe : A.numSets = 0 ∨ K ≠ []
  edges : ∀ q e, q < A.numStates → e ∈ A.out q → cls C e.dst ≤ cls C q ∧
    ∀ j, F.getD (cls C q) none = some j → j < A.numSets ∧ (internal C q e = true → j ∉ e.marks)
  cover : ∀ j, j < A.numSets → j ∈ K ∨ everywhere (accMarks A C F) j = true ∨
    ∃ k, k ∈ K ∧ implies (accMarks A C F) k j = true

theorem check_spec (A : GAut) (C : Array Nat) (F : Array (Option Nat)) (K : List Nat)
    (h : check A C F K = true) : Checked A C F K := by
  unfold check at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hsb, hk⟩, hlen⟩, hne⟩, hed⟩, hcov⟩ := h
  refine ⟨hsb, hk, hlen, ?_, ?_, ?_⟩
  · rcases hne with h | h
    · exact Or.inl h
    · right; intro hK; rw [hK] at h; simp at h
  · intro q e hq he
    have h1 := hed q hq e he
    refine ⟨h1.1, fun j hj => ?_⟩
    have h2 := h1.2
    rw [hj] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h2
    refine ⟨h2.1, fun hi hm => ?_⟩
    rcases h2.2 with h3 | h3
    · rw [hi] at h3; cases h3
    · have : e.marks.contains j = true := by simpa using hm
      rw [this] at h3; cases h3
  · intro j hj
    rcases hcov j hj with (h1 | h1) | ⟨k, hk, h1⟩
    · exact Or.inl (by simpa using h1)
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨k, hk, h1⟩)

theorem relabel_out (T : Array (List Nat)) (A : GAut) (C : Array Nat) (F : Array (Option Nat))
    (K : List Nat) (q : Nat) :
    (relabel T A C F K).out q = (A.out q).map fun e => { e with marks := newMarks T C F K q e } := by
  unfold relabel GAut.out
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  by_cases hq : q < A.numStates
  · simp [hq]
  · have : A.edges[q]? = none := Array.getElem?_eq_none (by unfold GAut.numStates at hq; omega)
    simp [hq, this]

theorem relabel_numStates (T : Array (List Nat)) (A : GAut) (C : Array Nat)
    (F : Array (Option Nat)) (K : List Nat) : (relabel T A C F K).numStates = A.numStates := by
  simp [relabel, GAut.numStates]

theorem newMarks_lt {T : Array (List Nat)} {C : Array Nat} {F : Array (Option Nat)} {K : List Nat}
    {q : Nat} {e : IEdge} {t : Nat} (h : t ∈ newMarks T C F K q e) : t < K.length := by
  unfold newMarks innerMarks at h
  split at h
  · split at h
    · exact List.mem_range.mp (List.mem_filter.mp h).1
    · cases h
  · exact of_decide_eq_true (List.mem_filter.mp h).2

theorem relabel_wf (T : Array (List Nat)) (A : GAut) (hwf : A.WF) (C : Array Nat)
    (F : Array (Option Nat)) (K : List Nat) (hc : Checked A C F K) : (relabel T A C F K).WF := by
  refine ⟨?_, ?_, fun q e he => ?_, fun q m hm => ?_, fun _ q => hwf.trans hc.trans q⟩
  · rw [relabel_numStates]; exact hwf.start
  · rw [relabel_numStates]; exact hwf.marksSize
  · rw [relabel_out] at he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    refine ⟨?_, fun m hm => newMarks_lt hm, fun hb => absurd hb (by simp [relabel, hc.trans])⟩
    rw [relabel_numStates]; exact (hwf.edges q e0 he0).1
  · have : (relabel T A C F K).marksOf q = A.marksOf q := rfl
    rw [this, hwf.trans hc.trans q] at hm
    cases hm

theorem mem_accMarks {A : GAut} {C : Array Nat} {F : Array (Option Nat)} {q : Nat} {e : IEdge}
    (hq : q < A.numStates) (he : e ∈ A.out q) (hi : internal C q e = true)
    (ha : accOf F C q = true) : e.marks ∈ accMarks A C F := by
  unfold accMarks
  exact List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq,
    List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [hi, ha]⟩, rfl⟩⟩

theorem of_everywhere {L : List (List Nat)} {j : Nat} (h : everywhere L j = true) {ms : List Nat}
    (hm : ms ∈ L) : j ∈ ms := by
  have := List.all_eq_true.mp h ms hm
  simpa using this

theorem of_implies {L : List (List Nat)} {k j : Nat} (h : implies L k j = true) {ms : List Nat}
    (hm : ms ∈ L) (hk : k ∈ ms) : j ∈ ms := by
  have := List.all_eq_true.mp h ms hm
  have hk' : ms.contains k = true := by simpa using hk
  simp only [hk', Bool.not_true, Bool.false_or] at this
  simpa using this

/-- The heart of the proof: on a run of `A`, the old marks satisfy the old
acceptance condition exactly when the new marks satisfy the new one. -/
theorem core (T : Array (List Nat)) (A : GAut) (hwf : A.WF) (C : Array Nat)
    (F : Array (Option Nat)) (K : List Nat) (hc : Checked A C F K) (w : IWord)
    (q : Nat → Nat) (E : Nat → IEdge) (hr : A.IsRun w q E) :
    (∀ j, j < A.numSets → InfinitelyOften (fun i => j ∈ (E i).marks)) ↔
      (∀ t, t < K.length → InfinitelyOften (fun i => t ∈ newMarks T C F K (q i) (E i))) := by
  have hlt := Bisim.lt_of_run A hwf hr
  obtain ⟨N, hN⟩ := settle (fun i => cls C (q i)) (fun i => by
    have := (hc.edges (q i) (E i) (hlt i) (hr.2 i).1).1
    rw [(hr.2 i).2.1] at this; exact this)
  have hint : ∀ i, N ≤ i → internal C (q i) (E i) = true := by
    intro i hi
    unfold internal
    rw [(hr.2 i).2.1, hN (i + 1) (by omega), hN i hi]
    exact beq_self_eq_true _
  have hacc : ∀ i, N ≤ i → accOf F C (q i) = accOf F C (q N) := by
    intro i hi; unfold accOf; rw [hN i hi]
  have hnew : ∀ i t, N ≤ i → (t ∈ newMarks T C F K (q i) (E i) ↔
      accOf F C (q N) = true ∧ t < K.length ∧ K.getD t 0 ∈ (E i).marks) := by
    intro i t hi
    unfold newMarks innerMarks
    rw [hint i hi, hacc i hi]
    simp only [ite_true]
    split
    · rename_i ha
      simp only [List.mem_filter, List.mem_range, ha, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa using h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa using h2⟩
    · rename_i ha
      simp only [List.not_mem_nil, false_iff, not_and]
      intro h; exact absurd h ha
  have hget : ∀ t, t < K.length → K.getD t 0 ∈ K := by
    intro t ht
    rw [← List.getElem_eq_getD (h := ht) 0]
    exact List.getElem_mem ht
  constructor
  · intro hA t ht n
    have hacN : accOf F C (q N) = true := by
      unfold accOf
      cases hF : F.getD (cls C (q N)) none with
      | none => rfl
      | some j =>
          exfalso
          obtain ⟨hj, _⟩ := (hc.edges (q N) (E N) (hlt N) (hr.2 N).1).2 j hF
          obtain ⟨m, hm, hjm⟩ := hA j hj N
          have hFm : F.getD (cls C (q m)) none = some j := by rw [hN m hm]; exact hF
          exact (hc.edges (q m) (E m) (hlt m) (hr.2 m).1).2 j hFm |>.2 (hint m hm) hjm
    obtain ⟨m, hm, hkm⟩ := hA (K.getD t 0) (hc.kLt _ (hget t ht)) (max n N)
    exact ⟨m, by omega, (hnew m t (by omega)).mpr ⟨hacN, ht, hkm⟩⟩
  · intro hB j hj n
    have hK : 0 < K.length := by
      rcases hc.kNe with h | h
      · omega
      · exact List.length_pos_iff.mpr h
    have hacN : accOf F C (q N) = true := by
      obtain ⟨m, hm, h⟩ := hB 0 hK N
      exact ((hnew m 0 hm).mp h).1
    have hmem : ∀ i, N ≤ i → (E i).marks ∈ accMarks A C F := fun i hi =>
      mem_accMarks (hlt i) (hr.2 i).1 (hint i hi) ((hacc i hi).trans hacN)
    have hkInf : ∀ k, k ∈ K → ∀ n, ∃ m, n ≤ m ∧ N ≤ m ∧ k ∈ (E m).marks := by
      intro k hk n
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hk
      obtain ⟨m, hm, h⟩ := hB t ht (max n N)
      have := ((hnew m t (by omega)).mp h).2.2
      rw [← List.getElem_eq_getD (h := ht) 0] at this
      exact ⟨m, by omega, by omega, this⟩
    rcases hc.cover j hj with h | h | ⟨k, hk, h⟩
    · obtain ⟨m, hm, _, h⟩ := hkInf j h n
      exact ⟨m, hm, h⟩
    · exact ⟨max n N, by omega, of_everywhere h (hmem _ (by omega))⟩
    · obtain ⟨m, hm, hNm, hkm⟩ := hkInf k hk n
      exact ⟨m, hm, of_implies h (hmem m hNm) hkm⟩

/-- Acceptance of an automaton without state marks only reads edge marks. -/
theorem acceptingRun_iff (A : GAut) (h : ∀ q, A.marksOf q = []) (q : Nat → Nat) (e : Nat → IEdge) :
    A.AcceptingRun q e ↔ ∀ j, j < A.numSets → InfinitelyOften (fun i => j ∈ (e i).marks) := by
  unfold GAut.AcceptingRun InfinitelyOften
  simp only [h, List.not_mem_nil, or_false]

theorem relabel_accepts (T : Array (List Nat)) (A : GAut) (hwf : A.WF) (C : Array Nat)
    (F : Array (Option Nat)) (K : List Nat) (hc : Checked A C F K) (w : IWord) :
    (relabel T A C F K).Accepts w ↔ A.Accepts w := by
  classical
  have hA := hwf.trans hc.trans
  have hB : ∀ q, (relabel T A C F K).marksOf q = [] := hA
  constructor
  · rintro ⟨q, e', ⟨h0, hr⟩, hacc⟩
    have hex : ∀ i, ∃ e, e ∈ A.out (q i) ∧
        { e with marks := newMarks T C F K (q i) e } = e' i := by
      intro i
      have := (hr i).1
      rw [relabel_out] at this
      exact List.mem_map.mp this
    let E : Nat → IEdge := fun i => Classical.choose (hex i)
    have hE : ∀ i, _ := fun i => Classical.choose_spec (hex i)
    have hrun : A.IsRun w q E := ⟨h0, fun i => ⟨(hE i).1,
      by have := (hr i).2.1; rw [← (hE i).2] at this; exact this,
      by have := (hr i).2.2; rw [← (hE i).2] at this; exact this⟩⟩
    refine ⟨q, E, hrun, (acceptingRun_iff A hA q E).mpr ((core T A hwf C F K hc w q E hrun).mpr ?_)⟩
    intro t ht
    have := (acceptingRun_iff _ hB q e').mp hacc t ht
    intro n
    obtain ⟨m, hm, h⟩ := this n
    rw [← (hE m).2] at h
    exact ⟨m, hm, h⟩
  · rintro ⟨q, e, hrun, hacc⟩
    have h := (core T A hwf C F K hc w q e hrun).mp ((acceptingRun_iff A hA q e).mp hacc)
    refine ⟨q, fun i => { e i with marks := newMarks T C F K (q i) (e i) },
      ⟨hrun.1, fun i => ⟨?_, (hrun.2 i).2.1, (hrun.2 i).2.2⟩⟩,
      (acceptingRun_iff _ hB _ _).mpr fun t ht => h t ht⟩
    rw [relabel_out]; exact List.mem_map_of_mem (hrun.2 i).1

end Acc

theorem cleanAcc_spec (A : GAut) (hwf : A.WF) :
    (∀ w, (cleanAcc A).Accepts w ↔ A.Accepts w) ∧ (cleanAcc A).WF ∧
      (A.numSets = 1 → (cleanAcc A).numSets = 1) ∧ (cleanAcc A).stateBased = A.stateBased := by
  unfold cleanAcc
  simp only
  split
  · rename_i h
    have hc := Acc.check_spec _ _ _ _ h
    refine ⟨fun w => (mergeParallel_accepts _ w).trans (Acc.relabel_accepts _ A hwf _ _ _ hc w),
      mergeParallel_wf _ (Acc.relabel_wf _ A hwf _ _ _ hc), fun h1 => ?_, rfl⟩
    show (Acc.keep A _).length = 1
    have hl := hc.kLen
    rcases hc.kNe with h0 | h0
    · omega
    · have := List.length_pos_iff.mpr h0; omega
  · exact ⟨fun _ => Iff.rfl, hwf, id, rfl⟩

end Ltl2tgba
