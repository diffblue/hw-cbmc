/-
Module: Proofs — removing useless states

`prune_spec`: `prune` keeps the language and well-formedness.  Every state
of an accepting run stays in every refinement of the candidate set
(`refine_run`), so restricting edges to the final set keeps all accepting
runs; restricting edges never adds one.
-/

import Ltl2tgba.Impl.Prune
import Ltl2tgba.Proof.Degen

namespace Ltl2tgba
namespace Prune

theorem mem_map_range (n : Nat) (f : Nat → Bool) (q : Nat) :
    mem ((List.range n).toArray.map f) q = (decide (q < n) && f q) := by
  unfold mem
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  by_cases hq : q < n
  · simp [hq]
  · simp [hq]

theorem closedCheck_spec (A : GAut) (K B R : Array Bool) (hB : B.size = A.numStates)
    (h : closedCheck A K B R = true) :
    (∀ q, mem B q = true → mem R q = true) ∧
    (∀ q e, mem K q = true → e ∈ A.out q → mem K e.dst = true → mem R e.dst = true →
      mem R q = true) := by
  unfold closedCheck at h
  have hall := List.all_eq_true.mp h
  refine ⟨fun q hq => ?_, fun q e hk he hkd hrd => ?_⟩
  · have hlt : q < A.numStates := by
      unfold mem at hq
      rw [Array.getD_eq_getD_getElem?] at hq
      by_cases hn : q < A.numStates
      · exact hn
      · rw [Array.getElem?_eq_none (by omega)] at hq
        simp at hq
    have := hall q (List.mem_range.mpr hlt)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this.1 with h1 | h1
    · rw [hq] at h1; cases h1
    · exact h1
  · have hlt := A.lt_of_mem_out he
    have := hall q (List.mem_range.mpr hlt)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at this
    rcases this.2 with (h1 | h1) | h1
    · rw [hk] at h1; cases h1
    · have : (A.out q).any (fun e => mem K e.dst && mem R e.dst) = true :=
        List.any_eq_true.mpr ⟨e, he, by simp [hkd, hrd]⟩
      rw [this] at h1; cases h1
    · exact h1

/-- The states of a run that stays in `K` are reached by `reach` when the
edge condition holds infinitely often along the run. -/
theorem reach_run (A : GAut) (hwf : A.WF) (K : Array Bool) (pr : Array (List Nat))
    (p : Nat → IEdge → Bool) (w : IWord) (q : Nat → Nat) (e : Nat → IEdge)
    (hrun : A.IsRun w q e) (hK : ∀ i, mem K (q i) = true)
    (hp : ∀ i, ∃ m, i ≤ m ∧ p (q m) (e m) = true) :
    ∀ i, mem (reach A K pr p) (q i) = true := by
  intro i
  unfold reach
  simp only
  split
  · rename_i hc
    have hBsize : (base A K p).size = A.numStates := by simp [base]
    obtain ⟨hbase, hclosed⟩ := closedCheck_spec A K _ _ hBsize hc
    obtain ⟨m, hm, hpm⟩ := hp i
    have hlt : ∀ t, q t < A.numStates := by
      intro t
      cases t with
      | zero => rw [hrun.1]; exact hwf.start
      | succ t => rw [← (hrun.2 t).2.1]; exact (hwf.edges _ _ (hrun.2 t).1).1
    have hbm : mem (base A K p) (q m) = true := by
      unfold base
      rw [mem_map_range]
      simp only [hlt m, decide_true, Bool.true_and, hK m]
      refine List.any_eq_true.mpr ⟨e m, (hrun.2 m).1, ?_⟩
      rw [(hrun.2 m).2.1, hK (m + 1), hpm]; rfl
    have key : ∀ d, mem (search K pr (A.numStates * (A.numStates + 1) + 1)
        ((List.range A.numStates).filter (mem (base A K p))) (base A K p)) (q (m - d)) = true := by
      intro d
      induction d with
      | zero => exact hbase _ hbm
      | succ d ih =>
          by_cases hd : m - (d + 1) = m - d
          · rw [hd]; exact ih
          · have he : m - d = m - (d + 1) + 1 := by omega
            refine hclosed (q (m - (d + 1))) (e (m - (d + 1))) (hK _) (hrun.2 _).1 ?_ ?_
            · rw [(hrun.2 _).2.1]; exact hK _
            · rw [(hrun.2 _).2.1, ← he]; exact ih
    have := key (m - i)
    rwa [show m - (m - i) = i by omega] at this
  · exact hK i

theorem refine_run (A : GAut) (hwf : A.WF) (pr : Array (List Nat)) (K : Array Bool)
    (w : IWord) (q : Nat → Nat) (e : Nat → IEdge) (hrun : A.IsRun w q e)
    (hacc : A.AcceptingRun q e) (hK : ∀ i, mem K (q i) = true) :
    ∀ i, mem (refine A pr K) (q i) = true := by
  intro i
  have hlt : ∀ t, q t < A.numStates := by
    intro t
    cases t with
    | zero => rw [hrun.1]; exact hwf.start
    | succ t => rw [← (hrun.2 t).2.1]; exact (hwf.edges _ _ (hrun.2 t).1).1
  unfold refine
  rw [mem_map_range]
  simp only [hlt i, decide_true, Bool.true_and, hK i, List.all_eq_true, List.mem_map]
  rintro R ⟨p, hp, rfl⟩
  refine reach_run A hwf K pr p w q e hrun hK ?_ i
  intro i'
  unfold conds at hp
  split at hp
  · simp only [List.mem_singleton] at hp; subst hp; exact ⟨i', Nat.le_refl _, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    obtain ⟨m, hm, hmk⟩ := hacc j (List.mem_range.mp hj) i'
    refine ⟨m, hm, ?_⟩
    simp only [edgeMarks, List.contains_iff_mem, List.mem_append]
    exact hmk

theorem iterate_run (A : GAut) (hwf : A.WF) (pr : Array (List Nat)) (w : IWord)
    (q : Nat → Nat) (e : Nat → IEdge) (hrun : A.IsRun w q e) (hacc : A.AcceptingRun q e) :
    ∀ fuel K, (∀ i, mem K (q i) = true) → ∀ i, mem (iterate A pr fuel K) (q i) = true
  | 0, K, hK => hK
  | fuel + 1, K, hK => by
      unfold iterate
      simp only
      split
      · exact hK
      · exact iterate_run A hwf pr w q e hrun hacc fuel _ (refine_run A hwf pr K w q e hrun hacc hK)

theorem useful_run (A : GAut) (hwf : A.WF) (w : IWord) (q : Nat → Nat) (e : Nat → IEdge)
    (hrun : A.IsRun w q e) (hacc : A.AcceptingRun q e) : ∀ i, mem (useful A) (q i) = true := by
  apply iterate_run A hwf _ w q e hrun hacc
  intro i
  have hlt : q i < A.numStates := by
    cases i with
    | zero => rw [hrun.1]; exact hwf.start
    | succ t => rw [← (hrun.2 t).2.1]; exact (hwf.edges _ _ (hrun.2 t).1).1
  unfold mem
  simp [Array.getD_eq_getD_getElem?, hlt]

theorem restrict_accepts (A : GAut) (hwf : A.WF) (w : IWord) :
    (restrictSAut A (useful A)).Accepts w ↔ A.Accepts w := by
  classical
  constructor
  · rintro ⟨s, e', ⟨hs0, hrun⟩, hacc⟩
    have hex : ∀ i, ∃ ed, ed ∈ A.out (s i) ∧ (ed.dst, ed.label, ed.marks) = e' i := by
      intro i
      obtain ⟨ed, hed, he⟩ := List.mem_map.mp (hrun i).1
      exact ⟨ed, (List.mem_filter.mp hed).1, he⟩
    let ED : Nat → IEdge := fun i => Classical.choose (hex i)
    have hED : ∀ i, _ := fun i => Classical.choose_spec (hex i)
    refine ⟨s, ED, ⟨hs0, fun i => ⟨(hED i).1, ?_, ?_⟩⟩, fun j hj n => ?_⟩
    · have := (hrun i).2.1; rw [← (hED i).2] at this; exact this
    · have := (hrun i).2.2; rw [← (hED i).2] at this; exact this
    · obtain ⟨m, hm, h⟩ := hacc j hj n
      refine ⟨m, hm, ?_⟩
      rcases h with h | h
      · rw [← (hED m).2] at h; exact Or.inl h
      · exact Or.inr h
  · rintro ⟨q, e, hr, hacc⟩
    have hu := useful_run A hwf w q e hr hacc
    refine ⟨q, fun i => ((e i).dst, (e i).label, (e i).marks), ⟨hr.1, fun i => ⟨?_, (hr.2 i).2.1,
      (hr.2 i).2.2⟩⟩, fun j hj n => hacc j hj n⟩
    refine List.mem_map.mpr ⟨e i, List.mem_filter.mpr ⟨(hr.2 i).1, ?_⟩, rfl⟩
    rw [(hr.2 i).2.1]; exact hu (i + 1)

end Prune

theorem prune_spec (A : GAut) (limit : Nat) (B : GAut) (hwf : A.WF) (h : prune A limit = .ok B) :
    (∀ w, B.Accepts w ↔ A.Accepts w) ∧ B.WF ∧ B.numSets = A.numSets ∧
      B.stateBased = A.stateBased := by
  unfold prune at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨sts, G⟩ := r
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hf := explore_facts _ limit _ sts G hr
    refine ⟨fun w => (explore_correct _ limit _ sts G hr w).trans (Prune.restrict_accepts A hwf w),
      ?_, hf.1.numSets, hf.2⟩
    refine explore_wf _ limit _ sts G hr ?_ ?_ ?_ ?_
    · intro s x hx m hm
      obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hx
      exact (hwf.edges s ed (List.mem_filter.mp hed).1).2.1 m hm
    · intro s m hm; exact hwf.smarks s m hm
    · intro hb s x hx
      obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hx
      exact (hwf.edges s ed (List.mem_filter.mp hed).1).2.2 hb
    · intro hb s; exact hwf.trans hb s

end Ltl2tgba
