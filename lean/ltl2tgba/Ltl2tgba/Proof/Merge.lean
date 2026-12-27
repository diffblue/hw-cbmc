/-
Module: Proofs — quotients by any partition

The greedy search of `Impl/Merge.lean` is not proved.  What the pipeline
relies on is proved here for every class map `σ` and member lists `mem`
that pass `memOk`:

* `quotSAut_accepts`: every word that `A` accepts is accepted by the
  quotient.  A run of `A` through states `q i` gives the run of the
  quotient through the classes of the `q i`, with the same labels and
  edge marks; a class carries the state marks of all its members.
* `quotient_spec`: the explicit quotient is well formed, accepts at least
  the words of `A`, and keeps the number of acceptance sets and the kind
  of acceptance.

Neither needs the merged states to be similar in any way: the inclusion
in the other direction is checked by the pipeline, as emptiness of the
product with the automaton of the negated formula.
-/

import Ltl2tgba.Impl.Merge
import Ltl2tgba.Proof.Degen
import Ltl2tgba.Proof.Post

namespace Ltl2tgba
namespace Merge

theorem memOk_mem (A : GAut) (σ : Array Nat) (mem : Array (List Nat))
    (h : memOk A σ mem = true) (t : Nat) (ht : t < A.numStates) : t ∈ mem.getD (cls σ t) [] := by
  unfold memOk at h
  simp only [List.all_eq_true, List.mem_range, List.contains_iff_mem] at h
  exact h t ht

/-- Every word of `A` is a word of the quotient. -/
theorem quotSAut_accepts (A : GAut) (σ : Array Nat) (mem : Array (List Nat)) (hwf : A.WF)
    (hm : memOk A σ mem = true) (w : IWord) (h : A.Accepts w) : (quotSAut A σ mem).Accepts w := by
  obtain ⟨q, e, ⟨h0, hr⟩, hacc⟩ := h
  have hq : ∀ i, q i < A.numStates := by
    intro i
    cases i with
    | zero => rw [h0]; exact hwf.start
    | succ i => rw [← (hr i).2.1]; exact (hwf.edges _ _ (hr i).1).1
  refine ⟨fun i => cls σ (q i), fun i => (cls σ (e i).dst, (e i).label, (e i).marks),
    ⟨by simp only [h0]; rfl, fun i => ⟨?_, by simp only [(hr i).2.1], (hr i).2.2⟩⟩, ?_⟩
  · show _ ∈ (mem.getD (cls σ (q i)) []).flatMap _
    exact List.mem_flatMap.mpr ⟨q i, memOk_mem A σ mem hm _ (hq i),
      List.mem_map_of_mem (f := fun e => (cls σ e.dst, e.label, e.marks)) (hr i).1⟩
  · intro j hj N
    obtain ⟨m, hmN, hjm⟩ := hacc j hj N
    refine ⟨m, hmN, ?_⟩
    rcases hjm with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      show j ∈ ((mem.getD (cls σ (q m)) []).flatMap A.marksOf).eraseDups
      exact List.mem_eraseDups.mpr
        (List.mem_flatMap.mpr ⟨q m, memOk_mem A σ mem hm _ (hq m), h⟩)

/-- What `quotient` guarantees. -/
theorem quotient_spec (A : GAut) (σ : Array Nat) (mem : Array (List Nat)) (Q : GAut)
    (hwf : A.WF) (hm : memOk A σ mem = true) (h : quotient A σ mem = .ok Q) :
    (∀ w, A.Accepts w → Q.Accepts w) ∧ Q.WF ∧ Q.numSets = A.numSets ∧
      Q.stateBased = A.stateBased := by
  unfold quotient at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨sts, G⟩ := r
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hf := explore_facts _ _ _ sts G hr
    have hG : G.WF := by
      refine explore_wf _ _ _ sts G hr ?_ ?_ ?_ ?_
      · intro s x hx m hmx
        obtain ⟨t, _, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hx
        exact (hwf.edges _ ed hed).2.1 m hmx
      · intro s m hms
        obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hms)
        exact hwf.smarks t m ht
      · intro hb s x hx
        obtain ⟨t, _, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hx
        exact (hwf.edges _ ed hed).2.2 hb
      · intro hb s
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro m hms
        obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hms)
        rw [hwf.trans hb t] at ht
        cases ht
    exact ⟨fun w hw => (mergeParallel_accepts G w).mpr
        ((explore_correct _ _ _ sts G hr w).mpr (quotSAut_accepts A σ mem hwf hm w hw)),
      mergeParallel_wf G hG, hf.1.numSets, hf.2⟩

end Merge
end Ltl2tgba
