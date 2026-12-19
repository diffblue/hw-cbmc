/-
Module: Proofs — pruning edges dominated by reverse simulation

`revPrune_spec`: `revPrune` keeps the language, well-formedness, the
number of acceptance sets and the kind of acceptance.  Nothing about the
pruning itself is proved.  When `shapeOk` holds, every edge of the result
has the destination and marks of an edge of the input at the same state,
and the result has the start state, state marks, sets and kind of
acceptance of the input, which gives well-formedness (`shapeOk_wf`).
When `RevSim.equiv` holds, `checkBwd_sound` in both directions gives the
language (`equiv_spec`).

`simIter_spec`: rounds of reverse pruning, reverse and direct merging and
direct pruning keep the same four properties, by composing the specs of
the passes.
-/

import Ltl2tgba.Impl.RevPrune
import Ltl2tgba.Proof.RevSim
import Ltl2tgba.Proof.RevWeak
import Ltl2tgba.Proof.SimPrune
import Ltl2tgba.Proof.Prune

namespace Ltl2tgba

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

namespace RevPrune

/-- A checked shape gives well-formedness. -/
theorem shapeOk_wf (A B : GAut) (hwf : A.WF) (h : shapeOk A B = true) : B.WF := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hsize, hstart⟩, hmarks⟩, hsets⟩, hsb⟩, hall⟩ := h
  have hn : B.numStates = A.numStates := hsize
  have hmo : ∀ q, B.marksOf q = A.marksOf q := by
    intro q; unfold GAut.marksOf; rw [hmarks]
  refine ⟨hn ▸ hstart ▸ hwf.start, hn ▸ hmarks ▸ hwf.marksSize, fun q e' he' => ?_,
    fun q m hm => hsets ▸ hwf.smarks q m (hmo q ▸ hm), fun hb q => hmo q ▸ hwf.trans (hsb ▸ hb) q⟩
  have hq : q < A.numStates := hn ▸ RevSim.lt_of_mem_out he'
  obtain ⟨e, he, hc⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hall q (List.mem_range.mpr hq)) e' he')
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨g1, g2, g3⟩ := hwf.edges q e he
  refine ⟨hn ▸ hc.1 ▸ g1, fun m hm => hsets ▸ g2 m (hc.2 ▸ hm), fun hb => ?_⟩
  rw [← hc.2]; exact g3 (hsb ▸ hb)

/-- `shapeOk` fixes the number of sets and the kind of acceptance. -/
theorem shapeOk_sets (A B : GAut) (h : shapeOk A B = true) :
    B.numSets = A.numSets ∧ B.stateBased = A.stateBased := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.2⟩

/-- An accepted candidate keeps the language, well-formedness, the number
of sets and the kind of acceptance. -/
theorem accept_spec (A B : GAut) (R : RevSim.Rel) (hwf : A.WF) :
    (∀ w, (accept A B R).Accepts w ↔ A.Accepts w) ∧ (accept A B R).WF ∧
      (accept A B R).numSets = A.numSets ∧ (accept A B R).stateBased = A.stateBased := by
  unfold accept
  split
  · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩
  · split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨hs, hb⟩, hc⟩ := h
      obtain ⟨hn, hsb⟩ := shapeOk_sets A _ hs
      refine ⟨fun w => ⟨checkBwdF_sound _ A _ hb w, fun ha => ?_⟩, shapeOk_wf A _ hwf hs, hn, hsb⟩
      rcases hc with hc | hc
      · exact checkBwdF_sound A _ _ hc w ha
      · exact checkBwdF_sound A _ _ hc w ha
    · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩

/-- A pruning step keeps the language, well-formedness, the number of sets
and the kind of acceptance. -/
theorem step_spec (limit : Nat) (keep : Bool) (R : RevSim.Rel) (A B : GAut)
    (ch : Bool) (hwf : A.WF) (h : step limit keep R A = .ok (B, ch)) :
    (∀ w, B.Accepts w ↔ A.Accepts w) ∧ B.WF ∧ B.numSets = A.numSets ∧
      B.stateBased = A.stateBased := by
  unfold step at h
  obtain ⟨l1, w1, n1, b1⟩ := accept_spec A (candidate keep R A) R hwf
  simp only at h
  split at h
  · cases h; exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩
  · split at h
    · rename_i C hC
      cases h
      obtain ⟨l2, w2, n2, b2⟩ := prune_spec _ limit _ w1 hC
      exact ⟨fun w => (l2 w).trans (l1 w), w2, n2.trans n1, b2.trans b1⟩
    · cases h

end RevPrune

/-- The merging step keeps the language, well-formedness, the number of
sets and the kind of acceptance. -/
theorem mergeStep_spec (limit : Nat) (R : RevSim.Rel) (A B : GAut) (hwf : A.WF)
    (h : revMergeStep limit R A = .ok B) :
    (∀ w, B.Accepts w ↔ A.Accepts w) ∧ B.WF ∧ B.numSets = A.numSets ∧
      B.stateBased = A.stateBased := by
  unfold revMergeStep at h
  obtain ⟨l1, w1, n1, b1⟩ := revRedWith_spec R A hwf
  simp only at h
  split at h
  · obtain ⟨l2, w2, n2, b2⟩ := simReduce_spec _ limit B w1 h
    exact ⟨fun w => (l2 w).trans (l1 w), w2, n2.trans n1, b2.trans b1⟩
  · cases h; exact ⟨l1, w1, n1, b1⟩

/-- The reverse half keeps the language, well-formedness, the number of
sets and the kind of acceptance. -/
theorem revHalf_spec (limit : Nat) (keep : Bool) (A B : GAut) (ch : Bool) (hwf : A.WF)
    (h : revHalf limit keep A = .ok (B, ch)) :
    (∀ w, B.Accepts w ↔ A.Accepts w) ∧ B.WF ∧ B.numSets = A.numSets ∧
      B.stateBased = A.stateBased := by
  unfold revHalf at h
  split at h
  · simp only at h
    split at h
    · rename_i C hC
      obtain ⟨l1, w1, n1, b1⟩ := mergeStep_spec limit _ A C hwf hC
      split at h
      · rename_i D ch' hD
        cases h
        obtain ⟨l2, w2, n2, b2⟩ := RevPrune.step_spec limit keep _ C D ch' w1 hD
        obtain ⟨l3, w3, n3, b3⟩ := revWeak_spec _ w2
        exact ⟨fun w => (l3 w).trans ((l2 w).trans (l1 w)), w3, n3.trans (n2.trans n1),
          b3.trans (b2.trans b1)⟩
      · cases h
    · cases h
  · cases h; exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩

/-- One round keeps the language, well-formedness, the number of sets and
the kind of acceptance. -/
theorem simRound_spec (limit : Nat) (keep : Bool) (A B : GAut) (hwf : A.WF)
    (h : simRound limit keep A = .ok (some B)) :
    (∀ w, B.Accepts w ↔ A.Accepts w) ∧ B.WF ∧ B.numSets = A.numSets ∧
      B.stateBased = A.stateBased := by
  unfold simRound at h
  split at h
  · cases h
  · rename_i C hC
    obtain ⟨l1, w1, n1, b1⟩ := revHalf_spec limit keep A C true hwf hC
    split at h
    · rename_i D hD
      obtain ⟨l2, w2, n2, b2⟩ := simReduce_spec _ limit D w1 hD
      obtain ⟨l3, w3, n3, b3⟩ := simPrune_spec D w2
      split at h
      · rename_i E hE
        cases h
        obtain ⟨l4, w4, n4, b4⟩ := prune_spec _ limit _ w3 hE
        exact ⟨fun w => (l4 w).trans ((l3 w).trans ((l2 w).trans (l1 w))), w4,
          n4.trans (n3.trans (n2.trans n1)), b4.trans (b3.trans (b2.trans b1))⟩
      · cases h
    · cases h
  · cases h

/-- Iterated rounds keep the language, well-formedness, the number of sets
and the kind of acceptance. -/
theorem simIter_spec (limit : Nat) (keep : Bool) : ∀ (k : Nat) (A : GAut), A.WF →
    (∀ w, (simIter limit keep k A).Accepts w ↔ A.Accepts w) ∧ (simIter limit keep k A).WF ∧
      (simIter limit keep k A).numSets = A.numSets ∧
      (simIter limit keep k A).stateBased = A.stateBased
  | 0, A, hwf => ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩
  | k + 1, A, hwf => by
      simp only [simIter]
      split
      · rename_i B hB
        obtain ⟨l1, w1, n1, b1⟩ := simRound_spec limit keep A B hwf hB
        split
        · obtain ⟨l2, w2, n2, b2⟩ := simIter_spec limit keep k B w1
          exact ⟨fun w => (l2 w).trans (l1 w), w2, n2.trans n1, b2.trans b1⟩
        · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩
      · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩

end Ltl2tgba
