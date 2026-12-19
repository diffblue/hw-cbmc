/-
Module: Proofs — translation-validated state merging

`valRed_spec`: `valRed` keeps the language, well-formedness, the number
of acceptance sets and the kind of acceptance.  The game solver and the
choice of classes are not proved: whatever classes are chosen, the
quotient is built by `explore` from edges and marks of the input, which
gives the shape facts (`quot_spec`), and the result replaces the input
only when the checker accepts certificates of inclusion in both
directions (`accept_spec`, from `checkEquiv_sound`).
-/

import Ltl2tgba.Impl.ValRed
import Ltl2tgba.Proof.Cert
import Ltl2tgba.Proof.Degen

namespace Ltl2tgba
namespace ValRed

/-- The explicit quotient is well-formed, whatever the classes. -/
theorem quot_spec (A : GAut) (rep : Array Nat) (B : GAut) (hwf : A.WF)
    (h : quot A rep = some B) :
    B.WF ∧ B.numSets = A.numSets ∧ B.stateBased = A.stateBased := by
  unfold quot at h
  split at h
  · rename_i sts G hr
    cases h
    have hf := explore_facts _ _ _ sts G hr
    have hG : G.WF := by
      refine explore_wf _ _ _ sts G hr ?_ ?_ ?_ ?_
      · intro s x hx m hm
        simp only [quotSAut] at hx
        obtain ⟨q, _, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        exact (hwf.edges q e he).2.1 m hm
      · intro s m hm
        simp only [quotSAut] at hm
        exact List.mem_range.mp (List.mem_filter.mp hm).1
      · intro hb s x hx
        simp only [quotSAut] at hx
        obtain ⟨q, _, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        exact (hwf.edges q e he).2.2 hb
      · intro hb s
        simp only [quotSAut]
        refine List.filter_eq_nil_iff.mpr fun j _ => ?_
        simp [hwf.trans hb]
    exact ⟨mergeParallel_wf G hG, hf.1.numSets, hf.2⟩
  · cases h

/-- `quotD` keeps the shape facts. -/
theorem quotD_spec (A : GAut) (rep : Array Nat) (hwf : A.WF) :
    (quotD A rep).WF ∧ (quotD A rep).numSets = A.numSets ∧
      (quotD A rep).stateBased = A.stateBased := by
  unfold quotD
  split
  · exact ⟨hwf, rfl, rfl⟩
  · cases hq : quot A rep with
    | none => exact ⟨hwf, rfl, rfl⟩
    | some B => exact quot_spec A rep B hwf hq

/-- An accepted candidate has the language of the input. -/
theorem accept_spec (A B : GAut) (h : accept A B = true) : ∀ w, B.Accepts w ↔ A.Accepts w := by
  unfold accept at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  · rename_i C1 C2 _ _
    exact fun w => (checkEquiv_sound A B C1 C2 h w).symm
  · cases h

/-- `pick` keeps the language and the shape facts. -/
theorem pick_spec (A B1 : GAut) (r2 : Array Nat) (hwf : A.WF)
    (h1 : B1.WF ∧ B1.numSets = A.numSets ∧ B1.stateBased = A.stateBased) :
    (∀ w, (pick A B1 r2).Accepts w ↔ A.Accepts w) ∧ (pick A B1 r2).WF ∧
      (pick A B1 r2).numSets = A.numSets ∧ (pick A B1 r2).stateBased = A.stateBased := by
  have h2 := quotD_spec B1 r2 h1.1
  unfold pick
  simp only
  split
  · rename_i ha
    exact ⟨accept_spec A _ ha, h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
  · split
    · rename_i _ ha
      simp only [Bool.and_eq_true] at ha
      exact ⟨accept_spec A _ ha.2, h1⟩
    · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩

end ValRed

/-- The validated reduction keeps the language, well-formedness, the
number of sets and the kind of acceptance. -/
theorem valRed_spec (A : GAut) (hwf : A.WF) :
    (∀ w, (valRed A).Accepts w ↔ A.Accepts w) ∧ (valRed A).WF ∧
      (valRed A).numSets = A.numSets ∧ (valRed A).stateBased = A.stateBased := by
  unfold valRed
  split
  · simp only
    split
    · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩
    · exact ValRed.pick_spec A _ _ hwf (ValRed.quotD_spec A _ hwf)
  · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩

end Ltl2tgba
