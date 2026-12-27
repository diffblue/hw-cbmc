/-
Module: Proofs — merging bisimilar states

`bisim_spec`: `bisim` keeps the language and well-formedness.  When the
stability check passes, every state has the marks and signature of its
class's representative, so an edge of a state can be matched, letter by
letter, by an edge of any other state of its class with the same marks
into the same class (`transfer`).  Runs then move between the automaton
and the quotient in both directions.
-/

import Ltl2tgba.Impl.Bisim
import Ltl2tgba.Proof.Degen

namespace Ltl2tgba
namespace Bisim

theorem sig_complete (A : GAut) (C : Array Nat) (q : Nat) (e : IEdge) (v : Nat → Bool)
    (he : e ∈ A.out q) (hv : e.label.eval v = true) :
    ∃ s, s ∈ sig A C q ∧ s.dst = cls C e.dst ∧ s.marks = e.marks ∧ s.label.eval v = true := by
  have hm : ({ e with dst := cls C e.dst } : IEdge) ∈
      (A.out q).map fun e => { e with dst := cls C e.dst } := List.mem_map_of_mem he
  obtain ⟨s, hs, h1, h2, h3⟩ := edgeMerge_complete v _ [] _ (Or.inr hm) hv
  exact ⟨s, List.mem_mergeSort.mpr hs, h1, h2, h3⟩

theorem sig_sound (A : GAut) (C : Array Nat) (q : Nat) (s : IEdge) (v : Nat → Bool)
    (hs : s ∈ sig A C q) (hv : s.label.eval v = true) :
    ∃ e, e ∈ A.out q ∧ cls C e.dst = s.dst ∧ e.marks = s.marks ∧ e.label.eval v = true := by
  have hs' := List.mem_mergeSort.mp hs
  obtain ⟨r, hr, h1, h2, h3⟩ := (edgeMerge_sound v _ _ [] (fun x hx => hx)
    (fun _ h => absurd h List.not_mem_nil) s hs').1 hv
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  exact ⟨e, he, h1, h2, h3⟩

/-- Equal signatures let an edge be matched by an edge of the other
state. -/
theorem transfer (A : GAut) (C : Array Nat) (q q' : Nat) (hsig : sig A C q = sig A C q')
    (e : IEdge) (v : Nat → Bool) (he : e ∈ A.out q) (hv : e.label.eval v = true) :
    ∃ e', e' ∈ A.out q' ∧ cls C e'.dst = cls C e.dst ∧ e'.marks = e.marks ∧
      e'.label.eval v = true := by
  obtain ⟨s, hs, h1, h2, h3⟩ := sig_complete A C q e v he hv
  rw [hsig] at hs
  obtain ⟨e', he', g1, g2, g3⟩ := sig_sound A C q' s v hs h3
  exact ⟨e', he', g1.trans h1, g2.trans h2, g3⟩

theorem stableCheck_spec (A : GAut) (C R : Array Nat) (h : stableCheck A C R = true) (q : Nat)
    (hq : q < A.numStates) :
    let r := R.getD (cls C q) 0
    cls C r = cls C q ∧ A.marksOf q = A.marksOf r ∧ sig A C q = sig A C r := by
  have := List.all_eq_true.mp h q (List.mem_range.mpr hq)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem lt_of_run (A : GAut) (hwf : A.WF) {w : IWord} {q : Nat → Nat} {e : Nat → IEdge}
    (hrun : A.IsRun w q e) (i : Nat) : q i < A.numStates := by
  cases i with
  | zero => rw [hrun.1]; exact hwf.start
  | succ t => rw [← (hrun.2 t).2.1]; exact (hwf.edges _ _ (hrun.2 t).1).1

private theorem dite_pos' {p : Prop} [Decidable p] {α : Sort _} {a : p → α} {b : ¬ p → α}
    (h : p) : (if h : p then a h else b h) = a h := by simp [h]

theorem quotient_accepts (A : GAut) (hwf : A.WF) (C R : Array Nat) (hc : stableCheck A C R = true)
    (w : IWord) : (quotientSAut A C R).Accepts w ↔ A.Accepts w := by
  classical
  have hst := stableCheck_spec A C R hc
  constructor
  · rintro ⟨c, E, ⟨hc0, hrun⟩, hacc⟩
    have hstep : ∀ i (p : Nat), p < A.numStates → cls C p = c i →
        ∃ e, e ∈ A.out p ∧ cls C e.dst = c (i + 1) ∧ e.marks = (E i).2.2 ∧
          e.label.eval (w i) = true := by
      intro i p hp hpc
      obtain ⟨e', he', hE⟩ := List.mem_map.mp (hrun i).1
      obtain ⟨_, _, hsig⟩ := hst p hp
      rw [hpc] at hsig
      have hv : e'.label.eval (w i) = true := by
        have := (hrun i).2.2; rw [← hE] at this; exact this
      obtain ⟨e'', he'', g1, g2, g3⟩ := transfer A C _ p hsig.symm e' (w i) he' hv
      refine ⟨e'', he'', ?_, ?_, g3⟩
      · rw [g1, ← (hrun i).2.1, ← hE]
      · rw [g2, ← hE]
    let nxt : Nat → Nat → IEdge := fun i p =>
      if h : p < A.numStates ∧ cls C p = c i then Classical.choose (hstep i p h.1 h.2) else default
    let Q : Nat → Nat := fun n => Nat.rec (motive := fun _ => Nat) A.start (fun i p => (nxt i p).dst) n
    have hQ : ∀ i, Q i < A.numStates ∧ cls C (Q i) = c i := by
      intro i
      induction i with
      | zero => exact ⟨hwf.start, hc0.symm⟩
      | succ i ih =>
          have hspec := Classical.choose_spec (hstep i (Q i) ih.1 ih.2)
          show (nxt i (Q i)).dst < A.numStates ∧ cls C (nxt i (Q i)).dst = c (i + 1)
          simp only [nxt]
          rw [dite_pos' ih]
          exact ⟨(hwf.edges _ _ hspec.1).1, hspec.2.1⟩
    have hE : ∀ i, nxt i (Q i) ∈ A.out (Q i) ∧ (nxt i (Q i)).marks = (E i).2.2 ∧
        (nxt i (Q i)).label.eval (w i) = true := by
      intro i
      have hspec := Classical.choose_spec (hstep i (Q i) (hQ i).1 (hQ i).2)
      simp only [nxt]
      rw [dite_pos' (hQ i)]
      exact ⟨hspec.1, hspec.2.2.1, hspec.2.2.2⟩
    refine ⟨Q, fun i => nxt i (Q i), ⟨rfl, fun i => ⟨(hE i).1, rfl, (hE i).2.2⟩⟩, fun j hj n => ?_⟩
    obtain ⟨m, hm, h⟩ := hacc j hj n
    refine ⟨m, hm, ?_⟩
    rcases h with h | h
    · exact Or.inl (by rw [(hE m).2.1]; exact h)
    · refine Or.inr ?_
      obtain ⟨_, hmk, _⟩ := hst (Q m) (hQ m).1
      rw [hmk, (hQ m).2]; exact h
  · rintro ⟨q, e, hrun, hacc⟩
    have hlt := lt_of_run A hwf hrun
    have hex : ∀ i, ∃ e', e' ∈ A.out (R.getD (cls C (q i)) 0) ∧ cls C e'.dst = cls C (e i).dst ∧
        e'.marks = (e i).marks ∧ e'.label.eval (w i) = true := by
      intro i
      obtain ⟨_, _, hsig⟩ := hst (q i) (hlt i)
      exact transfer A C _ _ hsig (e i) (w i) (hrun.2 i).1 (hrun.2 i).2.2
    let E' : Nat → IEdge := fun i => Classical.choose (hex i)
    have hE' : ∀ i, _ := fun i => Classical.choose_spec (hex i)
    refine ⟨fun i => cls C (q i), fun i => (cls C (E' i).dst, (E' i).label, (E' i).marks),
      ⟨by simp only [quotientSAut]; rw [hrun.1], fun i => ⟨List.mem_map_of_mem (hE' i).1, ?_,
        (hE' i).2.2.2⟩⟩, fun j hj n => ?_⟩
    · show cls C (E' i).dst = cls C (q (i + 1))
      rw [(hE' i).2.1, (hrun.2 i).2.1]
    · obtain ⟨m, hm, h⟩ := hacc j hj n
      refine ⟨m, hm, ?_⟩
      rcases h with h | h
      · exact Or.inl (by simp only; rw [(hE' m).2.2.1]; exact h)
      · refine Or.inr ?_
        obtain ⟨_, hmk, _⟩ := hst (q m) (hlt m)
        simp only [quotientSAut]; rw [← hmk]; exact h

end Bisim

theorem bisim_spec (A : GAut) (limit : Nat) (B : GAut) (hwf : A.WF) (h : bisim A limit = .ok B) :
    (∀ w, B.Accepts w ↔ A.Accepts w) ∧ B.WF ∧ B.numSets = A.numSets ∧
      B.stateBased = A.stateBased := by
  unfold bisim at h
  simp only at h
  split at h
  · rename_i hc
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hr
      obtain ⟨sts, G⟩ := r
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hf := explore_facts _ limit _ sts G hr
      have hG : G.WF := by
        refine explore_wf _ limit _ sts G hr ?_ ?_ ?_ ?_
        · intro s x hx m hm
          obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hx
          exact (hwf.edges _ ed hed).2.1 m hm
        · intro s m hm; exact hwf.smarks _ m hm
        · intro hb s x hx
          obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hx
          exact (hwf.edges _ ed hed).2.2 hb
        · intro hb s; exact hwf.trans hb _
      refine ⟨fun w => (mergeParallel_accepts G w).trans ((explore_correct _ limit _ sts G hr w).trans
        (Bisim.quotient_accepts A hwf _ _ hc w)), mergeParallel_wf G hG, hf.1.numSets, hf.2⟩
  · cases h
    exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩

end Ltl2tgba
