/-
Module: Proofs — pruning edges dominated by simulation

`simPrune_spec`: `simPrune` keeps the language and well-formedness, the
number of acceptance sets and the kind of acceptance.  When the checks
pass, every new edge reads only letters of an old edge with the same
destination and marks, so a run of the pruned automaton is a run of the
old one (`accepts_of_sim`).  Conversely, a run of the old automaton is
followed by a run of the pruned one whose state simulates it: the old
edge is matched by an old edge of the simulating state (`simul_edge`),
and that edge by a new edge with at least its marks into its destination
or a state related to it (the coverage check).  Matched edges and states
carry at least the old marks, so acceptance carries over.
-/

import Ltl2tgba.Impl.SimPrune
import Ltl2tgba.Proof.Sim

namespace Ltl2tgba
namespace SimPrune

open Sim

theorem out_lt (A : GAut) {q : Nat} {e : IEdge} (h : e ∈ A.out q) : q < A.numStates := by
  unfold GAut.out at h
  unfold GAut.numStates
  rw [Array.getD_eq_getD_getElem?] at h
  by_cases hq : q < A.edges.size
  · exact hq
  · simp [hq] at h

theorem eval_cover (R : Sim.Rel) (es' : List IEdge) (e : IEdge) (v : Nat → Bool) :
    (cover R es' e).eval v = true →
      ∃ e', e' ∈ es' ∧ covers R e e' = true ∧ e'.label.eval v = true := by
  unfold cover
  have key : ∀ (l : List IEdge) (b : Bdd), (l.foldl (fun acc e' =>
      if covers R e e' then acc.or e'.label else acc) b).eval v = true →
        b.eval v = true ∨ ∃ e', e' ∈ l ∧ covers R e e' = true ∧ e'.label.eval v = true := by
    intro l
    induction l with
    | nil => intro b h; exact Or.inl h
    | cons x xs ih =>
        intro b h
        rw [List.foldl_cons] at h
        rcases ih _ h with h | ⟨e', he', h1, h2⟩
        · split at h
          · rename_i hc
            rw [Bdd.eval_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl h
            · exact Or.inr ⟨x, List.mem_cons_self .., hc, h⟩
          · exact Or.inl h
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩
  intro h
  rcases key _ _ h with h | h
  · simp [Bdd.eval] at h
  · exact h

theorem within_spec {e' e : IEdge} (h : within e' e = true) :
    e.dst = e'.dst ∧ e.marks = e'.marks ∧ ∀ v, e'.label.eval v = true → e.label.eval v = true := by
  unfold within at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2, fun v hv => ?_⟩
  have : (e'.label.and e.label.not).eval v = false := by rw [h.2]; rfl
  rw [Bdd.eval_and, Bdd.eval_not, hv] at this
  simpa using this

section
variable (A B : GAut) (R : Sim.Rel) (hb : Bounded A R) (hs : simCheck A R = true)
  (hc : check A B R = true) (hsize : B.edges.size = A.edges.size)
  (hstart : B.start = A.start) (hmarks : B.stateMarks = A.stateMarks)
  (hsets : B.numSets = A.numSets) (hsb : B.stateBased = A.stateBased)

include hc in
theorem checkOut_at {q : Nat} (hq : q < A.numStates) :
    checkOut R (A.out q) (B.out q) = true :=
  List.all_eq_true.mp hc q (List.mem_range.mpr hq)

include hc hsize in
/-- A new edge reads only letters of an old edge with the same destination
and marks. -/
theorem new_sound {q : Nat} {e' : IEdge} (he' : e' ∈ B.out q) :
    ∃ e, e ∈ A.out q ∧ e.dst = e'.dst ∧ e.marks = e'.marks ∧
      ∀ v, e'.label.eval v = true → e.label.eval v = true := by
  have hq : q < A.numStates := by
    have := out_lt B he'; unfold GAut.numStates at this ⊢; omega
  have h := checkOut_at A B R hc hq
  unfold checkOut at h
  rw [Bool.and_eq_true] at h
  obtain ⟨e, he, hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.1 e' he')
  exact ⟨e, he, within_spec hw⟩

include hc in
/-- An old edge is covered by new edges with at least its marks into its
destination or a related state. -/
theorem old_covered {q : Nat} {e : IEdge} (he : e ∈ A.out q) (v : Nat → Bool)
    (hv : e.label.eval v = true) :
    ∃ e', e' ∈ B.out q ∧ (∀ x, x ∈ e.marks → x ∈ e'.marks) ∧ Simul R e.dst e'.dst ∧
      e'.label.eval v = true := by
  have h := checkOut_at A B R hc (out_lt A he)
  unfold checkOut at h
  rw [Bool.and_eq_true] at h
  have hz := List.all_eq_true.mp h.2 e he
  simp only [decide_eq_true_eq] at hz
  have : (e.label.and (cover R (B.out q) e).not).eval v = false := by rw [hz]; rfl
  rw [Bdd.eval_and, Bdd.eval_not, hv] at this
  simp only [Bool.true_and, Bool.not_eq_false'] at this
  obtain ⟨e', he', hcv, hv'⟩ := eval_cover R _ e v this
  unfold covers at hcv
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcv
  refine ⟨e', he', subMarks_spec hcv.1, ?_, hv'⟩
  rcases hcv.2 with h | h
  · rw [h]; exact Simul.refl _
  · exact Simul.single h

private theorem dite_pos' {p : Prop} [Decidable p] {α : Sort _} {a : p → α} {b : ¬ p → α}
    (h : p) : (if h : p then a h else b h) = a h := by simp [h]

include hb hs hc hsize hstart hmarks hsets in
theorem pruned_accepts (w : IWord) : B.Accepts w ↔ A.Accepts w := by
  classical
  have hmo : ∀ q, B.marksOf q = A.marksOf q := by
    intro q; unfold GAut.marksOf; rw [hmarks]
  constructor
  · intro h
    refine accepts_of_sim B A hstart.symm hsets.symm (fun q => (hmo q).symm) ?_ w h
    intro q e' v he' hv
    obtain ⟨e, he, h1, h2, h3⟩ := new_sound A B R hc hsize he'
    exact ⟨e, he, h1, h2, h3 v hv⟩
  · -- an old run is followed by a new run whose state simulates it
    rintro ⟨q, e, ⟨hq0, hrun⟩, hacc⟩
    have hstep : ∀ i p, Simul R (q i) p → ∃ e', e' ∈ B.out p ∧
        (∀ x, x ∈ (e i).marks → x ∈ e'.marks) ∧ Simul R (q (i + 1)) e'.dst ∧
        e'.label.eval (w i) = true := by
      intro i p hp
      obtain ⟨e1, he1, hm1, hs1, hv1⟩ := simul_edge A R hb hs hp (e i) (hrun i).1 (w i)
        (hrun i).2.2
      obtain ⟨e2, he2, hm2, hs2, hv2⟩ := old_covered A B R hc he1 (w i) hv1
      refine ⟨e2, he2, fun x hx => hm2 x (hm1 x hx), ?_, hv2⟩
      rw [← (hrun i).2.1]
      exact hs1.trans hs2
    let nxt : Nat → Nat → IEdge := fun i p =>
      if h : Simul R (q i) p then Classical.choose (hstep i p h) else default
    let Q : Nat → Nat := fun n => Nat.rec (motive := fun _ => Nat) A.start
      (fun i p => (nxt i p).dst) n
    have hQ : ∀ i, Simul R (q i) (Q i) := by
      intro i
      induction i with
      | zero => show Simul R (q 0) A.start; rw [hq0]; exact Simul.refl _
      | succ i ih =>
          have hspec := Classical.choose_spec (hstep i (Q i) ih)
          show Simul R (q (i + 1)) (nxt i (Q i)).dst
          simp only [nxt]; rw [dite_pos' ih]
          exact hspec.2.2.1
    have hE : ∀ i, nxt i (Q i) ∈ B.out (Q i) ∧ (∀ x, x ∈ (e i).marks → x ∈ (nxt i (Q i)).marks) ∧
        (nxt i (Q i)).label.eval (w i) = true := by
      intro i
      have hspec := Classical.choose_spec (hstep i (Q i) (hQ i))
      simp only [nxt]; rw [dite_pos' (hQ i)]
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.2⟩
    refine ⟨Q, fun i => nxt i (Q i), ⟨hstart.symm, fun i => ⟨(hE i).1, rfl, (hE i).2.2⟩⟩,
      fun j hj n => ?_⟩
    obtain ⟨m, hm, h⟩ := hacc j (hsets ▸ hj) n
    refine ⟨m, hm, ?_⟩
    rcases h with h | h
    · exact Or.inl ((hE m).2.1 j h)
    · exact Or.inr ((hmo (Q m)).symm ▸ simul_marks A R hb hs (hQ m) j h)

include hc hsize hstart hmarks hsets hsb in
theorem pruned_wf (hwf : A.WF) : B.WF := by
  have hn : B.numStates = A.numStates := hsize
  have hmo : ∀ q, B.marksOf q = A.marksOf q := by
    intro q; unfold GAut.marksOf; rw [hmarks]
  refine ⟨hn ▸ hstart ▸ hwf.start, hn ▸ hmarks ▸ hwf.marksSize, fun q e' he' => ?_,
    fun q m h => hsets ▸ hwf.smarks q m (hmo q ▸ h), fun h q => hmo q ▸ hwf.trans (hsb ▸ h) q⟩
  obtain ⟨e, he, h1, h2, _⟩ := new_sound A B R hc hsize he'
  obtain ⟨g1, g2, g3⟩ := hwf.edges q e he
  refine ⟨hn ▸ h1 ▸ g1, fun m hm => hsets ▸ g2 m (h2 ▸ hm), fun h => ?_⟩
  rw [← h2]; exact g3 (hsb ▸ h)

end

end SimPrune

theorem simPrune_spec (A : GAut) (hwf : A.WF) :
    (∀ w, (simPrune A).Accepts w ↔ A.Accepts w) ∧ (simPrune A).WF ∧
      (simPrune A).numSets = A.numSets ∧ (simPrune A).stateBased = A.stateBased := by
  unfold simPrune
  split
  · simp only
    split
    · rename_i h
      rw [Bool.and_eq_true] at h
      have hsize : (A.edges.map (SimPrune.pruneOut (Sim.relation A))).size = A.edges.size :=
        Array.size_map ..
      exact ⟨SimPrune.pruned_accepts A _ _ (Sim.bounded_relation A) h.1 h.2 hsize rfl rfl rfl,
        SimPrune.pruned_wf A _ _ h.2 hsize rfl rfl rfl rfl hwf, rfl, rfl⟩
    · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩
  · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩

end Ltl2tgba
