/-
Module: Proofs — merging states that simulate each other

`simReduce_spec`: `simReduce` keeps the language and well-formedness.
When the check passes, the reflexive-transitive closure `Simul` of the
computed relation is a direct simulation (`simul_marks`, `simul_edge`).
A state and its representative simulate each other, so a run of the
automaton is matched by a run of the quotient whose state simulates it,
and conversely; matched edges carry at least the same marks, so
acceptance carries over.
-/

import Ltl2tgba.Impl.Sim
import Ltl2tgba.Proof.Degen
import Ltl2tgba.Proof.Complete

namespace Ltl2tgba
namespace Sim

theorem subMarks_spec {m m' : List Nat} (h : subMarks m m' = true) : ∀ x, x ∈ m → x ∈ m' := by
  intro x hx
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h x hx)

theorem eval_matching (A : GAut) (R : Rel) (e : IEdge) (q' : Nat) (v : Nat → Bool) :
    (matching A R e q').eval v = true →
      ∃ e', e' ∈ A.out q' ∧ subMarks e.marks e'.marks = true ∧ rel R e.dst e'.dst = true ∧
        e'.label.eval v = true := by
  unfold matching
  have key : ∀ (l : List IEdge) (b : Bdd), (l.foldl (fun acc e' =>
      if subMarks e.marks e'.marks && rel R e.dst e'.dst then acc.or e'.label else acc) b).eval v
        = true → b.eval v = true ∨ ∃ e', e' ∈ l ∧ subMarks e.marks e'.marks = true ∧
          rel R e.dst e'.dst = true ∧ e'.label.eval v = true := by
    intro l
    induction l with
    | nil => intro b h; exact Or.inl h
    | cons x xs ih =>
        intro b h
        rw [List.foldl_cons] at h
        rcases ih _ h with h | ⟨e', he', h1, h2, h3⟩
        · split at h
          · rename_i hc
            rw [Bdd.eval_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl h
            · simp only [Bool.and_eq_true] at hc
              exact Or.inr ⟨x, List.mem_cons_self .., hc.1, hc.2, h⟩
          · exact Or.inl h
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h1, h2, h3⟩
  intro h
  rcases key _ _ h with h | h
  · simp [Bdd.eval] at h
  · exact h

theorem covered_spec (A : GAut) (R : Rel) (q q' : Nat) (h : covered A R q q' = true) :
    ∀ e, e ∈ A.out q → ∀ v, e.label.eval v = true →
      ∃ e', e' ∈ A.out q' ∧ subMarks e.marks e'.marks = true ∧ rel R e.dst e'.dst = true ∧
        e'.label.eval v = true := by
  intro e he v hv
  have hz := List.all_eq_true.mp h e he
  simp only [decide_eq_true_eq] at hz
  have : (e.label.and (matching A R e q').not).eval v = false := by rw [hz]; rfl
  rw [Bdd.eval_and, Bdd.eval_not, hv] at this
  simp only [Bool.true_and, Bool.not_eq_false'] at this
  exact eval_matching A R e q' v this

/-- Both indices of a relation entry are states. -/
def Bounded (A : GAut) (R : Rel) : Prop :=
  ∀ q q', rel R q q' = true → q < A.numStates ∧ q' < A.numStates

theorem bounded_map (A : GAut) (f : Nat → Nat → Bool) :
    Bounded A ((List.range A.numStates).toArray.map fun q =>
      (List.range A.numStates).toArray.map fun q' => f q q') := by
  intro q q' h
  unfold rel at h
  by_cases hq : q < A.numStates
  · by_cases hq' : q' < A.numStates
    · exact ⟨hq, hq'⟩
    · simp [Array.getD_eq_getD_getElem?, hq, hq'] at h
  · simp [Array.getD_eq_getD_getElem?, hq] at h

theorem bounded_refineStep (A : GAut) (E : Option MEdges) (R : Rel) (dirty : Array Bool)
    (h : Bounded A R) : Bounded A (refineStep A E R dirty) := by
  intro q q' hr
  unfold rel at hr
  by_cases hq : q < A.numStates
  · have hrow : (refineStep A E R dirty).getD q #[] =
        if dirty.getD q false then
          (List.range A.numStates).toArray.map fun q' => rel R q q' && coveredE A E R q q'
        else R.getD q #[] := by
      simp [refineStep, Array.getD_eq_getD_getElem?, hq]
    rw [hrow] at hr
    split at hr
    · by_cases hq' : q' < A.numStates
      · exact ⟨hq, hq'⟩
      · simp [Array.getD_eq_getD_getElem?, hq'] at hr
    · exact h q q' hr
  · simp [refineStep, Array.getD_eq_getD_getElem?, hq] at hr

theorem bounded_loop (A : GAut) (E : Option MEdges) :
    ∀ fuel R dirty, Bounded A R → Bounded A (loop A E fuel R dirty)
  | 0, _, _, h => h
  | fuel + 1, R, dirty, h => by
      unfold loop
      simp only
      split
      · exact bounded_loop A E fuel _ _ (bounded_refineStep A E R dirty h)
      · exact h

theorem bounded_relation (A : GAut) : Bounded A (relation A) := by
  unfold relation
  simp only
  by_cases h : A.numStates ≤ smallAut
  · simp only [h, ↓reduceIte]; exact bounded_loop A _ _ _ _ (bounded_map A _)
  · simp only [h, ↓reduceIte]; exact bounded_map A _

/-- The reflexive-transitive closure of the relation. -/
inductive Simul (R : Rel) : Nat → Nat → Prop
  | refl (q : Nat) : Simul R q q
  | step {q q' q'' : Nat} : rel R q q' = true → Simul R q' q'' → Simul R q q''

theorem Simul.trans {R : Rel} {a b c : Nat} (h1 : Simul R a b) (h2 : Simul R b c) : Simul R a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact Simul.step h (ih h2)

theorem Simul.single {R : Rel} {a b : Nat} (h : rel R a b = true) : Simul R a b :=
  Simul.step h (Simul.refl b)

section
variable (A : GAut) (R : Rel) (hb : Bounded A R) (hc : simCheck A R = true)
include hb hc

theorem check_at {q q' : Nat} (h : rel R q q' = true) :
    subMarks (A.marksOf q) (A.marksOf q') = true ∧ covered A R q q' = true := by
  obtain ⟨hq, hq'⟩ := hb q q' h
  have := List.all_eq_true.mp (List.all_eq_true.mp hc q (List.mem_range.mpr hq)) q'
    (List.mem_range.mpr hq')
  simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  exact this

theorem simul_marks {q q' : Nat} (h : Simul R q q') : ∀ x, x ∈ A.marksOf q → x ∈ A.marksOf q' := by
  induction h with
  | refl => exact fun _ h => h
  | step h _ ih => exact fun x hx => ih x (subMarks_spec (check_at A R hb hc h).1 x hx)

theorem simul_edge {q q' : Nat} (h : Simul R q q') :
    ∀ e, e ∈ A.out q → ∀ v, e.label.eval v = true →
      ∃ e', e' ∈ A.out q' ∧ (∀ x, x ∈ e.marks → x ∈ e'.marks) ∧ Simul R e.dst e'.dst ∧
        e'.label.eval v = true := by
  induction h with
  | refl q => exact fun e he v hv => ⟨e, he, fun _ h => h, Simul.refl _, hv⟩
  | step h _ ih =>
      intro e he v hv
      obtain ⟨e1, he1, hm1, hr1, hv1⟩ := covered_spec A R _ _ (check_at A R hb hc h).2 e he v hv
      obtain ⟨e2, he2, hm2, hr2, hv2⟩ := ih e1 he1 v hv1
      exact ⟨e2, he2, fun x hx => hm2 x (subMarks_spec hm1 x hx), (Simul.single hr1).trans hr2,
        hv2⟩

end

theorem rep_simul (A : GAut) (R : Rel) (q : Nat) :
    Simul R q (rep A R q) ∧ Simul R (rep A R q) q := by
  unfold rep
  split
  · rename_i q' hf
    have := List.find?_some hf
    simp only [Bool.and_eq_true] at this
    exact ⟨Simul.single this.1, Simul.single this.2⟩
  · exact ⟨Simul.refl _, Simul.refl _⟩

private theorem dite_pos' {p : Prop} [Decidable p] {α : Sort _} {a : p → α} {b : ¬ p → α}
    (h : p) : (if h : p then a h else b h) = a h := by simp [h]

theorem quotient_accepts (A : GAut) (R : Rel) (hb : Bounded A R) (hc : simCheck A R = true)
    (w : IWord) : (quotientSAut A R).Accepts w ↔ A.Accepts w := by
  classical
  constructor
  · -- a quotient run is followed by an automaton run that simulates it
    rintro ⟨c, E, ⟨hc0, hrun⟩, hacc⟩
    have hstep : ∀ i p, Simul R (c i) p → ∃ e, e ∈ A.out p ∧
        (∀ x, x ∈ (E i).2.2 → x ∈ e.marks) ∧ Simul R (c (i + 1)) e.dst ∧
        e.label.eval (w i) = true := by
      intro i p hp
      obtain ⟨e', he', hE⟩ := List.mem_map.mp (hrun i).1
      have hv : e'.label.eval (w i) = true := by
        have := (hrun i).2.2; rw [← hE] at this; exact this
      obtain ⟨e'', he'', hm, hs, hv''⟩ := simul_edge A R hb hc hp e' he' (w i) hv
      refine ⟨e'', he'', fun x hx => hm x (by rw [← hE] at hx; exact hx), ?_, hv''⟩
      have h1 : c (i + 1) = rep A R e'.dst := by rw [← (hrun i).2.1, ← hE]
      rw [h1]
      exact (rep_simul A R e'.dst).2.trans hs
    let nxt : Nat → Nat → IEdge := fun i p =>
      if h : Simul R (c i) p then Classical.choose (hstep i p h) else default
    let Q : Nat → Nat := fun n => Nat.rec (motive := fun _ => Nat) A.start
      (fun i p => (nxt i p).dst) n
    have hQ : ∀ i, Simul R (c i) (Q i) := by
      intro i
      induction i with
      | zero => show Simul R (c 0) A.start; rw [hc0]; exact (rep_simul A R A.start).2
      | succ i ih =>
          have hspec := Classical.choose_spec (hstep i (Q i) ih)
          show Simul R (c (i + 1)) (nxt i (Q i)).dst
          simp only [nxt]; rw [dite_pos' ih]
          exact hspec.2.2.1
    have hE : ∀ i, nxt i (Q i) ∈ A.out (Q i) ∧ (∀ x, x ∈ (E i).2.2 → x ∈ (nxt i (Q i)).marks) ∧
        (nxt i (Q i)).label.eval (w i) = true := by
      intro i
      have hspec := Classical.choose_spec (hstep i (Q i) (hQ i))
      simp only [nxt]; rw [dite_pos' (hQ i)]
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.2⟩
    refine ⟨Q, fun i => nxt i (Q i), ⟨rfl, fun i => ⟨(hE i).1, rfl, (hE i).2.2⟩⟩, fun j hj n => ?_⟩
    obtain ⟨m, hm, h⟩ := hacc j hj n
    refine ⟨m, hm, ?_⟩
    rcases h with h | h
    · exact Or.inl ((hE m).2.1 j h)
    · exact Or.inr (simul_marks A R hb hc (hQ m) j h)
  · -- an automaton run is followed by a quotient run that simulates it
    rintro ⟨q, e, hrun, hacc⟩
    have hstep : ∀ i p, Simul R (q i) p → ∃ e', e' ∈ A.out p ∧
        (∀ x, x ∈ (e i).marks → x ∈ e'.marks) ∧ Simul R (q (i + 1)) (rep A R e'.dst) ∧
        e'.label.eval (w i) = true := by
      intro i p hp
      obtain ⟨e', he', hm, hs, hv⟩ := simul_edge A R hb hc hp (e i) (hrun.2 i).1 (w i)
        (hrun.2 i).2.2
      refine ⟨e', he', hm, ?_, hv⟩
      rw [← (hrun.2 i).2.1]
      exact hs.trans (rep_simul A R e'.dst).1
    let nxt : Nat → Nat → IEdge := fun i p =>
      if h : Simul R (q i) p then Classical.choose (hstep i p h) else default
    let C : Nat → Nat := fun n => Nat.rec (motive := fun _ => Nat) (rep A R A.start)
      (fun i p => rep A R (nxt i p).dst) n
    have hC : ∀ i, Simul R (q i) (C i) := by
      intro i
      induction i with
      | zero => show Simul R (q 0) (rep A R A.start); rw [hrun.1]; exact (rep_simul A R _).1
      | succ i ih =>
          have hspec := Classical.choose_spec (hstep i (C i) ih)
          show Simul R (q (i + 1)) (rep A R (nxt i (C i)).dst)
          simp only [nxt]; rw [dite_pos' ih]
          exact hspec.2.2.1
    have hE : ∀ i, nxt i (C i) ∈ A.out (C i) ∧ (∀ x, x ∈ (e i).marks → x ∈ (nxt i (C i)).marks) ∧
        (nxt i (C i)).label.eval (w i) = true := by
      intro i
      have hspec := Classical.choose_spec (hstep i (C i) (hC i))
      simp only [nxt]; rw [dite_pos' (hC i)]
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.2⟩
    refine ⟨C, fun i => (rep A R (nxt i (C i)).dst, (nxt i (C i)).label, (nxt i (C i)).marks),
      ⟨rfl, fun i => ⟨List.mem_map_of_mem (hE i).1, rfl, (hE i).2.2⟩⟩, fun j hj n => ?_⟩
    obtain ⟨m, hm, h⟩ := hacc j hj n
    refine ⟨m, hm, ?_⟩
    rcases h with h | h
    · exact Or.inl ((hE m).2.1 j h)
    · exact Or.inr (simul_marks A R hb hc (hC m) j h)

end Sim

theorem simReduce_spec (A : GAut) (limit : Nat) (B : GAut) (hwf : A.WF)
    (h : simReduce A limit = .ok B) :
    (∀ w, B.Accepts w ↔ A.Accepts w) ∧ B.WF ∧ B.numSets = A.numSets ∧
      B.stateBased = A.stateBased := by
  unfold simReduce at h
  split at h
  · simp only at h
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
        refine ⟨fun w => (mergeParallel_accepts G w).trans
          ((explore_correct _ limit _ sts G hr w).trans
            (Sim.quotient_accepts A _ (Sim.bounded_relation A) hc w)),
          mergeParallel_wf G hG, hf.1.numSets, hf.2⟩
    · cases h; exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩
  · cases h; exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩

end Ltl2tgba
