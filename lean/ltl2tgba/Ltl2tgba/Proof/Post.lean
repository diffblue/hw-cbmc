/-
Module: Proofs — generic facts about explicit automata, merging parallel
edges, and the HOA automaton

* `accepts_of_sim`: replacing every enabled edge by an edge with the same
  destination and marks that is enabled on the same letter keeps every
  accepted word accepted;
* `mergeParallel_accepts`: merging parallel edges keeps the language;
* `toAut_accepts`: the HOA automaton accepts a word exactly when the
  explicit automaton accepts its index word;
* `GWF`: structural well-formedness, which `toAut` turns into
  `Aut.WellFormed`.
-/

import Ltl2tgba.Impl.Post
import Ltl2tgba.Proof.Bdd
import Ltl2tgba.Proof.Semantics
import Ltl2tgba.Proof.AccCond

namespace Ltl2tgba

namespace GAut

/-- Structural well-formedness of an explicit automaton. -/
structure WF (A : GAut) : Prop where
  start : A.start < A.numStates
  marksSize : A.stateMarks.size = A.numStates
  edges : ∀ q e, e ∈ A.out q → e.dst < A.numStates ∧ (∀ m, m ∈ e.marks → m < A.numSets) ∧
    (A.stateBased = true → e.marks = [])
  smarks : ∀ q m, m ∈ A.marksOf q → m < A.numSets
  trans : A.stateBased = false → ∀ q, A.marksOf q = []

end GAut

/-- Simulation edge by edge. -/
theorem accepts_of_sim (A B : GAut) (hstart : B.start = A.start) (hsets : B.numSets = A.numSets)
    (hmarks : ∀ q, B.marksOf q = A.marksOf q)
    (hsim : ∀ q e v, e ∈ A.out q → e.label.eval v = true →
      ∃ e', e' ∈ B.out q ∧ e'.dst = e.dst ∧ e'.marks = e.marks ∧ e'.label.eval v = true)
    (w : IWord) (h : A.Accepts w) : B.Accepts w := by
  classical
  obtain ⟨q, e, ⟨hq0, hrun⟩, hacc⟩ := h
  have hex : ∀ i, ∃ e', e' ∈ B.out (q i) ∧ e'.dst = (e i).dst ∧ e'.marks = (e i).marks ∧
      e'.label.eval (w i) = true := fun i => hsim (q i) (e i) (w i) (hrun i).1 (hrun i).2.2
  let e' : Nat → IEdge := fun i => Classical.choose (hex i)
  have he' : ∀ i, _ := fun i => Classical.choose_spec (hex i)
  refine ⟨q, e', ⟨hstart ▸ hq0, fun i => ⟨(he' i).1, (he' i).2.1.trans (hrun i).2.1,
    (he' i).2.2.2⟩⟩, fun j hj n => ?_⟩
  obtain ⟨m, hm, h⟩ := hacc j (hsets ▸ hj) n
  refine ⟨m, hm, ?_⟩
  rcases h with h | h
  · exact Or.inl ((he' m).2.2.1 ▸ h)
  · exact Or.inr (hmarks (q m) ▸ h)

theorem getD_map_edges (a : Array (List IEdge)) (f : List IEdge → List IEdge) (hf : f [] = [])
    (q : Nat) : (a.map f).getD q [] = f (a.getD q []) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[q]? <;> simp [hf]

/-! ## Merging parallel edges -/

/-- A step of `mergeParallel`. -/
def edgeStep (acc : List IEdge) (e : IEdge) : List IEdge := insertEdge e acc

theorem mem_insertEdge (c c' : IEdge) :
    ∀ acc, c' ∈ insertEdge c acc →
      c' ∈ acc ∨ c' = c ∨
        ∃ d, d ∈ acc ∧ d.dst = c.dst ∧ d.marks = c.marks ∧
          c' = ⟨d.dst, d.label.or c.label, d.marks⟩
  | [], h => by simp only [insertEdge, List.mem_singleton] at h; exact Or.inr (Or.inl h)
  | d :: ds, h => by
      unfold insertEdge at h
      split at h
      · rename_i hk
        rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (Or.inr ⟨d, List.mem_cons_self .., hk.1, hk.2, rfl⟩)
        · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl (List.mem_cons_self ..)
        · rcases mem_insertEdge c c' ds h with h | h | ⟨d', hd', h1, h2, h3⟩
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨d', List.mem_cons_of_mem _ hd', h1, h2, h3⟩)

theorem insertEdge_keeps (c : IEdge) (v : Nat → Bool) :
    ∀ acc d, (d ∈ acc ∨ d = c) → ∃ d', d' ∈ insertEdge c acc ∧ d'.dst = d.dst ∧
      d'.marks = d.marks ∧ (d.label.eval v = true → d'.label.eval v = true)
  | [], d, h => by
      rcases h with h | rfl
      · exact absurd h List.not_mem_nil
      · exact ⟨d, by simp [insertEdge], rfl, rfl, id⟩
  | e :: es, d, h => by
      unfold insertEdge
      split
      · rename_i hk
        rcases h with h | rfl
        · rcases List.mem_cons.mp h with rfl | h
          · exact ⟨⟨d.dst, d.label.or c.label, d.marks⟩, List.mem_cons_self ..,
              rfl, rfl, fun hv => by simp [Bdd.eval_or, hv]⟩
          · exact ⟨d, List.mem_cons_of_mem _ h, rfl, rfl, id⟩
        · exact ⟨⟨e.dst, e.label.or d.label, e.marks⟩, List.mem_cons_self ..,
            hk.1, hk.2, fun hv => by simp [Bdd.eval_or, hv]⟩
      · rcases h with h | rfl
        · rcases List.mem_cons.mp h with rfl | h
          · exact ⟨d, List.mem_cons_self .., rfl, rfl, id⟩
          · obtain ⟨d', h1, h2, h3, h4⟩ := insertEdge_keeps c v es d (Or.inl h)
            exact ⟨d', List.mem_cons_of_mem _ h1, h2, h3, h4⟩
        · obtain ⟨d', h1, h2, h3, h4⟩ := insertEdge_keeps d v es d (Or.inr rfl)
          exact ⟨d', List.mem_cons_of_mem _ h1, h2, h3, h4⟩

theorem edgeMerge_sound (v : Nat → Bool) (L0 : List IEdge) :
    ∀ (l acc : List IEdge), (∀ x, x ∈ l → x ∈ L0) →
      (∀ c, c ∈ acc → (c.label.eval v = true →
        ∃ r, r ∈ L0 ∧ r.dst = c.dst ∧ r.marks = c.marks ∧ r.label.eval v = true) ∧
        ∃ r, r ∈ L0 ∧ r.dst = c.dst ∧ r.marks = c.marks) →
      ∀ c, c ∈ l.foldl edgeStep acc → (c.label.eval v = true →
        ∃ r, r ∈ L0 ∧ r.dst = c.dst ∧ r.marks = c.marks ∧ r.label.eval v = true) ∧
        ∃ r, r ∈ L0 ∧ r.dst = c.dst ∧ r.marks = c.marks
  | [], _, _, hacc => hacc
  | x :: l, acc, hl, hacc => by
      rw [List.foldl_cons]
      apply edgeMerge_sound v L0 l _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      intro c hc
      rcases mem_insertEdge x c acc hc with h | rfl | ⟨d, hd, h1, h2, rfl⟩
      · exact hacc c h
      · exact ⟨fun hv => ⟨c, hl c (List.mem_cons_self ..), rfl, rfl, hv⟩,
          c, hl c (List.mem_cons_self ..), rfl, rfl⟩
      · refine ⟨fun hv => ?_, (hacc d hd).2⟩
        simp only [Bdd.eval_or, Bool.or_eq_true] at hv
        rcases hv with hv | hv
        · exact (hacc d hd).1 hv
        · exact ⟨x, hl x (List.mem_cons_self ..), h1.symm, h2.symm, hv⟩

theorem edgeMerge_complete (v : Nat → Bool) :
    ∀ (l acc : List IEdge) (r : IEdge), (r ∈ acc ∨ r ∈ l) → r.label.eval v = true →
      ∃ c, c ∈ l.foldl edgeStep acc ∧ c.dst = r.dst ∧ c.marks = r.marks ∧
        c.label.eval v = true
  | [], _, r, h, hv => by
      rcases h with h | h
      · exact ⟨r, h, rfl, rfl, hv⟩
      · exact absurd h List.not_mem_nil
  | x :: l, acc, r, h, hv => by
      rw [List.foldl_cons]
      rcases h with h | h
      · obtain ⟨d', h1, h2, h3, h4⟩ := insertEdge_keeps x v acc r (Or.inl h)
        obtain ⟨c, hc, e1, e2, e3⟩ := edgeMerge_complete v l _ d' (Or.inl h1) (h4 hv)
        exact ⟨c, hc, e1.trans h2, e2.trans h3, e3⟩
      · rcases List.mem_cons.mp h with rfl | h
        · obtain ⟨d', h1, h2, h3, h4⟩ := insertEdge_keeps r v acc r (Or.inr rfl)
          obtain ⟨c, hc, e1, e2, e3⟩ := edgeMerge_complete v l _ d' (Or.inl h1) (h4 hv)
          exact ⟨c, hc, e1.trans h2, e2.trans h3, e3⟩
        · exact edgeMerge_complete v l _ r (Or.inr h) hv

theorem mergeParallel_out (A : GAut) (q : Nat) :
    (mergeParallel A).out q = (A.out q).foldl edgeStep [] := by
  simp only [mergeParallel, GAut.out]
  exact getD_map_edges _ (fun es => es.foldl (fun acc e => insertEdge e acc) []) rfl q

theorem mergeParallel_accepts (A : GAut) (w : IWord) :
    (mergeParallel A).Accepts w ↔ A.Accepts w := by
  constructor
  · refine accepts_of_sim (mergeParallel A) A rfl rfl (fun _ => rfl) ?_ w
    intro q e v he hv
    rw [mergeParallel_out] at he
    obtain ⟨r, hr, h1, h2, h3⟩ := (edgeMerge_sound v (A.out q) (A.out q) [] (fun x hx => hx)
      (fun _ h => absurd h List.not_mem_nil) e he).1 hv
    exact ⟨r, hr, h1, h2, h3⟩
  · refine accepts_of_sim A (mergeParallel A) rfl rfl (fun _ => rfl) ?_ w
    intro q e v he hv
    rw [mergeParallel_out]
    exact edgeMerge_complete v _ [] e (Or.inr he) hv

theorem mergeParallel_wf (A : GAut) (h : A.WF) : (mergeParallel A).WF := by
  refine ⟨by have := h.start; simpa [GAut.numStates, mergeParallel] using this,
    by have := h.marksSize; simpa [GAut.numStates, mergeParallel] using this, fun q e he => ?_,
    fun q m hm => h.smarks q m hm, fun hs q => h.trans hs q⟩
  rw [mergeParallel_out] at he
  obtain ⟨r, hr, h1, h2⟩ := (edgeMerge_sound (fun _ => true) (A.out q) (A.out q) []
    (fun x hx => hx) (fun _ h => absurd h List.not_mem_nil) e he).2
  obtain ⟨d1, d2, d3⟩ := h.edges q r hr
  refine ⟨?_, fun m hm => d2 m (h2 ▸ hm), fun hs => h2 ▸ d3 hs⟩
  rw [← h1]; simpa [GAut.numStates, mergeParallel] using d1

/-! ## The HOA automaton -/

theorem eval_cubeLabel (aps : List String) (v : Valuation) :
    ∀ c : List (Nat × Bool), (cubeLabel c).eval aps v = true ↔
      ∀ x, x ∈ c → indexWord aps (fun _ => v) 0 x.1 = x.2
  | [] => by simp [cubeLabel, Label.eval]
  | [(p, b)] => by
      cases b <;> simp only [cubeLabel] <;>
      cases hp : aps[p]? <;> simp [Label.eval, indexWord, hp]
  | (p, b) :: c :: cs => by
      have ih := eval_cubeLabel aps v (c :: cs)
      have hl : (if b then Label.ap p else .not (.ap p)).eval aps v = true ↔
          indexWord aps (fun _ => v) 0 p = b := by
        cases b <;> cases hp : aps[p]? <;> simp [Label.eval, indexWord, hp]
      simp only [cubeLabel, Label.eval, Bool.and_eq_true, hl, ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩ x (rfl | hx)
        · exact h1
        · exact h2 x hx
      · intro h; exact ⟨h _ (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

theorem eval_cubesLabel (aps : List String) (v : Valuation) :
    ∀ cs : List (List (Nat × Bool)), (cubesLabel cs).eval aps v = true ↔
      ∃ c, c ∈ cs ∧ ∀ x, x ∈ c → indexWord aps (fun _ => v) 0 x.1 = x.2
  | [] => by simp [cubesLabel, Label.eval]
  | [c] => by simp [cubesLabel, eval_cubeLabel]
  | c :: d :: cs => by
      have ih := eval_cubesLabel aps v (d :: cs)
      simp only [cubesLabel, Label.eval, Bool.or_eq_true, eval_cubeLabel, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨c', hc', h⟩)
        · exact ⟨c, Or.inl rfl, h⟩
        · exact ⟨c', Or.inr hc', h⟩
      · rintro ⟨c', (rfl | hc'), h⟩
        · exact Or.inl h
        · exact Or.inr ⟨c', hc', h⟩

/-- The HOA label of a `Bdd` means the `Bdd`. -/
theorem eval_bddLabel (aps : List String) (v : Valuation) (b : Bdd) :
    (bddLabel b).eval aps v = b.eval (indexWord aps (fun _ => v) 0) := by
  have h1 := eval_cubesLabel aps v b.cubes
  have h2 := Bdd.eval_iff_cubes (indexWord aps (fun _ => v) 0) b
  unfold bddLabel
  cases hb : b.eval (indexWord aps (fun _ => v) 0)
  · cases hl : (cubesLabel b.cubes).eval aps v
    · rfl
    · exact absurd (h2.mpr (h1.mp hl)) (by simp [hb])
  · exact h1.mpr (h2.mp hb)

/-- The edge of the HOA automaton for an edge. -/
def toEdge (e : IEdge) : Edge := ⟨e.dst, bddLabel e.label, e.marks⟩

theorem toAut_out (aps : List String) (A : GAut) (q : Nat) :
    (toAut aps A).out q = (A.out q).map toEdge := by
  simp only [toAut, Aut.out, GAut.out, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?,
    List.getElem?_map, Array.getElem?_toList]
  cases A.edges[q]? <;> rfl

theorem toAut_out' (aps : List String) (A : GAut) (q : Nat) :
    (toAut aps A).edges.getD q [] = (A.out q).map toEdge := toAut_out aps A q

theorem toAut_marksOf' (aps : List String) (A : GAut) (q : Nat) :
    (toAut aps A).stateMarks.getD q [] = A.marksOf q := by
  simp [toAut, GAut.marksOf, List.getD_eq_getElem?_getD,
    Array.getD_eq_getD_getElem?, Array.getElem?_toList]

theorem toAut_marksOf (aps : List String) (A : GAut) (q : Nat) :
    (toAut aps A).marksOf q = A.marksOf q := by
  simp [toAut, Aut.marksOf, GAut.marksOf, List.getD_eq_getElem?_getD,
    Array.getD_eq_getD_getElem?, Array.getElem?_toList]

theorem indexWord_at (aps : List String) (w : Word) (i : Nat) :
    indexWord aps (fun _ => w i) 0 = indexWord aps w i := rfl

/-- The HOA automaton with any acceptance condition `c` over the sets of
`A` accepts a word exactly when `A` has a run on its index word whose
visits satisfy `c`. -/
theorem toAut_acc_accepts (aps : List String) (A : GAut) (c : AccCond) (w : Word) :
    ({ toAut aps A with acc := c } : Aut).Accepts w ↔
      ∃ q e, A.IsRun (indexWord aps w) q e ∧
        c.Holds fun j => InfinitelyOften (fun i => j ∈ (e i).marks ∨ j ∈ A.marksOf (q i)) := by
  classical
  constructor
  · rintro ⟨q, e, ⟨hq0, hrun⟩, hacc⟩
    have hex : ∀ i, ∃ e', e' ∈ A.out (q i) ∧ toEdge e' = e i := by
      intro i
      have := (hrun i).1
      rw [Aut.out, toAut_out'] at this
      exact List.mem_map.mp this
    let e' : Nat → IEdge := fun i => Classical.choose (hex i)
    have he' : ∀ i, e' i ∈ A.out (q i) ∧ toEdge (e' i) = e i :=
      fun i => Classical.choose_spec (hex i)
    refine ⟨q, e', ⟨hq0, fun i => ⟨(he' i).1, ?_, ?_⟩⟩, ?_⟩
    · have := (hrun i).2.1; rw [← (he' i).2] at this; exact this
    · have := (hrun i).2.2
      rw [← (he' i).2] at this
      simp only [toEdge, eval_bddLabel, indexWord_at] at this
      exact this
    · have hm : ∀ i, (e i).marks = (e' i).marks := fun i => by rw [← (he' i).2]; rfl
      have hP : (fun j => InfinitelyOften (fun i => j ∈ (e i).marks ∨
          j ∈ ({ toAut aps A with acc := c } : Aut).marksOf (q i))) =
          (fun j => InfinitelyOften (fun i => j ∈ (e' i).marks ∨ j ∈ A.marksOf (q i))) := by
        funext j; simp only [hm, Aut.marksOf, toAut_marksOf']
      unfold Aut.AcceptingRun at hacc
      rw [hP] at hacc; exact hacc
  · rintro ⟨q, e, ⟨hq0, hrun⟩, hacc⟩
    refine ⟨q, fun i => toEdge (e i), ⟨hq0, fun i => ⟨?_, (hrun i).2.1, ?_⟩⟩, ?_⟩
    · rw [Aut.out, toAut_out']; exact List.mem_map_of_mem (hrun i).1
    · simp only [toEdge, eval_bddLabel, indexWord_at]; exact (hrun i).2.2
    · have hP : (fun j => InfinitelyOften (fun i => j ∈ (toEdge (e i)).marks ∨
          j ∈ ({ toAut aps A with acc := c } : Aut).marksOf (q i))) =
          (fun j => InfinitelyOften (fun i => j ∈ (e i).marks ∨ j ∈ A.marksOf (q i))) := by
        funext j; simp only [toEdge, Aut.marksOf, toAut_marksOf']
      unfold Aut.AcceptingRun
      rw [hP]; exact hacc

theorem toAut_accepts (aps : List String) (A : GAut) (w : Word) :
    (toAut aps A).Accepts w ↔ A.Accepts (indexWord aps w) := by
  have h := toAut_acc_accepts aps A (.genBuchi A.numSets) w
  simp only [AccCond.holds_genBuchi] at h
  exact h

theorem toAut_wf (aps : List String) (A : GAut) (h : A.WF) : (toAut aps A).WellFormed := by
  have hn : (toAut aps A).numStates = A.numStates := by simp [toAut, Aut.numStates, GAut.numStates]
  refine ⟨hn ▸ h.start, ?_, fun q _ e he => ?_, fun q _ m hm => ?_, fun hs q => ?_,
    fun i hi => AccCond.sets_genBuchi _ i hi⟩
  · rw [hn, ← h.marksSize]; simp [toAut]
  · rw [toAut_out] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    obtain ⟨d1, d2, d3⟩ := h.edges q e' he'
    exact ⟨hn ▸ d1, d2, d3⟩
  · rw [toAut_marksOf] at hm; exact h.smarks q m hm
  · rw [toAut_marksOf]; exact h.trans hs q

theorem toAut_complete (aps : List String) (A : GAut)
    (h : ∀ q, q < A.numStates → ∀ v, ∃ e, e ∈ A.out q ∧ e.label.eval v = true) :
    (toAut aps A).Complete := by
  intro q hq v
  have hn : (toAut aps A).numStates = A.numStates := by simp [toAut, Aut.numStates, GAut.numStates]
  obtain ⟨e, he, hv⟩ := h q (hn ▸ hq) (indexWord aps (fun _ => v) 0)
  refine ⟨toEdge e, by rw [toAut_out]; exact List.mem_map_of_mem he, ?_⟩
  simp only [toEdge, eval_bddLabel]; exact hv

end Ltl2tgba
