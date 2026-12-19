/-
Module: Proofs — state-based acceptance and completion

* `toStateBased_spec`: remembering the marks of the incoming edge in the
  state keeps the language (acceptance is shifted by one position);
* `complete_spec`: the completed automaton is complete and has the same
  language: an accepting run never enters the sink, which has no marks.
  When the start state has no edge, both languages are empty
  (`rejecting_spec`).
-/

import Ltl2tgba.Proof.Degen

namespace Ltl2tgba

/-! ## State-based acceptance -/

theorem stateBased_accepts (A : GAut) (htr : ∀ q, A.marksOf q = [])
    (hb : ∀ q e, e ∈ A.out q → ∀ m, m ∈ e.marks → m < A.numSets) (w : IWord) :
    (stateBasedSAut A).Accepts w ↔ A.Accepts w := by
  classical
  constructor
  · rintro ⟨s, E, ⟨hs0, hrun⟩, hacc⟩
    have hex : ∀ i, ∃ ed, ed ∈ A.out (s i).1 ∧ ((ed.dst, ed.marks), ed.label, []) = E i := by
      intro i; exact List.mem_map.mp (hrun i).1
    let ED : Nat → IEdge := fun i => Classical.choose (hex i)
    have hED : ∀ i, _ := fun i => Classical.choose_spec (hex i)
    have hnext : ∀ i, s (i + 1) = ((ED i).dst, (ED i).marks) := by
      intro i; rw [← (hrun i).2.1, ← (hED i).2]
    refine ⟨fun i => (s i).1, ED, ⟨by show (s 0).1 = A.start; rw [hs0]; rfl,
      fun i => ⟨(hED i).1, by show (ED i).dst = (s (i + 1)).1; rw [hnext], ?_⟩⟩, ?_⟩
    · have := (hrun i).2.2; rw [← (hED i).2] at this; exact this
    · intro j hj n
      obtain ⟨m, hm, h⟩ := hacc j hj (n + 1)
      rcases h with h | h
      · rw [← (hED m).2] at h; exact absurd h List.not_mem_nil
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp only [stateBasedSAut, List.mem_filter, hnext] at h
        exact ⟨m', by omega, Or.inl h.1⟩
  · rintro ⟨q, ED, ⟨hq0, hrun⟩, hacc⟩
    let s : Nat → Nat × List Nat := fun i =>
      match i with
      | 0 => (A.start, [])
      | i + 1 => ((ED i).dst, (ED i).marks)
    have hs1 : ∀ i, (s i).1 = q i := by
      intro i
      cases i with
      | zero => exact hq0.symm
      | succ i => exact (hrun i).2.1
    let E : Nat → (Nat × List Nat) × Bdd × List Nat := fun i => (s (i + 1), (ED i).label, [])
    refine ⟨s, E, ⟨rfl, fun i => ⟨?_, rfl, (hrun i).2.2⟩⟩, ?_⟩
    · exact List.mem_map.mpr ⟨ED i, by rw [hs1]; exact (hrun i).1, rfl⟩
    · intro j hj n
      obtain ⟨m, hm, h⟩ := hacc j hj n
      have h' : j ∈ (ED m).marks := by
        rcases h with h | h
        · exact h
        · rw [htr] at h; exact absurd h List.not_mem_nil
      refine ⟨m + 1, by omega, Or.inr ?_⟩
      simp only [stateBasedSAut, List.mem_filter, decide_eq_true_eq]
      exact ⟨h', hb _ _ (hrun m).1 j h'⟩

theorem toStateBased_spec (A : GAut) (limit : Nat) (B : GAut) (hwf : A.WF)
    (htr : A.stateBased = false) (h : toStateBased A limit = .ok B) :
    (∀ w, B.Accepts w ↔ A.Accepts w) ∧ B.numSets = A.numSets ∧ B.WF ∧ B.stateBased = true := by
  unfold toStateBased at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨sts, G⟩ := r
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hf := explore_facts (stateBasedSAut A) limit true sts G hr
    refine ⟨fun w => (explore_correct _ limit true sts G hr w).trans
      (stateBased_accepts A (hwf.trans htr) (fun q e he => (hwf.edges q e he).2.1) w),
      hf.1.numSets, ?_, hf.2⟩
    refine explore_wf (stateBasedSAut A) limit true sts G hr ?_ ?_ ?_ (fun h => by simp at h)
    · intro s x hx m hm
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      exact absurd hm List.not_mem_nil
    · intro s m hm
      simp only [stateBasedSAut, List.mem_filter, decide_eq_true_eq] at hm
      exact hm.2
    · intro _ s x hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      rfl

/-! ## Completion -/

/-- Every state has an enabled edge for every letter. -/
def GAut.Complete (A : GAut) : Prop :=
  ∀ q, q < A.numStates → ∀ v, ∃ e, e ∈ A.out q ∧ e.label.eval v = true

theorem eval_foldOr (v : Nat → Bool) :
    ∀ (es : List IEdge) (b : Bdd),
      (es.foldl (fun (acc : Bdd) e => acc.or e.label) b).eval v = true ↔
        b.eval v = true ∨ ∃ e, e ∈ es ∧ e.label.eval v = true
  | [], b => by simp
  | e :: es, b => by
      rw [List.foldl_cons, eval_foldOr v es, Bdd.eval_or]
      simp only [Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨e', he', h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨e, Or.inl rfl, h⟩
        · exact Or.inr ⟨e', Or.inr he', h⟩
      · rintro (h | ⟨e', (rfl | he'), h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨e', he', h⟩

theorem eval_missing (v : Nat → Bool) (es : List IEdge) :
    (missing es).eval v = true ↔ ¬ ∃ e, e ∈ es ∧ e.label.eval v = true := by
  unfold missing
  rw [Bdd.eval_not]
  have := eval_foldOr v es .ff
  simp only [Bdd.eval, Bool.false_eq_true, false_or] at this
  rw [← this]
  cases (es.foldl (fun (acc : Bdd) e => acc.or e.label) Bdd.ff).eval v <;> simp

theorem enabled_of_missing_ff (v : Nat → Bool) (es : List IEdge) (h : missing es = .ff) :
    ∃ e, e ∈ es ∧ e.label.eval v = true :=
  Classical.byContradiction fun hn => by
    have := (eval_missing v es).mpr hn
    rw [h] at this; simp [Bdd.eval] at this

theorem addSink_out (B : GAut) (q : Nat) :
    (addSink B).out q =
      if q < B.numStates then
        (if missing (B.out q) = .ff then B.out q
         else B.out q ++ [⟨B.numStates, missing (B.out q), []⟩])
      else if q = B.numStates then [⟨B.numStates, .tt, []⟩] else [] := by
  simp only [addSink, GAut.out, GAut.numStates, Array.getD_eq_getD_getElem?, Array.getElem?_push,
    Array.size_map, Array.getElem?_map]
  by_cases hq : q < B.edges.size
  · simp [hq, Nat.ne_of_lt hq]
  · by_cases he : q = B.edges.size
    · simp [he]
    · simp [hq, he]

theorem addSink_marksOf (B : GAut) (hs : B.stateMarks.size = B.numStates) (q : Nat) :
    (addSink B).marksOf q = if q < B.numStates then B.marksOf q else [] := by
  simp only [addSink, GAut.marksOf, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  by_cases hq : q < B.numStates
  · simp [hq, Nat.ne_of_lt (hs ▸ hq)]
  · have : B.stateMarks[q]? = none := Array.getElem?_eq_none (by omega)
    simp only [hq, this, ite_false]
    split <;> rfl

theorem addSink_numStates (B : GAut) : (addSink B).numStates = B.numStates + 1 := by
  simp [addSink, GAut.numStates]

theorem addSink_spec (B : GAut) (hwf : B.WF) (hk : 1 ≤ B.numSets) :
    (∀ w, (addSink B).Accepts w ↔ B.Accepts w) ∧ (addSink B).WF ∧ (addSink B).Complete := by
  classical
  have hms := hwf.marksSize
  refine ⟨fun w => ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨q, e, ⟨hq0, hrun⟩, hacc⟩
    -- an accepting run never reaches the sink
    have hsink : ∀ i, q i = B.numStates → ∀ d, q (i + d) = B.numStates ∧
        e (i + d) = ⟨B.numStates, .tt, []⟩ := by
      intro i hi d
      induction d with
      | zero =>
          have := (hrun i).1
          rw [addSink_out, hi] at this
          simp only [Nat.lt_irrefl, ite_false, ite_true, List.mem_singleton] at this
          exact ⟨hi, this⟩
      | succ d ih =>
          have hq' : q (i + d + 1) = B.numStates := by rw [← (hrun (i + d)).2.1, ih.2]
          have := (hrun (i + d + 1)).1
          rw [addSink_out, hq'] at this
          simp only [Nat.lt_irrefl, ite_false, ite_true, List.mem_singleton] at this
          exact ⟨hq', this⟩
    have hlt : ∀ i, q i < B.numStates := by
      intro i
      have hle : q i ≤ B.numStates := by
        cases i with
        | zero => rw [hq0]; exact Nat.le_of_lt hwf.start
        | succ i =>
            rw [← (hrun i).2.1]
            have hm := (hrun i).1
            rw [addSink_out] at hm
            split at hm
            · split at hm
              · exact Nat.le_of_lt (hwf.edges _ _ hm).1
              · rcases List.mem_append.mp hm with hm | hm
                · exact Nat.le_of_lt (hwf.edges _ _ hm).1
                · simp only [List.mem_singleton] at hm; rw [hm]; exact Nat.le_refl _
            · split at hm
              · simp only [List.mem_singleton] at hm; rw [hm]; exact Nat.le_refl _
              · exact absurd hm List.not_mem_nil
      rcases Nat.lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        obtain ⟨m, hm, hmk⟩ := hacc 0 (by show 0 < B.numSets; omega) i
        obtain ⟨hqm, hem⟩ := hsink i h (m - i)
        rw [Nat.add_sub_cancel' hm] at hqm hem
        rcases hmk with hmk | hmk
        · rw [hem] at hmk; exact absurd hmk List.not_mem_nil
        · rw [addSink_marksOf B hms, hqm] at hmk; simp at hmk
    have hin : ∀ i, e i ∈ B.out (q i) := by
      intro i
      have hm := (hrun i).1
      rw [addSink_out] at hm
      simp only [hlt i, ite_true] at hm
      split at hm
      · exact hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact hm
        · simp only [List.mem_singleton] at hm
          have := (hrun i).2.1
          rw [hm] at this
          exact absurd (this ▸ hlt (i + 1)) (Nat.lt_irrefl _)
    refine ⟨q, e, ⟨hq0, fun i => ⟨hin i, (hrun i).2.1, (hrun i).2.2⟩⟩, fun j hj n => ?_⟩
    obtain ⟨m, hm, h⟩ := hacc j hj n
    refine ⟨m, hm, ?_⟩
    rcases h with h | h
    · exact Or.inl h
    · rw [addSink_marksOf B hms] at h; simp only [hlt m, ite_true] at h; exact Or.inr h
  · refine accepts_of_sim B (addSink B) rfl rfl (fun q => ?_) (fun q e v he hv => ?_) w
    · rw [addSink_marksOf B hms]
      split
      · rfl
      · simp only [GAut.marksOf, Array.getD_eq_getD_getElem?]
        rw [Array.getElem?_eq_none (by omega)]; rfl
    · refine ⟨e, ?_, rfl, rfl, hv⟩
      rw [addSink_out]
      simp only [B.lt_of_mem_out he, ite_true]
      split
      · exact he
      · exact List.mem_append_left _ he
  · rw [addSink_numStates]; simp only [addSink]; have := hwf.start; omega
  · rw [addSink_numStates]; simp [addSink, hms]
  · intro q e he
    rw [addSink_out] at he
    rw [addSink_numStates]
    have hsb : (addSink B).stateBased = B.stateBased := rfl
    have hns : (addSink B).numSets = B.numSets := rfl
    rw [hsb, hns]
    split at he
    · split at he
      · obtain ⟨d1, d2, d3⟩ := hwf.edges q e he; exact ⟨by omega, d2, d3⟩
      · rcases List.mem_append.mp he with he | he
        · obtain ⟨d1, d2, d3⟩ := hwf.edges q e he; exact ⟨by omega, d2, d3⟩
        · simp only [List.mem_singleton] at he; subst he
          exact ⟨Nat.lt_succ_self _, fun m hm => absurd hm List.not_mem_nil, fun _ => rfl⟩
    · split at he
      · simp only [List.mem_singleton] at he; subst he
        exact ⟨Nat.lt_succ_self _, fun m hm => absurd hm List.not_mem_nil, fun _ => rfl⟩
      · exact absurd he List.not_mem_nil
  · intro q m hm
    rw [addSink_marksOf B hms] at hm
    split at hm
    · exact hwf.smarks q m hm
    · exact absurd hm List.not_mem_nil
  · intro hs q
    rw [addSink_marksOf B hms]
    split
    · exact hwf.trans hs q
    · rfl
  · intro q hq v
    rw [addSink_numStates] at hq
    rw [addSink_out]
    by_cases hlt : q < B.numStates
    · simp only [hlt, ite_true]
      split
      · rename_i hm; exact enabled_of_missing_ff v _ hm
      · by_cases hex : ∃ e, e ∈ B.out q ∧ e.label.eval v = true
        · obtain ⟨e, he, hv⟩ := hex; exact ⟨e, List.mem_append_left _ he, hv⟩
        · exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl),
            (eval_missing v _).mpr hex⟩
    · have : q = B.numStates := by omega
      subst this
      simp only [Nat.lt_irrefl, ite_false, ite_true]
      exact ⟨⟨B.numStates, .tt, []⟩, List.mem_singleton.mpr rfl, rfl⟩

theorem bump_spec (A : GAut) (hwf : A.WF) :
    (∀ w, (bump A).Accepts w ↔ A.Accepts w) ∧ (bump A).WF ∧ 1 ≤ (bump A).numSets ∧
      (bump A).stateBased = A.stateBased ∧ (A.numSets ≠ 0 → (bump A).numSets = A.numSets) := by
  classical
  unfold bump
  split
  · rename_i h0
    -- every run of a run-accepting automaton is accepting after the change
    have hstates : ∀ q e (w : IWord), A.IsRun w q e → ∀ i, q i < A.numStates := by
      intro q e w hr i
      cases i with
      | zero => rw [hr.1]; exact hwf.start
      | succ i => rw [← (hr.2 i).2.1]; exact (hwf.edges _ _ (hr.2 i).1).1
    split
    · rename_i hsb
      let B : GAut := { A with stateMarks := A.stateMarks.map fun _ => [0], numSets := 1 }
      have hmk : ∀ q, q < A.numStates → B.marksOf q = [0] := by
        intro q hq
        simp only [B, GAut.marksOf, Array.getD_eq_getD_getElem?, Array.getElem?_map,
          Array.getElem?_eq_getElem (hwf.marksSize ▸ hq : q < A.stateMarks.size)]
        rfl
      refine ⟨fun w => ⟨fun ⟨q, e, hr, _⟩ => ⟨q, e, hr, fun j hj => by
          simp only [h0] at hj ⊢; omega⟩,
        fun ⟨q, e, hr, _⟩ => ⟨q, e, hr, fun j hj n => ⟨n, Nat.le_refl _, Or.inr (by
          have : j = 0 := by simpa [B] using hj
          subst this; rw [hmk _ (hstates q e w hr n)]; exact List.mem_singleton.mpr rfl)⟩⟩⟩,
        ⟨?_, ?_, fun q e he => ?_, fun q m hm => ?_, fun hs => by simp_all⟩, by simp,
        rfl, fun h => absurd h0 h⟩
      · simpa [B, GAut.numStates] using hwf.start
      · simpa [B, GAut.numStates] using hwf.marksSize
      · obtain ⟨d1, d2, d3⟩ := hwf.edges q e he
        refine ⟨d1, fun m hm => ?_, d3⟩
        have := d2 m hm; simp [h0] at this
      · have hq : q < A.numStates := by
          have := (show B.stateMarks.size = B.numStates by simpa [B, GAut.numStates] using
            hwf.marksSize)
          exact B.lt_of_mem_marks this hm
        rw [hmk q hq] at hm
        simp only [List.mem_singleton] at hm; subst hm; simp
    · rename_i hsb
      let f : IEdge → IEdge := fun e => { e with marks := [0] }
      let B : GAut := { A with edges := A.edges.map (·.map f), numSets := 1 }
      have hout : ∀ q, B.out q = (A.out q).map f := fun q => getD_map_edges _ _ rfl q
      refine ⟨fun w => ⟨?_, ?_⟩, ⟨?_, ?_, fun q e he => ?_, fun q m hm => ?_, fun hs q => ?_⟩,
        by simp, rfl, fun h => absurd h0 h⟩
      · rintro ⟨q, e, ⟨hq0, hrun⟩, _⟩
        have hex : ∀ i, ∃ e', e' ∈ A.out (q i) ∧ f e' = e i := by
          intro i; have := (hrun i).1; rw [hout] at this; exact List.mem_map.mp this
        let e' : Nat → IEdge := fun i => Classical.choose (hex i)
        have he' : ∀ i, _ := fun i => Classical.choose_spec (hex i)
        refine ⟨q, e', ⟨hq0, fun i => ⟨(he' i).1, ?_, ?_⟩⟩, fun j hj => by
          simp only [h0] at hj; omega⟩
        · have := (hrun i).2.1; rw [← (he' i).2] at this; exact this
        · have := (hrun i).2.2; rw [← (he' i).2] at this; exact this
      · rintro ⟨q, e, ⟨hq0, hrun⟩, _⟩
        refine ⟨q, fun i => f (e i), ⟨hq0, fun i => ⟨?_, (hrun i).2.1, (hrun i).2.2⟩⟩, ?_⟩
        · rw [hout]; exact List.mem_map_of_mem (hrun i).1
        · intro j hj n
          exact ⟨n, Nat.le_refl _, Or.inl (by simp only [f]; simp at hj; simp [hj])⟩
      · simpa [B, GAut.numStates] using hwf.start
      · simpa [B, GAut.numStates] using hwf.marksSize
      · rw [hout] at he
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact ⟨by simpa [B, GAut.numStates] using (hwf.edges q e' he').1,
          fun m hm => by simp [f] at hm; simp [hm], fun hs => by simp_all [B]⟩
      · change m ∈ A.marksOf q at hm
        rw [hwf.trans (by simpa using hsb) q] at hm; exact absurd hm List.not_mem_nil
      · exact hwf.trans (by simpa using hsb) q
  · rename_i h0
    exact ⟨fun _ => Iff.rfl, hwf, by omega, rfl, fun _ => rfl⟩

/-- An automaton whose start state has no edge has no run. -/
theorem not_accepts_of_out_start (A : GAut) (h : A.out A.start = []) (w : IWord) :
    ¬ A.Accepts w := by
  rintro ⟨q, e, ⟨hq0, hrun⟩, _⟩
  have := (hrun 0).1
  rw [hq0, h] at this
  exact List.not_mem_nil this

theorem rejecting_spec (A : GAut) (h : A.out A.start = []) :
    (∀ w, (rejecting A).Accepts w ↔ A.Accepts w) ∧ (rejecting A).WF ∧
      (rejecting A).Complete ∧ (rejecting A).stateBased = A.stateBased ∧
      (A.numSets ≠ 0 → (rejecting A).numSets = A.numSets) := by
  have hout : ∀ q, (rejecting A).out q = if q = 0 then [⟨0, .tt, []⟩] else [] := by
    intro q
    cases q with
    | zero => rfl
    | succ q => simp [rejecting, GAut.out, Array.getD_eq_getD_getElem?]
  have hmk : ∀ q, (rejecting A).marksOf q = [] := by
    intro q
    cases q with
    | zero => rfl
    | succ q => simp [rejecting, GAut.marksOf, Array.getD_eq_getD_getElem?]
  refine ⟨fun w => ⟨?_, fun hA => absurd hA (not_accepts_of_out_start A h w)⟩,
    ⟨by simp [rejecting, GAut.numStates], by simp [rejecting, GAut.numStates],
      fun q e he => ?_, fun q m hm => by rw [hmk] at hm; exact absurd hm List.not_mem_nil,
      fun _ q => hmk q⟩, fun q hq v => ?_, rfl, fun h0 => by simp [rejecting, h0]⟩
  · rintro ⟨q, e, ⟨_, hrun⟩, hacc⟩
    have hpos : 0 < (rejecting A).numSets := by
      simp only [rejecting]; split <;> omega
    obtain ⟨m, _, hm⟩ := hacc 0 hpos 0
    have he := (hrun m).1
    rw [hout] at he
    split at he
    · simp only [List.mem_singleton] at he
      rw [he, hmk] at hm
      simp at hm
    · exact absurd he List.not_mem_nil
  · rw [hout] at he
    split at he
    · simp only [List.mem_singleton] at he
      subst he
      exact ⟨by simp [rejecting, GAut.numStates], fun m hm => absurd hm List.not_mem_nil,
        fun _ => rfl⟩
    · exact absurd he List.not_mem_nil
  · have hq0 : q = 0 := by simp [rejecting, GAut.numStates] at hq; omega
    subst hq0
    exact ⟨⟨0, .tt, []⟩, by rw [hout]; simp, rfl⟩

theorem complete_spec (A : GAut) (hwf : A.WF) :
    (∀ w, (complete A).Accepts w ↔ A.Accepts w) ∧ (complete A).WF ∧ (complete A).Complete ∧
      (complete A).stateBased = A.stateBased ∧
      (A.numSets ≠ 0 → (complete A).numSets = A.numSets) := by
  unfold complete
  split
  · rename_i hall
    refine ⟨fun _ => Iff.rfl, hwf, fun q hq v => ?_, rfl, fun _ => rfl⟩
    have := (Array.all_eq_true.mp hall) q hq
    simp only [decide_eq_true_eq] at this
    have hout : A.out q = A.edges[q] := by
      simp [GAut.out, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hq]
    rw [hout]
    exact enabled_of_missing_ff v _ this
  · split
    · rename_i h0
      exact rejecting_spec A h0
    · obtain ⟨b1, b2, b3, b4, b5⟩ := bump_spec A hwf
      obtain ⟨s1, s2, s3⟩ := addSink_spec (bump A) b2 b3
      exact ⟨fun w => (s1 w).trans (b1 w), s2, s3, b4, b5⟩

end Ltl2tgba
