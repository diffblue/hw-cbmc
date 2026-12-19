/-
Module: Proofs — well-formedness of explored automata, and Büchi
acceptance

* `explore_wf`: an explored automaton is well formed when the symbolic
  marks are below the number of sets;
* `degen_accepts`: degeneralization keeps the language.  A level wraps
  around only after passing every level, and it can pass level `j` only on
  an edge that carries set `j`; conversely, when every set recurs, the
  level never gets stuck;
* `toBuchi_spec`: `toBuchi` keeps the language and produces one set.
-/

import Ltl2tgba.Proof.Explore
import Ltl2tgba.Proof.Post

namespace Ltl2tgba

theorem GAut.lt_of_mem_out (A : GAut) {q : Nat} {e : IEdge} (h : e ∈ A.out q) :
    q < A.numStates := by
  unfold GAut.out at h
  rw [Array.getD_eq_getD_getElem?] at h
  unfold GAut.numStates
  by_cases hq : q < A.edges.size
  · exact hq
  · rw [Array.getElem?_eq_none (by omega)] at h
    exact absurd h List.not_mem_nil

theorem GAut.lt_of_mem_marks (A : GAut) (hs : A.stateMarks.size = A.numStates) {q m : Nat}
    (h : m ∈ A.marksOf q) : q < A.numStates := by
  unfold GAut.marksOf at h
  rw [Array.getD_eq_getD_getElem?] at h
  by_cases hq : q < A.numStates
  · exact hq
  · rw [Array.getElem?_eq_none (by omega)] at h
    exact absurd h List.not_mem_nil

theorem explore_wf {σ : Type} [BEq σ] [LawfulBEq σ] [Hashable σ] (A : SAut σ) (limit : Nat)
    (sb : Bool) (sts : Array σ) (G : GAut) (h : explore A limit sb = .ok (sts, G))
    (hm : ∀ s x, x ∈ A.succ s → ∀ m, m ∈ x.2.2 → m < A.numSets)
    (hsm : ∀ s m, m ∈ A.smarks s → m < A.numSets)
    (hsb : sb = true → ∀ s x, x ∈ A.succ s → x.2.2 = [])
    (htr : sb = false → ∀ s, A.smarks s = []) : G.WF := by
  obtain ⟨hf, hsbG⟩ := explore_facts A limit sb sts G h
  have hsize : G.numStates = sts.size := hf.size
  refine ⟨?_, hf.marksSize.trans hsize.symm, fun q e he => ?_, fun q m hmq => ?_, fun hs q => ?_⟩
  · rw [hf.start, hsize]; exact (Array.getElem?_eq_some_iff.mp hf.init).1
  · have hq := G.lt_of_mem_out he
    obtain ⟨s, hs⟩ : ∃ s, sts[q]? = some s := ⟨_, Array.getElem?_eq_getElem (hsize ▸ hq)⟩
    obtain ⟨x, hx, hl, hmk, hd⟩ := (hf.edges q s hs).2 e he
    refine ⟨hsize ▸ (Array.getElem?_eq_some_iff.mp hd).1, fun m hmm => ?_, fun hb => ?_⟩
    · rw [hf.numSets]; exact hm s x hx m (hmk ▸ hmm)
    · rw [hmk]; exact hsb (hsbG ▸ hb) s x hx
  · have hq := G.lt_of_mem_marks (hf.marksSize.trans hsize.symm) hmq
    obtain ⟨s, hs⟩ : ∃ s, sts[q]? = some s := ⟨_, Array.getElem?_eq_getElem (hsize ▸ hq)⟩
    rw [hf.marks q s hs] at hmq
    rw [hf.numSets]; exact hsm s m hmq
  · by_cases hq : q < G.numStates
    · obtain ⟨s, hst⟩ : ∃ s, sts[q]? = some s := ⟨_, Array.getElem?_eq_getElem (hsize ▸ hq)⟩
      rw [hf.marks q s hst]; exact htr (hsbG ▸ hs) s
    · cases hmq : G.marksOf q with
      | nil => rfl
      | cons m _ =>
          exact absurd (G.lt_of_mem_marks (hf.marksSize.trans hsize.symm)
            (m := m) (by rw [hmq]; exact List.mem_cons_self ..)) hq

/-! ## Levels -/

theorem advance_ge (k : Nat) (M : List Nat) (l : Nat) : l ≤ advance k M l := by
  unfold advance
  split
  · have := advance_ge k M (l + 1); omega
  · exact Nat.le_refl _
termination_by k - l
decreasing_by omega

theorem advance_le (k : Nat) (M : List Nat) (l : Nat) (h : l ≤ k) : advance k M l ≤ k := by
  unfold advance
  split
  · rename_i hc; exact advance_le k M (l + 1) hc.1
  · exact h
termination_by k - l
decreasing_by omega

theorem advance_gt (k : Nat) (M : List Nat) (l : Nat) (h1 : l < k) (h2 : l ∈ M) :
    l < advance k M l := by
  have e : advance k M l = advance k M (l + 1) := by rw [advance.eq_1]; simp [h1, h2]
  have := advance_ge k M (l + 1); omega

theorem advance_le_of_not_mem (k : Nat) (M : List Nat) (l j : Nat) (hl : l ≤ j) (hj : j ∉ M) :
    advance k M l ≤ j := by
  unfold advance
  split
  · rename_i hc
    have : l ≠ j := fun he => hj (he ▸ hc.2)
    exact advance_le_of_not_mem k M (l + 1) j (by omega) hj
  · exact hl
termination_by k - l
decreasing_by omega

/-- The level after an edge with marks `M`, and whether the edge wraps. -/
def nextLevel (k : Nat) (M : List Nat) (l : Nat) : Nat :=
  if advance k M l = k then 0 else advance k M l

theorem degen_succ (A : GAut) (s : Nat × Nat) (x : (Nat × Nat) × Bdd × List Nat) :
    x ∈ (degenSAut A).succ s ↔ ∃ e, e ∈ A.out s.1 ∧
      x = ((e.dst, nextLevel A.numSets (e.marks ++ A.marksOf s.1) s.2), e.label,
        if advance A.numSets (e.marks ++ A.marksOf s.1) s.2 = A.numSets then [0] else []) := by
  simp only [degenSAut, List.mem_map, nextLevel]
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨e, he, ?_⟩
    split <;> simp_all
  · rintro ⟨e, he, rfl⟩
    refine ⟨e, he, ?_⟩
    split <;> simp_all

/-- Degeneralization keeps the language. -/
theorem degen_accepts (A : GAut) (w : IWord) :
    (degenSAut A).Accepts w ↔ A.Accepts w := by
  classical
  let k := A.numSets
  constructor
  · rintro ⟨s, e, ⟨hs0, hrun⟩, hacc⟩
    have hex : ∀ i, ∃ ed, ed ∈ A.out (s i).1 ∧
        e i = ((ed.dst, nextLevel k (ed.marks ++ A.marksOf (s i).1) (s i).2), ed.label,
          if advance k (ed.marks ++ A.marksOf (s i).1) (s i).2 = k then [0] else []) :=
      fun i => (degen_succ A (s i) (e i)).mp (hrun i).1
    let ED : Nat → IEdge := fun i => Classical.choose (hex i)
    have hED : ∀ i, _ := fun i => Classical.choose_spec (hex i)
    let M : Nat → List Nat := fun i => (ED i).marks ++ A.marksOf (s i).1
    have hnext : ∀ i, s (i + 1) = ((ED i).dst, nextLevel k (M i) (s i).2) := by
      intro i; rw [← (hrun i).2.1, (hED i).2]
    have hwrap : ∀ i, 0 ∈ (e i).2.2 → advance k (M i) (s i).2 = k := by
      intro i h
      rw [(hED i).2] at h
      simp only at h
      split at h
      · assumption
      · exact absurd h List.not_mem_nil
    refine ⟨fun i => (s i).1, ED, ⟨by show (s 0).1 = A.start; rw [hs0]; rfl,
      fun i => ⟨(hED i).1, ?_, ?_⟩⟩, ?_⟩
    · show (ED i).dst = (s (i + 1)).1; rw [hnext]
    · have := (hrun i).2.2; rw [(hED i).2] at this; exact this
    · intro j hj n
      -- the next wrap at or after n
      obtain ⟨w1, hw1, h1⟩ := hacc 0 (by simp [degenSAut]) n
      have h1' : 0 ∈ (e w1).2.2 := by
        rcases h1 with h1 | h1
        · exact h1
        · simp [degenSAut] at h1
      obtain ⟨w2, hw2, h2⟩ := hacc 0 (by simp [degenSAut]) (w1 + 1)
      have h2' : 0 ∈ (e w2).2.2 := by
        rcases h2 with h2 | h2
        · exact h2
        · simp [degenSAut] at h2
      have hl0 : (s (w1 + 1)).2 = 0 := by
        rw [hnext]; simp only [nextLevel, hwrap w1 h1', ite_true]
      -- from a level at most j, a wrap needs set j on the way
      have key : ∀ d t, (s t).2 ≤ j → advance k (M (t + d)) (s (t + d)).2 = k →
          ∃ t', t ≤ t' ∧ t' ≤ t + d ∧ j ∈ M t' := by
        intro d
        induction d with
        | zero =>
            intro t hl hw
            by_cases hjm : j ∈ M t
            · exact ⟨t, Nat.le_refl _, Nat.le_refl _, hjm⟩
            · have := advance_le_of_not_mem k (M t) _ j hl hjm
              simp only [Nat.add_zero] at hw
              omega
        | succ d ih =>
            intro t hl hw
            by_cases hjm : j ∈ M t
            · exact ⟨t, Nat.le_refl _, by omega, hjm⟩
            · have hl' : (s (t + 1)).2 ≤ j := by
                rw [hnext]
                simp only [nextLevel]
                split
                · omega
                · exact advance_le_of_not_mem k (M t) _ j hl hjm
              obtain ⟨t', h1, h2, h3⟩ := ih (t + 1) hl'
                (by have e : t + 1 + d = t + (d + 1) := by omega
                    rw [e]; exact hw)
              exact ⟨t', by omega, by omega, h3⟩
      obtain ⟨t', ht1, _, ht3⟩ := key (w2 - (w1 + 1)) (w1 + 1) (by rw [hl0]; omega)
        (by rw [Nat.add_sub_cancel' hw2]; exact hwrap w2 h2')
      exact ⟨t', by omega, List.mem_append.mp ht3⟩
  · rintro ⟨q, ED, ⟨hq0, hrun⟩, hacc⟩
    let M : Nat → List Nat := fun i => (ED i).marks ++ A.marksOf (q i)
    let L : Nat → Nat := fun n => Nat.rec (motive := fun _ => Nat) 0 (fun i l => nextLevel k (M i) l) n
    have hL : ∀ i, L (i + 1) = nextLevel k (M i) (L i) := fun _ => rfl
    let s : Nat → Nat × Nat := fun i => (q i, L i)
    let e : Nat → (Nat × Nat) × Bdd × List Nat := fun i =>
      (((ED i).dst, nextLevel k (M i) (L i)), (ED i).label,
        if advance k (M i) (L i) = k then [0] else [])
    refine ⟨s, e, ⟨by show (q 0, L 0) = (A.start, 0); rw [hq0]; rfl,
      fun i => ⟨?_, ?_, (hrun i).2.2⟩⟩, ?_⟩
    · exact (degen_succ A (s i) (e i)).mpr ⟨ED i, (hrun i).1, rfl⟩
    · show (((ED i).dst, nextLevel k (M i) (L i)) : Nat × Nat) = (q (i + 1), L (i + 1))
      rw [hL, (hrun i).2.1]
    · intro j hj n
      simp only [degenSAut] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      refine Classical.byContradiction fun hfin => ?_
      have hnw : ∀ m, n ≤ m → advance k (M m) (L m) ≠ k := by
        intro m hm hw
        exact hfin ⟨m, hm, Or.inl (by simp [e, hw])⟩
      have hstep : ∀ m, n ≤ m → L (m + 1) = advance k (M m) (L m) := by
        intro m hm; rw [hL]; simp only [nextLevel, hnw m hm, ite_false]
      have hbound : ∀ m, L m ≤ k := by
        intro m
        induction m with
        | zero => exact Nat.zero_le _
        | succ m ih =>
            rw [hL]; simp only [nextLevel]
            split
            · exact Nat.zero_le _
            · exact advance_le k _ _ ih
      have hlt : ∀ m, n ≤ m → L (m + 1) < k := by
        intro m hm
        have := advance_le k (M m) (L m) (hbound m)
        rw [hstep m hm]; have := hnw m hm; omega
      have hmono : ∀ d t, n ≤ t → L t ≤ L (t + d) := by
        intro d
        induction d with
        | zero => intro t _; exact Nat.le_refl _
        | succ d ih =>
            intro t ht
            have := ih t ht
            rw [← Nat.add_assoc, hstep _ (by omega)]
            exact Nat.le_trans this (advance_ge k _ _)
      have hreach : ∀ d, d ≤ k → ∃ t, n + 1 ≤ t ∧ d ≤ L t := by
        intro d
        induction d with
        | zero => intro _; exact ⟨n + 1, Nat.le_refl _, Nat.zero_le _⟩
        | succ d ih =>
            intro hd
            obtain ⟨t, ht, hdt⟩ := ih (by omega)
            by_cases hgt : d + 1 ≤ L t
            · exact ⟨t, ht, hgt⟩
            · have hdl : L t = d := by omega
              obtain ⟨t', ht', hm'⟩ := hacc d (by omega) t
              have hd' : d ∈ M t' := List.mem_append.mpr hm'
              have hmt := hmono (t' - t) t (by omega)
              rw [Nat.add_sub_cancel' ht'] at hmt
              by_cases hgt' : d + 1 ≤ L t'
              · exact ⟨t', by omega, hgt'⟩
              · have hdl' : L t' = d := by omega
                have := advance_gt k (M t') (L t') (by omega) (hdl' ▸ hd')
                refine ⟨t' + 1, by omega, ?_⟩
                rw [hstep t' (by omega)]; omega
      obtain ⟨t, ht, hkt⟩ := hreach k (Nat.le_refl _)
      have := hlt (t - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      omega

/-- `toBuchi` keeps the language of a well-formed transition-based
automaton and produces one acceptance set. -/
theorem toBuchi_spec (A : GAut) (limit : Nat) (B : GAut) (hwf : A.WF)
    (htr : A.stateBased = false) (h : toBuchi A limit = .ok B) :
    (∀ w, B.Accepts w ↔ A.Accepts w) ∧ B.numSets = 1 ∧ B.WF ∧ B.stateBased = false := by
  classical
  unfold toBuchi at h
  split at h
  · rename_i h0
    cases h
    let f : IEdge → IEdge := fun e => { e with marks := [0] }
    have hout : ∀ q, GAut.out { A with edges := A.edges.map (·.map f), numSets := 1 } q =
        (A.out q).map f := fun q => getD_map_edges _ _ rfl q
    refine ⟨fun w => ⟨?_, ?_⟩, rfl, ⟨?_, ?_, fun q e he => ?_, fun q m hm => ?_, fun hs q => ?_⟩,
      htr⟩
    · rintro ⟨q, e, ⟨hq0, hrun⟩, _⟩
      have hex : ∀ i, ∃ e', e' ∈ A.out (q i) ∧ f e' = e i := by
        intro i; have := (hrun i).1; rw [hout] at this; exact List.mem_map.mp this
      let e' : Nat → IEdge := fun i => Classical.choose (hex i)
      have he' : ∀ i, _ := fun i => Classical.choose_spec (hex i)
      refine ⟨q, e', ⟨hq0, fun i => ⟨(he' i).1, ?_, ?_⟩⟩, fun j hj => by omega⟩
      · have := (hrun i).2.1; rw [← (he' i).2] at this; exact this
      · have := (hrun i).2.2; rw [← (he' i).2] at this; exact this
    · rintro ⟨q, e, ⟨hq0, hrun⟩, _⟩
      refine ⟨q, fun i => f (e i), ⟨hq0, fun i => ⟨?_, (hrun i).2.1, (hrun i).2.2⟩⟩, ?_⟩
      · rw [hout]; exact List.mem_map_of_mem (hrun i).1
      · intro j hj n
        exact ⟨n, Nat.le_refl _, Or.inl (by simp only [f]; simp at hj; simp [hj])⟩
    · simpa [GAut.numStates] using hwf.start
    · simpa [GAut.numStates] using hwf.marksSize
    · rw [hout] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact ⟨by simpa [GAut.numStates] using (hwf.edges q e' he').1,
        fun m hm => by simp [f] at hm; simp [hm], fun hs => by simp_all⟩
    · change m ∈ A.marksOf q at hm
      rw [hwf.trans htr q] at hm; exact absurd hm List.not_mem_nil
    · exact hwf.trans htr q
  · split at h
    · cases h; exact ⟨fun _ => Iff.rfl, by assumption, hwf, htr⟩
    · rename_i h0 h1
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · rename_i r hr
        obtain ⟨sts, G⟩ := r
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        have hG := explore_correct (degenSAut A) limit false sts G hr
        have hf := (explore_facts (degenSAut A) limit false sts G hr)
        refine ⟨fun w => (mergeParallel_accepts G w).trans ((hG w).trans
          (degen_accepts A w)), hf.1.numSets, mergeParallel_wf G ?_, hf.2⟩
        refine explore_wf (degenSAut A) limit false sts G hr ?_ (fun _ m hm => by
          simp [degenSAut] at hm) (fun h => absurd h (by simp)) (fun _ _ => rfl)
        intro s x hx m hm
        obtain ⟨e, _, rfl⟩ := (degen_succ A s x).mp hx
        simp only at hm
        split at hm
        · simp only [List.mem_singleton] at hm; subst hm; simp [degenSAut]
        · exact absurd hm List.not_mem_nil

end Ltl2tgba
