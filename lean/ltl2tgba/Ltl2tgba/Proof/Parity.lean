/-
Module: Proofs — parity automata (`-P`, `-p`)

The facts behind `Impl/Parity.lean`:

* `recolor_lang`: renaming the colours of every edge (or state) by a
  function `h` of its mark list keeps the language when, for every
  sequence of mark lists below `k` colours, the new condition holds of the
  colours `h` gives infinitely often exactly when the old one holds of the
  old colours;
* the sequence lemmas for `reverse` (`rev_min_max`, `rev_max_min`),
  `shift` (`shift_min`, `shift_max`) and `colorMin` (`color_min`), from
  the meaning of parity conditions (`Proof/ParityCond.lean`): which
  colours are visited infinitely often after the renaming;
* `sameOn_sound`: the truth-table test of `fits` decides equivalence of
  conditions over the sets of the automaton;
* `toKind_lang`, `colorize_lang`, `dropAll_lang`: the language is kept;
* `chain_complete`: `chain` accepts every word the parity `min`
  automaton accepts, so `valid_sound`: a validated deterministic parity
  automaton has the language of the formula;
* `Aut.coloredB_spec`: the test `coloredB` is sound for `Aut.Colored`.
-/

import Ltl2tgba.Impl.Parity
import Ltl2tgba.Impl.Pipeline
import Ltl2tgba.Proof.ParityCond
import Ltl2tgba.Proof.Generic
import Ltl2tgba.Proof.DetCompl
import Ltl2tgba.Proof.Wdba
import Ltl2tgba.Proof.Ramsey

namespace Ltl2tgba
namespace Parity

/-! ## Renaming colours -/

/-- Colour `j` is visited infinitely often by a sequence of mark lists. -/
def V (M : Nat → List Nat) (j : Nat) : Prop := InfinitelyOften (fun i => j ∈ M i)

theorem getD_map {α β : Type} (a : Array α) (f : α → β) (d : α) (q : Nat) (hq : q < a.size) :
    (a.map f).getD q (f d) = f (a.getD q d) := by
  simp [Array.getD_eq_getD_getElem?, hq]

theorem recolor_out (A : GAut) (h : List Nat → List Nat) (k q : Nat) :
    (recolor A h k).out q =
      if A.stateBased then A.out q else (A.out q).map fun e => { e with marks := h e.marks } := by
  unfold recolor GAut.out
  by_cases hs : A.stateBased = true
  · simp [hs]
  · simp only [hs, Bool.false_eq_true, ite_false]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases A.edges[q]? <;> rfl

theorem recolor_marksOf (A : GAut) (h : List Nat → List Nat) (k q : Nat)
    (hq : q < A.stateMarks.size) :
    (recolor A h k).marksOf q = if A.stateBased then h (A.marksOf q) else A.marksOf q := by
  unfold recolor GAut.marksOf
  by_cases hs : A.stateBased = true
  · simp [hs, Array.getD_eq_getD_getElem?, hq]
  · simp [hs]

theorem recolor_marksOf_out (A : GAut) (h : List Nat → List Nat) (k q : Nat)
    (hq : ¬ q < A.stateMarks.size) : (recolor A h k).marksOf q = [] := by
  unfold recolor GAut.marksOf
  by_cases hs : A.stateBased = true
  · simp [hs, Array.getD_eq_getD_getElem?, Nat.le_of_not_lt hq]
  · simp [hs, Array.getD_eq_getD_getElem?, Nat.le_of_not_lt hq]

@[simp] theorem recolor_start (A : GAut) (h : List Nat → List Nat) (k : Nat) :
    (recolor A h k).start = A.start := by
  unfold recolor; split <;> rfl

@[simp] theorem recolor_numSets (A : GAut) (h : List Nat → List Nat) (k : Nat) :
    (recolor A h k).numSets = k := by
  unfold recolor; split <;> rfl

@[simp] theorem recolor_stateBased (A : GAut) (h : List Nat → List Nat) (k : Nat) :
    (recolor A h k).stateBased = A.stateBased := by
  unfold recolor; split <;> rfl

@[simp] theorem recolor_numStates (A : GAut) (h : List Nat → List Nat) (k : Nat) :
    (recolor A h k).numStates = A.numStates := by
  unfold recolor GAut.numStates; split <;> simp

/-- The mark list of a step of a run. -/
def stepM (A : GAut) (q : Nat → Nat) (e : Nat → IEdge) (i : Nat) : List Nat :=
  (e i).marks ++ A.marksOf (q i)

theorem visits_stepM (A : GAut) (q : Nat → Nat) (e : Nat → IEdge) :
    A.Visits q e = V (stepM A q e) := by
  funext j
  simp only [GAut.Visits, V, stepM, List.mem_append]

/-- Renaming colours by `h` keeps the language, when the condition `c'`
on the new colours holds exactly when that of `E` does on the old ones,
for the mark lists of every run. -/
theorem recolor_lang_run (E : EAut) (hwf : E.aut.WF) (h : List Nat → List Nat) (k : Nat)
    (c' : AccCond) (w : IWord)
    (hseq : ∀ q e, E.aut.IsRun w q e →
      (c'.Holds (V fun i => h (stepM E.aut q e i)) ↔ E.acc.Holds (V (stepM E.aut q e)))) :
    (⟨recolor E.aut h k, c'⟩ : EAut).Accepts w ↔ E.Accepts w := by
  classical
  have hlt : ∀ q (e : IEdge), e ∈ E.aut.out q → q < E.aut.stateMarks.size := by
    intro q e he
    rw [hwf.marksSize]
    exact DetCompl.mem_out_lt _ q e he
  -- the new step list is `h` of the old one
  have step : ∀ q (e : IEdge), e ∈ E.aut.out q →
      (if E.aut.stateBased then e.marks else h e.marks) ++ (recolor E.aut h k).marksOf q =
        h (e.marks ++ E.aut.marksOf q) := by
    intro q e he
    rw [recolor_marksOf _ _ _ _ (hlt q e he)]
    by_cases hs : E.aut.stateBased = true
    · simp only [hs, ite_true, (hwf.edges q e he).2.2 hs, List.nil_append]
    · have hs' : E.aut.stateBased = false := by simpa using hs
      simp only [hs', Bool.false_eq_true, ite_false, hwf.trans hs' q, List.append_nil]
  constructor
  · rintro ⟨q, e', ⟨h0, hr⟩, hacc⟩
    -- the edges of `E.aut` behind the run
    have back : ∀ i, ∃ e, e ∈ E.aut.out (q i) ∧ e.dst = (e' i).dst ∧ e.label = (e' i).label ∧
        (e' i).marks = (if E.aut.stateBased then e.marks else h e.marks) := by
      intro i
      have hm := (hr i).1
      rw [recolor_out] at hm
      by_cases hs : E.aut.stateBased = true
      · simp only [hs, ite_true] at hm ⊢
        exact ⟨e' i, hm, rfl, rfl, rfl⟩
      · simp only [hs, Bool.false_eq_true, ite_false] at hm ⊢
        obtain ⟨e, he, hee⟩ := List.mem_map.mp hm
        rw [← hee]
        exact ⟨e, he, rfl, rfl, rfl⟩
    let e : Nat → IEdge := fun i => Classical.choose (back i)
    have he : ∀ i, _ := fun i => Classical.choose_spec (back i)
    refine ⟨q, e, ⟨by simpa using h0, fun i => ⟨(he i).1, by rw [(he i).2.1]; exact (hr i).2.1,
      by rw [(he i).2.2.1]; exact (hr i).2.2⟩⟩, ?_⟩
    have hrun : E.aut.IsRun w q e := ⟨by simpa using h0, fun i => ⟨(he i).1,
      by rw [(he i).2.1]; exact (hr i).2.1, by rw [(he i).2.2.1]; exact (hr i).2.2⟩⟩
    rw [visits_stepM, ← hseq _ _ hrun]
    have : (recolor E.aut h k).Visits q e' = V fun i => h (stepM E.aut q e i) := by
      rw [visits_stepM]
      congr 1
      funext i
      simp only [stepM]
      rw [(he i).2.2.2, step _ _ (he i).1]
    rw [← this]
    exact hacc
  · rintro ⟨q, e, ⟨h0, hr⟩, hacc⟩
    let e' : Nat → IEdge := fun i =>
      if E.aut.stateBased then e i else { e i with marks := h (e i).marks }
    refine ⟨q, e', ⟨by simpa using h0, fun i => ⟨?_, ?_, ?_⟩⟩, ?_⟩
    · rw [recolor_out]
      by_cases hs : E.aut.stateBased = true
      · simp only [e', hs, ite_true]; exact (hr i).1
      · simp only [e', hs, Bool.false_eq_true, ite_false]
        exact List.mem_map_of_mem (hr i).1
    · simp only [e']; split <;> exact (hr i).2.1
    · simp only [e']; split <;> exact (hr i).2.2
    · have : (recolor E.aut h k).Visits q e' = V fun i => h (stepM E.aut q e i) := by
        rw [visits_stepM]
        congr 1
        funext i
        simp only [stepM, e']
        rw [← step _ _ (hr i).1]
        split <;> rfl
      show c'.Holds ((recolor E.aut h k).Visits q e')
      rw [this, hseq _ _ ⟨h0, hr⟩, ← visits_stepM]
      exact hacc

/-- The same, when the conditions agree on every sequence of mark lists
that satisfy `Q`, which every step of the automaton does. -/
theorem recolor_lang (E : EAut) (hwf : E.aut.WF) (h : List Nat → List Nat) (k : Nat)
    (c' : AccCond) (Q : List Nat → Prop)
    (hQ : ∀ q e, q < E.aut.numStates → e ∈ E.aut.out q → Q (e.marks ++ E.aut.marksOf q))
    (hseq : ∀ M : Nat → List Nat, (∀ i, Q (M i)) →
      (c'.Holds (V fun i => h (M i)) ↔ E.acc.Holds (V M))) (w : IWord) :
    (⟨recolor E.aut h k, c'⟩ : EAut).Accepts w ↔ E.Accepts w :=
  recolor_lang_run E hwf h k c' w fun _ _ hr =>
    hseq _ fun i => hQ _ _ (DetCompl.mem_out_lt _ _ _ (hr.2 i).1) (hr.2 i).1

/-- The mark lists of the steps of `A` are below its number of sets. -/
theorem steps_lt (A : GAut) (hwf : A.WF) (q : Nat) (e : IEdge) (he : e ∈ A.out q) :
    ∀ m, m ∈ e.marks ++ A.marksOf q → m < A.numSets := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · exact (hwf.edges q e he).2.1 m hm
  · exact hwf.smarks q m hm

theorem recolor_wf (A : GAut) (hwf : A.WF) (h : List Nat → List Nat) (k : Nat)
    (hh : ∀ M, (∀ m, m ∈ M → m < A.numSets) → ∀ m, m ∈ h M → m < k) :
    (recolor A h k).WF := by
  refine ⟨by simpa using hwf.start, ?_, fun q e he => ?_, fun q m hm => ?_, fun hs q => ?_⟩
  · unfold recolor GAut.numStates; split <;> simp [hwf.marksSize, GAut.numStates]
  · rw [recolor_out] at he
    by_cases hs : A.stateBased = true
    · simp only [hs, ite_true] at he
      have := hwf.edges q e he
      refine ⟨by simpa using this.1, fun m hm => ?_, fun _ => this.2.2 hs⟩
      rw [this.2.2 hs] at hm; cases hm
    · simp only [hs, Bool.false_eq_true, ite_false] at he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      have := hwf.edges q e0 he0
      refine ⟨by simpa using this.1, fun m hm => by simpa using hh _ this.2.1 m hm, fun h' => ?_⟩
      simp at h'; exact absurd h' hs
  · by_cases hq : q < A.stateMarks.size
    · rw [recolor_marksOf _ _ _ _ hq] at hm
      by_cases hs : A.stateBased = true
      · simp only [hs, ite_true] at hm
        simpa using hh _ (fun m hm => hwf.smarks q m hm) m hm
      · simp only [hs, Bool.false_eq_true, ite_false] at hm
        have hs' : A.stateBased = false := by simpa using hs
        rw [hwf.trans hs' q] at hm; cases hm
    · rw [recolor_marksOf_out _ _ _ _ hq] at hm; cases hm
  · simp only [recolor_stateBased] at hs
    by_cases hq : q < A.stateMarks.size
    · rw [recolor_marksOf _ _ _ _ hq]; simp [hs, hwf.trans hs q]
    · exact recolor_marksOf_out _ _ _ _ hq

/-! ## Sequences of mark lists -/

section Seq

variable (M : Nat → List Nat)

theorem ev_ge : ∀ c, (∀ j, j < c → ¬ V M j) → ∃ N, ∀ i, N ≤ i → ∀ m, m ∈ M i → c ≤ m
  | 0, _ => ⟨0, fun _ _ _ _ => Nat.zero_le _⟩
  | c + 1, h => by
      obtain ⟨N1, h1⟩ := ev_ge c (fun j hj => h j (by omega))
      obtain ⟨N2, h2⟩ := Ramsey.bounded_of_not_inf (h c (by omega))
      refine ⟨max N1 N2, fun i hi m hm => ?_⟩
      have a := h1 i (by omega) m hm
      have b : m ≠ c := fun e => h2 i (by omega) (e ▸ hm)
      omega

theorem ev_empty (K : Nat) (hM : ∀ i m, m ∈ M i → m < K) (h : ∀ j, j < K → ¬ V M j) :
    ∃ N, ∀ i, N ≤ i → M i = [] := by
  obtain ⟨N, hN⟩ := ev_ge M K h
  refine ⟨N, fun i hi => ?_⟩
  cases hc : M i with
  | nil => rfl
  | cons m ms =>
      have h1 := hN i hi m (by rw [hc]; exact List.mem_cons_self)
      have h2 := hM i m (by rw [hc]; exact List.mem_cons_self)
      omega

theorem io_of_ev {p : Nat → Prop} (N : Nat) (h : ∀ i, N ≤ i → p i) : InfinitelyOften p :=
  fun n => ⟨max n N, Nat.le_max_left _ _, h _ (Nat.le_max_right _ _)⟩

theorem V_lt (K : Nat) (hM : ∀ i m, m ∈ M i → m < K) (j : Nat) (h : V M j) : j < K := by
  obtain ⟨i, -, hi⟩ := h 0
  exact hM i j hi

end Seq

/-- Parity arithmetic: the parity of `K - c`. -/
theorem par_sub (K c : Nat) (h : c ≤ K) :
    ((K - c) % 2 == 1) = ((K % 2 == 1) != (c % 2 == 1)) := by
  rcases Nat.mod_two_eq_zero_or_one K with hk | hk <;>
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc
  · have : (K - c) % 2 = 0 := by omega
    simp [this, hk, hc]
  · have : (K - c) % 2 = 1 := by omega
    simp [this, hk, hc]
  · have : (K - c) % 2 = 1 := by omega
    simp [this, hk, hc]
  · have : (K - c) % 2 = 0 := by omega
    simp [this, hk, hc]

theorem revOdd_rel (K c : Nat) (od : Bool) (h : c ≤ K) :
    (((K - c) % 2 == 1) = !revOdd K od) ↔ ((c % 2 == 1) = od) := by
  rw [par_sub K c h]
  unfold revOdd
  rcases Nat.mod_two_eq_zero_or_one K with hk | hk <;>
    cases hc : (c % 2 == 1) <;> cases od <;> simp [hk]

theorem revOdd_revOdd (K : Nat) (od : Bool) : revOdd K (revOdd K od) = od := by
  unfold revOdd; split <;> simp

/-- From `min` to `max`: with `P' j` iff `P (K-1-j)`, colour `c` least
becomes `K - 1 - c` greatest. -/
theorem rev_min_max (K : Nat) (od : Bool) (P P' : Nat → Prop)
    (hP : ∀ j, P j → j < K) (hP' : ∀ j, P' j ↔ j < K ∧ P (K - 1 - j)) :
    (AccCond.parity true (revOdd K od) K).Holds P' ↔ (AccCond.parity false od K).Holds P := by
  rw [AccCond.holds_parity_max, AccCond.holds_parity_min]
  constructor
  · rintro ⟨c, h1, h2, h3, h4⟩
    refine ⟨K - c, by omega, fun j hj hpj => ?_, fun hc => ?_, ?_⟩
    · have hjK := hP j hpj
      apply h2 (K - 1 - j) (by omega) (by omega)
      rw [hP']
      exact ⟨by omega, by rw [show K - 1 - (K - 1 - j) = j by omega]; exact hpj⟩
    · have := (hP' (c - 1)).mp (h3 (by omega))
      rw [show K - 1 - (c - 1) = K - c by omega] at this
      exact this.2
    · have := (revOdd_rel K (K - c) od (by omega)).mp
      rw [show K - (K - c) = c by omega] at this
      exact this h4
  · rintro ⟨c, h1, h2, h3, h4⟩
    refine ⟨K - c, by omega, fun j hj1 hj2 hpj => ?_, fun hc => ?_, ?_⟩
    · have := (hP' j).mp hpj
      exact h2 (K - 1 - j) (by omega) this.2
    · rw [hP']
      exact ⟨by omega, by rw [show K - 1 - (K - c - 1) = c by omega]; exact h3 (by omega)⟩
    · exact (revOdd_rel K c od h1).mpr h4

/-- From `max` to `min`, the same renaming. -/
theorem rev_max_min (K : Nat) (od : Bool) (P P' : Nat → Prop)
    (hP : ∀ j, P j → j < K) (hP' : ∀ j, P' j ↔ j < K ∧ P (K - 1 - j)) :
    (AccCond.parity false (revOdd K od) K).Holds P' ↔ (AccCond.parity true od K).Holds P := by
  have hP'lt : ∀ j, P' j → j < K := fun j h => ((hP' j).mp h).1
  have hPr : ∀ j, P j ↔ j < K ∧ P' (K - 1 - j) := by
    intro j
    constructor
    · intro h
      have := hP j h
      refine ⟨this, (hP' _).mpr ⟨by omega, ?_⟩⟩
      rw [show K - 1 - (K - 1 - j) = j by omega]; exact h
    · rintro ⟨hj, h⟩
      have := ((hP' _).mp h).2
      rwa [show K - 1 - (K - 1 - j) = j by omega] at this
  have := rev_min_max K (revOdd K od) P' P hP'lt hPr
  rw [revOdd_revOdd] at this
  exact this.symm


/-- Shifting `min` colours by one changes the style. -/
theorem shift_min (K : Nat) (od : Bool) (P P' : Nat → Prop)
    (hP' : ∀ j, P' j ↔ 0 < j ∧ P (j - 1)) :
    (AccCond.parity false (!od) (K + 1)).Holds P' ↔ (AccCond.parity false od K).Holds P := by
  rw [AccCond.holds_parity_min, AccCond.holds_parity_min]
  constructor
  · rintro ⟨c, h1, h2, h3, h4⟩
    have hc : 0 < c := by
      apply Classical.byContradiction
      intro h0
      have : c = 0 := by omega
      subst this
      exact absurd (((hP' 0).mp (h3 (by omega))).1) (by omega)
    refine ⟨c - 1, by omega, fun j hj hpj => h2 (j + 1) (by omega) ((hP' _).mpr ⟨by omega, by simpa using hpj⟩),
      fun hlt => by have := ((hP' c).mp (h3 (by omega))).2; exact this, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one c with hm | hm
    · have : (c - 1) % 2 = 1 := by omega
      simp [hm, this] at h4 ⊢; cases od <;> simp_all
    · have : (c - 1) % 2 = 0 := by omega
      simp [hm, this] at h4 ⊢; cases od <;> simp_all
  · rintro ⟨c, h1, h2, h3, h4⟩
    refine ⟨c + 1, by omega, fun j hj hpj => ?_, fun hlt => (hP' _).mpr ⟨by omega, by simpa using h3 (by omega)⟩, ?_⟩
    · obtain ⟨hj0, hpj'⟩ := (hP' j).mp hpj
      exact h2 (j - 1) (by omega) hpj'
    · rcases Nat.mod_two_eq_zero_or_one c with hm | hm
      · have : (c + 1) % 2 = 1 := by omega
        simp [hm, this] at h4 ⊢; cases od <;> simp_all
      · have : (c + 1) % 2 = 0 := by omega
        simp [hm, this] at h4 ⊢; cases od <;> simp_all

/-- Shifting `max` colours by one, with colour `0` for no colour, changes
the style. -/
theorem shift_max (M : Nat → List Nat) (K : Nat) (hM : ∀ i m, m ∈ M i → m < K) (od : Bool) :
    (AccCond.parity true (!od) (K + 1)).Holds (V fun i => shiftMaxMarks (M i)) ↔
      (AccCond.parity true od K).Holds (V M) := by
  have h0 : V (fun i => shiftMaxMarks (M i)) 0 ↔ InfinitelyOften (fun i => M i = []) := by
    unfold V
    apply Generic.io_congr
    intro i
    unfold shiftMaxMarks
    cases hm : M i <;> simp [hm]
  have hs : ∀ j, V (fun i => shiftMaxMarks (M i)) (j + 1) ↔ V M j := by
    intro j
    unfold V
    apply Generic.io_congr
    intro i
    unfold shiftMaxMarks
    cases hm : M i <;> simp [hm]
  rw [AccCond.holds_parity_max, AccCond.holds_parity_max]
  constructor
  · rintro ⟨c, h1, h2, h3, h4⟩
    have hc : 0 < c := by
      apply Classical.byContradiction
      intro hc0
      have : c = 0 := by omega
      subst this
      have hn : ¬ InfinitelyOften (fun i => M i = []) := fun h => h2 0 (Nat.le_refl _) (by omega) (h0.mpr h)
      obtain ⟨N, hN⟩ := ev_empty M K hM (fun j hj hv => h2 (j + 1) (by omega) (by omega) ((hs j).mpr hv))
      exact hn (io_of_ev N hN)
    refine ⟨c - 1, by omega, fun j hj1 hj2 hv => h2 (j + 1) (by omega) (by omega) ((hs j).mpr hv),
      fun hc' => ?_, ?_⟩
    · have := h3 hc
      rw [show c - 1 = (c - 1 - 1) + 1 by omega] at this
      rw [show c - 1 - 1 = c - 1 - 1 from rfl]
      exact (hs _).mp this
    · rcases Nat.mod_two_eq_zero_or_one c with hm | hm
      · have : (c - 1) % 2 = 1 := by omega
        simp [hm, this] at h4 ⊢; cases od <;> simp_all
      · have : (c - 1) % 2 = 0 := by omega
        simp [hm, this] at h4 ⊢; cases od <;> simp_all
  · rintro ⟨c, h1, h2, h3, h4⟩
    refine ⟨c + 1, by omega, fun j hj1 hj2 hv => ?_, fun _ => ?_, ?_⟩
    · have := (hs (j - 1)).mp (by rw [show j - 1 + 1 = j by omega]; exact hv)
      exact h2 (j - 1) (by omega) (by omega) this
    · rcases Nat.eq_zero_or_pos c with hc | hc
      · subst hc
        apply h0.mpr
        obtain ⟨N, hN⟩ := ev_empty M K hM (fun j hj => h2 j (Nat.zero_le _) hj)
        exact io_of_ev N hN
      · have := (hs (c - 1)).mpr (h3 hc)
        rwa [show c - 1 + 1 = c by omega] at this
    · rcases Nat.mod_two_eq_zero_or_one c with hm | hm
      · have : (c + 1) % 2 = 1 := by omega
        simp [hm, this] at h4 ⊢; cases od <;> simp_all
      · have : (c + 1) % 2 = 0 := by omega
        simp [hm, this] at h4 ⊢; cases od <;> simp_all

theorem least_none : ∀ M : List Nat, least M = none ↔ M = []
  | [] => by simp [least]
  | m :: ms => by simp [least]

theorem least_some : ∀ (M : List Nat) (x : Nat), least M = some x → x ∈ M ∧ ∀ y, y ∈ M → x ≤ y
  | [], _, h => by simp [least] at h
  | m :: ms, x, h => by
      simp only [least, Option.some.injEq] at h
      cases hl : least ms with
      | none =>
          rw [hl] at h
          simp only [Option.elim] at h
          subst h
          rw [least_none] at hl
          subst hl
          exact ⟨List.mem_cons_self, fun y hy => by simp at hy; omega⟩
      | some z =>
          rw [hl] at h
          simp only [Option.elim] at h
          obtain ⟨hz, hzm⟩ := least_some ms z hl
          subst h
          refine ⟨?_, fun y hy => ?_⟩
          · rcases Nat.le_total m z with hmz | hmz
            · rw [Nat.min_eq_left hmz]; exact List.mem_cons_self
            · rw [Nat.min_eq_right hmz]; exact List.mem_cons_of_mem _ hz
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact Nat.min_le_left _ _
            · exact Nat.le_trans (Nat.min_le_right _ _) (hzm y hy)

theorem least_of_mem (M : List Nat) (x : Nat) (hx : x ∈ M) (hmin : ∀ y, y ∈ M → x ≤ y) :
    least M = some x := by
  cases hl : least M with
  | none => rw [least_none] at hl; subst hl; cases hx
  | some z =>
      obtain ⟨hz, hzm⟩ := least_some M z hl
      have := hmin z hz
      have := hzm x hx
      rw [show z = x by omega]

theorem mem_colorMarks (K : Nat) (M : List Nat) (j : Nat) :
    j ∈ colorMarks K M ↔ least M = some j ∨ (M = [] ∧ j = K) := by
  unfold colorMarks
  cases hl : least M with
  | none => rw [least_none] at hl; simp [hl]
  | some x =>
      have : M ≠ [] := fun h => by rw [h] at hl; simp [least] at hl
      simp [this, eq_comm]

/-- Keeping the least `min` colour of each step, and colour `K` for no
colour. -/
theorem color_min (M : Nat → List Nat) (K : Nat) (hM : ∀ i m, m ∈ M i → m < K) (od : Bool) :
    (AccCond.parity false od (K + 1)).Holds (V fun i => colorMarks K (M i)) ↔
      (AccCond.parity false od K).Holds (V M) := by
  classical
  -- a colour that is least infinitely often is visited
  have sub : ∀ j, j < K → V (fun i => colorMarks K (M i)) j → V M j := by
    intro j hj h n
    obtain ⟨i, hi, hm⟩ := h n
    rcases (mem_colorMarks K (M i) j).mp hm with hl | ⟨-, rfl⟩
    · exact ⟨i, hi, (least_some _ _ hl).1⟩
    · omega
  -- the least colour visited infinitely often is least infinitely often
  have up : ∀ c, c < K → V M c → (∀ j, j < c → ¬ V M j) → V (fun i => colorMarks K (M i)) c := by
    intro c hc hv hlt n
    obtain ⟨N, hN⟩ := ev_ge M c hlt
    obtain ⟨i, hi, hm⟩ := hv (max n N)
    exact ⟨i, by omega, (mem_colorMarks K (M i) c).mpr (Or.inl
      (least_of_mem _ _ hm (fun y hy => hN i (by omega) y hy)))⟩
  rw [AccCond.holds_parity_min, AccCond.holds_parity_min]
  constructor
  · rintro ⟨c, h1, h2, h3, h4⟩
    have hcK : c ≤ K := by
      apply Classical.byContradiction
      intro hc
      have hc' : c = K + 1 := by omega
      subst hc'
      -- some value is the step's colour infinitely often
      obtain ⟨a, ha, hinf⟩ := Ramsey.pigeon (fun i => ((least (M i)).getD K))
        (List.range (K + 1)) (fun _ => True) (fun n => ⟨n, Nat.le_refl _, trivial⟩)
        (fun i _ => by
          apply List.mem_range.mpr
          cases hl : least (M i) with
          | none => simp
          | some x => simp only [Option.getD_some]; have := hM i x (least_some _ _ hl).1; omega)
      apply h2 a (by have := List.mem_range.mp ha; omega)
      intro n
      obtain ⟨i, hi, -, hia⟩ := hinf n
      refine ⟨i, hi, (mem_colorMarks K (M i) a).mpr ?_⟩
      cases hl : least (M i) with
      | none => rw [hl] at hia; simp at hia; exact Or.inr ⟨(least_none _).mp hl, hia.symm⟩
      | some x => rw [hl] at hia; simp at hia; subst hia; exact Or.inl rfl
    refine ⟨c, hcK, fun j hj hv => ?_, fun hlt => sub c hlt (h3 (by omega)), h4⟩
    obtain ⟨j0, hv0, hmin⟩ := exists_least (V M) j hv
    exact h2 j0 (by
      have : j0 ≤ j := by
        apply Classical.byContradiction; intro h; exact hmin j (by omega) hv
      omega) (up j0 (V_lt M K hM j0 hv0) hv0 (fun x hx => hmin x hx))
  · rintro ⟨c, h1, h2, h3, h4⟩
    refine ⟨c, by omega, fun j hj hv => h2 j hj (sub j (by omega) hv), fun _ => ?_, h4⟩
    rcases Nat.lt_or_ge c K with hc | hc
    · exact up c hc (h3 hc) h2
    · have hcK : c = K := by omega
      subst hcK
      obtain ⟨N, hN⟩ := ev_empty M c hM h2
      intro n
      refine ⟨max n N, Nat.le_max_left _ _, (mem_colorMarks c _ c).mpr (Or.inr ⟨hN _ (by omega), rfl⟩)⟩

/-! ## Equivalence of conditions by truth table -/

theorem holds_evalB (P : Nat → Prop) (S : List Bool) (h : ∀ i, P i ↔ S.getD i false = true) :
    ∀ c : AccCond, c.Holds P ↔ evalB S c = true
  | .t => by simp [AccCond.Holds, evalB]
  | .f => by simp [AccCond.Holds, evalB]
  | .inf i => h i
  | .fin i => by simp [AccCond.Holds, evalB, h i]
  | .and a b => by simp [AccCond.Holds, evalB, holds_evalB P S h a, holds_evalB P S h b]
  | .or a b => by simp [AccCond.Holds, evalB, holds_evalB P S h a, holds_evalB P S h b]

theorem mem_assignments : ∀ (k : Nat) (l : List Bool), l.length = k → l ∈ assignments k
  | 0, [], _ => by simp [assignments]
  | k + 1, b :: l, h => by
      simp only [assignments, List.mem_flatMap]
      refine ⟨l, mem_assignments k l (by simpa using h), ?_⟩
      cases b <;> simp

theorem sameOn_sound (k : Nat) (a b : AccCond) (h : sameOn k a b = true) (P : Nat → Prop)
    (hP : ∀ j, P j → j < k) : a.Holds P ↔ b.Holds P := by
  classical
  unfold sameOn at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  let S := (List.range k).map fun j => decide (P j)
  have hS : ∀ i, P i ↔ S.getD i false = true := by
    intro i
    rcases Nat.lt_or_ge i k with hi | hi
    · simp [S, List.getD_eq_getElem?_getD, hi]
    · have : ¬ P i := fun hp => by have := hP i hp; omega
      simp [S, List.getD_eq_getElem?_getD, this, hi]
  rw [holds_evalB P S hS, holds_evalB P S hS, h.2 S (mem_assignments k S (by simp [S]))]

/-- What `fits` finds: a parity condition of the allowed kind and style,
equivalent to the condition of `E` over its sets. -/
theorem fits_spec (wm wo : Option Bool) (E : EAut) (mx od : Bool)
    (h : fits wm wo E = some (mx, od)) :
    wm.all (· == mx) = true ∧ wo.all (· == od) = true ∧
      ∀ P : Nat → Prop, (∀ j, P j → j < E.aut.numSets) →
        (E.acc.Holds P ↔ (AccCond.parity mx od E.aut.numSets).Holds P) := by
  unfold fits at h
  have := List.find?_some h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨h1, h2, fun P hP => ?_⟩
  rcases h3 with h3 | h3
  · rw [h3]
  · exact sameOn_sound _ _ _ h3 P hP

/-! ## The renamings keep the language -/

/-- A step of `E'` keeps what matters of `E`: well-formedness and, for a
well-formed `E`, the language and the kind of acceptance. -/
def Keeps (E E' : EAut) : Prop :=
  E.aut.WF → E'.aut.WF ∧ E'.aut.stateBased = E.aut.stateBased ∧ ∀ w, E'.Accepts w ↔ E.Accepts w

theorem Keeps.refl (E : EAut) : Keeps E E := fun h => ⟨h, rfl, fun _ => Iff.rfl⟩

theorem Keeps.trans {E F G : EAut} (h1 : Keeps E F) (h2 : Keeps F G) : Keeps E G := fun h => by
  obtain ⟨wf1, sb1, l1⟩ := h1 h
  obtain ⟨wf2, sb2, l2⟩ := h2 wf1
  exact ⟨wf2, sb2.trans sb1, fun w => (l2 w).trans (l1 w)⟩

theorem V_rev (M : Nat → List Nat) (K : Nat) (hM : ∀ i m, m ∈ M i → m < K) (j : Nat) :
    V (fun i => revMarks K (M i)) j ↔ j < K ∧ V M (K - 1 - j) := by
  by_cases hj : j < K
  · simp only [hj, true_and]
    apply Generic.io_congr
    intro i
    unfold revMarks
    constructor
    · intro h
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
      have := hM i m hm
      rwa [show K - 1 - (K - 1 - m) = m by omega]
    · intro h
      exact List.mem_map.mpr ⟨K - 1 - j, h, by omega⟩
  · simp only [hj, false_and, iff_false]
    intro h
    obtain ⟨i, -, hi⟩ := h 0
    obtain ⟨m, hm, he⟩ := List.mem_map.mp hi
    have := hM i m hm
    omega

theorem V_shift (M : Nat → List Nat) (j : Nat) :
    V (fun i => shiftMarks (M i)) j ↔ 0 < j ∧ V M (j - 1) := by
  by_cases hj : 0 < j
  · simp only [hj, true_and]
    apply Generic.io_congr
    intro i
    unfold shiftMarks
    constructor
    · intro h
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
      simpa using hm
    · intro h
      exact List.mem_map.mpr ⟨j - 1, h, by omega⟩
  · simp only [hj, false_and, iff_false]
    intro h
    obtain ⟨i, -, hi⟩ := h 0
    obtain ⟨m, -, he⟩ := List.mem_map.mp hi
    omega

/-- The bound on the colours of every step. -/
def Bnd (K : Nat) (M : List Nat) : Prop := ∀ m, m ∈ M → m < K

theorem bnd_steps (E : EAut) (hwf : E.aut.WF) :
    ∀ q e, q < E.aut.numStates → e ∈ E.aut.out q → Bnd E.aut.numSets (e.marks ++ E.aut.marksOf q) :=
  fun q e _ he => steps_lt E.aut hwf q e he

theorem fits_holds (wm wo : Option Bool) (E : EAut) (mx od : Bool)
    (h : fits wm wo E = some (mx, od)) (M : Nat → List Nat) (hM : ∀ i, Bnd E.aut.numSets (M i)) :
    (AccCond.parity mx od E.aut.numSets).Holds (V M) ↔ E.acc.Holds (V M) :=
  ((fits_spec wm wo E mx od h).2.2 (V M) (V_lt M _ fun i => hM i)).symm

theorem kindOf_holds (E : EAut) (mx od : Bool) (h : kindOf E = some (mx, od)) (M : Nat → List Nat)
    (hM : ∀ i, Bnd E.aut.numSets (M i)) :
    (AccCond.parity mx od E.aut.numSets).Holds (V M) ↔ E.acc.Holds (V M) :=
  fits_holds none none E mx od h M hM

theorem reverse_keeps (E : EAut) : Keeps E (reverse E) := by
  intro hwf
  unfold reverse
  split
  · rename_i mx od hk
    refine ⟨recolor_wf _ hwf _ _ fun M hM m hm => ?_, by simp, fun w => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm; have := hM x hx; omega
    · refine recolor_lang E hwf _ _ _ (Bnd E.aut.numSets) (bnd_steps E hwf) (fun M hM => ?_) w
      rw [← kindOf_holds E mx od hk M hM]
      have hP := V_lt M _ fun i => hM i
      cases mx
      · exact rev_min_max _ od _ _ hP (V_rev M _ fun i => hM i)
      · exact rev_max_min _ od _ _ hP (V_rev M _ fun i => hM i)
  · exact ⟨hwf, rfl, fun _ => Iff.rfl⟩

theorem shift_keeps (wm : Option Bool) (E : EAut) : Keeps E (shift wm E) := by
  intro hwf
  unfold shift
  split
  · rename_i od hk
    refine ⟨recolor_wf _ hwf _ _ fun M hM m hm => ?_, by simp, fun w => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm; have := hM x hx; omega
    · refine recolor_lang E hwf _ _ _ (Bnd E.aut.numSets) (bnd_steps E hwf) (fun M hM => ?_) w
      rw [← fits_holds wm none E false od hk M hM]
      exact shift_min _ od _ _ (V_shift M)
  · rename_i od hk
    refine ⟨recolor_wf _ hwf _ _ fun M hM m hm => ?_, by simp, fun w => ?_⟩
    · unfold shiftMaxMarks at hm
      split at hm
      · simp at hm; omega
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm; have := hM x hx; omega
    · refine recolor_lang E hwf _ _ _ (Bnd E.aut.numSets) (bnd_steps E hwf) (fun M hM => ?_) w
      rw [← fits_holds wm none E true od hk M hM]
      exact shift_max M _ (fun i => hM i) od
  · exact ⟨hwf, rfl, fun _ => Iff.rfl⟩

theorem colorMin_keeps (E : EAut) : Keeps E (colorMin E) := by
  intro hwf
  unfold colorMin
  split
  · rename_i od hk
    refine ⟨recolor_wf _ hwf _ _ fun M hM m hm => ?_, by simp, fun w => ?_⟩
    · rcases (mem_colorMarks _ M m).mp hm with hl | ⟨-, rfl⟩
      · have := hM m (least_some M m hl).1; omega
      · omega
    · refine recolor_lang E hwf _ _ _ (Bnd E.aut.numSets) (bnd_steps E hwf) (fun M hM => ?_) w
      rw [← kindOf_holds E false od hk M hM]
      exact color_min M _ (fun i => hM i) od
  · exact ⟨hwf, rfl, fun _ => Iff.rfl⟩

theorem colorize_keeps (E : EAut) : Keeps E (colorize E) := by
  unfold colorize
  split
  · exact colorMin_keeps E
  · exact ((reverse_keeps E).trans (colorMin_keeps _)).trans (reverse_keeps _)
  · exact Keeps.refl E

theorem canon_keeps (wm wo : Option Bool) (E : EAut) : Keeps E (canon wm wo E) := by
  intro hwf
  unfold canon
  split
  · rename_i mx od hf
    refine ⟨hwf, rfl, fun w => ?_⟩
    have heq := (fits_spec wm wo E mx od hf).2.2
    unfold EAut.Accepts
    refine exists_congr fun q => exists_congr fun e => and_congr_right fun hr => ?_
    rw [visits_stepM]
    exact (heq _ (V_lt _ _ fun i m hm =>
      steps_lt E.aut hwf (q i) (e i) (hr.2 i).1 m hm)).symm
  · exact ⟨hwf, rfl, fun _ => Iff.rfl⟩

theorem toKind_keeps (wm wo : Option Bool) (E : EAut) : Keeps E (toKind wm wo E) := by
  unfold toKind
  split
  · exact canon_keeps wm wo E
  · have h1 : Keeps E (fixKind wm E) := by
      unfold fixKind; split
      · exact Keeps.refl E
      · exact reverse_keeps E
    have h2 : ∀ F, Keeps F (fixStyle wm wo F) := by
      intro F; unfold fixStyle; split
      · exact Keeps.refl F
      · exact shift_keeps wm F
    exact (h1.trans (h2 _)).trans (canon_keeps _ _ _)

/-- A sequence of numbers that never increases is eventually constant. -/
theorem ev_const (f : Nat → Nat) (h : ∀ i, f (i + 1) ≤ f i) : ∃ N, ∀ i, N ≤ i → f i = f N := by
  have mono : ∀ i j, i ≤ j → f j ≤ f i := by
    intro i j hij
    induction hij with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans (h _) ih
  obtain ⟨v, ⟨N, hN⟩, hmin⟩ := exists_least (fun v => ∃ N, f N = v) (f 0) ⟨0, rfl⟩
  refine ⟨N, fun i hi => ?_⟩
  have h1 := mono N i hi
  have h2 : ¬ f i < v := fun hlt => hmin (f i) hlt ⟨i, rfl⟩
  omega

/-- With a rank certificate, every run eventually takes only edges whose
mark list satisfies `p`. -/
theorem rankOk_ev (A : GAut) (r : Array Nat) (p : List Nat → Bool) (hk : rankOk A r p = true)
    (w : IWord) (q : Nat → Nat) (e : Nat → IEdge) (hr : A.IsRun w q e) :
    ∃ N, ∀ i, N ≤ i → p (stepM A q e i) = true := by
  unfold rankOk at hk
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hk
  have step : ∀ i, r.getD (q (i + 1)) 0 ≤ r.getD (q i) 0 ∧
      (p (stepM A q e i) = true ∨ r.getD (q (i + 1)) 0 < r.getD (q i) 0) := by
    intro i
    have := hk (q i) (DetCompl.mem_out_lt _ _ _ (hr.2 i).1) (e i) (hr.2 i).1
    rw [(hr.2 i).2.1] at this
    exact this
  obtain ⟨N, hN⟩ := ev_const (fun i => r.getD (q i) 0) (fun i => (step i).1)
  refine ⟨N, fun i hi => ?_⟩
  rcases (step i).2 with h | h
  · exact h
  · have a := hN i hi
    have b := hN (i + 1) (by omega)
    omega

theorem dropAll_keeps (E : EAut) : Keeps E (dropAll E) := by
  intro hwf
  unfold dropAll
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    obtain ⟨-, hc⟩ := hc
    refine ⟨recolor_wf E.aut hwf (fun _ => []) 0 (fun _ _ m hm => by simp at hm), by simp,
      fun w => recolor_lang_run E hwf _ _ _ w fun q e hr => ?_⟩
    rcases hc with ⟨ha, hk⟩ | ⟨ha, hk⟩
    · obtain ⟨N, hN⟩ := rankOk_ev _ _ _ hk w q e hr
      rw [ha]
      simp only [AccCond.Holds, true_iff]
      exact io_of_ev N fun i hi => by simpa using hN i hi
    · obtain ⟨N, hN⟩ := rankOk_ev _ _ _ hk w q e hr
      rw [ha]
      simp only [AccCond.Holds, true_iff]
      intro hv
      obtain ⟨i, hi, hm⟩ := hv N
      have := hN i hi
      simp [hm] at this
  · exact ⟨hwf, rfl, fun _ => Iff.rfl⟩

/-! ## The validation -/

/-- Equivalent conditions over the sets give the same language. -/
theorem acc_swap (A : GAut) (hwf : A.WF) (c c' : AccCond)
    (h : ∀ P : Nat → Prop, (∀ j, P j → j < A.numSets) → (c.Holds P ↔ c'.Holds P)) (w : IWord) :
    (⟨A, c⟩ : EAut).Accepts w ↔ (⟨A, c'⟩ : EAut).Accepts w := by
  unfold EAut.Accepts
  refine exists_congr fun q => exists_congr fun e => and_congr_right fun hr => ?_
  simp only
  rw [visits_stepM]
  exact h _ (V_lt _ _ fun i m hm => steps_lt A hwf (q i) (e i) (hr.2 i).1 m hm)

theorem width_pos (lv : List Nat) : 0 < width lv := by unfold width; omega

theorem enc_div (lv : List Nat) (q j : Nat) (h : j < width lv) : enc lv q j / width lv = q := by
  unfold enc
  rw [Nat.add_mul_div_right _ _ (width_pos lv), Nat.div_eq_of_lt h, Nat.zero_add]

theorem enc_mod (lv : List Nat) (q j : Nat) (h : j < width lv) : enc lv q j % width lv = j := by
  unfold enc
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem enc_lt (lv : List Nat) (n q j : Nat) (hq : q < n) (hj : j < width lv) :
    enc lv q j < n * width lv := by
  unfold enc
  have : (q + 1) * width lv ≤ n * width lv := Nat.mul_le_mul_right _ hq
  rw [Nat.succ_mul] at this
  omega

theorem out_chain (A : GAut) (od : Bool) (k s : Nat) (h : s < A.numStates * width (levels od k)) :
    (chain A od k).out s = chainOut A k (levels od k) s := by
  simp [chain, GAut.out, Array.getD, h]

theorem mem_chain0_follow (A : GAut) (k : Nat) (lv : List Nat) (q : Nat) (e : IEdge)
    (he : e ∈ A.out q) :
    (⟨enc lv e.dst 0, e.label, []⟩ : IEdge) ∈ chainOut A k lv (enc lv q 0) := by
  have hw := width_pos lv
  unfold chainOut
  rw [enc_div lv q 0 hw, enc_mod lv q 0 hw]
  simp only [ite_true]
  exact List.mem_flatMap.2 ⟨e, he, List.mem_cons_self⟩

theorem mem_chain0_jump (A : GAut) (k : Nat) (lv : List Nat) (q : Nat) (e : IEdge)
    (he : e ∈ A.out q) (t : Nat) (ht : t < lv.length) :
    (⟨enc lv e.dst (t + 1), e.label, []⟩ : IEdge) ∈ chainOut A k lv (enc lv q 0) := by
  have hw := width_pos lv
  unfold chainOut
  rw [enc_div lv q 0 hw, enc_mod lv q 0 hw]
  simp only [ite_true]
  exact List.mem_flatMap.2 ⟨e, he, List.mem_cons_of_mem _
    (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)⟩

theorem mem_chain_copy (A : GAut) (k : Nat) (lv : List Nat) (q : Nat) (e : IEdge)
    (he : e ∈ A.out q) (t : Nat) (ht : t < lv.length) (ha : admits A (lv.getD t 0) q e = true) :
    (⟨enc lv e.dst (t + 1), e.label, if hits A k (lv.getD t 0) q e then [0] else []⟩ : IEdge) ∈
      chainOut A k lv (enc lv q (t + 1)) := by
  have hw : t + 1 < width lv := by unfold width; omega
  unfold chainOut
  rw [enc_div lv q _ hw, enc_mod lv q _ hw]
  have h1 : (t + 1 = 0) = False := by simp
  simp only [h1, ite_false, Nat.add_sub_cancel]
  exact List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, ha⟩, rfl⟩

/-- `chain A od k` accepts every word that `A` with `parity min od k`
accepts (`k` the number of sets of `A`). -/
theorem chain_complete (A : GAut) (od : Bool) (w : IWord)
    (h : (⟨A, AccCond.parity false od A.numSets⟩ : EAut).Accepts w) :
    (chain A od A.numSets).Accepts w := by
  classical
  obtain ⟨q, e, hr, hacc⟩ := h
  simp only at hacc
  rw [visits_stepM, AccCond.holds_parity_min] at hacc
  obtain ⟨c, hc, hlt, hat, hpar⟩ := hacc
  let K := A.numSets
  let lv := levels od K
  have hmem : c ∈ lv := List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simp [hpar]⟩
  obtain ⟨t, ht, htc⟩ := List.getElem_of_mem hmem
  have hgt : lv.getD t 0 = c := by simp [List.getD_eq_getElem?_getD, ht, htc]
  obtain ⟨N, hN⟩ := ev_ge (stepM A q e) c hlt
  have hq : ∀ i, q i < A.numStates := fun i => DetCompl.mem_out_lt _ _ _ (hr.2 i).1
  let s : Nat → Nat := fun i => if i ≤ N then enc lv (q i) 0 else enc lv (q i) (t + 1)
  let ed : Nat → IEdge := fun i =>
    if i < N then ⟨enc lv (e i).dst 0, (e i).label, []⟩
    else if i = N then ⟨enc lv (e i).dst (t + 1), (e i).label, []⟩
    else ⟨enc lv (e i).dst (t + 1), (e i).label, if hits A K c (q i) (e i) then [0] else []⟩
  have hw0 : 0 < width lv := width_pos lv
  have hwt : t + 1 < width lv := by unfold width; omega
  refine ⟨s, ed, ⟨?_, fun i => ?_⟩, fun j hj => ?_⟩
  · simp only [s, Nat.zero_le, ite_true, chain, hr.1]; rfl
  · obtain ⟨hei, hdst, hlab⟩ := hr.2 i
    have hsl : s i < A.numStates * width lv := by
      simp only [s]; split
      · exact enc_lt lv _ _ _ (hq i) hw0
      · exact enc_lt lv _ _ _ (hq i) hwt
    rw [out_chain A od K _ hsl]
    by_cases hiN : i < N
    · have h1 : i ≤ N := Nat.le_of_lt hiN
      have h2 : i + 1 ≤ N := hiN
      simp only [s, ed, h1, h2, hiN, ite_true]
      exact ⟨mem_chain0_follow A K lv _ _ hei, by rw [hdst], hlab⟩
    · by_cases hie : i = N
      · subst hie
        have h2 : ¬ (i + 1 ≤ i) := by omega
        simp only [s, ed, Nat.le_refl, ite_true, h2, hiN, ite_false]
        exact ⟨mem_chain0_jump A K lv _ _ hei t ht, by rw [hdst], hlab⟩
      · have h1 : ¬ i ≤ N := by omega
        have h2 : ¬ (i + 1 ≤ N) := by omega
        simp only [s, ed, h1, h2, hiN, hie, ite_false]
        have ha : admits A (lv.getD t 0) (q i) (e i) = true := by
          rw [hgt]
          simp only [admits, List.all_eq_true, decide_eq_true_eq]
          exact fun m hm => hN i (by omega) m hm
        have := mem_chain_copy A K lv _ _ hei t ht ha
        rw [hgt] at this
        exact ⟨this, by rw [hdst], hlab⟩
  · have hj0 : j = 0 := by simp [chain] at hj; omega
    subst hj0
    intro n
    have hm : (chain A od K).marksOf = fun _ => [] := by
      funext x; simp [chain, GAut.marksOf, Array.getD]
    -- a later position whose edge carries mark 0
    have key : ∃ m, max n (N + 1) ≤ m ∧ hits A K c (q m) (e m) = true := by
      rcases Nat.lt_or_ge c K with hcK | hcK
      · obtain ⟨m, hm1, hm2⟩ := hat hcK (max n (N + 1))
        exact ⟨m, hm1, by simp [hits, stepM, stepMarks] at hm2 ⊢; exact Or.inr hm2⟩
      · exact ⟨max n (N + 1), Nat.le_refl _, by simp [hits, K]; omega⟩
    obtain ⟨m, hm1, hm2⟩ := key
    refine ⟨m, by omega, Or.inl ?_⟩
    have h1 : ¬ m < N := by omega
    have h2 : ¬ m = N := by omega
    simp only [ed, h1, h2, ite_false, hm2, ite_true]
    exact List.mem_singleton.2 rfl

/-- A validated automaton accepts a word exactly when `A1` does, for
every word on which `An` is the complement of `A1`. -/
theorem valid_sound (A1 An : GAut) (P : EAut) (hv : valid A1 An P = true) :
    P.aut.WF ∧ Wdba.isDet P.aut = true ∧ P.aut.Complete ∧
      ∀ (w : IWord) (L : Prop), (A1.Accepts w ↔ L) → (An.Accepts w ↔ ¬ L) → (P.Accepts w ↔ L) := by
  classical
  unfold valid at hv
  split at hv
  · rename_i mx od hf
    simp only [Bool.and_eq_true] at hv
    obtain ⟨⟨⟨⟨hwfb, hdet⟩, hcomp⟩, he1⟩, he2⟩ := hv
    have hwf := wfb_spec _ hwfb
    have hc : P.aut.Complete := Generic.complete_of_check _ hcomp
    obtain ⟨hmx, -, heq⟩ := fits_spec _ _ P mx od hf
    have hmx' : mx = false := by simpa using hmx.symm
    subst hmx'
    have hP : ∀ w, P.Accepts w ↔ (⟨P.aut, AccCond.parity false od P.aut.numSets⟩ : EAut).Accepts w :=
      acc_swap P.aut hwf _ _ heq
    refine ⟨hwf, hdet, hc, fun w L h1 hn => ⟨fun ha => ?_, fun hl => ?_⟩⟩
    · have hch := chain_complete P.aut od w ((hP w).mp ha)
      apply Classical.byContradiction
      intro hnl
      exact Empty.isEmpty_sound _ _ _ he1 w hch (hn.mpr hnl)
    · apply Classical.byContradiction
      intro hna
      have hneg := (neg_accepts P hwf hc hdet w).mpr hna
      have hflip : (⟨P.aut, AccCond.parity false (!od) P.aut.numSets⟩ : EAut).Accepts w := by
        refine (acc_swap P.aut hwf _ _ (fun Q hQ => ?_) w).mp hneg
        rw [AccCond.holds_parity_min_flip, AccCond.holds_neg, heq Q hQ]
      exact Empty.isEmpty_sound _ _ _ he2 w (h1.mpr hl) (chain_complete P.aut (!od) w hflip)
  · cases hv

/-! ## Colored automata -/

theorem single_spec (M : List Nat) (h : single M = true) : ∃ c, ∀ m, m ∈ M ↔ m = c := by
  unfold single at h
  split at h
  · cases h
  · rename_i c ms
    simp only [List.all_eq_true, beq_iff_eq] at h
    refine ⟨c, fun m => ⟨fun hm => ?_, fun hm => ?_⟩⟩
    · rcases List.mem_cons.mp hm with rfl | hm
      · rfl
      · exact h m hm
    · subst hm; exact List.mem_cons_self

end Parity

/-- The test `coloredB` is sound. -/
theorem Aut.coloredB_spec (A : Aut) (h : A.coloredB = true) : A.Colored := by
  unfold Aut.coloredB at h
  simp only [List.all_eq_true, List.mem_range] at h
  intro q hq
  have := h q hq
  refine ⟨fun hs => ?_, fun hs e he => ?_⟩
  · simp only [hs, ite_true] at this
    exact Parity.single_spec _ this
  · simp only [hs, Bool.false_eq_true, ite_false, List.all_eq_true] at this
    exact Parity.single_spec _ (this e he)

namespace Parity

end Parity
end Ltl2tgba
