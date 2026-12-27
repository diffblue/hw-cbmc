/-
Module: Proofs — validation of a WDBA candidate

The candidate construction of `Impl/Wdba.lean` is not proved; only the
checks that the pipeline applies to its result are.

* `wfb_spec`: the well-formedness test is sound.
* `flipAcc_accepts`: for a complete automaton `M` with one acceptance set,
  every word that `M` rejects is accepted by `flipAcc M`.  Completeness
  gives a run; it is not accepting, so from some point on it carries no
  mark, and then every edge of the same run in `flipAcc M` is marked.
  Neither determinism nor weakness is needed for this direction, which is
  the only one the validation uses.
* `inclIn_sound`: when `inclIn A M` holds, `M` is well formed, has one
  acceptance set, and accepts every word that `A` accepts.
* `disjoint_sound`: when `disjoint M An` holds, no word is accepted by
  both.
-/

import Ltl2tgba.Impl.Wdba
import Ltl2tgba.Proof.Empty
import Ltl2tgba.Proof.Complete

namespace Ltl2tgba

theorem wfb_spec (A : GAut) (h : A.wfb = true) : A.WF := by
  unfold GAut.wfb at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨hs, hm⟩, he⟩, hsm⟩, htr⟩ := h
  have hout : ∀ q, ¬ q < A.numStates → A.out q = [] := by
    intro q hq
    unfold GAut.out
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by unfold GAut.numStates at hq; omega)]
    rfl
  have hmk : ∀ q, ¬ q < A.numStates → A.marksOf q = [] := by
    intro q hq
    unfold GAut.marksOf
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    rfl
  refine ⟨hs, hm, fun q e he' => ?_, fun q m hm' => ?_, fun hsb q => ?_⟩
  · by_cases hq : q < A.numStates
    · obtain ⟨⟨h1, h2⟩, h3⟩ := he q hq e he'
      refine ⟨h1, fun m hm' => h2 m hm', fun hsb => ?_⟩
      rcases h3 with h3 | h3
      · rw [hsb] at h3; cases h3
      · exact h3
    · rw [hout q hq] at he'; cases he'
  · by_cases hq : q < A.numStates
    · exact hsm q hq m hm'
    · rw [hmk q hq] at hm'; cases hm'
  · by_cases hq : q < A.numStates
    · rcases htr with h3 | h3
      · rw [hsb] at h3; cases h3
      · exact h3 q hq
    · exact hmk q hq

/-- The marks of a flipped edge. -/
def flipMarks (M : GAut) (q : Nat) (e : IEdge) : List Nat :=
  if e.marks.contains 0 || (M.marksOf q).contains 0 then [] else [0]

theorem flipAcc_out (M : GAut) (q : Nat) :
    (flipAcc M).out q = (M.out q).map fun e => { e with marks := flipMarks M q e } := by
  unfold flipAcc GAut.out
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
  cases M.edges[q]? <;> rfl

theorem flipAcc_marksOf (M : GAut) (q : Nat) : (flipAcc M).marksOf q = [] := by
  unfold flipAcc GAut.marksOf
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases M.stateMarks[q]? <;> rfl

/-- A complete automaton with one set: every rejected word is accepted
by the flipped automaton. -/
theorem flipAcc_accepts (M : GAut) (hwf : M.WF) (hc : M.Complete) (h1 : M.numSets = 1)
    (w : IWord) (hrej : ¬ M.Accepts w) : (flipAcc M).Accepts w := by
  let nxt : Nat → Nat → IEdge := fun i p =>
    if h : p < M.numStates then Classical.choose (hc p h (w i)) else default
  let Q : Nat → Nat := fun n => Nat.rec (motive := fun _ => Nat) M.start (fun i p => (nxt i p).dst) n
  have hQ : ∀ i, Q i < M.numStates := by
    intro i
    induction i with
    | zero => exact hwf.start
    | succ i ih =>
        have hspec := Classical.choose_spec (hc (Q i) ih (w i))
        show (nxt i (Q i)).dst < M.numStates
        simp only [nxt, ih, dite_true]
        exact (hwf.edges _ _ hspec.1).1
  have hE : ∀ i, nxt i (Q i) ∈ M.out (Q i) ∧ (nxt i (Q i)).label.eval (w i) = true := by
    intro i
    have hspec := Classical.choose_spec (hc (Q i) (hQ i) (w i))
    simp only [nxt, hQ i, dite_true]
    exact hspec
  have hrun : M.IsRun w Q (fun i => nxt i (Q i)) := ⟨rfl, fun i => ⟨(hE i).1, rfl, (hE i).2⟩⟩
  have hnacc : ¬ M.AcceptingRun Q (fun i => nxt i (Q i)) := fun ha => hrej ⟨_, _, hrun, ha⟩
  have hfin : ∃ n, ∀ m, n ≤ m → ¬ (0 ∈ (nxt m (Q m)).marks ∨ 0 ∈ M.marksOf (Q m)) := by
    apply Classical.byContradiction
    intro hne
    apply hnacc
    intro j hj n
    have hj0 : j = 0 := by omega
    subst hj0
    apply Classical.byContradiction
    intro hno
    exact hne ⟨n, fun m hm hmk => hno ⟨m, hm, hmk⟩⟩
  obtain ⟨n, hn⟩ := hfin
  refine ⟨Q, fun i => { nxt i (Q i) with marks := flipMarks M (Q i) (nxt i (Q i)) },
    ⟨rfl, fun i => ⟨?_, rfl, (hE i).2⟩⟩, fun j hj N => ?_⟩
  · rw [flipAcc_out]
    exact List.mem_map_of_mem (hE i).1
  · have hj0 : j = 0 := by simp [flipAcc] at hj; omega
    subst hj0
    refine ⟨max N n, Nat.le_max_left _ _, Or.inl ?_⟩
    have := hn (max N n) (Nat.le_max_right _ _)
    simp only [flipMarks, List.contains_iff_mem, Bool.or_eq_true]
    simp [this]

/-- What `inclIn` guarantees. -/
theorem inclIn_sound (A M : GAut) (h : inclIn A M = true) :
    M.WF ∧ M.numSets = 1 ∧ ∀ w, A.Accepts w → M.Accepts w := by
  unfold inclIn at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hn, hw⟩, he⟩ := h
  have hwf := wfb_spec M hw
  refine ⟨hwf, hn, fun w hA => ?_⟩
  obtain ⟨cl, cw, cc, _, cn⟩ := complete_spec M hwf
  have cn1 : (complete M).numSets = 1 := by rw [cn (by omega), hn]
  apply Classical.byContradiction
  intro hM
  have hrej : ¬ (complete M).Accepts w := fun h => hM ((cl w).mp h)
  exact Empty.isEmpty_sound A _ Wdba.emptyLimit he w hA (flipAcc_accepts _ cw cc cn1 w hrej)

/-- What `disjoint` guarantees. -/
theorem disjoint_sound (M An : GAut) (h : disjoint M An = true) (w : IWord) :
    M.Accepts w → An.Accepts w → False :=
  Empty.isEmpty_sound M An Wdba.emptyLimit h w

end Ltl2tgba
