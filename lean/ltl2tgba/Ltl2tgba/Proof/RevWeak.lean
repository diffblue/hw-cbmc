/-
Module: Proofs — merging transient states by reverse simulation

`checkBwdW_sound`: when `checkBwdW B A R W rk` holds, every word accepted
by `B` is accepted by `A`.  Fix an accepting run of `B`.  The ranks along
it never increase, so from some position `N` on they are constant
(`eventually_const`) and no edge of the run decreases them.  Let `Mb'` be
the marks of the run from `N` on (nothing before).  By induction on `n`,
every strong state listed for the `n`-th state of the run ends a path of
`A` from its start that reads the first `n` letters and dominates `Mb'`
(as in `checkBwd_sound`), and every weak state ends such a path that
dominates nothing.  At a rank decrease (so before `N`) a strong state may
be entered from a weak one, whose path dominates `Mb'` anyway since
`Mb'` is empty before `N`.  König's lemma of `Proof/RevSim.lean` then
gives an infinite run of `A` dominating `Mb'`, which is accepting since
`Mb'` agrees with the accepting run of `B` from `N` on.

`revWeak_spec`: the merge keeps the language, well-formedness, the number
of sets and the kind of acceptance.
-/

import Ltl2tgba.Impl.RevWeak
import Ltl2tgba.Proof.RevSim

namespace Ltl2tgba
namespace RevSim

/-- A non-increasing sequence of naturals is eventually constant. -/
theorem eventually_const (r : Nat → Nat) (h : ∀ i, r (i + 1) ≤ r i) :
    ∃ N, ∀ i, N ≤ i → r (i + 1) = r i := by
  suffices key : ∀ m k, r k ≤ m → ∃ N, ∀ i, N ≤ i → r (i + 1) = r i from key _ 0 (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
      intro k hk
      refine ⟨k, fun i hi => ?_⟩
      have mono : ∀ d, r (k + d) ≤ r k := by
        intro d
        induction d with
        | zero => exact Nat.le_refl _
        | succ d ih => exact Nat.le_trans (h _) ih
      have h1 := mono (i + 1 - k)
      have h2 := mono (i - k)
      rw [show k + (i + 1 - k) = i + 1 by omega] at h1
      rw [show k + (i - k) = i by omega] at h2
      omega
  | succ m ih =>
      intro k hk
      by_cases hall : ∀ i, k ≤ i → r (i + 1) = r i
      · exact ⟨k, hall⟩
      · have : ∃ i, k ≤ i ∧ r (i + 1) ≠ r i :=
          Classical.byContradiction fun hc => hall fun i hi =>
            Classical.byContradiction fun hne => hc ⟨i, hi, hne⟩
        obtain ⟨i, hi, hne⟩ := this
        have mono : ∀ d, r (k + d) ≤ r k := by
          intro d
          induction d with
          | zero => exact Nat.le_refl _
          | succ d ih => exact Nat.le_trans (h _) ih
        have h1 := mono (i - k)
        rw [show k + (i - k) = i by omega] at h1
        have h2 := h i
        exact ih (i + 1) (by omega)

section Paths

variable (A : GAut) (w : IWord)

/-- Dominating fewer marks keeps a path good. -/
theorem good_mono (M M' : Nat → List Nat) :
    ∀ (l : List IEdge) (q i : Nat), Good A w M q i l →
      (∀ k, k < l.length → ∀ j, j ∈ M' (i + k) → j ∈ M (i + k)) → Good A w M' q i l
  | [], _, _, _, _ => trivial
  | e :: l, q, i, h, hm => by
      obtain ⟨g1, g2, g3, g4⟩ := h
      refine ⟨g1, g2, fun j hj hjm => g3 j hj (by simpa using hm 0 (by simp) j (by simpa using hjm)),
        good_mono M M' l e.dst (i + 1) g4 fun k hk j hj => ?_⟩
      have := hm (k + 1) (by simp; omega) j (by rw [show i + (k + 1) = i + 1 + k by omega]; exact hj)
      rwa [show i + (k + 1) = i + 1 + k by omega] at this

end Paths

end RevSim

open RevSim in
/-- A checked certificate with weak states and ranks proves language
inclusion. -/
theorem checkBwdW_sound (B A : GAut) (R W : List (List Nat)) (rk : List Nat)
    (h : checkBwdW B A R W rk = true) : ∀ w, B.Accepts w → A.Accepts w := by
  simp only [checkBwdW, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn, hs⟩, hsw⟩, hC⟩ := h
  rintro w ⟨qb, eb, ⟨h0, hrun⟩, hacc⟩
  let Mb : Nat → List Nat := fun i => (eb i).marks ++ B.marksOf (qb i)
  have hok : ∀ i, stateOkW B A (inEdges A) R W rk (qb i) = true := fun i =>
    List.all_eq_true.mp hC _ (List.mem_range.mpr (lt_of_mem_out (hrun i).1))
  -- the facts checked for the edge of the run at position `i`
  have hedge : ∀ i, rankOf rk (eb i).dst ≤ rankOf rk (qb i) ∧
      (∀ q, q ∈ get R (eb i).dst →
        ((coverF A (inEdges A) (memRow A.numStates (get R (qb i))) q
          ((eb i).marks ++ B.marksOf (qb i))).eval (w i) = true ∨
        (rankOf rk (eb i).dst < rankOf rk (qb i) ∧
          (coverF A (inEdges A) (memRow A.numStates (get R (qb i) ++ get W (qb i))) q []).eval
            (w i) = true))) ∧
      (∀ q, q ∈ get W (eb i).dst →
        (coverF A (inEdges A) (memRow A.numStates (get R (qb i) ++ get W (qb i))) q []).eval
          (w i) = true) := by
    intro i
    have hk := hok i
    simp only [stateOkW, Bool.and_eq_true] at hk
    have := List.all_eq_true.mp hk.2 (eb i) (hrun i).1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    refine ⟨this.1.1, fun q hq => ?_, fun q hq => ?_⟩
    · have hv := implies_of_andNot (of_decide_eq_true (List.all_eq_true.mp this.1.2 q hq))
        (hrun i).2.2
      rw [Bdd.eval_or, Bool.or_eq_true] at hv
      rcases hv with hv | hv
      · exact Or.inl hv
      · split at hv
        · rename_i hlt; exact Or.inr ⟨hlt, hv⟩
        · simp [Bdd.eval] at hv
    · exact implies_of_andNot (of_decide_eq_true (List.all_eq_true.mp this.2 q hq)) (hrun i).2.2
  -- the ranks along the run settle from some position `N` on
  obtain ⟨N, hN⟩ := eventually_const (fun i => rankOf rk (qb i)) fun i => by
    have := (hedge i).1
    rwa [(hrun i).2.1] at this
  let Mb' : Nat → List Nat := fun i => if N ≤ i then Mb i else []
  let M0 : Nat → List Nat := fun _ => []
  have hsub : ∀ i j, j ∈ Mb' i → j ∈ Mb i := by
    intro i j hj
    simp only [Mb'] at hj
    split at hj
    · exact hj
    · simp at hj
  -- strong states end paths dominating `Mb'`, weak states plain paths
  have hpre : ∀ n, (∀ q, q ∈ get R (qb n) →
      ∃ l, l.length = n ∧ Good A w Mb' A.start 0 l ∧ endOf A.start l = q) ∧
      (∀ q, q ∈ get W (qb n) →
      ∃ l, l.length = n ∧ Good A w M0 A.start 0 l ∧ endOf A.start l = q) := by
    intro n
    induction n with
    | zero =>
        refine ⟨fun q hq => ?_, fun q hq => ?_⟩
        · rw [h0] at hq
          have := List.all_eq_true.mp hs q hq
          simp only [decide_eq_true_eq] at this
          exact ⟨[], rfl, trivial, this.symm⟩
        · rw [h0] at hq
          have := List.all_eq_true.mp hsw q hq
          simp only [decide_eq_true_eq] at this
          exact ⟨[], rfl, trivial, this.symm⟩
    | succ n ih =>
        obtain ⟨ihR, ihW⟩ := ih
        -- a path to any listed state of the source reads the first `n` letters
        have anyPath : ∀ p, p ∈ get R (qb n) ++ get W (qb n) →
            ∃ l, l.length = n ∧ Good A w M0 A.start 0 l ∧ endOf A.start l = p := by
          intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · obtain ⟨l, hl, hg, he⟩ := ihR p hp
            exact ⟨l, hl, good_mono A w Mb' M0 l _ _ hg fun _ _ _ hj => by simp [M0] at hj, he⟩
          · exact ihW p hp
        refine ⟨fun q hq => ?_, fun q hq => ?_⟩
        · rw [← (hrun n).2.1] at hq
          rcases (hedge n).2.1 q hq with hc | ⟨hlt, hc⟩
          · -- matched from a strong state with the marks
            obtain ⟨p, e, hp, he, hd, hm, hl⟩ := coverF_spec A _ q _ (w n) hc
            obtain ⟨l, hlen, hg, hlast⟩ := ihR p (mem_of_memRow hp)
            have hd' : ∀ j, j < A.numSets → j ∈ Mb' (0 + l.length) →
                j ∈ e.marks ++ A.marksOf (endOf A.start l) := by
              intro j hj hjm
              rw [hlast]
              rw [hlen, Nat.zero_add] at hjm
              exact dom_spec hm j (hsub n j hjm) hj
            obtain ⟨g, hlast'⟩ := good_snoc A w Mb' l A.start 0 e hg (hlast ▸ he)
              (by rw [hlen, Nat.zero_add]; exact hl) hd'
            exact ⟨l ++ [e], by simp [hlen], g, by rw [← hlast']; exact hd⟩
          · -- a rank decrease, before `N`: matched from any listed state
            rw [(hrun n).2.1] at hlt
            have hnN : n < N := by
              refine Classical.byContradiction fun hc' => ?_
              have := hN n (by omega)
              omega
            obtain ⟨p, e, hp, he, hd, _, hl⟩ := coverF_spec A _ q _ (w n) hc
            obtain ⟨l, hlen, hg, hlast⟩ := anyPath p (mem_of_memRow hp)
            have hg' : Good A w Mb' A.start 0 l :=
              good_mono A w M0 Mb' l _ _ hg fun k hk j hj => by
                rw [hlen] at hk
                simp only [Mb', Nat.zero_add, show ¬ N ≤ k from by omega, ↓reduceIte] at hj
                simp at hj
            have hd' : ∀ j, j < A.numSets → j ∈ Mb' (0 + l.length) →
                j ∈ e.marks ++ A.marksOf (endOf A.start l) := by
              intro j _ hjm
              simp only [Mb', hlen, Nat.zero_add, show ¬ N ≤ n from by omega, ↓reduceIte] at hjm
              simp at hjm
            obtain ⟨g, hlast'⟩ := good_snoc A w Mb' l A.start 0 e hg' (hlast ▸ he)
              (by rw [hlen, Nat.zero_add]; exact hl) hd'
            exact ⟨l ++ [e], by simp [hlen], g, by rw [← hlast']; exact hd⟩
        · rw [← (hrun n).2.1] at hq
          have hc := (hedge n).2.2 q hq
          obtain ⟨p, e, hp, he, hd, _, hl⟩ := coverF_spec A _ q _ (w n) hc
          obtain ⟨l, hlen, hg, hlast⟩ := anyPath p (mem_of_memRow hp)
          obtain ⟨g, hlast'⟩ := good_snoc A w M0 l A.start 0 e hg (hlast ▸ he)
            (by rw [hlen, Nat.zero_add]; exact hl) (fun _ _ hj => by simp [M0] at hj)
          exact ⟨l ++ [e], by simp [hlen], g, by rw [← hlast']; exact hd⟩
  have hext : GoodExt A w Mb' A.start 0 := by
    intro m
    have hk := hok m
    simp only [stateOkW, Bool.and_eq_true] at hk
    cases hq : get R (qb m) with
    | nil => rw [hq] at hk; simp at hk
    | cons q _ =>
        obtain ⟨l, hl, hg, _⟩ := (hpre m).1 q (by rw [hq]; exact List.mem_cons_self ..)
        exact ⟨l, hl, hg⟩
  obtain ⟨qa, ea, hra, hdom⟩ := run_of_ext A w Mb' hext
  refine ⟨qa, ea, hra, fun j hj N' => ?_⟩
  obtain ⟨m, hm, hb⟩ := hacc j (by rw [hn]; exact hj) (max N N')
  have hm' : j ∈ Mb' m := by
    simp only [Mb', Mb, show N ≤ m from by omega, ↓reduceIte]
    exact List.mem_append.mpr hb
  exact ⟨m, by omega, List.mem_append.mp (hdom m j hj hm')⟩

namespace RevWeak

/-- An accepted candidate has the language of the input. -/
theorem accept_spec (A B : GAut) (h : accept A B = true) : ∀ w, B.Accepts w ↔ A.Accepts w := by
  simp only [accept, checkW, Bool.and_eq_true] at h
  exact fun w => ⟨checkBwdW_sound B A _ _ _ h.1.2 w, checkBwdF_sound A B _ h.2 w⟩

end RevWeak

/-- Merging transient states keeps the language, well-formedness, the
number of sets and the kind of acceptance. -/
theorem revWeak_spec (A : GAut) (hwf : A.WF) :
    (∀ w, (revWeak A).Accepts w ↔ A.Accepts w) ∧ (revWeak A).WF ∧
      (revWeak A).numSets = A.numSets ∧ (revWeak A).stateBased = A.stateBased := by
  unfold revWeak
  split
  · simp only
    split
    · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩
    · split
      · rename_i ha
        exact ⟨RevWeak.accept_spec A _ ha, ValRed.quotD_spec A _ hwf⟩
      · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩
  · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩

end Ltl2tgba
