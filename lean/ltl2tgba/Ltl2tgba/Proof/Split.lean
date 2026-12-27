/-
Module: Proofs — products with suspendable automata and `G F` automata

`prod_accepts`: the product of `Impl/Split.lean` accepts the intersection
of the languages, provided

* along every run of `L` the targets settle (they are either in or out
  of the targets from some point on), and every accepting run of `L`
  settles inside the targets;
* `R` has an acceptance set, unless every state is a target;
* every state is a target, or the language of `R` is suspendable: it
  contains `w` exactly when it contains every suffix of `w`.

A run of the product that settles inside the targets restarts `R` for the
last time where it enters them, so it contains a run of `R` on a suffix
of the word; conversely a product run follows, after each entry into the
targets, an accepting run of `R` on the suffix from there.

`gf_sound` and `gf_complete`: the automaton `gfAut A t` accepts only
words with infinitely many suffixes that `A` accepts, and accepts every
word all of whose suffixes `A` accepts.  It cuts a run into segments, each
a path of `A` from the start to `t`.
-/

import Ltl2tgba.Impl.Split
import Ltl2tgba.Proof.Acc
import Ltl2tgba.Proof.Degen
import Ltl2tgba.Proof.Bdd
import Ltl2tgba.Proof.Shift
import Ltl2tgba.Proof.Simplify

namespace Ltl2tgba
namespace Split

/-! ## The product -/

theorem mem_prod_succ (L R : GAut) (T : Nat → Bool) (s : Nat × Option Nat)
    (x : (Nat × Option Nat) × Bdd × List Nat) :
    x ∈ (prodSAut L R T).succ s ↔ ∃ e, e ∈ L.out s.1 ∧
      ((T e.dst = true ∧ ∃ f, f ∈ R.out (s.2.getD R.start) ∧ e.label.and f.label ≠ .ff ∧
          x = ((e.dst, some f.dst), e.label.and f.label, e.marks ++ f.marks.map (· + L.numSets))) ∨
        (T e.dst = false ∧ x = ((e.dst, none), e.label, e.marks))) := by
  simp only [prodSAut, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hx⟩
    refine ⟨e, he, ?_⟩
    cases hT : T e.dst
    · simp only [hT, Bool.false_eq_true, ite_false, List.mem_singleton] at hx
      exact Or.inr ⟨rfl, hx⟩
    · simp only [hT, ite_true, List.mem_filterMap] at hx
      obtain ⟨f, hf, hx⟩ := hx
      split at hx
      · cases hx
      · rename_i hne
        exact Or.inl ⟨rfl, f, hf, hne, (Option.some.inj hx).symm⟩
  · rintro ⟨e, he, ⟨hT, f, hf, hne, rfl⟩ | ⟨hT, rfl⟩⟩
    · refine ⟨e, he, ?_⟩
      simp only [hT, ite_true, List.mem_filterMap]
      exact ⟨f, hf, by simp [hne]⟩
    · refine ⟨e, he, ?_⟩
      simp [hT]

/-- What `prod_accepts` assumes of the targets. -/
structure TargetsOk (L R : GAut) (T : Nat → Bool) : Prop where
  settle : ∀ w q e, L.IsRun w q e → ∃ N, ∀ i, N ≤ i → T (q i) = T (q N)
  acc : ∀ w q e, L.IsRun w q e → L.AcceptingRun q e → ∃ N, ∀ i, N ≤ i → T (q i) = true
  sets : R.numSets = 0 → ∀ q, T q = true
  susp : (∀ q, T q = true) ∨ ∀ w p, R.Accepts (shift w p) ↔ R.Accepts w

theorem marks_lt_of_wf {A : GAut} (hwf : A.WF) {q : Nat} {e : IEdge} (he : e ∈ A.out q)
    {j : Nat} (hj : j ∈ e.marks) : j < A.numSets := (hwf.edges q e he).2.1 j hj

theorem accRun_trans (A : GAut) (hwf : A.WF) (ht : A.stateBased = false) (q : Nat → Nat)
    (e : Nat → IEdge) :
    A.AcceptingRun q e ↔ ∀ j, j < A.numSets → InfinitelyOften (fun i => j ∈ (e i).marks) :=
  Acc.acceptingRun_iff A (hwf.trans ht) q e

theorem mem_shifted {nL j : Nat} {ms : List Nat} : nL + j ∈ ms.map (· + nL) ↔ j ∈ ms := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩; rw [show a = j by omega] at ha; exact ha
  · intro h; exact ⟨j, h, by omega⟩

theorem not_mem_shifted {nL j : Nat} {ms : List Nat} (hj : j < nL) : j ∉ ms.map (· + nL) := by
  simp only [List.mem_map, not_exists, not_and]
  intro a _ h; omega

/-- The product accepts only words that both automata accept. -/
theorem prod_sound (L R : GAut) (T : Nat → Bool) (hL : L.WF) (hLt : L.stateBased = false)
    (hR : R.WF) (hRt : R.stateBased = false) (hT : TargetsOk L R T) (w : IWord)
    (h : (prodSAut L R T).Accepts w) : L.Accepts w ∧ R.Accepts w := by
  classical
  obtain ⟨s, x, ⟨hs0, hrun⟩, hacc⟩ := h
  have hmem := fun i => (mem_prod_succ L R T (s i) (x i)).mp (hrun i).1
  let eL : Nat → IEdge := fun i => Classical.choose (hmem i)
  have heL : ∀ i, eL i ∈ L.out (s i).1 ∧
      ((T (eL i).dst = true ∧ ∃ f, f ∈ R.out ((s i).2.getD R.start) ∧
          (eL i).label.and f.label ≠ .ff ∧
          x i = (((eL i).dst, some f.dst), (eL i).label.and f.label,
            (eL i).marks ++ f.marks.map (· + L.numSets))) ∨
        (T (eL i).dst = false ∧ x i = (((eL i).dst, none), (eL i).label, (eL i).marks))) :=
    fun i => Classical.choose_spec (hmem i)
  -- the left run
  have hdst : ∀ i, (eL i).dst = (s (i + 1)).1 := by
    intro i
    rw [← (hrun i).2.1]
    rcases (heL i).2 with ⟨_, f, _, _, hx⟩ | ⟨_, hx⟩ <;> rw [hx]
  have hTdst : ∀ i, T (s (i + 1)).1 = T (eL i).dst := fun i => by rw [hdst i]
  have hlab : ∀ i, (eL i).label.eval (w i) = true := by
    intro i
    have := (hrun i).2.2
    rcases (heL i).2 with ⟨_, f, _, _, hx⟩ | ⟨_, hx⟩ <;> rw [hx] at this
    · rw [Bdd.eval_and] at this; exact (Bool.and_eq_true _ _ ▸ this).1
    · exact this
  have hLrun : L.IsRun w (fun i => (s i).1) eL :=
    ⟨by show (s 0).1 = L.start; rw [hs0]; simp only [prodSAut]; split <;> rfl,
     fun i => ⟨(heL i).1, hdst i, hlab i⟩⟩
  have hleft : ∀ i j, j < L.numSets → (j ∈ (x i).2.2 ↔ j ∈ (eL i).marks) := by
    intro i j hj
    rcases (heL i).2 with ⟨_, f, _, _, hx⟩ | ⟨_, hx⟩ <;> rw [hx]
    · simp only [List.mem_append, not_mem_shifted hj, or_false]
  have hPacc : ∀ j, j < L.numSets + R.numSets → InfinitelyOften (fun i => j ∈ (x i).2.2) := by
    intro j hj n
    obtain ⟨m, hm, h⟩ := hacc j hj n
    simp only [prodSAut, List.not_mem_nil, or_false] at h
    exact ⟨m, hm, h⟩
  have hLacc : L.AcceptingRun (fun i => (s i).1) eL := by
    rw [accRun_trans L hL hLt]
    intro j hj n
    obtain ⟨m, hm, h⟩ := hPacc j (by omega) n
    exact ⟨m, hm, (hleft m j hj).mp h⟩
  refine ⟨⟨_, _, hLrun, hLacc⟩, ?_⟩
  -- outside the targets the product has no right state
  have hnone : ∀ i, T (s i).1 = false → (s i).2 = none := by
    intro i hi
    cases i with
    | zero => rw [hs0] at hi ⊢; simp only [prodSAut] at hi ⊢; split <;> simp_all
    | succ i =>
        rw [← (hrun i).2.1]
        rcases (heL i).2 with ⟨hT', f, _, _, hx⟩ | ⟨_, hx⟩
        · rw [hTdst i] at hi; rw [hi] at hT'; cases hT'
        · rw [hx]
  obtain ⟨N, hN⟩ := hT.settle w _ _ hLrun
  cases hTN : T (s N).1 with
  | false =>
      exfalso
      have hz : R.numSets ≠ 0 := fun h0 => by rw [hT.sets h0] at hTN; cases hTN
      obtain ⟨m, hm, h⟩ := hPacc L.numSets (by omega) N
      rcases (heL m).2 with ⟨hT', f, _, _, hx⟩ | ⟨_, hx⟩
      · rw [← hTdst m, hN (m + 1) (by omega), hTN] at hT'; cases hT'
      · rw [hx] at h
        have := marks_lt_of_wf hL (heL m).1 h
        omega
  | true =>
      have hP : ∀ i, N ≤ i → T (s i).1 = true := fun i hi => (hN i hi).trans hTN
      obtain ⟨p0, hp0, hleast⟩ := exists_least (fun p => ∀ i, p ≤ i → T (s i).1 = true) N hP
      let p' := p0 - 1
      have hafter : ∀ i, p' ≤ i → T (eL i).dst = true := fun i hi => by
        rw [← hTdst i]; exact hp0 (i + 1) (by omega)
      have hstart : (s p').2.getD R.start = R.start := by
        cases hp : p0 with
        | zero =>
            have h0 : T (s 0).1 = true := hp0 0 (by omega)
            have : p' = 0 := by omega
            rw [this]
            rw [hs0] at h0 ⊢
            simp only [prodSAut] at h0 ⊢
            split <;> simp_all
        | succ k =>
            have hk : p' = k := by omega
            have hTk : T (s k).1 = false := by
              cases hc : T (s k).1 with
              | false => rfl
              | true =>
                  exfalso
                  apply hleast k (by omega)
                  intro i hi
                  rcases Nat.lt_or_ge i (k + 1) with h | h
                  · rw [show i = k by omega]; exact hc
                  · exact hp0 i (by omega)
            rw [hk, hnone k hTk]; rfl
      -- the right edges
      have hf : ∀ i, ∃ f : IEdge, T (eL i).dst = true →
          f ∈ R.out ((s i).2.getD R.start) ∧ (x i).2.1 = (eL i).label.and f.label ∧
          (x i).2.2 = (eL i).marks ++ f.marks.map (· + L.numSets) ∧
          (s (i + 1)).2 = some f.dst := by
        intro i
        rcases (heL i).2 with ⟨_, f, hf, _, hx⟩ | ⟨hT', _⟩
        · refine ⟨f, fun _ => ⟨hf, by rw [hx], by rw [hx], ?_⟩⟩
          rw [← (hrun i).2.1, hx]
        · exact ⟨default, fun h => by rw [hT'] at h; cases h⟩
      let fR : Nat → IEdge := fun i => Classical.choose (hf i)
      have hfR : ∀ i, p' ≤ i → _ := fun i hi => Classical.choose_spec (hf i) (hafter i hi)
      let rq : Nat → Nat := fun k => (s (p' + k)).2.getD R.start
      have hRrun : R.IsRun (shift w p') rq (fun k => fR (p' + k)) := by
        refine ⟨hstart, fun k => ⟨(hfR (p' + k) (by omega)).1, ?_, ?_⟩⟩
        · show (fR (p' + k)).dst = (s (p' + k + 1)).2.getD R.start
          rw [(hfR (p' + k) (by omega)).2.2.2]; rfl
        · have := (hrun (p' + k)).2.2
          rw [(hfR (p' + k) (by omega)).2.1, Bdd.eval_and] at this
          exact (Bool.and_eq_true _ _ ▸ this).2
      have hRacc : R.AcceptingRun rq (fun k => fR (p' + k)) := by
        rw [accRun_trans R hR hRt]
        intro j hj n
        obtain ⟨m, hm, h⟩ := hPacc (L.numSets + j) (by omega) (n + p')
        rw [(hfR m (by omega)).2.2.1, List.mem_append] at h
        rcases h with h | h
        · have := marks_lt_of_wf hL (heL m).1 h; omega
        · refine ⟨m - p', by omega, ?_⟩
          show j ∈ (fR (p' + (m - p'))).marks
          rw [show p' + (m - p') = m by omega]
          exact mem_shifted.mp h
      have hacc' : R.Accepts (shift w p') := ⟨_, _, hRrun, hRacc⟩
      rcases hT.susp with hall | hsusp
      · have : p0 = 0 := by
          apply Classical.byContradiction
          intro hne
          exact hleast 0 (by omega) (fun i _ => hall _)
        have : p' = 0 := by omega
        rw [this, shift_zero] at hacc'
        exact hacc'
      · exact (hsusp w p').mp hacc'

/-- The entry point of the current visit to the targets. -/
def entry (T : Nat → Bool) (q : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if T (q i) then entry T q i else i

theorem entry_le (T : Nat → Bool) (q : Nat → Nat) : ∀ i, entry T q i ≤ i
  | 0 => Nat.le_refl _
  | i + 1 => by
      simp only [entry]
      split
      · have := entry_le T q i; omega
      · omega

theorem entry_succ_le (T : Nat → Bool) (q : Nat → Nat) (i : Nat) : entry T q (i + 1) ≤ i := by
  simp only [entry]
  split
  · exact entry_le T q i
  · exact Nat.le_refl _

theorem entry_all (T : Nat → Bool) (q : Nat → Nat) (hall : ∀ q, T q = true) : ∀ i, entry T q i = 0
  | 0 => rfl
  | i + 1 => by simp only [entry, hall, ite_true]; exact entry_all T q hall i

theorem entry_const (T : Nat → Bool) (q : Nat → Nat) (N : Nat) (hN : ∀ i, N ≤ i → T (q i) = true) :
    ∀ i, N ≤ i → entry T q i = entry T q N := by
  intro i hi
  induction i with
  | zero => rw [show N = 0 by omega]
  | succ i ih =>
      rcases Nat.lt_or_ge i N with h | h
      · rw [show N = i + 1 by omega]
      · simp only [entry, hN i h, ite_true]; exact ih h

/-- The product accepts every word that both automata accept. -/
theorem prod_complete (L R : GAut) (T : Nat → Bool) (hL : L.WF) (hLt : L.stateBased = false)
    (hR : R.WF) (hRt : R.stateBased = false) (hT : TargetsOk L R T) (w : IWord)
    (hLa : L.Accepts w) (hRa : R.Accepts w) : (prodSAut L R T).Accepts w := by
  classical
  obtain ⟨ql, el, hLrun, hLacc⟩ := hLa
  obtain ⟨N, hN⟩ := hT.acc w ql el hLrun hLacc
  let st := entry T ql
  -- an accepting run of `R` on the suffix from each entry point
  have hRs : ∀ i, R.Accepts (shift w (st i)) := by
    intro i
    rcases hT.susp with hall | hsusp
    · rw [show st i = 0 from entry_all T ql hall i, shift_zero]; exact hRa
    · exact (hsusp w _).mpr hRa
  have hex : ∀ p, ∃ rq : Nat → Nat, ∃ re : Nat → IEdge,
      R.Accepts (shift w p) → R.IsRun (shift w p) rq re ∧ R.AcceptingRun rq re := by
    intro p
    by_cases h : R.Accepts (shift w p)
    · obtain ⟨rq, re, h1, h2⟩ := h; exact ⟨rq, re, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => 0, fun _ => default, fun h' => absurd h' h⟩
  let rq : Nat → Nat → Nat := fun p => Classical.choose (hex p)
  let re : Nat → Nat → IEdge := fun p => Classical.choose (Classical.choose_spec (hex p))
  have hre : ∀ p, R.Accepts (shift w p) → R.IsRun (shift w p) (rq p) (re p) ∧
      R.AcceptingRun (rq p) (re p) :=
    fun p => Classical.choose_spec (Classical.choose_spec (hex p))
  have hRr : ∀ i, R.IsRun (shift w (st i)) (rq (st i)) (re (st i)) := fun i => (hre _ (hRs i)).1
  -- the product run
  let fE : Nat → IEdge := fun i => re (st (i + 1)) (i - st (i + 1))
  let s : Nat → Nat × Option Nat := fun i =>
    (ql i, if T (ql i) then some (rq (st i) (i - st i)) else none)
  let x : Nat → (Nat × Option Nat) × Bdd × List Nat := fun i =>
    if T (ql (i + 1)) then
      ((ql (i + 1), some (fE i).dst), (el i).label.and (fE i).label,
        (el i).marks ++ (fE i).marks.map (· + L.numSets))
    else ((ql (i + 1), none), (el i).label, (el i).marks)
  have hst1 : ∀ i, st (i + 1) ≤ i := entry_succ_le T ql
  -- the right edge leaves the right state of the product
  have hfE : ∀ i, T (ql (i + 1)) = true →
      fE i ∈ R.out ((s i).2.getD R.start) ∧
      (fE i).dst = rq (st (i + 1)) (i + 1 - st (i + 1)) ∧
      (fE i).label.eval (w i) = true := by
    intro i _
    have hr := (hRr (i + 1)).2 (i - st (i + 1))
    have hsub : i + 1 - st (i + 1) = i - st (i + 1) + 1 := by have := hst1 i; omega
    refine ⟨?_, by rw [hsub]; exact hr.2.1, ?_⟩
    · have hsrc : (s i).2.getD R.start = rq (st (i + 1)) (i - st (i + 1)) := by
        show (if T (ql i) then some (rq (st i) (i - st i)) else none).getD R.start = _
        cases hTi : T (ql i) with
        | true =>
            have : st (i + 1) = st i := by
              show entry T ql (i + 1) = entry T ql i
              simp only [entry, hTi, ite_true]
            simp only [ite_true, Option.getD_some, this]
        | false =>
            have : st (i + 1) = i := by
              show entry T ql (i + 1) = i
              simp only [entry, hTi, Bool.false_eq_true, ite_false]
            simp only [Bool.false_eq_true, ite_false, Option.getD_none, this, Nat.sub_self]
            exact ((hRr (i + 1)).1.symm.trans (by rw [this])).symm ▸ rfl
      rw [hsrc]; exact hr.1
    · have := hr.2.2
      simp only [shift] at this
      rwa [show st (i + 1) + (i - st (i + 1)) = i by have := hst1 i; omega] at this
  have hlab : ∀ i, (x i).2.1.eval (w i) = true := by
    intro i
    simp only [x]
    split
    · rename_i hT'
      simp only [Bdd.eval_and, (hLrun.2 i).2.2, (hfE i hT').2.2, Bool.and_self]
    · exact (hLrun.2 i).2.2
  refine ⟨s, x, ⟨?_, fun i => ⟨?_, ?_, hlab i⟩⟩, ?_⟩
  · show (ql 0, if T (ql 0) then some (rq (st 0) (0 - st 0)) else none) = (prodSAut L R T).init
    have h0 : rq (st 0) (0 - st 0) = R.start := (hRr 0).1
    simp only [prodSAut, hLrun.1, h0]
    split <;> rfl
  · rw [mem_prod_succ]
    refine ⟨el i, (hLrun.2 i).1, ?_⟩
    have hd := (hLrun.2 i).2.1
    show (T (el i).dst = true ∧ _) ∨ (T (el i).dst = false ∧ _)
    rw [hd]
    cases hT' : T (ql (i + 1)) with
    | true =>
        left
        refine ⟨rfl, fE i, (hfE i hT').1, ?_, ?_⟩
        · intro hff
          have := hlab i
          simp only [x, hT', ite_true] at this
          rw [hff] at this; cases this
        · simp only [x, hT', ite_true]
    | false =>
        right
        exact ⟨rfl, by simp only [x, hT', Bool.false_eq_true, ite_false]⟩
  · show (x i).1 = (ql (i + 1), if T (ql (i + 1)) then some (rq (st (i + 1)) (i + 1 - st (i + 1))) else none)
    simp only [x]
    split
    · rename_i hT'; rw [(hfE i hT').2.1]
    · simp
  · intro j hj n
    simp only [prodSAut, List.not_mem_nil, or_false]
    rcases Nat.lt_or_ge j L.numSets with hjl | hjl
    · obtain ⟨m, hm, h⟩ := (accRun_trans L hL hLt ql el).mp hLacc j hjl n
      refine ⟨m, hm, ?_⟩
      simp only [x]
      split
      · exact List.mem_append_left _ h
      · exact h
    · obtain ⟨k, rfl⟩ := exists_add_of_le hjl
      have hk : k < R.numSets := by simp only [prodSAut] at hj; omega
      have hconst := entry_const T ql N hN
      let S := st N
      obtain ⟨m, hm, h⟩ := (accRun_trans R hR hRt _ _).mp (hre S (hRs N)).2 k hk (n + N)
      refine ⟨S + m, by omega, ?_⟩
      have hT' : T (ql (S + m + 1)) = true := hN _ (by omega)
      have hS : st (S + m + 1) = S := hconst _ (by omega)
      simp only [x, hT', ite_true]
      apply List.mem_append_right
      show L.numSets + k ∈ (re (st (S + m + 1)) (S + m - st (S + m + 1))).marks.map (· + L.numSets)
      rw [hS, show S + m - S = m by omega]
      exact mem_shifted.mpr h

theorem prod_accepts (L R : GAut) (T : Nat → Bool) (hL : L.WF) (hLt : L.stateBased = false)
    (hR : R.WF) (hRt : R.stateBased = false) (hT : TargetsOk L R T) (w : IWord) :
    (prodSAut L R T).Accepts w ↔ L.Accepts w ∧ R.Accepts w :=
  ⟨prod_sound L R T hL hLt hR hRt hT w, fun h => prod_complete L R T hL hLt hR hRt hT w h.1 h.2⟩

/-! ## The targets -/

theorem targetsOk_all (L R : GAut) : TargetsOk L R (fun _ => true) :=
  ⟨fun _ _ _ _ => ⟨0, fun _ _ => rfl⟩, fun _ _ _ _ _ => ⟨0, fun _ _ => rfl⟩,
    fun _ _ => rfl, Or.inl fun _ => rfl⟩

theorem targetsOk_checked (L R : GAut) (hL : L.WF) (C : Array Nat) (F : Array (Option Nat))
    (hc : Acc.Checked L C F (List.range L.numSets)) (hz : R.numSets ≠ 0)
    (hsusp : ∀ w p, R.Accepts (shift w p) ↔ R.Accepts w) : TargetsOk L R (Acc.accOf F C) := by
  have hset : ∀ w q e, L.IsRun w q e → ∃ N, ∀ i, N ≤ i → Acc.cls C (q i) = Acc.cls C (q N) :=
    fun w q e hr => Acc.settle (fun i => Acc.cls C (q i)) (fun i => by
      have := (hc.edges (q i) (e i) (Bisim.lt_of_run L hL hr i) (hr.2 i).1).1
      rw [(hr.2 i).2.1] at this; exact this)
  refine ⟨fun w q e hr => ?_, fun w q e hr hacc => ?_, fun h => absurd h hz, Or.inr hsusp⟩
  · obtain ⟨N, hN⟩ := hset w q e hr
    exact ⟨N, fun i hi => by unfold Acc.accOf; rw [hN i hi]⟩
  · obtain ⟨N, hN⟩ := hset w q e hr
    refine ⟨N, fun i hi => ?_⟩
    unfold Acc.accOf
    rw [hN i hi]
    cases hF : F.getD (Acc.cls C (q N)) none with
    | none => rfl
    | some j =>
        exfalso
        obtain ⟨hj, _⟩ := (hc.edges (q N) (e N) (Bisim.lt_of_run L hL hr N) (hr.2 N).1).2 j hF
        obtain ⟨m, hm, hjm⟩ := (accRun_trans L hL hc.trans q e).mp hacc j hj N
        have hFm : F.getD (Acc.cls C (q m)) none = some j := by rw [hN m hm]; exact hF
        have hint : Acc.internal C (q m) (e m) = true := by
          unfold Acc.internal
          rw [(hr.2 m).2.1, hN (m + 1) (by omega), hN m hm]
          exact beq_self_eq_true _
        exact (hc.edges (q m) (e m) (Bisim.lt_of_run L hL hr m) (hr.2 m).1).2 j hFm |>.2 hint hjm

theorem chooseTargets_ok (susp : Bool) (L R : GAut) (hL : L.WF)
    (hsusp : susp = true → ∀ w p, R.Accepts (shift w p) ↔ R.Accepts w) :
    TargetsOk L R (chooseTargets susp L R) := by
  unfold chooseTargets
  split
  · rename_i h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    unfold targets
    simp only
    split
    · rename_i hc
      exact targetsOk_checked L R hL _ _ (Acc.check_spec _ _ _ _ hc) h.2 (hsusp h.1)
    · exact targetsOk_all L R
  · exact targetsOk_all L R

/-- The product keeps well-formedness and accepts the intersection. -/
theorem product_spec (susp : Bool) (L R : GAut) (limit : Nat) (P : GAut) (hL : L.WF)
    (hLt : L.stateBased = false) (hR : R.WF) (hRt : R.stateBased = false)
    (hsusp : susp = true → ∀ w p, R.Accepts (shift w p) ↔ R.Accepts w)
    (h : product susp L R limit = .ok P) :
    (∀ w, P.Accepts w ↔ L.Accepts w ∧ R.Accepts w) ∧ P.WF ∧ P.stateBased = false := by
  unfold product at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨sts, P'⟩ := r
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hT := chooseTargets_ok susp L R hL hsusp
    refine ⟨fun w => (explore_correct _ _ _ _ _ hr w).trans
        (prod_accepts L R _ hL hLt hR hRt hT w), ?_, (explore_facts _ _ _ _ _ hr).2⟩
    refine explore_wf _ _ _ _ _ hr ?_ (fun _ _ hm => absurd hm List.not_mem_nil)
      (fun hb => absurd hb (by simp)) (fun _ _ => rfl)
    intro s x hx m hm
    obtain ⟨e, he, ⟨_, f, hf, _, rfl⟩ | ⟨_, rfl⟩⟩ := (mem_prod_succ _ _ _ s x).mp hx
    · simp only [prodSAut, List.mem_append, List.mem_map] at hm ⊢
      rcases hm with hm | ⟨a, ha, rfl⟩
      · have := marks_lt_of_wf hL he hm; omega
      · have := marks_lt_of_wf hR hf ha; omega
    · simp only [prodSAut]
      have := marks_lt_of_wf hL he hm; omega

/-! ## `G F` automata -/

/-- What `gfCheck` guarantees. -/
structure GfOk (A : GAut) (t m : Nat) (C : Array Nat) : Prop where
  trans : A.stateBased = false
  sink : ∃ e, e ∈ A.out t ∧ e.dst = t ∧ e.label = .tt ∧ ∀ j, j < A.numSets → j ∈ e.marks
  mlt : m < A.numSets
  mono : ∀ q e, q < A.numStates → e ∈ A.out q → Acc.cls C e.dst ≤ Acc.cls C q
  only : ∀ q e, q < A.numStates → e ∈ A.out q → m ∈ e.marks → Acc.internal C q e = true → q = t

theorem gfCheck_spec (A : GAut) (t : Nat) (h : gfCheck A = some t) :
    ∃ m, GfOk A t m (Acc.components A) := by
  unfold gfCheck at h
  split at h
  · cases h
  · rename_i hsb
    simp only at h
    split at h
    · cases h
    · rename_i t' ht'
      split at h
      · rename_i hany
        cases h
        have hs := List.find?_some ht'
        simp only [isSink, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
          List.mem_range, List.elem_eq_mem, decide_eq_true_eq] at hs
        obtain ⟨e, he, ⟨⟨hd, hl⟩, hm⟩⟩ := hs
        obtain ⟨m, hm', hon⟩ := List.any_eq_true.mp hany
        simp only [onlyAt, List.all_eq_true, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hon
        refine ⟨m, ⟨by simpa using hsb, ⟨e, he, hd, hl, fun j hj => ?_⟩, List.mem_range.mp hm',
          fun q e hq he => (hon q hq e he).1, fun q e hq he hme hint => ?_⟩⟩
        · simpa using hm j hj
        · rcases (hon q hq e he).2 with (h1 | h1) | h1
          · simp only [List.contains_eq_mem, decide_eq_false_iff_not] at h1
            exact absurd hme h1
          · rw [hint] at h1; cases h1
          · exact h1
      · cases h

theorem gfAut_out (A : GAut) (t q : Nat) :
    (gfAut A t).out q = (A.out q).map (gfImg A.start t) :=
  getD_map_edges _ _ rfl q

theorem gfAut_marksOf (A : GAut) (t q : Nat) : (gfAut A t).marksOf q = [] := by
  unfold GAut.marksOf gfAut
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases A.stateMarks[q]? <;> rfl

theorem gfImg_label (s t : Nat) (e : IEdge) : (gfImg s t e).label = e.label := by
  unfold gfImg; split <;> rfl

theorem gfAut_wf (A : GAut) (t : Nat) (hwf : A.WF) : (gfAut A t).WF := by
  have hn : (gfAut A t).numStates = A.numStates := by simp [gfAut, GAut.numStates]
  refine ⟨?_, ?_, fun q e he => ?_, fun q m hm => ?_, fun _ q => gfAut_marksOf A t q⟩
  · rw [hn]; exact hwf.start
  · rw [hn]; simp [gfAut, hwf.marksSize]
  · rw [gfAut_out] at he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    unfold gfImg
    split
    · refine ⟨by rw [hn]; exact hwf.start, fun m hm => ?_, fun hb => absurd hb (by simp [gfAut])⟩
      simp only [List.mem_singleton] at hm; subst hm; simp [gfAut]
    · exact ⟨by rw [hn]; exact (hwf.edges q a ha).1, fun m hm => absurd hm List.not_mem_nil,
        fun _ => rfl⟩
  · rw [gfAut_marksOf] at hm; cases hm

/-- Every accepting run of `A` visits `t` after its first step. -/
theorem gf_reach (A : GAut) (t m : Nat) (C : Array Nat) (hok : GfOk A t m C) (hwf : A.WF)
    (w : IWord) (Q : Nat → Nat) (E : Nat → IEdge) (hr : A.IsRun w Q E) (ha : A.AcceptingRun Q E) :
    ∃ i, 1 ≤ i ∧ Q i = t := by
  obtain ⟨N, hN⟩ := Acc.settle (fun i => Acc.cls C (Q i)) (fun i => by
    have := hok.mono (Q i) (E i) (Bisim.lt_of_run A hwf hr i) (hr.2 i).1
    rw [(hr.2 i).2.1] at this; exact this)
  obtain ⟨i, hi, hm⟩ := (accRun_trans A hwf hok.trans Q E).mp ha m hok.mlt (N + 1)
  refine ⟨i, by omega, hok.only (Q i) (E i) (Bisim.lt_of_run A hwf hr i) (hr.2 i).1 hm ?_⟩
  unfold Acc.internal
  rw [(hr.2 i).2.1]
  show (Acc.cls C (Q (i + 1)) == Acc.cls C (Q i)) = true
  rw [hN (i + 1) (by omega), hN i (by omega)]
  exact beq_self_eq_true _

/-- `gfAut A t` accepts only words with infinitely many suffixes in the
language of `A`. -/
theorem gf_sound (A : GAut) (t m : Nat) (C : Array Nat) (hok : GfOk A t m C) (w : IWord)
    (h : (gfAut A t).Accepts w) : ∀ n, ∃ p, n ≤ p ∧ A.Accepts (shift w p) := by
  classical
  obtain ⟨q, e, ⟨h0, hr⟩, hacc⟩ := h
  have hex : ∀ i, ∃ a, a ∈ A.out (q i) ∧ gfImg A.start t a = e i := by
    intro i
    have := (hr i).1
    rw [gfAut_out] at this
    exact List.mem_map.mp this
  let a : Nat → IEdge := fun i => Classical.choose (hex i)
  have ha : ∀ i, a i ∈ A.out (q i) ∧ gfImg A.start t (a i) = e i :=
    fun i => Classical.choose_spec (hex i)
  have hlab : ∀ i, (a i).label.eval (w i) = true := by
    intro i; rw [← gfImg_label A.start t, (ha i).2]; exact (hr i).2.2
  have hnext : ∀ i, (a i).dst ≠ t → (a i).dst = q (i + 1) := by
    intro i hne
    rw [← (hr i).2.1, ← (ha i).2]
    unfold gfImg; simp [hne]
  have hmark : ∀ n, ∃ i, n ≤ i ∧ (a i).dst = t := by
    intro n
    obtain ⟨i, hi, h⟩ := hacc 0 (by simp [gfAut]) n
    rw [gfAut_marksOf] at h
    refine ⟨i, hi, ?_⟩
    rcases h with h | h
    · rw [← (ha i).2] at h
      unfold gfImg at h
      split at h
      · assumption
      · cases h
    · cases h
  have hreset : ∀ i, (a i).dst = t → q (i + 1) = A.start := by
    intro i hd
    rw [← (hr i).2.1, ← (ha i).2]
    unfold gfImg; simp [hd]
  obtain ⟨es, hes, hesd, hesl, hesm⟩ := hok.sink
  have hseg : ∀ p, q p = A.start → A.Accepts (shift w p) := by
    intro p hp
    obtain ⟨i, hi, hd⟩ := hmark p
    obtain ⟨d0, hd0, hleast⟩ := exists_least (fun d => (a (p + d)).dst = t) (i - p)
      (by rw [show p + (i - p) = i by omega]; exact hd)
    let Q : Nat → Nat := fun k => if k ≤ d0 then q (p + k) else t
    let E : Nat → IEdge := fun k => if k ≤ d0 then a (p + k) else es
    refine ⟨Q, E, ⟨by simp [Q, hp], fun k => ?_⟩, fun j hj n => ⟨n + d0 + 1, by omega, ?_⟩⟩
    · rcases Nat.lt_or_ge d0 k with hk | hk
      · simp only [Q, E, show ¬ k ≤ d0 by omega, show ¬ k + 1 ≤ d0 by omega, ite_false]
        refine ⟨hes, hesd, by rw [hesl]; rfl⟩
      · simp only [Q, E, hk, ite_true]
        refine ⟨(ha (p + k)).1, ?_, hlab (p + k)⟩
        rcases Nat.lt_or_ge k d0 with hk' | hk'
        · simp only [show k + 1 ≤ d0 by omega, ite_true]
          exact (hnext (p + k) (hleast k hk')).trans (by rw [Nat.add_assoc])
        · simp only [show ¬ k + 1 ≤ d0 by omega, ite_false]
          rw [show k = d0 by omega]; exact hd0
    · left
      simp only [E, show ¬ n + d0 + 1 ≤ d0 by omega, ite_false]
      exact hesm j hj
  intro n
  obtain ⟨i, hi, hd⟩ := hmark n
  exact ⟨i + 1, by omega, hseg (i + 1) (hreset i hd)⟩

/-- The start of the current segment. -/
def gfBase (K : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if i + 1 - gfBase K i = K (gfBase K i) then i + 1 else gfBase K i

theorem gfBase_inv (K : Nat → Nat) (hK : ∀ p, 0 < K p) :
    ∀ i, gfBase K i ≤ i ∧ i - gfBase K i < K (gfBase K i)
  | 0 => ⟨Nat.le_refl _, by simp [gfBase, hK 0]⟩
  | i + 1 => by
      have ih := gfBase_inv K hK i
      simp only [gfBase]
      split
      · exact ⟨Nat.le_refl _, by simp [hK]⟩
      · rename_i hne; exact ⟨by omega, by omega⟩

/-- `gfAut A t` accepts every word all of whose suffixes `A` accepts. -/
theorem gf_complete (A : GAut) (t m : Nat) (C : Array Nat) (hok : GfOk A t m C) (hwf : A.WF)
    (w : IWord) (h : ∀ p, A.Accepts (shift w p)) : (gfAut A t).Accepts w := by
  classical
  have hseg : ∀ p, ∃ K : Nat, ∃ Q : Nat → Nat, ∃ E : Nat → IEdge, 0 < K ∧ Q 0 = A.start ∧
      ∀ k, k < K → E k ∈ A.out (Q k) ∧ (E k).label.eval (w (p + k)) = true ∧
        (k + 1 < K → (E k).dst = Q (k + 1) ∧ (E k).dst ≠ t) ∧ (k + 1 = K → (E k).dst = t) := by
    intro p
    obtain ⟨Q, E, hr, ha⟩ := h p
    obtain ⟨i, hi, hQi⟩ := gf_reach A t m C hok hwf _ Q E hr ha
    obtain ⟨d0, hd0, hleast⟩ := exists_least (fun d => Q (d + 1) = t) (i - 1)
      (by rw [show i - 1 + 1 = i by omega]; exact hQi)
    refine ⟨d0 + 1, Q, E, by omega, hr.1, fun k hk => ⟨(hr.2 k).1, (hr.2 k).2.2, fun hk' => ?_,
      fun hk' => ?_⟩⟩
    · exact ⟨(hr.2 k).2.1, by rw [(hr.2 k).2.1]; exact hleast k (by omega)⟩
    · rw [(hr.2 k).2.1, show k = d0 by omega]; exact hd0
  let K : Nat → Nat := fun p => Classical.choose (hseg p)
  let Q : Nat → Nat → Nat := fun p => Classical.choose (Classical.choose_spec (hseg p))
  let E : Nat → Nat → IEdge := fun p =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hseg p)))
  have hS : ∀ p, 0 < K p ∧ Q p 0 = A.start ∧
      ∀ k, k < K p → E p k ∈ A.out (Q p k) ∧ (E p k).label.eval (w (p + k)) = true ∧
        (k + 1 < K p → (E p k).dst = Q p (k + 1) ∧ (E p k).dst ≠ t) ∧
        (k + 1 = K p → (E p k).dst = t) :=
    fun p => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hseg p)))
  have hinv := gfBase_inv K (fun p => (hS p).1)
  refine ⟨fun i => Q (gfBase K i) (i - gfBase K i),
    fun i => gfImg A.start t (E (gfBase K i) (i - gfBase K i)),
    ⟨(hS 0).2.1, fun i => ?_⟩, fun j hj n => ?_⟩
  · obtain ⟨hb, hd⟩ := hinv i
    obtain ⟨hE, hl, hmid, hend⟩ := (hS (gfBase K i)).2.2 (i - gfBase K i) hd
    refine ⟨?_, ?_, ?_⟩
    · rw [gfAut_out]; exact List.mem_map_of_mem hE
    · show (gfImg A.start t (E (gfBase K i) (i - gfBase K i))).dst =
        Q (gfBase K (i + 1)) (i + 1 - gfBase K (i + 1))
      simp only [gfBase]
      split
      · rename_i heq
        have hdt := hend (by omega)
        simp only [gfImg, hdt, ite_true, Nat.sub_self, (hS (i + 1)).2.1]
      · rename_i hne
        obtain ⟨h1, h2⟩ := hmid (by omega)
        simp only [gfImg, h2, ite_false]
        rw [h1, show i + 1 - gfBase K i = i - gfBase K i + 1 by omega]
    · rw [gfImg_label]
      rwa [show gfBase K i + (i - gfBase K i) = i by omega] at hl
  · have hj0 : j = 0 := by simp [gfAut] at hj; omega
    subst hj0
    obtain ⟨hb, hd⟩ := hinv n
    generalize hp : gfBase K n = p at hb hd
    have hconst : ∀ k, n + k ≤ p + K p - 1 → gfBase K (n + k) = p := by
      intro k
      induction k with
      | zero => intro _; exact hp
      | succ k ih =>
          intro hk
          have hk' := ih (by omega)
          show gfBase K (n + k + 1) = p
          simp only [gfBase]
          split
          · rename_i heq
            exfalso
            rw [hk'] at heq; omega
          · exact hk'
    have hK := (hS p).1
    have hbi : gfBase K (p + K p - 1) = p := by
      have := hconst (p + K p - 1 - n) (by omega)
      rwa [show n + (p + K p - 1 - n) = p + K p - 1 by omega] at this
    refine ⟨p + K p - 1, by omega, Or.inl ?_⟩
    show 0 ∈ (gfImg A.start t (E (gfBase K (p + K p - 1)) (p + K p - 1 - gfBase K (p + K p - 1)))).marks
    rw [hbi]
    have hend := ((hS p).2.2 (p + K p - 1 - p) (by omega)).2.2.2 (by omega)
    simp [gfImg, hend]

/-! ## Formulas -/

theorem sat_G (w : IWord) (i : Nat) (x : Nnf) :
    Nnf.Sat w i (.R .ff x) ↔ ∀ j, i ≤ j → Nnf.Sat w j x := by
  simp only [Nnf.Sat]
  constructor
  · intro h j hj
    rcases h j hj with h | ⟨_, _, _, h⟩
    · exact h
    · exact h.elim
  · intro h j hj; exact Or.inl (h j hj)

theorem sat_F (w : IWord) (i : Nat) (x : Nnf) :
    Nnf.Sat w i (.U .tt x) ↔ ∃ j, i ≤ j ∧ Nnf.Sat w j x := by
  simp only [Nnf.Sat]
  constructor
  · rintro ⟨j, h1, h2, _⟩; exact ⟨j, h1, h2⟩
  · rintro ⟨j, h1, h2⟩; exact ⟨j, h1, h2, fun _ _ _ => trivial⟩

theorem unF_sat {f h : Nnf} (hf : unF f = some h) : f = .U .tt h := by
  unfold unF at hf; split at hf <;> simp_all

/-- `nestF` builds an `F` formula that holds everywhere exactly when every
operand does. -/
theorem nestF_spec : ∀ (l : List Nnf) (f : Nnf), nestF l = some f →
    (∃ h, f = .U .tt h) ∧ ∀ w, (∀ p, ∀ c ∈ l, Nnf.Sat w p c) ↔ ∀ p, Nnf.Sat w p f
  | [], f, h => by simp [nestF] at h
  | [c], f, h => by
      simp only [nestF, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      rw [unF_sat hx]
      exact ⟨⟨x, rfl⟩, fun w => by simp⟩
  | c :: d :: fs, f, h => by
      simp only [nestF, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨x, hx, r, hr, rfl⟩ := h
      obtain ⟨⟨y, rfl⟩, ih⟩ := nestF_spec (d :: fs) r hr
      rw [unF_sat hx]
      refine ⟨⟨_, rfl⟩, fun w => ?_⟩
      have ih := ih w
      simp only [List.mem_cons, forall_eq_or_imp] at ih ⊢
      constructor
      · rintro hall p
        obtain ⟨j, hj, hxj⟩ := (sat_F w p x).mp (hall p).1
        exact (sat_F w p _).mpr ⟨j, hj, hxj, ih.mp (fun q => (hall q).2) j⟩
      · intro hall
        have hr : ∀ p, Nnf.Sat w p (.U .tt y) := fun p => by
          obtain ⟨j, hj, _, hy⟩ := (sat_F w p _).mp (hall p)
          obtain ⟨k, hk, hy⟩ := (sat_F w j y).mp hy
          exact (sat_F w p y).mpr ⟨k, by omega, hy⟩
        intro p
        obtain ⟨j, hj, hxj, _⟩ := (sat_F w p _).mp (hall p)
        exact ⟨(sat_F w p x).mpr ⟨j, hj, hxj⟩, ih.mpr hr p⟩

theorem splitG_sat (w : IWord) (i : Nat) (b : Nnf) :
    Nnf.Sat w i (splitG b) ↔ Nnf.Sat w i (.R .ff b) := by
  unfold splitG
  simp only
  rw [Nnf.sat_conj, sat_G]
  constructor
  · intro hall j hj
    rw [← Nnf.sat_andLeaves]
    intro c hc
    cases hs : Nnf.isSusp c with
    | true =>
        have := hall c (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hc, hs⟩)))
        exact (Nnf.isSusp_sat hs w i j).mp this
    | false =>
        cases he : Nnf.isEv c with
        | true =>
            have := hall (.R .ff c) (List.mem_append_left _ (List.mem_append_right _
              (List.mem_map_of_mem (List.mem_filter.mpr ⟨hc, by simp [hs, he]⟩))))
            exact (sat_G w i c).mp this j hj
        | false =>
            have hre : c ∈ (Nnf.andLeaves b).filter fun c => !Nnf.isSusp c && !Nnf.isEv c :=
              List.mem_filter.mpr ⟨hc, by simp [hs, he]⟩
            have hne : ((Nnf.andLeaves b).filter fun c => !Nnf.isSusp c && !Nnf.isEv c).isEmpty
                = false := by
              cases hl : ((Nnf.andLeaves b).filter fun c => !Nnf.isSusp c && !Nnf.isEv c) with
              | nil => rw [hl] at hre; cases hre
              | cons _ _ => rfl
            have := hall _ (List.mem_append_right _ (by rw [hne]; exact List.mem_singleton_self _))
            exact (Nnf.sat_conj w j _).mp ((sat_G w i _).mp this j hj) c hre
  · intro hall x hx
    have hcs : ∀ c ∈ Nnf.andLeaves b, ∀ j, i ≤ j → Nnf.Sat w j c :=
      fun c hc j hj => (Nnf.sat_andLeaves w j b).mpr (hall j hj) c hc
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hcs x (List.mem_filter.mp hx).1 i (Nat.le_refl _)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact (sat_G w i c).mpr (hcs c (List.mem_filter.mp hc).1)
    · split at hx
      · cases hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact (sat_G w i _).mpr fun j hj => (Nnf.sat_conj w j _).mpr fun c hc =>
          hcs c (List.mem_filter.mp hc).1 j hj

theorem topOf_sat (bu : Bool) (ψ : Nnf) (w : IWord) (i : Nat) :
    Nnf.Sat w i (topOf bu ψ) ↔ Nnf.Sat w i ψ := by
  unfold topOf
  split
  · split
    · exact Iff.rfl
    · exact splitG_sat w i _
  · exact Iff.rfl

theorem classify_mem (bu : Bool) (cs : List Nnf) (x : Nnf) :
    x ∈ cs ↔ x ∈ (classify bu cs).1 ∨ x ∈ (classify bu cs).2.1 ∨ x ∈ (classify bu cs).2.2 := by
  unfold classify
  simp only
  split <;> split <;> simp only [List.mem_append, List.mem_filter, List.not_mem_nil, or_false] <;>
    cases h1 : isObl x <;> cases h2 : isSuspG x <;> cases h3 : isSafe x <;> simp_all

theorem classify_susp (bu : Bool) (cs : List Nnf) :
    ∀ x ∈ (classify bu cs).2.2, Nnf.isSusp x = true := by
  intro x hx
  unfold classify at hx
  simp only at hx
  split at hx <;> split at hx <;> simp_all [List.mem_filter, isSuspG]

theorem sat_part (w : IWord) (i : Nat) (l : List Nnf) :
    (∀ f ∈ (if l.isEmpty then [] else [Nnf.conj l]), Nnf.Sat w i f) ↔ ∀ x ∈ l, Nnf.Sat w i x := by
  cases l with
  | nil => simp
  | cons a l => simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.mem_singleton,
      forall_eq, Nnf.sat_conj]

/-- The split keeps the meaning, and the separated conjuncts are
suspendable. -/
theorem plan_spec (bu : Bool) (ψ : Nnf) (ps su : List Nnf) (h : plan bu ψ = some (ps, su)) :
    (∀ w i, Nnf.Sat w i ψ ↔ (∀ f ∈ ps, Nnf.Sat w i f) ∧ ∀ f ∈ su, Nnf.Sat w i f) ∧
      ∀ f ∈ su, Nnf.isSusp f = true := by
  unfold plan at h
  split at h
  · cases h
  · split at h
    · rename_i a b hr
      split at h
      · cases h
      · simp only at h
        split at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hmem := classify_mem bu (Nnf.andLeaves (.and a b))
          refine ⟨fun w i => ?_, classify_susp _ _⟩
          rw [← topOf_sat bu ψ w i, hr, ← Nnf.sat_andLeaves]
          simp only [List.mem_append]
          constructor
          · intro hall
            refine ⟨fun f hf => ?_, fun f hf => hall f ((hmem f).mpr (Or.inr (Or.inr hf)))⟩
            rcases hf with hf | hf
            · exact (sat_part w i _).mpr (fun x hx => hall x ((hmem x).mpr (Or.inl hx))) f hf
            · exact (sat_part w i _).mpr (fun x hx => hall x ((hmem x).mpr (Or.inr (Or.inl hx)))) f hf
          · rintro ⟨hp, hs⟩ x hx
            rcases (hmem x).mp hx with hx | hx | hx
            · exact (sat_part w i _).mp (fun f hf => hp f (Or.inl hf)) x hx
            · exact (sat_part w i _).mp (fun f hf => hp f (Or.inr hf)) x hx
            · exact hs x hx
    · cases h

end Split
end Ltl2tgba
