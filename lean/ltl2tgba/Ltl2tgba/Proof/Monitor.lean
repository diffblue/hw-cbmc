/-
Module: Proofs — monitors

`restrict_closure`: the monitor of a generalized Büchi automaton `G`
(`Monitor.restrictSAut`, `G` restricted to its useful states without
marks) has a run on the index word of `w` exactly when every finite
prefix of `w` is a prefix of a word that `G` accepts.  One direction
follows the run to position `n` and continues with an accepting run from
there, which the checked ranks of `liveCheck` provide (`live_run`); the
other cuts accepting runs after `n` letters, and König's lemma
(`run_of_paths`: an automaton with finitely many edges per state that has
paths of every length from its initial state has a run) joins the paths.

`pow_accepts`: the powerset automaton of an automaton without acceptance
sets has a run on exactly the words the automaton has one on, again by
König's lemma.  `monitorOf_spec` and `detMonitor_spec` state what the
pipeline uses.
-/

import Ltl2tgba.Impl.Monitor
import Ltl2tgba.Proof.Prune
import Ltl2tgba.Proof.Bdd
import Ltl2tgba.Proof.Degen
import Ltl2tgba.Proof.Bisim
import Ltl2tgba.Proof.RevPrune

namespace Ltl2tgba

namespace Monitor

/-! ## König's lemma for symbolic automata -/

section Konig

variable {σ : Type}

/-- A path of `m` edges from `s` that reads `w i, w (i + 1), …`. -/
def PathFrom (A : SAut σ) (w : IWord) : σ → Nat → Nat → Prop
  | _, _, 0 => True
  | s, i, m + 1 => ∃ x, x ∈ A.succ s ∧ x.2.1.eval (w i) = true ∧ PathFrom A w x.1 (i + 1) m

theorem pathFrom_succ (A : SAut σ) (w : IWord) (s : σ) (i m : Nat) :
    PathFrom A w s i (m + 1) ↔
      ∃ x, x ∈ A.succ s ∧ x.2.1.eval (w i) = true ∧ PathFrom A w x.1 (i + 1) m := Iff.rfl

theorem pathFrom_mono (A : SAut σ) (w : IWord) :
    ∀ (m : Nat) (s : σ) (i k : Nat), PathFrom A w s i m → k ≤ m → PathFrom A w s i k
  | _, _, _, 0, _, _ => trivial
  | 0, _, _, _ + 1, _, hk => by omega
  | m + 1, s, i, k + 1, h, hk => by
      obtain ⟨x, hx, he, hp⟩ := (pathFrom_succ A w s i m).mp h
      exact (pathFrom_succ A w s i k).mpr ⟨x, hx, he, pathFrom_mono A w m x.1 (i + 1) k hp (by omega)⟩

/-- Paths of every length from `s`. -/
def Ext (A : SAut σ) (w : IWord) (s : σ) (i : Nat) : Prop := ∀ m, PathFrom A w s i m

/-- States without paths of every length have no paths of a common
length. -/
theorem bound_list (A : SAut σ) (w : IWord) (i : Nat) : ∀ (l : List (σ × Bdd × List Nat)),
    (∀ x, x ∈ l → ¬ Ext A w x.1 i) → ∃ M, ∀ x, x ∈ l → ¬ PathFrom A w x.1 i M
  | [], _ => ⟨0, fun x hx => by simp at hx⟩
  | y :: l, h => by
      obtain ⟨M, hM⟩ := bound_list A w i l (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have hy : ¬ Ext A w y.1 i := h y (List.mem_cons_self ..)
      simp only [Ext, Classical.not_forall] at hy
      obtain ⟨my, hmy⟩ := hy
      refine ⟨max M my, fun x hx hp => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hmy (pathFrom_mono A w _ _ _ _ hp (by omega))
      · exact hM x hx (pathFrom_mono A w _ _ _ _ hp (by omega))

/-- König's lemma, one step: some edge keeps paths of every length. -/
theorem ext_step (A : SAut σ) (w : IWord) (s : σ) (i : Nat) (h : Ext A w s i) :
    ∃ x, x ∈ A.succ s ∧ x.2.1.eval (w i) = true ∧ Ext A w x.1 (i + 1) := by
  refine Classical.byContradiction fun hc => ?_
  obtain ⟨M, hM⟩ := bound_list A w (i + 1) ((A.succ s).filter fun x => x.2.1.eval (w i))
    (fun x hx hext => hc ⟨x, (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2, hext⟩)
  obtain ⟨x, hx, he, hp⟩ := (pathFrom_succ A w s i M).mp (h (M + 1))
  exact hM x (List.mem_filter.mpr ⟨hx, he⟩) hp

private theorem dite_pos' {p : Prop} [Decidable p] {α : Sort _} {a : p → α} {b : ¬ p → α}
    (h : p) : (if h : p then a h else b h) = a h := by simp [h]

/-- A run from an invariant that some edge always keeps. -/
theorem run_of_inv (A : SAut σ) (w : IWord) (P : Nat → σ → Prop) (h0 : P 0 A.init)
    (hs : ∀ i s, P i s → ∃ x, x ∈ A.succ s ∧ x.2.1.eval (w i) = true ∧ P (i + 1) x.1) :
    ∃ s e, A.IsRun w s e := by
  classical
  let nxt : Nat → σ → σ × Bdd × List Nat := fun i s =>
    if h : P i s then Classical.choose (hs i s h) else (s, .ff, [])
  let S : Nat → σ := fun n => Nat.rec (motive := fun _ => σ) A.init (fun i s => (nxt i s).1) n
  have hS : ∀ i, P i (S i) := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih =>
        show P (i + 1) (nxt i (S i)).1
        simp only [nxt]
        rw [dite_pos' ih]
        exact (Classical.choose_spec (hs i _ ih)).2.2
  refine ⟨S, fun i => nxt i (S i), rfl, fun i => ⟨?_, rfl, ?_⟩⟩
  · simp only [nxt]
    rw [dite_pos' (hS i)]
    exact (Classical.choose_spec (hs i _ (hS i))).1
  · simp only [nxt]
    rw [dite_pos' (hS i)]
    exact (Classical.choose_spec (hs i _ (hS i))).2.1

/-- König's lemma: paths of every length from the initial state give a
run. -/
theorem run_of_paths (A : SAut σ) (w : IWord) (h : ∀ m, PathFrom A w A.init 0 m) :
    ∃ s e, A.IsRun w s e :=
  run_of_inv A w (fun i s => Ext A w s i) h (fun i s hs => ext_step A w s i hs)

/-- A path from steps of a run. -/
theorem pathFrom_of_steps (A : SAut σ) (w : IWord) (s : Nat → σ) (e : Nat → σ × Bdd × List Nat) :
    ∀ m i, (∀ k, k < m → e (i + k) ∈ A.succ (s (i + k)) ∧ (e (i + k)).1 = s (i + k + 1) ∧
      (e (i + k)).2.1.eval (w (i + k)) = true) → PathFrom A w (s i) i m
  | 0, _, _ => trivial
  | m + 1, i, h => by
      obtain ⟨h1, h2, h3⟩ := h 0 (by omega)
      simp only [Nat.add_zero] at h1 h2 h3
      refine (pathFrom_succ A w (s i) i m).mpr ⟨e i, h1, h3, ?_⟩
      rw [h2]
      refine pathFrom_of_steps A w s e m (i + 1) (fun k hk => ?_)
      have := h (k + 1) (by omega)
      rw [show i + (k + 1) = i + 1 + k by omega] at this
      exact this

/-- A symbolic automaton without acceptance sets accepts the words it has a
run on. -/
theorem accepts_of_run (A : SAut σ) (h0 : A.numSets = 0) (w : IWord) :
    A.Accepts w ↔ ∃ s e, A.IsRun w s e :=
  ⟨fun ⟨s, e, hr, _⟩ => ⟨s, e, hr⟩, fun ⟨s, e, hr⟩ => ⟨s, e, hr, fun j hj => by omega⟩⟩

end Konig

/-! ## Accepting runs from the checked ranks -/

section Live

variable (aps : List String) (A : GAut) (K : Array Bool) (rk : Array (Array Nat))

theorem mem_liveEdges (q : Nat) (e : IEdge) :
    e ∈ liveEdges aps A K q ↔
      e ∈ A.out q ∧ Prune.mem K e.dst = true ∧ realizable aps e.label = true := by
  simp [liveEdges, List.mem_filter, Bool.and_eq_true]

theorem lt_of_mem (q : Nat) (h : Prune.mem K q = true) : q < K.size := by
  unfold Prune.mem at h
  refine Classical.byContradiction fun hlt => ?_
  simp [Array.getD_eq_getD_getElem?, hlt] at h

theorem liveCheck_spec (hc : liveCheck aps A K rk = true) (q : Nat) (hq : Prune.mem K q = true) :
    (∃ e, e ∈ liveEdges aps A K q) ∧ ∀ j, j < A.numSets → ∃ e, e ∈ liveEdges aps A K q ∧
      (j ∈ Prune.edgeMarks A q e ∨ rank rk j e.dst < rank rk j q) := by
  unfold liveCheck at hc
  have h := List.all_eq_true.mp hc q (List.mem_range.mpr (lt_of_mem K q hq))
  simp only [hq, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, List.mem_range, List.any_eq_true,
    Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h1
  exact ⟨e, he⟩

/-- The edge the live run takes in state `x.1` and phase `x.2`. -/
noncomputable def pick (x : Nat × Nat) : IEdge := by
  classical
  exact if h : ∃ e, e ∈ liveEdges aps A K x.1 ∧ (A.numSets = 0 ∨ x.2 ∈ Prune.edgeMarks A x.1 e ∨
      rank rk x.2 e.dst < rank rk x.2 x.1) then Classical.choose h else default

/-- The phase after the edge `e`: the next set once `e` carries the
current one. -/
def nextP (x : Nat × Nat) (e : IEdge) : Nat :=
  if (Prune.edgeMarks A x.1 e).contains x.2 then (x.2 + 1) % A.numSets else x.2

/-- The live run from `q0`, as pairs of a state and a phase. -/
noncomputable def liveSeq (q0 : Nat) : Nat → Nat × Nat
  | 0 => (q0, 0)
  | i + 1 => ((pick aps A K rk (liveSeq q0 i)).dst, nextP A (liveSeq q0 i) (pick aps A K rk (liveSeq q0 i)))

theorem pick_spec (x : Nat × Nat)
    (h : ∃ e, e ∈ liveEdges aps A K x.1 ∧ (A.numSets = 0 ∨ x.2 ∈ Prune.edgeMarks A x.1 e ∨
      rank rk x.2 e.dst < rank rk x.2 x.1)) :
    pick aps A K rk x ∈ liveEdges aps A K x.1 ∧ (A.numSets = 0 ∨
      x.2 ∈ Prune.edgeMarks A x.1 (pick aps A K rk x) ∨
      rank rk x.2 (pick aps A K rk x).dst < rank rk x.2 x.1) := by
  unfold pick
  simp only [h, dite_true]
  exact Classical.choose_spec h

/-- An accepting run of `A` from every state of `K` that reads letters of
`aps`. -/
theorem live_run (hc : liveCheck aps A K rk = true) (q0 : Nat) (hq0 : Prune.mem K q0 = true) :
    ∃ (r : Nat → Nat) (f : Nat → IEdge), r 0 = q0 ∧
      (∀ i, f i ∈ A.out (r i) ∧ (f i).dst = r (i + 1) ∧ realizable aps (f i).label = true) ∧
      ∀ j, j < A.numSets → InfinitelyOften (fun i => j ∈ (f i).marks ∨ j ∈ A.marksOf (r i)) := by
  have hl := liveCheck_spec aps A K rk hc
  let X := liveSeq aps A K rk q0
  have hX : ∀ i, X (i + 1) = ((pick aps A K rk (X i)).dst, nextP A (X i) (pick aps A K rk (X i))) :=
    fun _ => rfl
  have hinv : ∀ i, Prune.mem K (X i).1 = true ∧ (A.numSets = 0 ∨ (X i).2 < A.numSets) := by
    intro i
    induction i with
    | zero =>
        refine ⟨hq0, ?_⟩
        show A.numSets = 0 ∨ 0 < A.numSets
        omega
    | succ i ih =>
        have hex : ∃ e, e ∈ liveEdges aps A K (X i).1 ∧ (A.numSets = 0 ∨
            (X i).2 ∈ Prune.edgeMarks A (X i).1 e ∨ rank rk (X i).2 e.dst < rank rk (X i).2 (X i).1) := by
          rcases ih.2 with hk | hk
          · obtain ⟨e, he⟩ := (hl _ ih.1).1
            exact ⟨e, he, Or.inl hk⟩
          · obtain ⟨e, he, h⟩ := (hl _ ih.1).2 _ hk
            exact ⟨e, he, Or.inr h⟩
        have hp := pick_spec aps A K rk (X i) hex
        rw [hX]
        refine ⟨((mem_liveEdges aps A K _ _).mp hp.1).2.1, ?_⟩
        rcases Nat.eq_zero_or_pos A.numSets with hk | hk
        · exact Or.inl hk
        · right
          show nextP A (X i) _ < A.numSets
          unfold nextP
          split
          · exact Nat.mod_lt _ hk
          · rcases ih.2 with h | h
            · omega
            · exact h
  have hex : ∀ i, ∃ e, e ∈ liveEdges aps A K (X i).1 ∧ (A.numSets = 0 ∨
      (X i).2 ∈ Prune.edgeMarks A (X i).1 e ∨ rank rk (X i).2 e.dst < rank rk (X i).2 (X i).1) := by
    intro i
    rcases (hinv i).2 with hk | hk
    · obtain ⟨e, he⟩ := (hl _ (hinv i).1).1
      exact ⟨e, he, Or.inl hk⟩
    · obtain ⟨e, he, h⟩ := (hl _ (hinv i).1).2 _ hk
      exact ⟨e, he, Or.inr h⟩
  have hp : ∀ i, _ := fun i => pick_spec aps A K rk (X i) (hex i)
  refine ⟨fun i => (X i).1, fun i => pick aps A K rk (X i), rfl, fun i => ?_, fun j hj => ?_⟩
  · obtain ⟨h1, -, h3⟩ := (mem_liveEdges aps A K _ _).mp (hp i).1
    refine ⟨h1, ?_, h3⟩
    show (pick aps A K rk (X i)).dst = (X (i + 1)).1
    rw [hX]
  · have hk : A.numSets ≠ 0 := by omega
    have hP : ∀ i, (X i).2 < A.numSets := fun i => by
      rcases (hinv i).2 with h | h
      · exact absurd h hk
      · exact h
    -- the phase is left only through an edge that carries it
    have L1 : ∀ n i, rank rk (X i).2 (X i).1 ≤ n → ∃ m, i ≤ m ∧ (X m).2 = (X i).2 ∧
        (X i).2 ∈ Prune.edgeMarks A (X m).1 (pick aps A K rk (X m)) := by
      intro n
      induction n with
      | zero =>
          intro i hr
          by_cases hm : (X i).2 ∈ Prune.edgeMarks A (X i).1 (pick aps A K rk (X i))
          · exact ⟨i, Nat.le_refl _, rfl, hm⟩
          · rcases (hp i).2 with h | h | h
            · exact absurd h hk
            · exact absurd h hm
            · omega
      | succ n ih =>
          intro i hr
          by_cases hm : (X i).2 ∈ Prune.edgeMarks A (X i).1 (pick aps A K rk (X i))
          · exact ⟨i, Nat.le_refl _, rfl, hm⟩
          · have hP1 : (X (i + 1)).2 = (X i).2 := by
              rw [hX]
              show nextP A (X i) _ = _
              unfold nextP
              simp [hm]
            rcases (hp i).2 with h | h | h
            · exact absurd h hk
            · exact absurd h hm
            · have hr1 : rank rk (X (i + 1)).2 (X (i + 1)).1 ≤ n := by
                rw [hP1]
                show rank rk (X i).2 (pick aps A K rk (X i)).dst ≤ n
                omega
              obtain ⟨m, hm1, hm2, hm3⟩ := ih (i + 1) hr1
              rw [hP1] at hm2 hm3
              exact ⟨m, by omega, hm2, hm3⟩
    have L1' : ∀ i, ∃ m, i ≤ m ∧ (X m).2 = (X i).2 ∧
        (X i).2 ∈ Prune.edgeMarks A (X m).1 (pick aps A K rk (X m)) :=
      fun i => L1 _ i (Nat.le_refl _)
    have hnext : ∀ m, (X m).2 ∈ Prune.edgeMarks A (X m).1 (pick aps A K rk (X m)) →
        (X (m + 1)).2 = ((X m).2 + 1) % A.numSets := by
      intro m hm
      rw [hX]
      show nextP A (X m) _ = _
      unfold nextP
      simp [hm]
    have L2 : ∀ d i, ∃ m, i ≤ m ∧ (X m).2 = ((X i).2 + d) % A.numSets := by
      intro d
      induction d with
      | zero => intro i; exact ⟨i, Nat.le_refl _, by rw [Nat.add_zero, Nat.mod_eq_of_lt (hP i)]⟩
      | succ d ih =>
          intro i
          obtain ⟨m, hm1, hm2⟩ := ih i
          obtain ⟨m', hm1', hm2', hm3'⟩ := L1' m
          refine ⟨m' + 1, by omega, ?_⟩
          rw [hnext m' (hm2' ▸ hm3'), hm2', hm2, Nat.mod_add_mod, Nat.add_assoc]
    intro N
    have hjN : (X N).2 + (j + A.numSets - (X N).2) = j + A.numSets := by
      have := hP N
      omega
    obtain ⟨m, hm1, hm2⟩ := L2 (j + A.numSets - (X N).2) N
    rw [hjN, Nat.add_mod_right, Nat.mod_eq_of_lt hj] at hm2
    obtain ⟨m', hm1', hm2', hm3'⟩ := L1' m
    refine ⟨m', by omega, ?_⟩
    rw [hm2] at hm3'
    exact List.mem_append.mp hm3'

end Live

/-! ## The monitor accepts the safety closure -/

/-- A run of `A` on `w` for `n` letters, followed by an accepting run on
`z`, accepts the word made of the two. -/
theorem concat_accepts (A : GAut) (w z : IWord) (n : Nat) (s : Nat → Nat) (ed : Nat → IEdge)
    (hs0 : s 0 = A.start)
    (hpre : ∀ i, i < n → ed i ∈ A.out (s i) ∧ (ed i).dst = s (i + 1) ∧
      (ed i).label.eval (w i) = true)
    (r : Nat → Nat) (f : Nat → IEdge) (hr0 : r 0 = s n)
    (hsuf : ∀ i, f i ∈ A.out (r i) ∧ (f i).dst = r (i + 1) ∧ (f i).label.eval (z i) = true)
    (hacc : ∀ j, j < A.numSets → InfinitelyOften (fun i => j ∈ (f i).marks ∨ j ∈ A.marksOf (r i))) :
    A.Accepts (fun i => if i < n then w i else z (i - n)) := by
  refine ⟨fun i => if i < n then s i else r (i - n), fun i => if i < n then ed i else f (i - n),
    ⟨?_, fun i => ?_⟩, fun j hj N => ?_⟩
  · by_cases h : 0 < n
    · simp [h, hs0]
    · have : n = 0 := by omega
      subst this
      simp [hr0, hs0]
  · by_cases hi : i < n
    · obtain ⟨h1, h2, h3⟩ := hpre i hi
      refine ⟨by simp [hi, h1], ?_, by simp [hi, h3]⟩
      by_cases hi1 : i + 1 < n
      · simp [hi, hi1, h2]
      · have : i + 1 - n = 0 := by omega
        simp [h2, hr0, show n = i + 1 by omega]
    · obtain ⟨h1, h2, h3⟩ := hsuf (i - n)
      refine ⟨by simp [hi, h1], ?_, by simp [hi, h3]⟩
      have hi1 : ¬ i + 1 < n := by omega
      simp [hi, hi1, h2, show i - n + 1 = i + 1 - n by omega]
  · obtain ⟨m, hm, h⟩ := hacc j hj N
    refine ⟨n + m, by omega, ?_⟩
    simp only [show ¬ n + m < n by omega, ite_false, Nat.add_sub_cancel_left]
    exact h

theorem indexWord_letter (aps : List String) (w : Word) (i : Nat) :
    indexWord aps w i = letterOf aps (w i) := rfl

/-- The monitor of `A` for a set `K` that passes the liveness check and
contains every state of every accepting run: it has a run on the index
word of `w` exactly when every prefix of `w` starts a word that `A`
accepts. -/
theorem restrict_closure (aps : List String) (A : GAut) (K : Array Bool) (rk : Array (Array Nat))
    (hc : liveCheck aps A K rk = true)
    (hK : ∀ w q e, A.IsRun w q e → A.AcceptingRun q e → ∀ i, Prune.mem K (q i) = true)
    (w : Word) :
    (restrictSAut A K).Accepts (indexWord aps w) ↔
      ∀ n, ∃ u : Word, (∀ i, i < n → u i = w i) ∧ A.Accepts (indexWord aps u) := by
  classical
  rw [accepts_of_run _ rfl]
  constructor
  · rintro ⟨s, e, hs0, hrun⟩ n
    have hmem : ∀ i, Prune.mem K (s i) = true ∧ ∃ ed, ed ∈ A.out (s i) ∧
        (ed.dst, ed.label, []) = e i := by
      intro i
      have h1 := (hrun i).1
      simp only [restrictSAut] at h1
      split at h1
      · rename_i hk
        obtain ⟨ed, hed, he⟩ := List.mem_map.mp h1
        exact ⟨hk, ed, (List.mem_filter.mp hed).1, he⟩
      · simp at h1
    let ED : Nat → IEdge := fun i => Classical.choose (hmem i).2
    have hED : ∀ i, ED i ∈ A.out (s i) ∧ ((ED i).dst, (ED i).label, []) = e i :=
      fun i => Classical.choose_spec (hmem i).2
    obtain ⟨r, f, hr0, hf, hacc⟩ := live_run aps A K rk hc (s n) (hmem n).1
    refine ⟨fun i => if i < n then w i else wit aps (f (i - n)).label, fun i hi => by simp [hi], ?_⟩
    have hword : indexWord aps (fun i => if i < n then w i else wit aps (f (i - n)).label) =
        fun i => if i < n then indexWord aps w i else
          (fun k => letterOf aps (wit aps (f k).label)) (i - n) := by
      funext i
      by_cases hi : i < n <;> simp [hi, indexWord_letter]
    rw [hword]
    refine concat_accepts A _ _ n s ED hs0 (fun i _ => ⟨(hED i).1, ?_, ?_⟩) r f hr0
      (fun i => ⟨(hf i).1, (hf i).2.1, (hf i).2.2⟩) hacc
    · have h2 := (hrun i).2.1
      rw [← (hED i).2] at h2
      exact h2
    · have h3 := (hrun i).2.2
      rw [← (hED i).2] at h3
      exact h3
  · intro h
    refine run_of_paths _ _ fun m => ?_
    obtain ⟨u, hu, q, e, hr, hacc⟩ := h m
    have hk := hK _ q e hr hacc
    have hp := pathFrom_of_steps (restrictSAut A K) (indexWord aps w) q
      (fun i => ((e i).dst, (e i).label, [])) m 0 (fun k hk' => ?_)
    · rw [hr.1] at hp
      exact hp
    · simp only [Nat.zero_add]
      obtain ⟨h1, h2, h3⟩ := hr.2 k
      refine ⟨?_, h2, ?_⟩
      · simp only [restrictSAut, hk k, ite_true]
        exact List.mem_map.mpr ⟨e k, List.mem_filter.mpr ⟨h1, by rw [h2]; exact hk (k + 1)⟩, rfl⟩
      · show (e k).label.eval (indexWord aps w k) = true
        rw [indexWord_letter, ← hu k hk', ← indexWord_letter]
        exact h3

/-! ## The powerset automaton -/

/-- What the classes of `split` guarantee, for the edges `done` split so
far: on the letters of a class, the edges that hold are those whose
destinations it lists, and every letter is in a class. -/
def SplitOk (done : List IEdge) (cls : List (Bdd × List Nat)) : Prop :=
  (∀ x, x ∈ cls → ∀ v, x.1.eval v = true →
    ∀ d, d ∈ x.2 ↔ ∃ e, e ∈ done ∧ e.dst = d ∧ e.label.eval v = true) ∧
  ∀ v, ∃ x, x ∈ cls ∧ x.1.eval v = true

theorem splitStep_ok (done : List IEdge) (cls : List (Bdd × List Nat)) (e : IEdge)
    (h : SplitOk done cls) : SplitOk (done ++ [e]) (splitStep cls e) := by
  refine ⟨fun x hx v hv d => ?_, fun v => ?_⟩
  · obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
    have hd := h.1 y hy v
    rcases List.mem_append.mp hx with hx | hx
    · split at hx
      · simp at hx
      · rw [List.mem_singleton] at hx
        subst hx
        simp only [Bdd.eval_and, Bool.and_eq_true] at hv
        rw [List.mem_cons, hd hv.1 d]
        constructor
        · rintro (rfl | ⟨e', he', h1, h2⟩)
          · exact ⟨e, List.mem_append_right _ (List.mem_singleton_self _), rfl, hv.2⟩
          · exact ⟨e', List.mem_append_left _ he', h1, h2⟩
        · rintro ⟨e', he', h1, h2⟩
          rcases List.mem_append.mp he' with he' | he'
          · exact Or.inr ⟨e', he', h1, h2⟩
          · rw [List.mem_singleton] at he'
            subst he'
            exact Or.inl h1.symm
    · split at hx
      · simp at hx
      · rw [List.mem_singleton] at hx
        subst hx
        simp only [Bdd.eval_andNot, Bool.and_eq_true, Bool.not_eq_true'] at hv
        rw [hd hv.1 d]
        constructor
        · rintro ⟨e', he', h1, h2⟩
          exact ⟨e', List.mem_append_left _ he', h1, h2⟩
        · rintro ⟨e', he', h1, h2⟩
          rcases List.mem_append.mp he' with he' | he'
          · exact ⟨e', he', h1, h2⟩
          · rw [List.mem_singleton] at he'
            subst he'
            rw [hv.2] at h2
            cases h2
  · obtain ⟨y, hy, hv⟩ := h.2 v
    by_cases he : e.label.eval v = true
    · have hev : (y.1.and e.label).eval v = true := by
        rw [Bdd.eval_and, hv, he]; rfl
      have hne : y.1.and e.label ≠ .ff := fun h' => by
        rw [h'] at hev; cases hev
      refine ⟨(y.1.and e.label, e.dst :: y.2), List.mem_flatMap.mpr ⟨y, hy, ?_⟩, hev⟩
      simp [hne]
    · have hev : (y.1.andNot e.label).eval v = true := by
        rw [Bdd.eval_andNot, hv]
        simp only [Bool.not_eq_true] at he
        rw [he]; rfl
      have hne : y.1.andNot e.label ≠ .ff := fun h' => by
        rw [h'] at hev; cases hev
      refine ⟨(y.1.andNot e.label, y.2), List.mem_flatMap.mpr ⟨y, hy, ?_⟩, hev⟩
      simp [hne]

theorem split_foldl_ok : ∀ (rest done : List IEdge) (cls : List (Bdd × List Nat)),
    SplitOk done cls → SplitOk (done ++ rest) (rest.foldl splitStep cls)
  | [], done, cls, h => by simpa using h
  | e :: rest, done, cls, h => by
      have := split_foldl_ok rest (done ++ [e]) (splitStep cls e) (splitStep_ok done cls e h)
      simpa using this

theorem split_ok (es : List IEdge) : SplitOk es (split es) := by
  have := split_foldl_ok es [] [(.tt, [])] ⟨fun x hx v _ d => by
    rw [List.mem_singleton] at hx
    subst hx
    simp, fun v => ⟨(.tt, []), List.mem_singleton_self _, rfl⟩⟩
  simpa [split] using this

theorem mem_norm (ds : List Nat) (d : Nat) : d ∈ norm ds ↔ d ∈ ds := by
  simp [norm, List.mem_eraseDups, List.mem_mergeSort]

/-- An explicit automaton as a symbolic one. -/
def view (M : GAut) : SAut Nat where
  init := M.start
  succ q := (M.out q).map fun e => (e.dst, e.label, e.marks)
  smarks := M.marksOf
  numSets := M.numSets

theorem run_of_view (M : GAut) (w : IWord) (s : Nat → Nat) (e : Nat → Nat × Bdd × List Nat)
    (h : (view M).IsRun w s e) : ∃ q ed, M.IsRun w q ed := by
  classical
  have hex : ∀ i, ∃ ed, ed ∈ M.out (s i) ∧ (ed.dst, ed.label, ed.marks) = e i :=
    fun i => List.mem_map.mp (h.2 i).1
  let ED : Nat → IEdge := fun i => Classical.choose (hex i)
  have hED : ∀ i, ED i ∈ M.out (s i) ∧ ((ED i).dst, (ED i).label, (ED i).marks) = e i :=
    fun i => Classical.choose_spec (hex i)
  refine ⟨s, ED, h.1, fun i => ⟨(hED i).1, ?_, ?_⟩⟩
  · have := (h.2 i).2.1; rw [← (hED i).2] at this; exact this
  · have := (h.2 i).2.2; rw [← (hED i).2] at this; exact this

/-- `d` is reached from the start state by a path reading the first `i`
letters of `w`. -/
def ReachIn (M : GAut) (w : IWord) (i d : Nat) : Prop :=
  ∃ (qs : Nat → Nat) (es : Nat → IEdge), qs 0 = M.start ∧ qs i = d ∧
    ∀ k, k < i → es k ∈ M.out (qs k) ∧ (es k).dst = qs (k + 1) ∧ (es k).label.eval (w k) = true

theorem reachIn_step (M : GAut) (w : IWord) (i p : Nat) (e : IEdge) (hp : ReachIn M w i p)
    (he : e ∈ M.out p) (hv : e.label.eval (w i) = true) : ReachIn M w (i + 1) e.dst := by
  obtain ⟨qs, es, h0, hi, hk⟩ := hp
  refine ⟨fun k => if k ≤ i then qs k else e.dst, fun k => if k < i then es k else e,
    by simp [h0], by simp [show ¬ i + 1 ≤ i by omega], fun k hk' => ?_⟩
  by_cases hki : k < i
  · obtain ⟨h1, h2, h3⟩ := hk k hki
    simp [hki, Nat.le_of_lt hki, h1, h3, show k + 1 ≤ i by omega, h2]
  · have hk : k = i := by omega
    subst hk
    simp [hi, he, hv, show ¬ k + 1 ≤ k by omega]

theorem pathFrom_of_reachIn (M : GAut) (w : IWord) (m d : Nat) (h : ReachIn M w m d) :
    PathFrom (view M) w (view M).init 0 m := by
  obtain ⟨qs, es, h0, -, hk⟩ := h
  have := pathFrom_of_steps (view M) w qs (fun k => ((es k).dst, (es k).label, (es k).marks)) m 0
    (fun k hk' => by
      simp only [Nat.zero_add]
      obtain ⟨h1, h2, h3⟩ := hk k hk'
      exact ⟨List.mem_map.mpr ⟨es k, h1, rfl⟩, h2, h3⟩)
  rw [h0] at this
  exact this

/-- The powerset automaton has a run on exactly the words the automaton
has one on. -/
theorem pow_accepts (M : GAut) (h0 : M.numSets = 0) (w : IWord) :
    (powSAut M).Accepts w ↔ M.Accepts w := by
  classical
  rw [accepts_of_run _ rfl]
  constructor
  · rintro ⟨S, E, hS0, hrun⟩
    have hinv : ∀ i, (∃ d, d ∈ S i) ∧ ∀ d, d ∈ S i → ReachIn M w i d := by
      intro i
      induction i with
      | zero =>
          rw [hS0]
          refine ⟨⟨M.start, List.mem_singleton_self _⟩, fun d hd => ?_⟩
          simp only [powSAut, List.mem_singleton] at hd
          subst hd
          exact ⟨fun _ => M.start, fun _ => default, rfl, rfl, fun k hk => by omega⟩
      | succ i ih =>
          obtain ⟨h1, h2, h3⟩ := hrun i
          obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h1
          obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
          rw [← h2, ← hxe]
          have hv : x.1.eval (w i) = true := by rw [← hxe] at h3; exact h3
          have hok := (split_ok ((S i).flatMap M.out)).1 x hx1 (w i) hv
          refine ⟨?_, fun d hd => ?_⟩
          · match hxs : x.2 with
            | [] => simp [hxs] at hx2
            | d :: _ => exact ⟨d, (mem_norm _ _).mpr (List.mem_cons_self ..)⟩
          · obtain ⟨e, he, hed, hev⟩ := (hok d).mp ((mem_norm _ _).mp hd)
            obtain ⟨p, hp, hep⟩ := List.mem_flatMap.mp he
            rw [← hed]
            exact reachIn_step M w i p e (ih.2 p hp) hep hev
    have hp : ∀ m, PathFrom (view M) w (view M).init 0 m := fun m => by
      obtain ⟨d, hd⟩ := (hinv m).1
      exact pathFrom_of_reachIn M w m d ((hinv m).2 d hd)
    obtain ⟨s, e, hr⟩ := run_of_paths _ _ hp
    obtain ⟨q, ed, hq⟩ := run_of_view M w s e hr
    exact ⟨q, ed, hq, fun j hj => by omega⟩
  · rintro ⟨q, e, ⟨hq0, hrun⟩, -⟩
    refine run_of_inv (powSAut M) w (fun i S => q i ∈ S) (by rw [hq0]; exact List.mem_singleton_self _)
      fun i S hS => ?_
    obtain ⟨h1, h2, h3⟩ := hrun i
    have hmem : e i ∈ S.flatMap M.out := List.mem_flatMap.mpr ⟨q i, hS, h1⟩
    obtain ⟨x, hx, hxv⟩ := (split_ok (S.flatMap M.out)).2 (w i)
    have hd : (e i).dst ∈ x.2 := ((split_ok _).1 x hx (w i) hxv (e i).dst).mpr ⟨e i, hmem, rfl, h3⟩
    refine ⟨(norm x.2, x.1, []), List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, rfl⟩, hxv, ?_⟩
    · cases hx2 : x.2 with
      | nil => rw [hx2] at hd; cases hd
      | cons _ _ => rfl
    · show q (i + 1) ∈ norm x.2
      rw [← h2]
      exact (mem_norm _ _).mpr hd

/-! ## What the pipeline uses -/

/-- The monitor of `G`: a run on the index word of `w` exactly when every
prefix of `w` starts a word that `G` accepts; state-based acceptance `t`. -/
theorem monitorOf_spec (aps : List String) (G M : GAut) (hwf : G.WF)
    (limit : Nat) (h : monitorOf aps G limit = .ok M) :
    (∀ w : Word, M.Accepts (indexWord aps w) ↔
      ∀ n, ∃ u : Word, (∀ i, i < n → u i = w i) ∧ G.Accepts (indexWord aps u)) ∧
      M.WF ∧ M.numSets = 0 ∧ M.stateBased = true := by
  unfold monitorOf at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hr
      obtain ⟨sts, P⟩ := r
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hf := explore_facts _ limit true sts P hr
      refine ⟨fun w => ?_, mergeParallel_wf _ ?_, hf.1.numSets, hf.2⟩
      · rw [mergeParallel_accepts, explore_correct _ limit true sts P hr]
        exact restrict_closure aps G _ _ hc
          (fun w q e hr' ha => Prune.useful_run G hwf w q e hr' ha) w
      · refine explore_wf _ limit true sts P hr ?_ ?_ ?_ ?_
        · intro s x hx m hm
          simp only [restrictSAut] at hx
          split at hx
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
            simp at hm
          · simp at hx
        · intro s m hm; simp [restrictSAut] at hm
        · intro _ s x hx
          simp only [restrictSAut] at hx
          split at hx
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
            rfl
          · simp at hx
        · intro hb; cases hb
  · cases h

/-- The deterministic monitor has a run on exactly the words the monitor
has one on. -/
theorem detMonitor_spec (M : GAut) (limit : Nat) (D : GAut) (h0 : M.numSets = 0)
    (h : detMonitor M limit = .ok D) :
    (∀ w, D.Accepts w ↔ M.Accepts w) ∧ D.WF ∧ D.numSets = 0 ∧ D.stateBased = true := by
  unfold detMonitor at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨sts, P⟩ := r
    have hf := explore_facts _ limit true sts P hr
    have pw : P.WF := by
      refine explore_wf _ limit true sts P hr ?_ ?_ ?_ ?_
      · intro s x hx m hm
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        simp at hm
      · intro s m hm; simp [powSAut] at hm
      · intro _ s x hx
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        rfl
      · intro hb; cases hb
    obtain ⟨bl, bw, bn, bb⟩ := bisim_spec _ limit D (mergeParallel_wf P pw) h
    refine ⟨fun w => ?_, bw, bn.trans hf.1.numSets, bb.trans hf.2⟩
    rw [bl, mergeParallel_accepts, explore_correct _ limit true sts P hr]
    exact pow_accepts M h0 w

end Monitor

end Ltl2tgba
