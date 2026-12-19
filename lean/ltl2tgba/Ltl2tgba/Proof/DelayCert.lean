/-
Module: Proofs — certified language inclusion with bounded delay

`checkDelay_sound`: when `checkDelay A B d C` holds, every word accepted
by `A` is accepted by `B`.  `checkProof_sound` extends this to chains of
plain and bounded-delay certificates, and `checkEquivProof_sound` is the
two-way version.

Given an accepting run of `A`, a run of `B` is built that answers step `j`
of `A` in round `j + d`.  During the first `d` rounds only `A` moves, and
the buffer grows to the steps `0, …, d - 1`.  From then on the position
reached after round `j + d` is an entry whose `A`-state is that of `A` at
time `j + d`, whose buffer holds the steps `j, …, j + d - 1`, and whose
`B`-state is that of `B` at time `j`.  Indexed by `j`, this is exactly the
situation of `Proof/Cert.lean`: the marks of step `j` of `A` and of `B`
update the owed list, and the rank argument is the same, so `B` visits
every set infinitely often.
-/

import Ltl2tgba.Impl.DelayCert
import Ltl2tgba.Proof.Cert

namespace Ltl2tgba
namespace Delay

open Cert

theorem find_mem : ∀ (T : Tree) (p : Nat) (b : List (Nat × Nat)) (q : Nat) (o : List Nat)
    (r : Nat), T.find p b q o = some r → (⟨p, b, q, o, r⟩ : Entry) ∈ T.toList
  | .leaf, _, _, _, _, _, h => by simp [Tree.find] at h
  | .node l x t, p, b, q, o, r, h => by
      simp only [Tree.find] at h
      simp only [Tree.toList, List.mem_append, List.mem_cons]
      split at h
      · rename_i hx
        obtain ⟨h1, h2, h3, h4⟩ := hx
        simp only [Option.some.injEq] at h
        obtain ⟨p', b', q', o', r'⟩ := x
        simp only at h1 h2 h3 h4 h
        subst h1 h2 h3 h4 h
        exact Or.inr (Or.inl rfl)
      · split at h
        · exact Or.inl (find_mem l p b q o r h)
        · exact Or.inr (Or.inr (find_mem t p b q o r h))

theorem allIdx_spec (f : Nat → IEdge → Bool) : ∀ (l : List IEdge) (k : Nat),
    allIdx f k l = true → ∀ i e, l[i]? = some e → f (k + i) e = true
  | [], _, _, i, e, he => by simp at he
  | y :: ys, k, h, i, e, he => by
      simp only [allIdx, Bool.and_eq_true] at h
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at he
          subst he
          exact h.1
      | succ i =>
          simp only [List.getElem?_cons_succ] at he
          have := allIdx_spec f ys (k + 1) h.2 i e he
          rw [show k + (i + 1) = k + 1 + i by omega]
          exact this

theorem eval_answers (A B : GAut) (T : Tree) (x : Entry) (dst : Nat)
    (rest : List (Nat × Nat)) (s0 : Nat) (e0 : IEdge) (v : Nat → Bool) :
    (answers A B T x dst rest s0 e0).eval v = true →
      ∃ e', e' ∈ B.out x.q ∧
        rankOk x.owed (succOwed A.numSets x.owed (e0.marks ++ A.marksOf s0)
            (e'.marks ++ B.marksOf x.q)) x.rank (hasSet A.numSets (e0.marks ++ A.marksOf s0))
          (T.find dst rest e'.dst (succOwed A.numSets x.owed (e0.marks ++ A.marksOf s0)
            (e'.marks ++ B.marksOf x.q))) = true ∧
        e'.label.eval v = true := by
  unfold answers
  simp only [outL_eq, marksL_eq]
  have key : ∀ (l : List IEdge) (b : Bdd), (l.foldl (fun acc e' =>
      let ma := e0.marks ++ A.marksOf s0
      let o := succOwed A.numSets x.owed ma (e'.marks ++ B.marksOf x.q)
      if rankOk x.owed o x.rank (hasSet A.numSets ma) (T.find dst rest e'.dst o) then
        bor acc e'.label
      else acc) b).eval v = true → b.eval v = true ∨ ∃ e', e' ∈ l ∧
          rankOk x.owed (succOwed A.numSets x.owed (e0.marks ++ A.marksOf s0)
              (e'.marks ++ B.marksOf x.q)) x.rank (hasSet A.numSets (e0.marks ++ A.marksOf s0))
            (T.find dst rest e'.dst (succOwed A.numSets x.owed (e0.marks ++ A.marksOf s0)
              (e'.marks ++ B.marksOf x.q))) = true ∧
          e'.label.eval v = true := by
    intro l
    induction l with
    | nil => intro b h; exact Or.inl h
    | cons y ys ih =>
        intro b h
        rw [List.foldl_cons] at h
        rcases ih _ h with h | ⟨e', he', h1, h2⟩
        · dsimp only at h
          split at h
          · rename_i hc
            rw [eval_bor, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl h
            · exact Or.inr ⟨y, List.mem_cons_self .., hc, h⟩
          · exact Or.inl h
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩
  intro h
  rcases key _ _ h with h | h
  · simp [Bdd.eval] at h
  · exact h

/-- The move along edge number `k` of a checked entry is checked. -/
theorem move_ok (A B : GAut) (T : Tree) (d : Nat)
    (hC : T.toList.all (entryOk A B T d) = true) (x : Entry) (hx : x ∈ T.toList)
    (k : Nat) (e : IEdge) (hk : (A.out x.p)[k]? = some e) : moveOk A B T d x k e = true := by
  have hz := List.all_eq_true.mp hC x hx
  have := allIdx_spec _ _ 0 hz k e (by rw [outL_eq]; exact hk)
  rw [Nat.zero_add] at this
  exact this

/-- A move of `A` that `B` does not answer yet. -/
theorem move_wait (A B : GAut) (T : Tree) (d : Nat)
    (hC : T.toList.all (entryOk A B T d) = true) (x : Entry) (hx : x ∈ T.toList)
    (k : Nat) (e : IEdge) (hk : (A.out x.p)[k]? = some e)
    (hlen : (x.buf ++ [(x.p, k)]).length ≤ d) :
    ∃ r', (⟨e.dst, x.buf ++ [(x.p, k)], x.q, x.owed, r'⟩ : Entry) ∈ T.toList := by
  have hm := move_ok A B T d hC x hx k e hk
  simp only [moveOk, hlen, ite_true] at hm
  obtain ⟨r', hl, _⟩ := rankOk_spec hm
  exact ⟨r', find_mem _ _ _ _ _ _ hl⟩

/-- A move of `A` after which `B` answers the oldest buffered step. -/
theorem move_answer (A B : GAut) (T : Tree) (d : Nat)
    (hC : T.toList.all (entryOk A B T d) = true) (x : Entry) (hx : x ∈ T.toList)
    (k : Nat) (e : IEdge) (hk : (A.out x.p)[k]? = some e) (s0 k0 : Nat)
    (rest : List (Nat × Nat)) (hb : x.buf ++ [(x.p, k)] = (s0, k0) :: rest)
    (hlen : d < rest.length + 1) (e0 : IEdge) (h0 : (A.out s0)[k0]? = some e0)
    (v : Nat → Bool) (hv : e0.label.eval v = true) :
    ∃ e' r', e' ∈ B.out x.q ∧ e'.label.eval v = true ∧
      (⟨e.dst, rest, e'.dst, succOwed A.numSets x.owed (e0.marks ++ A.marksOf s0)
          (e'.marks ++ B.marksOf x.q), r'⟩ : Entry) ∈ T.toList ∧
      (x.owed ≠ [] → succOwed A.numSets x.owed (e0.marks ++ A.marksOf s0)
          (e'.marks ++ B.marksOf x.q) ≠ [] →
        r' ≤ x.rank ∧ (hasSet A.numSets (e0.marks ++ A.marksOf s0) = true → r' < x.rank)) := by
  have hm := move_ok A B T d hC x hx k e hk
  have hn : ¬ (rest.length + 1 ≤ d) := by omega
  have he0 : edgeAt A s0 k0 = some e0 := by simp only [edgeAt, outL_eq]; exact h0
  simp only [moveOk, hb, List.length_cons, hn, ite_false, he0] at hm
  have := implies_spec v _ _ [] hm (consistent_nil v) hv
  obtain ⟨e', he', hr, hv'⟩ := eval_answers A B T x e.dst rest s0 e0 v this
  obtain ⟨r', hl, hlt⟩ := rankOk_spec hr
  exact ⟨e', r', he', hv', find_mem _ _ _ _ _ _ hl, hlt⟩

/-- The window of `n` steps of `S` starting at `j`. -/
def win (S : Nat → Nat × Nat) : Nat → Nat → List (Nat × Nat)
  | _, 0 => []
  | j, n + 1 => S j :: win S (j + 1) n

theorem win_length (S : Nat → Nat × Nat) : ∀ n j, (win S j n).length = n
  | 0, _ => rfl
  | n + 1, j => by simp [win, win_length S n (j + 1)]

theorem win_snoc (S : Nat → Nat × Nat) : ∀ n j, win S j n ++ [S (j + n)] = win S j (n + 1)
  | 0, j => by simp [win]
  | n + 1, j => by
      have := win_snoc S n (j + 1)
      rw [show j + 1 + n = j + (n + 1) by omega] at this
      simp only [win, List.cons_append, this]

private theorem dite_pos' {p : Prop} [Decidable p] {α : Sort _} {a : p → α} {b : ¬ p → α}
    (h : p) : (if h : p then a h else b h) = a h := by simp [h]

end Delay

open Cert Delay in
/-- A checked bounded-delay certificate tree proves language inclusion. -/
theorem checkDelayTree_sound (A B : GAut) (d : Nat) (T : Delay.Tree)
    (h : checkDelayTree A B d T = true) : ∀ w, A.Accepts w → B.Accepts w := by
  classical
  simp only [checkDelayTree, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hs⟩, hC⟩ := h
  obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp hs
  have hx0 := Delay.find_mem _ _ _ _ _ _ hr0
  rintro w ⟨qa, ea, ⟨h0, hrun⟩, hacc⟩
  let n := A.numSets
  let Ma : Nat → List Nat := fun i => (ea i).marks ++ A.marksOf (qa i)
  -- the steps of `A`: its state and the index of the edge taken
  have hidx : ∀ t, ∃ k, (A.out (qa t))[k]? = some (ea t) :=
    fun t => List.mem_iff_getElem?.mp (hrun t).1
  let kidx : Nat → Nat := fun t => Classical.choose (hidx t)
  have hk : ∀ t, (A.out (qa t))[kidx t]? = some (ea t) := fun t => Classical.choose_spec (hidx t)
  let S : Nat → Nat × Nat := fun t => (qa t, kidx t)
  -- the first `d` rounds: only `A` moves
  have hinit : ∀ i, i ≤ d → ∃ r, (⟨qa i, win S 0 i, B.start, [], r⟩ : Delay.Entry) ∈ T.toList := by
    intro i
    induction i with
    | zero => intro _; exact ⟨r0, by rw [h0]; exact hx0⟩
    | succ i ih =>
        intro hi
        obtain ⟨r, hr⟩ := ih (by omega)
        have hb : win S 0 i ++ [(qa i, kidx i)] = win S 0 (i + 1) := by
          have := win_snoc S i 0
          rw [Nat.zero_add] at this
          exact this
        obtain ⟨r', hr'⟩ := move_wait A B T d hC _ hr (kidx i) (ea i) (hk i)
          (by simp only; rw [hb, win_length]; exact hi)
        simp only at hr'
        rw [hb, (hrun i).2.1] at hr'
        exact ⟨r', hr'⟩
  let x0 : Delay.Entry := ⟨qa d, win S 0 d, B.start, [], Classical.choose (hinit d (Nat.le_refl d))⟩
  have hx0' : x0 ∈ T.toList := Classical.choose_spec (hinit d (Nat.le_refl d))
  -- from then on, round `j + d` answers step `j`
  have hstep : ∀ j (x : Delay.Entry), x ∈ T.toList ∧ x.p = qa (j + d) ∧ x.buf = win S j d →
      ∃ y : Delay.Entry × IEdge,
      (y.1 ∈ T.toList ∧ y.1.p = qa (j + 1 + d) ∧ y.1.buf = win S (j + 1) d) ∧
      y.2 ∈ B.out x.q ∧ y.2.label.eval (w j) = true ∧
      y.2.dst = y.1.q ∧ y.1.owed = succOwed n x.owed (Ma j) (y.2.marks ++ B.marksOf x.q) ∧
      (x.owed ≠ [] → y.1.owed ≠ [] →
        y.1.rank ≤ x.rank ∧ (hasSet n (Ma j) = true → y.1.rank < x.rank)) := by
    intro j x ⟨hx, hp, hbuf⟩
    have hkx : (A.out x.p)[kidx (j + d)]? = some (ea (j + d)) := by rw [hp]; exact hk _
    have hb : x.buf ++ [(x.p, kidx (j + d))] = (qa j, kidx j) :: win S (j + 1) d := by
      rw [hbuf, hp]
      exact win_snoc S d j
    obtain ⟨e', r', he', hv', hmem, hlt⟩ :=
      move_answer A B T d hC x hx (kidx (j + d)) (ea (j + d)) hkx (qa j) (kidx j)
        (win S (j + 1) d) hb (by rw [win_length]; omega) (ea j) (hk j) (w j) (hrun j).2.2
    refine ⟨(⟨(ea (j + d)).dst, win S (j + 1) d, e'.dst,
      succOwed n x.owed (Ma j) (e'.marks ++ B.marksOf x.q), r'⟩, e'),
      ⟨hmem, ?_, rfl⟩, he', hv', rfl, rfl, hlt⟩
    show (ea (j + d)).dst = qa (j + 1 + d)
    rw [(hrun (j + d)).2.1, show j + d + 1 = j + 1 + d by omega]
  let nxt : Nat → Delay.Entry → Delay.Entry × IEdge := fun j x =>
    if h : x ∈ T.toList ∧ x.p = qa (j + d) ∧ x.buf = win S j d then
      Classical.choose (hstep j x h)
    else default
  let X : Nat → Delay.Entry := fun k => Nat.rec (motive := fun _ => Delay.Entry) x0
    (fun j x => (nxt j x).1) k
  have hX : ∀ j, X j ∈ T.toList ∧ (X j).p = qa (j + d) ∧ (X j).buf = win S j d := by
    intro j
    induction j with
    | zero => exact ⟨hx0', show qa d = qa (0 + d) by rw [Nat.zero_add], rfl⟩
    | succ j ih =>
        have hspec := Classical.choose_spec (hstep j (X j) ih)
        show (nxt j (X j)).1 ∈ T.toList ∧ (nxt j (X j)).1.p = qa (j + 1 + d) ∧
          (nxt j (X j)).1.buf = win S (j + 1) d
        simp only [nxt]; rw [dite_pos' ih]
        exact hspec.1
  let eb : Nat → IEdge := fun j => (nxt j (X j)).2
  have hE : ∀ i, eb i ∈ B.out (X i).q ∧ (eb i).label.eval (w i) = true ∧
      (eb i).dst = (X (i + 1)).q ∧
      (X (i + 1)).owed = succOwed n (X i).owed (Ma i) ((eb i).marks ++ B.marksOf (X i).q) ∧
      ((X i).owed ≠ [] → (X (i + 1)).owed ≠ [] → (X (i + 1)).rank ≤ (X i).rank ∧
        (hasSet n (Ma i) = true → (X (i + 1)).rank < (X i).rank)) := by
    intro i
    have hspec := Classical.choose_spec (hstep i (X i) (hX i))
    show (nxt i (X i)).2 ∈ B.out (X i).q ∧ (nxt i (X i)).2.label.eval (w i) = true ∧
      (nxt i (X i)).2.dst = (nxt i (X i)).1.q ∧
      (nxt i (X i)).1.owed = succOwed n (X i).owed (Ma i)
        ((nxt i (X i)).2.marks ++ B.marksOf (X i).q) ∧
      ((X i).owed ≠ [] → (nxt i (X i)).1.owed ≠ [] → (nxt i (X i)).1.rank ≤ (X i).rank ∧
        (hasSet n (Ma i) = true → (nxt i (X i)).1.rank < (X i).rank))
    simp only [nxt]; rw [dite_pos' (hX i)]
    exact hspec.2
  let Mb : Nat → List Nat := fun i => (eb i).marks ++ B.marksOf (X i).q
  have hbound : ∀ i j, j ∈ (X i).owed → j < n := by
    intro i j hj
    cases i with
    | zero => change j ∈ ([] : List Nat) at hj; cases hj
    | succ i => rw [(hE i).2.2.2.1] at hj; exact (mem_succOwed.mp hj).1
  -- the owed list is empty infinitely often: otherwise the rank never
  -- grows and shrinks whenever `A` visits a set, which it does forever
  have hempty : ∀ N, ∃ m, N ≤ m ∧ (X m).owed = [] := by
    intro N
    refine Classical.byContradiction fun hc => ?_
    have hne : ∀ m, N ≤ m → (X m).owed ≠ [] := fun m hm h => hc ⟨m, hm, h⟩
    by_cases hn0 : n = 0
    · cases hO : (X N).owed with
      | nil => exact hne N (Nat.le_refl _) hO
      | cons j _ =>
          have := hbound N j (by rw [hO]; exact List.mem_cons_self ..)
          omega
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hmono : ∀ m, N ≤ m → ∀ k, (X (m + k)).rank ≤ (X m).rank := by
        intro m hm k
        induction k with
        | zero => exact Nat.le_refl _
        | succ k ih =>
            have := ((hE (m + k)).2.2.2.2 (hne _ (by omega)) (hne (m + k + 1) (by omega))).1
            have e1 : m + (k + 1) = m + k + 1 := rfl
            rw [e1]
            omega
      have key : ∀ r m, N ≤ m → (X m).rank ≤ r → False := by
        intro r
        induction r with
        | zero =>
            intro m hm hr
            obtain ⟨m', hm', ha⟩ := hacc 0 hpos m
            have hv : hasSet n (Ma m') = true :=
              hasSet_spec.mpr ⟨0, List.mem_append.mpr ha, hpos⟩
            have h1 := (hE m').2.2.2.2 (hne _ (by omega)) (hne (m' + 1) (by omega))
            have h2 := hmono m hm (m' - m)
            rw [Nat.add_sub_of_le hm'] at h2
            have := h1.2 hv
            omega
        | succ r ih =>
            intro m hm hr
            obtain ⟨m', hm', ha⟩ := hacc 0 hpos m
            have hv : hasSet n (Ma m') = true :=
              hasSet_spec.mpr ⟨0, List.mem_append.mpr ha, hpos⟩
            have h1 := (hE m').2.2.2.2 (hne _ (by omega)) (hne (m' + 1) (by omega))
            have h2 := hmono m hm (m' - m)
            rw [Nat.add_sub_of_le hm'] at h2
            have := h1.2 hv
            exact ih (m' + 1) (by omega) (by omega)
      exact key _ N (Nat.le_refl _) (Nat.le_refl _)
  -- an owed set is visited by `B` later
  have hpay : ∀ i j, j ∈ (X i).owed → ∃ m, i ≤ m ∧ j ∈ Mb m := by
    intro i j hj
    refine Classical.byContradiction fun hc => ?_
    have hn' : ∀ m, i ≤ m → j ∉ Mb m := fun m hm h => hc ⟨m, hm, h⟩
    have hk : ∀ k, j ∈ (X (i + k)).owed := by
      intro k
      induction k with
      | zero => exact hj
      | succ k ih =>
          have e1 : i + (k + 1) = i + k + 1 := rfl
          rw [e1, (hE (i + k)).2.2.2.1]
          exact mem_succOwed.mpr ⟨hbound _ _ ih, Or.inl ih, hn' _ (Nat.le_add_right _ _)⟩
    obtain ⟨m, hm, hm0⟩ := hempty i
    have := hk (m - i)
    rw [Nat.add_sub_of_le hm, hm0] at this
    exact List.not_mem_nil this
  refine ⟨fun i => (X i).q, eb, ⟨rfl, fun i => ⟨(hE i).1, (hE i).2.2.1, (hE i).2.1⟩⟩, ?_⟩
  intro j hj N
  have hjn : j < n := by simp only [n]; rw [hn]; exact hj
  obtain ⟨m, hm, ha⟩ := hacc j hjn N
  by_cases hb : j ∈ Mb m
  · exact ⟨m, hm, List.mem_append.mp hb⟩
  · have hj1 : j ∈ (X (m + 1)).owed := by
      rw [(hE m).2.2.2.1]
      exact mem_succOwed.mpr ⟨hjn, Or.inr (List.mem_append.mpr ha), hb⟩
    obtain ⟨m', hm', hb'⟩ := hpay (m + 1) j hj1
    exact ⟨m', by omega, List.mem_append.mp hb'⟩

/-- A checked bounded-delay certificate proves language inclusion. -/
theorem checkDelay_sound (A B : GAut) (d : Nat) (C : DelayCert)
    (h : checkDelay A B d C = true) : ∀ w, A.Accepts w → B.Accepts w :=
  checkDelayTree_sound A B d _ h

/-- Checked evidence (plain, bounded-delay or chained) proves language
inclusion. -/
theorem checkProof_sound : ∀ (A B : GAut) (P : InclProof),
    checkProof A B P = true → ∀ w, A.Accepts w → B.Accepts w
  | A, B, .plain C, h => checkIncl_sound A B C h
  | A, B, .delay d C, h => checkDelay_sound A B d C h
  | A, B, .trans M P1 P2, h => by
      simp only [checkProof, Bool.and_eq_true] at h
      exact fun w hw => checkProof_sound M B P2 h.2 w (checkProof_sound A M P1 h.1 w hw)

/-- Checked evidence in both directions proves language equivalence. -/
theorem checkEquivProof_sound (A B : GAut) (P1 P2 : InclProof)
    (h : checkEquivProof A B P1 P2 = true) : ∀ w, A.Accepts w ↔ B.Accepts w := by
  simp only [checkEquivProof, Bool.and_eq_true] at h
  exact fun w => ⟨checkProof_sound A B P1 h.1 w, checkProof_sound B A P2 h.2 w⟩

end Ltl2tgba
