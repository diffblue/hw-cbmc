/-
Module: Proofs — certified language inclusion

`checkIncl_sound`: when `checkIncl A B C` holds, every word accepted by
`A` is accepted by `B`; `checkEquiv_sound` is the two-way version.  Both
follow from `checkTree_sound`, which does not depend on how the search
tree was built.

An accepting run of `A` is followed step by step by a run of `B` whose
position, together with the owed list and a rank, is always an entry of
the certificate.  While the owed list stays non-empty the rank never
grows and shrinks whenever `A` visits a set; `A` visits sets forever, so
the owed list is empty infinitely often (when there are no sets, it is
always empty).  A set visited by `A` and not
by `B` on the same step becomes owed, and it leaves the owed list only
when `B` visits it, so `B` visits every set infinitely often.
-/

import Ltl2tgba.Impl.Cert
import Ltl2tgba.Proof.Semantics
import Ltl2tgba.Proof.Bdd

namespace Ltl2tgba
namespace Cert

theorem find_mem : ∀ (T : Tree) (p q : Nat) (o : List Nat) (r : Nat),
    T.find p q o = some r → (⟨p, q, o, r⟩ : Entry) ∈ T.toList
  | .leaf, _, _, _, _, h => by simp [Tree.find] at h
  | .node l x t, p, q, o, r, h => by
      simp only [Tree.find] at h
      simp only [Tree.toList, List.mem_append, List.mem_cons]
      split at h
      · rename_i hx
        obtain ⟨h1, h2, h3⟩ := hx
        simp only [Option.some.injEq] at h
        obtain ⟨p', q', o', r'⟩ := x
        simp only at h1 h2 h3 h
        subst h1 h2 h3 h
        exact Or.inr (Or.inl rfl)
      · split at h
        · exact Or.inl (find_mem l p q o r h)
        · exact Or.inr (Or.inr (find_mem t p q o r h))

theorem outL_eq (A : GAut) (q : Nat) : outL A q = A.out q := by
  simp [outL, GAut.out, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem marksL_eq (A : GAut) (q : Nat) : marksL A q = A.marksOf q := by
  simp [marksL, GAut.marksOf, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem mem_succOwed {n : Nat} {owed ma mb : List Nat} {j : Nat} :
    j ∈ succOwed n owed ma mb ↔ j < n ∧ (j ∈ owed ∨ j ∈ ma) ∧ j ∉ mb := by
  simp [succOwed, List.mem_filter, List.mem_range]

theorem hasSet_spec {n : Nat} {m : List Nat} : hasSet n m = true ↔ ∃ j, j ∈ m ∧ j < n := by
  simp [hasSet, List.any_eq_true]

theorem rankOk_spec {owed o : List Nat} {r : Nat} {visit : Bool} {l : Option Nat}
    (h : rankOk owed o r visit l = true) :
    ∃ r', l = some r' ∧ (owed ≠ [] → o ≠ [] → r' ≤ r ∧ (visit = true → r' < r)) := by
  cases l with
  | none => simp [rankOk] at h
  | some r' =>
      refine ⟨r', rfl, fun h1 h2 => ?_⟩
      simp only [rankOk, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff,
        decide_eq_true_eq, Bool.not_eq_true'] at h
      rcases h with (h | h) | ⟨h3, h4⟩
      · exact absurd h h1
      · exact absurd h h2
      · refine ⟨h3, fun hv => ?_⟩
        rcases h4 with h4 | h4
        · rw [hv] at h4; cases h4
        · exact h4

theorem eval_restrict (x : Nat → Bool) (v : Nat) (b : Bool) (hx : x v = b) :
    ∀ g : Bdd, (restrict v b g).eval x = g.eval x
  | .tt => rfl
  | .ff => rfl
  | .node w lo hi => by
      have il := eval_restrict x v b hx lo
      have ih := eval_restrict x v b hx hi
      by_cases hw : w = v
      · subst hw
        cases b <;> simp [restrict, Bdd.eval, hx, il, ih]
      · simp [restrict, hw, Bdd.eval, il, ih]

theorem eval_bor (x : Nat → Bool) : ∀ f g : Bdd, (bor f g).eval x = (f.eval x || g.eval x)
  | .tt, _ => rfl
  | .ff, g => by simp [bor, Bdd.eval]
  | .node v lo hi, g => by
      cases hv : x v
      · simp [bor, Bdd.eval, hv, eval_bor x lo, eval_restrict x v false hv]
      · simp [bor, Bdd.eval, hv, eval_bor x hi, eval_restrict x v true hv]

/-- A valuation extends a partial assignment. -/
def Consistent (asg : List (Nat × Bool)) (x : Nat → Bool) : Prop :=
  ∀ v b, lk asg v = some b → x v = b

theorem consistent_nil (x : Nat → Bool) : Consistent [] x := by
  intro v b h; simp [lk] at h

theorem consistent_cons {asg : List (Nat × Bool)} {x : Nat → Bool} {v : Nat} {b : Bool}
    (h : Consistent asg x) (hv : x v = b) : Consistent ((v, b) :: asg) x := by
  intro u c hu
  simp only [lk] at hu
  split at hu
  · rename_i he
    subst he
    simp only [Option.some.injEq] at hu
    rw [← hu]; exact hv
  · exact h u c hu

theorem valid_spec (x : Nat → Bool) : ∀ (g : Bdd) (asg : List (Nat × Bool)),
    valid asg g = true → Consistent asg x → g.eval x = true
  | .tt, _, _, _ => rfl
  | .ff, _, h, _ => by simp [valid] at h
  | .node v lo hi, asg, h, hc => by
      simp only [valid] at h
      split at h
      · rename_i hl
        simp only [Bdd.eval, hc v true hl, ite_true]
        exact valid_spec x hi asg h hc
      · rename_i hl
        simp only [Bdd.eval, hc v false hl]
        exact valid_spec x lo asg h hc
      · simp only [Bool.and_eq_true] at h
        cases hv : x v
        · simp only [Bdd.eval, hv]
          exact valid_spec x lo _ h.1 (consistent_cons hc hv)
        · simp only [Bdd.eval, hv, ite_true]
          exact valid_spec x hi _ h.2 (consistent_cons hc hv)

theorem implies_spec (x : Nat → Bool) (g : Bdd) : ∀ (f : Bdd) (asg : List (Nat × Bool)),
    implies asg g f = true → Consistent asg x → f.eval x = true → g.eval x = true
  | .tt, asg, h, hc, _ => valid_spec x g asg h hc
  | .ff, _, _, _, hf => by simp [Bdd.eval] at hf
  | .node v lo hi, asg, h, hc, hf => by
      simp only [implies] at h
      split at h
      · rename_i hl
        simp only [Bdd.eval, hc v true hl, ite_true] at hf
        exact implies_spec x g hi asg h hc hf
      · rename_i hl
        simp only [Bdd.eval, hc v false hl] at hf
        exact implies_spec x g lo asg h hc hf
      · simp only [Bool.and_eq_true] at h
        cases hv : x v
        · simp only [Bdd.eval, hv] at hf
          exact implies_spec x g lo _ h.1 (consistent_cons hc hv) hf
        · simp only [Bdd.eval, hv, ite_true] at hf
          exact implies_spec x g hi _ h.2 (consistent_cons hc hv) hf

theorem eval_matching (A B : GAut) (T : Tree) (x : Entry) (e : IEdge) (v : Nat → Bool) :
    (matching A B T x e).eval v = true →
      ∃ e', e' ∈ B.out x.q ∧
        rankOk x.owed (succOwed A.numSets x.owed (e.marks ++ A.marksOf x.p)
            (e'.marks ++ B.marksOf x.q)) x.rank (hasSet A.numSets (e.marks ++ A.marksOf x.p))
          (T.find e.dst e'.dst (succOwed A.numSets x.owed (e.marks ++ A.marksOf x.p)
            (e'.marks ++ B.marksOf x.q))) = true ∧
        e'.label.eval v = true := by
  unfold matching
  simp only [outL_eq, marksL_eq]
  have key : ∀ (l : List IEdge) (b : Bdd), (l.foldl (fun acc e' =>
      let ma := e.marks ++ A.marksOf x.p
      let o := succOwed A.numSets x.owed ma (e'.marks ++ B.marksOf x.q)
      if rankOk x.owed o x.rank (hasSet A.numSets ma) (T.find e.dst e'.dst o) then
        bor acc e'.label
      else acc) b).eval v = true → b.eval v = true ∨ ∃ e', e' ∈ l ∧
          rankOk x.owed (succOwed A.numSets x.owed (e.marks ++ A.marksOf x.p)
              (e'.marks ++ B.marksOf x.q)) x.rank (hasSet A.numSets (e.marks ++ A.marksOf x.p))
            (T.find e.dst e'.dst (succOwed A.numSets x.owed (e.marks ++ A.marksOf x.p)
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

/-- One matching step from a checked entry. -/
theorem entry_step (A B : GAut) (T : Tree) (hC : T.toList.all (entryOk A B T) = true)
    (x : Entry) (hx : x ∈ T.toList) (e : IEdge) (he : e ∈ A.out x.p) (v : Nat → Bool)
    (hv : e.label.eval v = true) :
    ∃ e' r', e' ∈ B.out x.q ∧ e'.label.eval v = true ∧
      (⟨e.dst, e'.dst, succOwed A.numSets x.owed (e.marks ++ A.marksOf x.p)
          (e'.marks ++ B.marksOf x.q), r'⟩ : Entry) ∈ T.toList ∧
      (x.owed ≠ [] → succOwed A.numSets x.owed (e.marks ++ A.marksOf x.p)
          (e'.marks ++ B.marksOf x.q) ≠ [] →
        r' ≤ x.rank ∧ (hasSet A.numSets (e.marks ++ A.marksOf x.p) = true → r' < x.rank)) := by
  have hz := List.all_eq_true.mp (List.all_eq_true.mp hC x hx) e (by rw [outL_eq]; exact he)
  have := implies_spec v _ _ [] hz (consistent_nil v) hv
  obtain ⟨e', he', hr, hv'⟩ := eval_matching A B T x e v this
  obtain ⟨r', hl, hlt⟩ := rankOk_spec hr
  exact ⟨e', r', he', hv', find_mem _ _ _ _ _ hl, hlt⟩

private theorem dite_pos' {p : Prop} [Decidable p] {α : Sort _} {a : p → α} {b : ¬ p → α}
    (h : p) : (if h : p then a h else b h) = a h := by simp [h]

end Cert

open Cert in
/-- A checked certificate tree proves language inclusion. -/
theorem checkTree_sound (A B : GAut) (T : Tree) (h : checkTree A B T = true) :
    ∀ w, A.Accepts w → B.Accepts w := by
  classical
  simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hs⟩, hC⟩ := h
  obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp hs
  have hx0 := find_mem _ _ _ _ _ hr0
  rintro w ⟨qa, ea, ⟨h0, hrun⟩, hacc⟩
  let n := A.numSets
  let Ma : Nat → List Nat := fun i => (ea i).marks ++ A.marksOf (qa i)
  have hstep : ∀ i (x : Entry), x ∈ T.toList ∧ x.p = qa i → ∃ y : Entry × IEdge,
      (y.1 ∈ T.toList ∧ y.1.p = qa (i + 1)) ∧ y.2 ∈ B.out x.q ∧ y.2.label.eval (w i) = true ∧
      y.2.dst = y.1.q ∧ y.1.owed = succOwed n x.owed (Ma i) (y.2.marks ++ B.marksOf x.q) ∧
      (x.owed ≠ [] → y.1.owed ≠ [] →
        y.1.rank ≤ x.rank ∧ (hasSet n (Ma i) = true → y.1.rank < x.rank)) := by
    intro i x ⟨hx, hp⟩
    have he : ea i ∈ A.out x.p := by rw [hp]; exact (hrun i).1
    obtain ⟨e', r', he', hv', hmem, hlt⟩ :=
      entry_step A B T hC x hx (ea i) he (w i) (hrun i).2.2
    rw [hp] at hmem hlt
    exact ⟨(⟨(ea i).dst, e'.dst, succOwed n x.owed (Ma i) (e'.marks ++ B.marksOf x.q), r'⟩, e'),
      ⟨hmem, (hrun i).2.1⟩, he', hv', rfl, rfl, hlt⟩
  let nxt : Nat → Entry → Entry × IEdge := fun i x =>
    if h : x ∈ T.toList ∧ x.p = qa i then Classical.choose (hstep i x h) else default
  let X : Nat → Entry := fun k => Nat.rec (motive := fun _ => Entry) ⟨A.start, B.start, [], r0⟩
    (fun i x => (nxt i x).1) k
  have hX : ∀ i, X i ∈ T.toList ∧ (X i).p = qa i := by
    intro i
    induction i with
    | zero => exact ⟨hx0, h0.symm⟩
    | succ i ih =>
        have hspec := Classical.choose_spec (hstep i (X i) ih)
        show (nxt i (X i)).1 ∈ T.toList ∧ (nxt i (X i)).1.p = qa (i + 1)
        simp only [nxt]; rw [dite_pos' ih]
        exact hspec.1
  let eb : Nat → IEdge := fun i => (nxt i (X i)).2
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

/-- A checked certificate proves language inclusion. -/
theorem checkIncl_sound (A B : GAut) (C : InclCert) (h : checkIncl A B C = true) :
    ∀ w, A.Accepts w → B.Accepts w :=
  checkTree_sound A B _ h

/-- Two checked certificates prove language equivalence. -/
theorem checkEquiv_sound (A B : GAut) (C1 C2 : InclCert) (h : checkEquiv A B C1 C2 = true) :
    ∀ w, A.Accepts w ↔ B.Accepts w := by
  simp only [checkEquiv, Bool.and_eq_true] at h
  exact fun w => ⟨checkIncl_sound A B C1 h.1 w, checkIncl_sound B A C2 h.2 w⟩

end Ltl2tgba
