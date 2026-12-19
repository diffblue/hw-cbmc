/-
Module: Proofs — automata with Emerson-Lei acceptance (`-G`)

The facts behind `Impl/Generic.lean` and the `-G` stage of
`Impl/Pipeline.lean`, for explicit automata with an acceptance condition
(`EAut.Accepts`):

* a complete automaton whose states have pairwise disjoint edge labels
  (`Wdba.isDet`) has exactly one run on every word
  (`GAut.isDet_run_unique`, `GAut.complete_run_exists`), so every run
  satisfies a condition exactly when the automaton accepts the word
  (`det_holds_iff`); hence the dual of a generalized Büchi automaton
  (`GAut.dual_iff`) and the negated condition (`AccCond.holds_neg`)
  accept the complement;
* exploration keeps runs together with the sets they visit
  (`explore_runs`);
* the runs of the product are the pairs of runs (`prod_runs`), so the
  product with a combined condition accepts the Boolean combination of the
  languages, under the conditions of `Generic.needs` (`product_lang`).
-/

import Ltl2tgba.Impl.Generic
import Ltl2tgba.Impl.Wdba
import Ltl2tgba.Proof.Post
import Ltl2tgba.Proof.Complete
import Ltl2tgba.Proof.Split

namespace Ltl2tgba

/-! ## Acceptance conditions -/

namespace AccCond

theorem holds_congr (P Q : Nat → Prop) :
    ∀ c : AccCond, (∀ i, i ∈ c.sets → (P i ↔ Q i)) → (c.Holds P ↔ c.Holds Q)
  | .t, _ => Iff.rfl
  | .f, _ => Iff.rfl
  | .inf i, h => h i (by simp [sets])
  | .fin i, h => not_congr (h i (by simp [sets]))
  | .and a b, h => and_congr (holds_congr P Q a fun i hi => h i (by simp [sets, hi]))
      (holds_congr P Q b fun i hi => h i (by simp [sets, hi]))
  | .or a b, h => or_congr (holds_congr P Q a fun i hi => h i (by simp [sets, hi]))
      (holds_congr P Q b fun i hi => h i (by simp [sets, hi]))

theorem holds_shift (n : Nat) (P : Nat → Prop) :
    ∀ c : AccCond, (c.shift n).Holds P ↔ c.Holds (fun k => P (k + n))
  | .t | .f | .inf _ | .fin _ => Iff.rfl
  | .and a b => and_congr (holds_shift n P a) (holds_shift n P b)
  | .or a b => or_congr (holds_shift n P a) (holds_shift n P b)

theorem holds_neg (P : Nat → Prop) : ∀ c : AccCond, c.neg.Holds P ↔ ¬ c.Holds P
  | .t => by simp [neg, Holds]
  | .f => by simp [neg, Holds]
  | .inf i => Iff.rfl
  | .fin i => (Classical.not_not).symm
  | .and a b => by
      simp only [neg, Holds, holds_neg P a, holds_neg P b]
      exact (Classical.not_and_iff_not_or_not).symm
  | .or a b => by
      simp only [neg, Holds, holds_neg P a, holds_neg P b]
      exact not_or.symm

theorem holds_mkAnd (P : Nat → Prop) (a b : AccCond) :
    (mkAnd a b).Holds P ↔ a.Holds P ∧ b.Holds P := by
  unfold mkAnd
  split
  · rename_i h; rw [beq_iff_eq.mp h]; simp [Holds]
  · split
    · rename_i h; rw [beq_iff_eq.mp h]; simp [Holds]
    · rfl

theorem holds_mkOr (P : Nat → Prop) (a b : AccCond) :
    (mkOr a b).Holds P ↔ a.Holds P ∨ b.Holds P := by
  unfold mkOr
  split
  · rename_i h; rw [beq_iff_eq.mp h]; simp [Holds]
  · split
    · rename_i h; rw [beq_iff_eq.mp h]; simp [Holds]
    · rfl

theorem sets_shift (n : Nat) :
    ∀ (c : AccCond) (i : Nat), i ∈ (c.shift n).sets → ∃ k, k ∈ c.sets ∧ i = k + n
  | .t, _, h | .f, _, h => by simp [shift, sets] at h
  | .inf j, i, h | .fin j, i, h => ⟨j, by simp [sets], by simpa [shift, sets] using h⟩
  | .and a b, i, h | .or a b, i, h => by
      simp only [shift, sets, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨k, hk, rfl⟩ := sets_shift n a i h
        exact ⟨k, by simp [sets, hk], rfl⟩
      · obtain ⟨k, hk, rfl⟩ := sets_shift n b i h
        exact ⟨k, by simp [sets, hk], rfl⟩

theorem sets_neg : ∀ c : AccCond, c.neg.sets = c.sets
  | .t | .f | .inf _ | .fin _ => rfl
  | .and a b | .or a b => by simp [neg, sets, sets_neg a, sets_neg b]

theorem sets_mkAnd (a b : AccCond) (i : Nat) (h : i ∈ (mkAnd a b).sets) :
    i ∈ a.sets ∨ i ∈ b.sets := by
  unfold mkAnd at h
  split at h
  · exact Or.inr h
  · split at h
    · exact Or.inl h
    · simpa [sets] using h

theorem sets_mkOr (a b : AccCond) (i : Nat) (h : i ∈ (mkOr a b).sets) :
    i ∈ a.sets ∨ i ∈ b.sets := by
  unfold mkOr at h
  split at h
  · exact Or.inr h
  · split at h
    · exact Or.inl h
    · simpa [sets] using h

end AccCond

/-! ## Automata with a condition -/

/-- Set `j` is visited infinitely often by the run `q`, `e`. -/
def GAut.Visits (A : GAut) (q : Nat → Nat) (e : Nat → IEdge) (j : Nat) : Prop :=
  InfinitelyOften (fun i => j ∈ (e i).marks ∨ j ∈ A.marksOf (q i))

/-- The language of an automaton with a condition. -/
def EAut.Accepts (E : EAut) (w : IWord) : Prop :=
  ∃ q e, E.aut.IsRun w q e ∧ E.acc.Holds (E.aut.Visits q e)

/-- What every automaton of the `-G` stage satisfies: well formed, the
condition names existing sets, complete when `c`, state-based when
`sb`. -/
structure EAut.Ok (E : EAut) (c sb : Bool) : Prop where
  wf : E.aut.WF
  sets : ∀ i, i ∈ E.acc.sets → i < E.aut.numSets
  complete : c = true → E.aut.Complete
  sb : sb = true → E.aut.stateBased = true

/-- With generalized Büchi acceptance this is the language of `GAut`. -/
theorem EAut.accepts_genBuchi (A : GAut) (w : IWord) :
    (⟨A, .genBuchi A.numSets⟩ : EAut).Accepts w ↔ A.Accepts w := by
  simp only [EAut.Accepts, AccCond.holds_genBuchi, GAut.Accepts, GAut.AcceptingRun, GAut.Visits]

/-- The HOA automaton of an automaton with a condition accepts its
language. -/
theorem eAut_hoa_accepts (aps : List String) (E : EAut) (w : Word) :
    ({ toAut aps E.aut with acc := E.acc } : Aut).Accepts w ↔ E.Accepts (indexWord aps w) :=
  toAut_acc_accepts aps E.aut E.acc w

theorem eAut_hoa_wf (aps : List String) (E : EAut) (hwf : E.aut.WF)
    (hs : ∀ i, i ∈ E.acc.sets → i < E.aut.numSets) :
    ({ toAut aps E.aut with acc := E.acc } : Aut).WellFormed := by
  obtain ⟨a, b, c, d, e, -⟩ := toAut_wf aps E.aut hwf
  exact ⟨a, b, c, d, e, hs⟩

theorem eAut_hoa_complete (aps : List String) (E : EAut) (hc : E.aut.Complete) :
    ({ toAut aps E.aut with acc := E.acc } : Aut).Complete :=
  toAut_complete aps E.aut hc

/-! ## Deterministic automata -/

namespace GAut

/-- In a list with pairwise disjoint labels, two edges enabled on the
same letter are equal. -/
theorem isDet_go_unique (v : Nat → Bool) :
    ∀ (es : List IEdge), Wdba.isDet.go es = true → ∀ e1 e2, e1 ∈ es → e2 ∈ es →
      e1.label.eval v = true → e2.label.eval v = true → e1 = e2
  | [], _, _, _, h1, _, _, _ => by simp at h1
  | e :: rest, h, e1, e2, h1, h2, v1, v2 => by
      simp only [Wdba.isDet.go, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨hd, hr⟩ := h
      have dis : ∀ x, x ∈ rest → e.label.eval v = true → x.label.eval v = true → False := by
        intro x hx he hxv
        have := hd x hx
        have hz : (e.label.and x.label).eval v = false := by
          rw [beq_iff_eq.mp this]; rfl
        rw [Bdd.eval_and, he, hxv] at hz
        cases hz
      rcases List.mem_cons.mp h1 with rfl | m1 <;> rcases List.mem_cons.mp h2 with rfl | m2
      · rfl
      · exact (dis e2 m2 v1 v2).elim
      · exact (dis e1 m1 v2 v1).elim
      · exact isDet_go_unique v rest hr e1 e2 m1 m2 v1 v2

/-- In a deterministic automaton, two edges of a state enabled on the
same letter are equal. -/
theorem isDet_unique (A : GAut) (h : Wdba.isDet A = true) (q : Nat) (v : Nat → Bool)
    (e1 e2 : IEdge) (h1 : e1 ∈ A.out q) (h2 : e2 ∈ A.out q)
    (v1 : e1.label.eval v = true) (v2 : e2.label.eval v = true) : e1 = e2 := by
  unfold Wdba.isDet at h
  unfold GAut.out at h1 h2
  rw [Array.all_eq_true] at h
  rw [Array.getD_eq_getD_getElem?] at h1 h2
  by_cases hq : q < A.edges.size
  · rw [Array.getElem?_eq_getElem hq, Option.getD_some] at h1 h2
    exact isDet_go_unique v _ (h q hq) e1 e2 h1 h2 v1 v2
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hq), Option.getD_none] at h1
    simp at h1

/-- A deterministic automaton has at most one run on a word. -/
theorem isDet_run_unique (A : GAut) (h : Wdba.isDet A = true) (w : IWord)
    (q q' : Nat → Nat) (e e' : Nat → IEdge) (r : A.IsRun w q e) (r' : A.IsRun w q' e') :
    ∀ i, q i = q' i ∧ e i = e' i := by
  intro i
  have hq : q i = q' i := by
    induction i with
    | zero => rw [r.1, r'.1]
    | succ i ih =>
        have he : e i = e' i := isDet_unique A h (q i) (w i) _ _ (r.2 i).1
          (ih ▸ (r'.2 i).1) (r.2 i).2.2 (r'.2 i).2.2
        rw [← (r.2 i).2.1, ← (r'.2 i).2.1, he]
  exact ⟨hq, isDet_unique A h (q i) (w i) _ _ (r.2 i).1 (hq ▸ (r'.2 i).1)
    (r.2 i).2.2 (r'.2 i).2.2⟩

/-- A well-formed complete automaton has a run on every word. -/
theorem complete_run_exists (A : GAut) (hwf : A.WF) (hc : A.Complete) (w : IWord) :
    ∃ q e, A.IsRun w q e := by
  classical
  -- the edge chosen from state `p` at position `i`
  let sel : Nat → Nat → IEdge := fun p i =>
    if hp : p < A.numStates then Classical.choose (hc p hp (w i)) else default
  have hsel : ∀ p i, p < A.numStates → sel p i ∈ A.out p ∧ (sel p i).label.eval (w i) = true := by
    intro p i hp
    simp only [sel, hp, dite_true]
    exact Classical.choose_spec (hc p hp (w i))
  let q : Nat → Nat := fun i => Nat.rec (motive := fun _ => Nat) A.start (fun j p => (sel p j).dst) i
  have hq : ∀ i, q i < A.numStates := by
    intro i
    induction i with
    | zero => exact hwf.start
    | succ i ih => exact (hwf.edges _ _ (hsel (q i) i ih).1).1
  exact ⟨q, fun i => sel (q i) i, rfl, fun i => ⟨(hsel _ i (hq i)).1, rfl, (hsel _ i (hq i)).2⟩⟩

/-- A complete deterministic automaton has a run on a word that misses
some acceptance set from some point on exactly when it rejects the word. -/
theorem dual_iff (A : GAut) (hwf : A.WF) (hc : A.Complete) (hd : Wdba.isDet A = true)
    (w : IWord) :
    (∃ q e, A.IsRun w q e ∧
      ∃ j, j < A.numSets ∧ ¬ InfinitelyOften (fun i => j ∈ (e i).marks ∨ j ∈ A.marksOf (q i))) ↔
    ¬ A.Accepts w := by
  constructor
  · rintro ⟨q, e, r, j, hj, hf⟩ ⟨q', e', r', acc⟩
    have hu := isDet_run_unique A hd w q q' e e' r r'
    apply hf
    have := acc j hj
    have hfun : (fun i => j ∈ (e i).marks ∨ j ∈ A.marksOf (q i)) =
        (fun i => j ∈ (e' i).marks ∨ j ∈ A.marksOf (q' i)) := by
      funext i; rw [(hu i).1, (hu i).2]
    rw [hfun]; exact this
  · intro hn
    obtain ⟨q, e, r⟩ := complete_run_exists A hwf hc w
    refine ⟨q, e, r, ?_⟩
    apply Classical.byContradiction
    intro hno
    apply hn
    refine ⟨q, e, r, fun j hj => ?_⟩
    apply Classical.byContradiction
    intro hf
    exact hno ⟨j, hj, hf⟩

end GAut

/-- The dual of a complete deterministic automaton accepts exactly the
words it rejects. -/
theorem dual_accepts (D : GAut) (hwf : D.WF) (hc : D.Complete) (hd : Wdba.isDet D = true)
    (w : IWord) : (⟨D, .genCoBuchi D.numSets⟩ : EAut).Accepts w ↔ ¬ D.Accepts w := by
  simp only [EAut.Accepts, AccCond.holds_genCoBuchi, GAut.Visits]
  exact GAut.dual_iff D hwf hc hd w

/-- In a complete deterministic automaton, any statement about whether
the run satisfies the condition holds for some run exactly when it holds
of acceptance. -/
theorem det_exists_iff (E : EAut) (hwf : E.aut.WF) (hc : E.aut.Complete)
    (hd : Wdba.isDet E.aut = true) (w : IWord) (F : Prop → Prop) :
    (∃ q e, E.aut.IsRun w q e ∧ F (E.acc.Holds (E.aut.Visits q e))) ↔ F (E.Accepts w) := by
  obtain ⟨q0, e0, r0⟩ := GAut.complete_run_exists E.aut hwf hc w
  -- every run is the run `q0`, `e0`
  have same : ∀ q e, E.aut.IsRun w q e → E.aut.Visits q e = E.aut.Visits q0 e0 := by
    intro q e r
    have hu := GAut.isDet_run_unique E.aut hd w q q0 e e0 r r0
    funext j
    unfold GAut.Visits
    have : (fun i => j ∈ (e i).marks ∨ j ∈ E.aut.marksOf (q i)) =
        (fun i => j ∈ (e0 i).marks ∨ j ∈ E.aut.marksOf (q0 i)) := by
      funext i; rw [(hu i).1, (hu i).2]
    rw [this]
  have hacc : E.Accepts w = E.acc.Holds (E.aut.Visits q0 e0) := by
    apply propext
    constructor
    · rintro ⟨q, e, r, h⟩; rw [same q e r] at h; exact h
    · intro h; exact ⟨q0, e0, r0, h⟩
  rw [hacc]
  constructor
  · rintro ⟨q, e, r, h⟩; rw [same q e r] at h; exact h
  · intro h; exact ⟨q0, e0, r0, h⟩

/-- The negated condition on a complete deterministic automaton accepts
the complement. -/
theorem neg_accepts (E : EAut) (hwf : E.aut.WF) (hc : E.aut.Complete)
    (hd : Wdba.isDet E.aut = true) (w : IWord) :
    (⟨E.aut, E.acc.neg⟩ : EAut).Accepts w ↔ ¬ E.Accepts w := by
  have := det_exists_iff E hwf hc hd w Not
  simp only [EAut.Accepts, AccCond.holds_neg] at this ⊢
  exact this

/-! ## Exploration with any condition -/

namespace SAut

variable {σ : Type}

/-- Set `j` is visited infinitely often by a run of a symbolic automaton. -/
def Visits (A : SAut σ) (s : Nat → σ) (e : Nat → σ × Bdd × List Nat) (j : Nat) : Prop :=
  InfinitelyOften (fun i => j ∈ (e i).2.2 ∨ j ∈ A.smarks (s i))

end SAut

private theorem dite_pos' {p : Prop} [Decidable p] {α : Sort _} {a : p → α} {b : ¬ p → α}
    (h : p) : (if h : p then a h else b h) = a h := by simp [h]

/-- Exploration keeps the runs and the sets they visit. -/
theorem explore_runs {σ : Type} (A : SAut σ) (sts : Array σ) (G : GAut) (hf : ExploreFacts A sts G)
    (P : (Nat → Prop) → Prop) (w : IWord) :
    (∃ q e, G.IsRun w q e ∧ P (G.Visits q e)) ↔ (∃ s e, A.IsRun w s e ∧ P (A.Visits s e)) := by
  classical
  constructor
  · rintro ⟨q, e, ⟨hq0, hrun⟩, hacc⟩
    have hstate : ∀ i, ∃ s, sts[q i]? = some s := by
      intro i
      induction i with
      | zero => exact ⟨A.init, by rw [hq0, hf.start]; exact hf.init⟩
      | succ i ih =>
          obtain ⟨s, hs⟩ := ih
          obtain ⟨he, hd, _⟩ := hrun i
          obtain ⟨x, _, hr⟩ := (hf.edges _ s hs).2 _ he
          exact ⟨x.1, hd ▸ hr.2.2⟩
    let S : Nat → σ := fun i => Classical.choose (hstate i)
    have hS : ∀ i, sts[q i]? = some (S i) := fun i => Classical.choose_spec (hstate i)
    let E : Nat → σ × Bdd × List Nat := fun i => (S (i + 1), (e i).label, (e i).marks)
    refine ⟨S, E, ⟨?_, fun i => ⟨?_, rfl, (hrun i).2.2⟩⟩, ?_⟩
    · have := hS 0
      rw [hq0, hf.start, hf.init] at this
      exact (Option.some.inj this).symm
    · obtain ⟨he, hd, _⟩ := hrun i
      obtain ⟨x, hx, hl, hm, hdst⟩ := (hf.edges _ _ (hS i)).2 _ he
      rw [hd, hS (i + 1)] at hdst
      have hx1 := Option.some.inj hdst
      have : x = E i := by
        obtain ⟨x1, x2, x3⟩ := x
        simp only [E] at hl hm hx1 ⊢
        rw [hl, hm, hx1]
      exact this ▸ hx
    · have hv : A.Visits S E = G.Visits q e := by
        funext j
        unfold SAut.Visits GAut.Visits
        have : (fun i => j ∈ (E i).2.2 ∨ j ∈ A.smarks (S i)) =
            (fun i => j ∈ (e i).marks ∨ j ∈ G.marksOf (q i)) := by
          funext i; simp only [E, hf.marks _ _ (hS i)]
        rw [this]
      rw [hv]; exact hacc
  · rintro ⟨s, e, ⟨hs0, hrun⟩, hacc⟩
    have hstep : ∀ (q i : Nat), sts[q]? = some (s i) →
        ∃ ed, ed ∈ G.out q ∧ Rel sts (e i) ed := by
      intro q i hq
      exact (hf.edges q (s i) hq).1 (e i) (hrun i).1
    let nxt : Nat → Nat → IEdge := fun i q =>
      if h : sts[q]? = some (s i) then Classical.choose (hstep q i h) else default
    let Q : Nat → Nat := fun n => Nat.rec 0 (fun i q => (nxt i q).dst) n
    have hQ : ∀ i, sts[Q i]? = some (s i) := by
      intro i
      induction i with
      | zero => show sts[0]? = some (s 0); rw [hs0]; exact hf.init
      | succ i ih =>
          show sts[(nxt i (Q i)).dst]? = some (s (i + 1))
          have hspec := Classical.choose_spec (hstep (Q i) i ih)
          simp only [nxt]
          rw [dite_pos' ih, hspec.2.2.2, (hrun i).2.1]
    have hE : ∀ i, nxt i (Q i) ∈ G.out (Q i) ∧ Rel sts (e i) (nxt i (Q i)) := by
      intro i
      have hspec := Classical.choose_spec (hstep (Q i) i (hQ i))
      simp only [nxt]
      rw [dite_pos' (hQ i)]
      exact hspec
    refine ⟨Q, fun i => nxt i (Q i), ⟨hf.start.symm ▸ rfl, fun i => ⟨(hE i).1, rfl, ?_⟩⟩, ?_⟩
    · rw [(hE i).2.1]; exact (hrun i).2.2
    · have hv : G.Visits Q (fun i => nxt i (Q i)) = A.Visits s e := by
        funext j
        unfold SAut.Visits GAut.Visits
        have : (fun i => j ∈ (nxt i (Q i)).marks ∨ j ∈ G.marksOf (Q i)) =
            (fun i => j ∈ (e i).2.2 ∨ j ∈ A.smarks (s i)) := by
          funext i; rw [(hE i).2.2.1, hf.marks _ _ (hQ i)]
        rw [this]
      rw [hv]; exact hacc

/-! ## Products -/

namespace Generic

/-- The meaning of a connective. -/
def Op.Eval : Op → Prop → Prop → Prop
  | .and, a, b => a ∧ b
  | .or, a, b => a ∨ b
  | .xor, a, b => (a ∧ ¬ b) ∨ (¬ a ∧ b)
  | .equiv, a, b => (a ∧ b) ∨ (¬ a ∧ ¬ b)
  | .implies, a, b => ¬ a ∨ b

theorem holds_combine (op : Op) (n : Nat) (a b : AccCond) (P : Nat → Prop) :
    (combine op n a b).Holds P ↔ op.Eval (a.Holds P) ((b.shift n).Holds P) := by
  cases op <;>
    simp only [combine, Op.Eval, AccCond.holds_mkAnd, AccCond.holds_mkOr, AccCond.holds_neg]

theorem sets_combine (op : Op) (n : Nat) (a b : AccCond) (i : Nat)
    (h : i ∈ (combine op n a b).sets) : i ∈ a.sets ∨ i ∈ (b.shift n).sets := by
  have mA := AccCond.sets_mkAnd
  have mO := AccCond.sets_mkOr
  have nN := AccCond.sets_neg
  cases op <;> simp only [combine] at h
  · exact mA _ _ i h
  · exact mO _ _ i h
  · rcases mO _ _ i h with h | h <;> rcases mA _ _ i h with h | h <;> simp_all
  · rcases mO _ _ i h with h | h <;> rcases mA _ _ i h with h | h <;> simp_all
  · rcases mO _ _ i h with h | h
    · rw [nN] at h; exact Or.inl h
    · exact Or.inr h

theorem mem_prod_succ (A B : GAut) (s : Nat × Nat) (x : (Nat × Nat) × Bdd × List Nat) :
    x ∈ (prodSAut A B).succ s ↔ ∃ ea, ea ∈ A.out s.1 ∧ ∃ eb, eb ∈ B.out s.2 ∧
      ea.label.and eb.label ≠ .ff ∧
      x = ((ea.dst, eb.dst), ea.label.and eb.label, ea.marks ++ eb.marks.map (· + A.numSets)) := by
  simp only [prodSAut, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨ea, hea, eb, heb, h⟩
    split at h
    · cases h
    · rename_i hl; cases h; exact ⟨ea, hea, eb, heb, hl, rfl⟩
  · rintro ⟨ea, hea, eb, heb, hl, rfl⟩
    exact ⟨ea, hea, eb, heb, by simp [hl]⟩

theorem mem_shift_iff {n j : Nat} {ms : List Nat} : j ∈ ms.map (· + n) ↔ n ≤ j ∧ j - n ∈ ms := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨by omega, by simpa using ha⟩
  · rintro ⟨h1, h2⟩; exact ⟨j - n, h2, by omega⟩

/-- The sets the product visits: those of the left run below `n`, those
of the right run shifted by `n` above. -/
def pairVisits (n : Nat) (va vb : Nat → Prop) (j : Nat) : Prop :=
  if j < n then va j else vb (j - n)

theorem io_congr {p q : Nat → Prop} (h : ∀ i, p i ↔ q i) :
    InfinitelyOften p ↔ InfinitelyOften q := by
  unfold InfinitelyOften
  exact forall_congr' fun n => exists_congr fun m => and_congr Iff.rfl (h m)

/-- The runs of the product are the pairs of runs. -/
theorem prod_runs (A B : GAut) (hA : A.WF) (w : IWord) (P : (Nat → Prop) → Prop) :
    (∃ s e, (prodSAut A B).IsRun w s e ∧ P ((prodSAut A B).Visits s e)) ↔
      ∃ qa ea qb eb, A.IsRun w qa ea ∧ B.IsRun w qb eb ∧
        P (pairVisits A.numSets (A.Visits qa ea) (B.Visits qb eb)) := by
  classical
  have vis : ∀ (qa qb : Nat → Nat) (ea eb : Nat → IEdge), (∀ i, ea i ∈ A.out (qa i)) →
      ∀ e : Nat → (Nat × Nat) × Bdd × List Nat,
      (∀ i, (e i).2.2 = (ea i).marks ++ (eb i).marks.map (· + A.numSets)) →
      (prodSAut A B).Visits (fun i => (qa i, qb i)) e =
        pairVisits A.numSets (A.Visits qa ea) (B.Visits qb eb) := by
    intro qa qb ea eb hea e he
    funext j
    apply propext
    unfold SAut.Visits pairVisits GAut.Visits
    split
    · rename_i hj
      apply io_congr; intro i
      simp only [he i, prodSAut, List.mem_append, mem_shift_iff]
      constructor
      · rintro ((h | ⟨h, _⟩) | (h | ⟨h, _⟩))
        · exact Or.inl h
        · omega
        · exact Or.inr h
        · omega
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
    · rename_i hj
      have hlt : ∀ i, j ∉ (ea i).marks := fun i h => hj (Split.marks_lt_of_wf hA (hea i) h)
      have hlt2 : ∀ i, j ∉ A.marksOf (qa i) := fun i h => hj (hA.smarks _ _ h)
      apply io_congr; intro i
      simp only [he i, prodSAut, List.mem_append, mem_shift_iff]
      constructor
      · rintro ((h | ⟨_, h⟩) | (h | ⟨_, h⟩))
        · exact absurd h (hlt i)
        · exact Or.inl h
        · exact absurd h (hlt2 i)
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Or.inr ⟨by omega, h⟩)
        · exact Or.inr (Or.inr ⟨by omega, h⟩)
  constructor
  · rintro ⟨s, e, ⟨hs0, hrun⟩, hacc⟩
    have hex : ∀ i, ∃ ea, ea ∈ A.out (s i).1 ∧ ∃ eb, eb ∈ B.out (s i).2 ∧
        ea.label.and eb.label ≠ .ff ∧
        e i = ((ea.dst, eb.dst), ea.label.and eb.label,
          ea.marks ++ eb.marks.map (· + A.numSets)) :=
      fun i => (mem_prod_succ A B (s i) (e i)).mp (hrun i).1
    let ea : Nat → IEdge := fun i => Classical.choose (hex i)
    have hea : ∀ i, ea i ∈ A.out (s i).1 ∧ ∃ eb, eb ∈ B.out (s i).2 ∧
        (ea i).label.and eb.label ≠ .ff ∧
        e i = (((ea i).dst, eb.dst), (ea i).label.and eb.label,
          (ea i).marks ++ eb.marks.map (· + A.numSets)) := fun i => Classical.choose_spec (hex i)
    let eb : Nat → IEdge := fun i => Classical.choose (hea i).2
    have heb : ∀ i, eb i ∈ B.out (s i).2 ∧ (ea i).label.and (eb i).label ≠ .ff ∧
        e i = (((ea i).dst, (eb i).dst), (ea i).label.and (eb i).label,
          (ea i).marks ++ (eb i).marks.map (· + A.numSets)) :=
      fun i => Classical.choose_spec (hea i).2
    have hdst : ∀ i, ((ea i).dst, (eb i).dst) = s (i + 1) := by
      intro i; have := (hrun i).2.1; rw [(heb i).2.2] at this; exact this
    have hlab : ∀ i, (ea i).label.eval (w i) = true ∧ (eb i).label.eval (w i) = true := by
      intro i
      have := (hrun i).2.2
      rw [(heb i).2.2] at this
      simp only [Bdd.eval_and, Bool.and_eq_true] at this
      exact this
    refine ⟨fun i => (s i).1, ea, fun i => (s i).2, eb,
      ⟨show (s 0).1 = A.start by rw [hs0]; rfl,
        fun i => ⟨(hea i).1, show (ea i).dst = (s (i + 1)).1 by rw [← hdst i], (hlab i).1⟩⟩,
      ⟨show (s 0).2 = B.start by rw [hs0]; rfl,
        fun i => ⟨(heb i).1, show (eb i).dst = (s (i + 1)).2 by rw [← hdst i], (hlab i).2⟩⟩, ?_⟩
    rw [← vis _ _ ea eb (fun i => (hea i).1) e (fun i => by rw [(heb i).2.2])]
    exact hacc
  · rintro ⟨qa, ea, qb, eb, ⟨ha0, hra⟩, ⟨hb0, hrb⟩, hacc⟩
    let e : Nat → (Nat × Nat) × Bdd × List Nat := fun i =>
      (((ea i).dst, (eb i).dst), (ea i).label.and (eb i).label,
        (ea i).marks ++ (eb i).marks.map (· + A.numSets))
    refine ⟨fun i => (qa i, qb i), e,
      ⟨show (qa 0, qb 0) = (A.start, B.start) by rw [ha0, hb0], fun i => ⟨?_, ?_, ?_⟩⟩, ?_⟩
    · refine (mem_prod_succ A B _ _).mpr ⟨ea i, (hra i).1, eb i, (hrb i).1, fun hff => ?_, rfl⟩
      have h1 := (hra i).2.2
      have h2 := (hrb i).2.2
      have : ((ea i).label.and (eb i).label).eval (w i) = true := by
        rw [Bdd.eval_and, h1, h2]; rfl
      rw [hff] at this; cases this
    · show ((ea i).dst, (eb i).dst) = (qa (i + 1), qb (i + 1))
      rw [(hra i).2.1, (hrb i).2.1]
    · show ((ea i).label.and (eb i).label).eval (w i) = true
      rw [Bdd.eval_and, (hra i).2.2, (hrb i).2.2]; rfl
    · rw [vis qa qb ea eb (fun i => (hra i).1) e (fun _ => rfl)]
      exact hacc

/-- What `product` gives: a well-formed automaton whose runs are the
pairs of runs. -/
theorem product_spec (A B : GAut) (limit : Nat) (P : GAut) (hA : A.WF) (hB : B.WF)
    (h : product A B limit = .ok P) :
    P.WF ∧ P.numSets = A.numSets + B.numSets ∧ P.stateBased = A.stateBased ∧
      ∀ (Q : (Nat → Prop) → Prop) (w : IWord),
        (∃ q e, P.IsRun w q e ∧ Q (P.Visits q e)) ↔
          ∃ qa ea qb eb, A.IsRun w qa ea ∧ B.IsRun w qb eb ∧
            Q (pairVisits A.numSets (A.Visits qa ea) (B.Visits qb eb)) := by
  unfold product at h
  split at h
  · rename_i hsb
    have hsb' : A.stateBased = B.stateBased := beq_iff_eq.mp hsb
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hr
      obtain ⟨sts, P'⟩ := r
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hf, hsbP⟩ := explore_facts _ _ _ _ _ hr
      refine ⟨?_, hf.numSets, hsbP, fun Q w => (explore_runs _ _ _ hf Q w).trans (prod_runs A B hA w Q)⟩
      refine explore_wf _ _ _ _ _ hr ?_ ?_ ?_ ?_
      · intro s x hx m hm
        obtain ⟨ea, hea, eb, heb, -, rfl⟩ := (mem_prod_succ A B s x).mp hx
        simp only [prodSAut, List.mem_append, List.mem_map] at hm ⊢
        rcases hm with hm | ⟨a, ha, rfl⟩
        · have := Split.marks_lt_of_wf hA hea hm; omega
        · have := Split.marks_lt_of_wf hB heb ha; omega
      · intro s m hm
        simp only [prodSAut, List.mem_append, List.mem_map] at hm ⊢
        rcases hm with hm | ⟨a, ha, rfl⟩
        · have := hA.smarks _ _ hm; omega
        · have := hB.smarks _ _ ha; omega
      · intro hs s x hx
        obtain ⟨ea, hea, eb, heb, -, rfl⟩ := (mem_prod_succ A B s x).mp hx
        simp only [(hA.edges _ _ hea).2.2 hs, (hB.edges _ _ heb).2.2 (hsb' ▸ hs), List.map_nil,
          List.append_nil]
      · intro hs s
        simp only [prodSAut, hA.trans hs, hB.trans (hsb' ▸ hs), List.map_nil, List.append_nil]
  · cases h

/-- The condition of the product holds of a pair of runs exactly when the
connective holds of the conditions of the two runs. -/
theorem holds_pair (op : Op) (A B : EAut)
    (hsa : ∀ i, i ∈ A.acc.sets → i < A.aut.numSets) (va vb : Nat → Prop) :
    (combine op A.aut.numSets A.acc B.acc).Holds (pairVisits A.aut.numSets va vb) ↔
      op.Eval (A.acc.Holds va) (B.acc.Holds vb) := by
  rw [holds_combine]
  have h1 : A.acc.Holds (pairVisits A.aut.numSets va vb) ↔ A.acc.Holds va :=
    AccCond.holds_congr _ _ _ fun i hi => by simp [pairVisits, hsa i hi]
  have h2 : (B.acc.shift A.aut.numSets).Holds (pairVisits A.aut.numSets va vb) ↔
      B.acc.Holds vb := by
    rw [AccCond.holds_shift]
    exact AccCond.holds_congr _ _ _ fun i _ => by
      have hn : ¬ (i + A.aut.numSets < A.aut.numSets) := by omega
      simp only [pairVisits, Nat.add_sub_cancel, hn, ite_false]
  cases op <;> simp only [Op.Eval, h1, h2]

/-- The language of the product with the combined condition, for the
connectives whose requirements (`needs`) the automata meet. -/
theorem product_lang (op : Op) (A B : EAut) (P : GAut) (limit : Nat) (w : IWord)
    (hA : A.Ok true false ∨ (op = .and ∧ A.aut.WF)) (hB : B.Ok true false ∨ (op = .and ∧ B.aut.WF))
    (hsa : ∀ i, i ∈ A.acc.sets → i < A.aut.numSets)
    (hda : (needs op).2.1 = true → Wdba.isDet A.aut = true)
    (hdb : (needs op).2.2 = true → Wdba.isDet B.aut = true)
    (h : product A.aut B.aut limit = .ok P) :
    (⟨P, combine op A.aut.numSets A.acc B.acc⟩ : EAut).Accepts w ↔
      op.Eval (A.Accepts w) (B.Accepts w) := by
  have wfA : A.aut.WF := by rcases hA with h | h; exact h.wf; exact h.2
  have wfB : B.aut.WF := by rcases hB with h | h; exact h.wf; exact h.2
  obtain ⟨-, -, -, runs⟩ := product_spec A.aut B.aut limit P wfA wfB h
  show (∃ q e, P.IsRun w q e ∧ (combine op A.aut.numSets A.acc B.acc).Holds (P.Visits q e)) ↔ _
  rw [runs (fun v => (combine op A.aut.numSets A.acc B.acc).Holds v) w]
  simp only [holds_pair op A B hsa]
  -- complete automata have runs
  have cA : op ≠ .and → A.aut.Complete := fun hne => by
    rcases hA with h | h; exact h.complete rfl; exact absurd h.1 hne
  have cB : op ≠ .and → B.aut.Complete := fun hne => by
    rcases hB with h | h; exact h.complete rfl; exact absurd h.1 hne
  cases op with
  | and =>
      simp only [Op.Eval, EAut.Accepts]
      constructor
      · rintro ⟨qa, ea, qb, eb, ra, rb, ha, hb⟩; exact ⟨⟨qa, ea, ra, ha⟩, ⟨qb, eb, rb, hb⟩⟩
      · rintro ⟨⟨qa, ea, ra, ha⟩, ⟨qb, eb, rb, hb⟩⟩; exact ⟨qa, ea, qb, eb, ra, rb, ha, hb⟩
  | or =>
      simp only [Op.Eval, EAut.Accepts]
      obtain ⟨qa0, ea0, ra0⟩ := GAut.complete_run_exists A.aut wfA (cA (by decide)) w
      obtain ⟨qb0, eb0, rb0⟩ := GAut.complete_run_exists B.aut wfB (cB (by decide)) w
      constructor
      · rintro ⟨qa, ea, qb, eb, ra, rb, ha | hb⟩
        · exact Or.inl ⟨qa, ea, ra, ha⟩
        · exact Or.inr ⟨qb, eb, rb, hb⟩
      · rintro (⟨qa, ea, ra, ha⟩ | ⟨qb, eb, rb, hb⟩)
        · exact ⟨qa, ea, qb0, eb0, ra, rb0, Or.inl ha⟩
        · exact ⟨qa0, ea0, qb, eb, ra0, rb, Or.inr hb⟩
  | implies =>
      simp only [Op.Eval]
      obtain ⟨qb0, eb0, rb0⟩ := GAut.complete_run_exists B.aut wfB (cB (by decide)) w
      have dA := det_exists_iff A wfA (cA (by decide)) (hda rfl) w
        (fun a => ∃ qb eb, B.aut.IsRun w qb eb ∧ (¬ a ∨ B.acc.Holds (B.aut.Visits qb eb)))
      have key : (∃ qa ea qb eb, A.aut.IsRun w qa ea ∧ B.aut.IsRun w qb eb ∧
          (¬ A.acc.Holds (A.aut.Visits qa ea) ∨ B.acc.Holds (B.aut.Visits qb eb))) ↔
          ∃ qb eb, B.aut.IsRun w qb eb ∧ (¬ A.Accepts w ∨ B.acc.Holds (B.aut.Visits qb eb)) := by
        rw [← dA]
        constructor
        · rintro ⟨qa, ea, qb, eb, ra, rb, h⟩; exact ⟨qa, ea, ra, qb, eb, rb, h⟩
        · rintro ⟨qa, ea, ra, qb, eb, rb, h⟩; exact ⟨qa, ea, qb, eb, ra, rb, h⟩
      rw [key]
      constructor
      · rintro ⟨qb, eb, rb, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨qb, eb, rb, h⟩
      · rintro (h | ⟨qb, eb, rb, h⟩)
        · exact ⟨qb0, eb0, rb0, Or.inl h⟩
        · exact ⟨qb, eb, rb, Or.inr h⟩
  | xor | equiv =>
      have dA := fun F => det_exists_iff A wfA (cA (by decide)) (hda rfl) w F
      have dB := fun F => det_exists_iff B wfB (cB (by decide)) (hdb rfl) w F
      constructor
      · rintro ⟨qa, ea, qb, eb, ra, rb, h⟩
        have hb := (dB (fun b => Op.Eval _ (A.acc.Holds (A.aut.Visits qa ea)) b)).mp
          ⟨qb, eb, rb, h⟩
        exact (dA (fun a => Op.Eval _ a (B.Accepts w))).mp ⟨qa, ea, ra, hb⟩
      · intro h
        obtain ⟨qa, ea, ra, ha⟩ := (dA (fun a => Op.Eval _ a (B.Accepts w))).mpr h
        obtain ⟨qb, eb, rb, hb⟩ :=
          (dB (fun b => Op.Eval _ (A.acc.Holds (A.aut.Visits qa ea)) b)).mpr ha
        exact ⟨qa, ea, qb, eb, ra, rb, hb⟩

/-- The product of complete automata is complete when the check says so. -/
theorem complete_of_check (A : GAut) (h : A.edges.all (fun es => missing es = .ff) = true) :
    A.Complete := by
  intro q hq v
  rw [Array.all_eq_true] at h
  have := h q hq
  have hout : A.out q = A.edges[q] := by
    simp [GAut.out, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hq]
  rw [hout]
  exact enabled_of_missing_ff v _ (by simpa using this)

end Generic

end Ltl2tgba
