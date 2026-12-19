/-
Module: Proofs — exploration

`explore_correct`: the explicit automaton produced by `explore` has the
language of the symbolic automaton, and its states correspond to symbolic
states (`ExploreFacts`), which is what the later proofs use about its
shape.

The loop invariant: the hash index maps a symbolic state only to the
position of that state in the state array, positions never change once
filled, and the numbered edges of every processed state are, in both
directions, the symbolic edges with destinations replaced by positions.
-/

import Std.Data.HashMap.Lemmas
import Ltl2tgba.Proof.Semantics

namespace Ltl2tgba

variable {σ : Type}

/-- The index only maps states to their position. -/
def IdxOk [BEq σ] [Hashable σ] (sts : Array σ) (idx : Std.HashMap σ Nat) : Prop :=
  ∀ (s : σ) (n : Nat), idx[s]? = some n → sts[n]? = some s

/-- `b` extends `a`. -/
def Ext (a b : Array σ) : Prop := ∀ (n : Nat) (x : σ), a[n]? = some x → b[n]? = some x

/-- A numbered edge `e` stands for the symbolic edge `x`. -/
def Rel (sts : Array σ) (x : σ × Bdd × List Nat) (e : IEdge) : Prop :=
  e.label = x.2.1 ∧ e.marks = x.2.2 ∧ sts[e.dst]? = some x.1

/-- The numbered edges `es` are exactly the symbolic edges `cs`. -/
def Corr (sts : Array σ) (cs : List (σ × Bdd × List Nat)) (es : List IEdge) : Prop :=
  (∀ x, x ∈ cs → ∃ e, e ∈ es ∧ Rel sts x e) ∧ (∀ e, e ∈ es → ∃ x, x ∈ cs ∧ Rel sts x e)

theorem ext_refl (a : Array σ) : Ext a a := fun _ _ h => h

theorem ext_trans {a b c : Array σ} (h1 : Ext a b) (h2 : Ext b c) : Ext a c :=
  fun n x h => h2 n x (h1 n x h)

theorem ext_push (a : Array σ) (x : σ) : Ext a (a.push x) := by
  intro n y h
  rw [Array.getElem?_push]
  have : n < a.size := (Array.getElem?_eq_some_iff.mp h).1
  simp only [Nat.ne_of_lt this, ite_false, h]

theorem ext_size {a b : Array σ} (h : Ext a b) : a.size ≤ b.size := by
  rcases Nat.eq_zero_or_pos a.size with h0 | hpos
  · omega
  · have : a[a.size - 1]? = some a[a.size - 1] := Array.getElem?_eq_getElem (by omega)
    have := (Array.getElem?_eq_some_iff.mp (h _ _ this)).1
    omega

theorem rel_mono {a b : Array σ} (h : Ext a b) {x : σ × Bdd × List Nat} {e : IEdge}
    (hr : Rel a x e) : Rel b x e :=
  ⟨hr.1, hr.2.1, h _ _ hr.2.2⟩

theorem corr_mono {a b : Array σ} (h : Ext a b) {cs : List (σ × Bdd × List Nat)}
    {es : List IEdge} (hc : Corr a cs es) : Corr b cs es := by
  refine ⟨fun x hx => ?_, fun e he => ?_⟩
  · obtain ⟨e, he, hr⟩ := hc.1 x hx; exact ⟨e, he, rel_mono h hr⟩
  · obtain ⟨x, hx, hr⟩ := hc.2 e he; exact ⟨x, hx, rel_mono h hr⟩

theorem numberEdges_spec [BEq σ] [LawfulBEq σ] [Hashable σ] :
    ∀ (cs : List (σ × Bdd × List Nat)) (sts : Array σ) (idx : Std.HashMap σ Nat),
      IdxOk sts idx →
      IdxOk (numberEdges cs sts idx).1 (numberEdges cs sts idx).2.1 ∧
      Ext sts (numberEdges cs sts idx).1 ∧
      Corr (numberEdges cs sts idx).1 cs (numberEdges cs sts idx).2.2
  | [], sts, idx, hok => by
      simp only [numberEdges]
      exact ⟨hok, ext_refl _, fun _ h => absurd h List.not_mem_nil,
        fun _ h => absurd h List.not_mem_nil⟩
  | (s, lab, m) :: rest, sts, idx, hok => by
      unfold numberEdges
      split
      · rename_i n hn
        obtain ⟨h1, h2, h3⟩ := numberEdges_spec rest sts idx hok
        refine ⟨h1, h2, fun x hx => ?_, fun e he => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨⟨n, lab, m⟩, List.mem_cons_self .., rfl, rfl, h2 _ _ (hok s n hn)⟩
          · obtain ⟨e, he, hr⟩ := h3.1 x hx
            exact ⟨e, List.mem_cons_of_mem _ he, hr⟩
        · rcases List.mem_cons.mp he with rfl | he
          · exact ⟨(s, lab, m), List.mem_cons_self .., rfl, rfl, h2 _ _ (hok s n hn)⟩
          · obtain ⟨x, hx, hr⟩ := h3.2 e he
            exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩
      · rename_i hn
        have hok' : IdxOk (sts.push s) (idx.insert s sts.size) := by
          intro t n ht
          rw [Std.HashMap.getElem?_insert] at ht
          split at ht
          · rename_i hst
            cases ht
            rw [beq_iff_eq] at hst
            subst hst
            simp
          · exact ext_push sts s n t (hok t n ht)
        obtain ⟨h1, h2, h3⟩ := numberEdges_spec rest (sts.push s) (idx.insert s sts.size) hok'
        have hnew : (numberEdges rest (sts.push s) (idx.insert s sts.size)).1[sts.size]? =
            some s := h2 _ _ (by simp)
        refine ⟨h1, ext_trans (ext_push sts s) h2, fun x hx => ?_, fun e he => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨⟨sts.size, lab, m⟩, List.mem_cons_self .., rfl, rfl, hnew⟩
          · obtain ⟨e, he, hr⟩ := h3.1 x hx
            exact ⟨e, List.mem_cons_of_mem _ he, hr⟩
        · rcases List.mem_cons.mp he with rfl | he
          · exact ⟨(s, lab, m), List.mem_cons_self .., rfl, rfl, hnew⟩
          · obtain ⟨x, hx, hr⟩ := h3.2 e he
            exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

/-- The invariant of `exploreLoop`. -/
def LoopInv (A : SAut σ) (sts : Array σ) (out : Array (List IEdge)) : Prop :=
  out.size ≤ sts.size ∧
    ∀ (q : Nat) (es : List IEdge), out[q]? = some es → ∃ s, sts[q]? = some s ∧ Corr sts (A.succ s) es

theorem exploreLoop_spec [BEq σ] [LawfulBEq σ] [Hashable σ] (A : SAut σ) :
    ∀ (fuel : Nat) (sts : Array σ) (idx : Std.HashMap σ Nat) (out : Array (List IEdge))
      (sts' : Array σ) (out' : Array (List IEdge)),
      IdxOk sts idx → LoopInv A sts out →
      exploreLoop A fuel sts idx out = .ok (sts', out') →
      Ext sts sts' ∧ out'.size = sts'.size ∧ LoopInv A sts' out'
  | 0, _, _, _, _, _, _, _, h => by simp [exploreLoop] at h
  | fuel + 1, sts, idx, out, sts', out', hok, hinv, h => by
      unfold exploreLoop at h
      split at h
      · rename_i hlt
        obtain ⟨h1, h2, h3⟩ := numberEdges_spec (A.succ sts[out.size]) sts idx hok
        have hinv' : LoopInv A (numberEdges (A.succ sts[out.size]) sts idx).1
            (out.push (numberEdges (A.succ sts[out.size]) sts idx).2.2) := by
          refine ⟨?_, fun q es hq => ?_⟩
          · rw [Array.size_push]; have := ext_size h2; omega
          · rw [Array.getElem?_push] at hq
            split at hq
            · rename_i hqe
              cases hq
              subst hqe
              exact ⟨sts[out.size], h2 _ _ (Array.getElem?_eq_getElem hlt), h3⟩
            · obtain ⟨s, hs, hc⟩ := hinv.2 q es hq
              exact ⟨s, h2 _ _ hs, corr_mono h2 hc⟩
        obtain ⟨e1, e2, e3⟩ := exploreLoop_spec A fuel _ _ _ sts' out' h1 hinv' h
        exact ⟨ext_trans h2 e1, e2, e3⟩
      · rename_i hge
        cases h
        exact ⟨ext_refl _, by have := hinv.1; omega, hinv⟩

/-- What `explore` guarantees about its result. -/
structure ExploreFacts (A : SAut σ) (sts : Array σ) (G : GAut) : Prop where
  start : G.start = 0
  init : sts[0]? = some A.init
  size : G.edges.size = sts.size
  marksSize : G.stateMarks.size = sts.size
  numSets : G.numSets = A.numSets
  marks : ∀ (q : Nat) (s : σ), sts[q]? = some s → G.marksOf q = A.smarks s
  edges : ∀ (q : Nat) (s : σ), sts[q]? = some s → Corr sts (A.succ s) (G.out q)

theorem explore_facts [BEq σ] [LawfulBEq σ] [Hashable σ] (A : SAut σ) (limit : Nat) (sb : Bool) (sts : Array σ) (G : GAut)
    (h : explore A limit sb = .ok (sts, G)) : ExploreFacts A sts G ∧ G.stateBased = sb := by
  unfold explore at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨sts0, out0⟩ := r
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hok : IdxOk #[A.init] ((∅ : Std.HashMap σ Nat).insert A.init 0) := by
      intro t n ht
      rw [Std.HashMap.getElem?_insert] at ht
      split at ht
      · rename_i hst; cases ht; rw [beq_iff_eq] at hst; subst hst; rfl
      · simp at ht
    have hinv : LoopInv A #[A.init] #[] := ⟨by simp, fun q es hq => by simp at hq⟩
    obtain ⟨hext, hsize, _, hcorr⟩ := exploreLoop_spec A limit _ _ _ _ _ hok hinv hr
    refine ⟨⟨rfl, hext 0 _ rfl, hsize, by simp, rfl, fun q s hs => ?_, fun q s hs => ?_⟩, rfl⟩
    · simp [GAut.marksOf, Array.getD_eq_getD_getElem?, Array.getElem?_map, hs]
    · have hq : q < out0.size := by
        rw [hsize]; exact (Array.getElem?_eq_some_iff.mp hs).1
      obtain ⟨s', hs', hc⟩ := hcorr q out0[q] (Array.getElem?_eq_getElem hq)
      rw [hs] at hs'; cases hs'
      simp only [GAut.out, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hq,
        Option.getD_some]
      exact hc

private theorem dite_pos' {p : Prop} [Decidable p] {α : Sort _} {a : p → α} {b : ¬ p → α}
    (h : p) : (if h : p then a h else b h) = a h := by simp [h]

/-- Exploration keeps the language. -/
theorem facts_accepts (A : SAut σ) (sts : Array σ) (G : GAut) (hf : ExploreFacts A sts G)
    (w : IWord) : G.Accepts w ↔ A.Accepts w := by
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
    · intro j hj n
      obtain ⟨m, hm, h⟩ := hacc j (hf.numSets ▸ hj) n
      refine ⟨m, hm, ?_⟩
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [← hf.marks _ _ (hS m)]; exact h)
  · rintro ⟨s, e, ⟨hs0, hrun⟩, hacc⟩
    -- follow the run in the explicit automaton, one numbered edge per symbolic edge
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
    · intro j hj n
      obtain ⟨m, hm, h⟩ := hacc j (hf.numSets ▸ hj) n
      refine ⟨m, hm, ?_⟩
      rcases h with h | h
      · exact Or.inl (by rw [(hE m).2.2.1]; exact h)
      · exact Or.inr (by rw [hf.marks _ _ (hQ m)]; exact h)

/-- `explore` keeps the language. -/
theorem explore_correct [BEq σ] [LawfulBEq σ] [Hashable σ] (A : SAut σ) (limit : Nat) (sb : Bool) (sts : Array σ) (G : GAut)
    (h : explore A limit sb = .ok (sts, G)) (w : IWord) : G.Accepts w ↔ A.Accepts w :=
  facts_accepts A sts G (explore_facts A limit sb sts G h).1 w

end Ltl2tgba
