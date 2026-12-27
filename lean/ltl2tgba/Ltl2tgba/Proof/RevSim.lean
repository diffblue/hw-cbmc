/-
Module: Proofs — certified merging by reverse simulation

`checkBwd_sound`: when `checkBwd B A R` holds, every word accepted by `B`
is accepted by `A`.  Fix an accepting run of `B`.  By induction on `n`,
every state of `A` that the certificate lists for the `n`-th state of the
run is the end of a path of `A` from its start state that reads the first
`n` letters and, at each step, carries at least the marks of the run of
`B` (a *dominating* path): the start state of `B` lists only the start
state of `A`, and an edge of `B` into a state is matched by an edge of `A`
into each listed state from a state listed for the source.  Every state of
`B` lists some state, so dominating paths of every length exist.  They
form a finitely branching tree, and König's lemma, proved here for this
tree, gives an infinite dominating run, which is accepting.

`revRed_spec` and `revIter_spec`: the reduction and its alternation with
direct simulation keep the language, well-formedness, the number of sets
and the kind of acceptance.
-/

import Ltl2tgba.Impl.RevSim
import Ltl2tgba.Proof.Cert
import Ltl2tgba.Proof.ValRed
import Ltl2tgba.Proof.Sim

namespace Ltl2tgba
namespace RevSim

theorem dom_spec {n : Nat} {mb ma : List Nat} (h : dom n mb ma = true) :
    ∀ j, j ∈ mb → j < n → j ∈ ma := by
  intro j hj hn
  have := List.all_eq_true.mp h j hj
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at this
  rcases this with h1 | h1
  · omega
  · exact h1

theorem eval_cover_inner (A : GAut) (q : Nat) (mb : List Nat) (p : Nat) (v : Nat → Bool) :
    ∀ (l : List IEdge) (acc : Bdd), (l.foldl (fun acc e =>
      if decide (e.dst = q) && dom A.numSets mb (e.marks ++ Cert.marksL A p) then
        Cert.bor acc e.label
      else acc) acc).eval v = true →
      acc.eval v = true ∨ ∃ e, e ∈ l ∧ e.dst = q ∧
        dom A.numSets mb (e.marks ++ A.marksOf p) = true ∧ e.label.eval v = true := by
  intro l
  induction l with
  | nil => intro acc h; exact Or.inl h
  | cons y ys ih =>
      intro acc h
      rw [List.foldl_cons] at h
      rcases ih _ h with h | ⟨e, he, h1, h2, h3⟩
      · split at h
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, Cert.marksL_eq] at hc
          rw [Cert.eval_bor, Bool.or_eq_true] at h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨y, List.mem_cons_self .., hc.1, hc.2, h⟩
        · exact Or.inl h
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h1, h2, h3⟩

theorem eval_cover (A : GAut) (q : Nat) (mb : List Nat) (v : Nat → Bool) :
    ∀ (ps : List Nat) (acc : Bdd), (ps.foldl (fun acc p =>
      (Cert.outL A p).foldl (fun acc e =>
        if decide (e.dst = q) && dom A.numSets mb (e.marks ++ Cert.marksL A p) then
          Cert.bor acc e.label
        else acc) acc) acc).eval v = true →
      acc.eval v = true ∨ ∃ p e, p ∈ ps ∧ e ∈ A.out p ∧ e.dst = q ∧
        dom A.numSets mb (e.marks ++ A.marksOf p) = true ∧ e.label.eval v = true := by
  intro ps
  induction ps with
  | nil => intro acc h; exact Or.inl h
  | cons p ps ih =>
      intro acc h
      rw [List.foldl_cons] at h
      rcases ih _ h with h | ⟨p', e, hp, he, h1, h2, h3⟩
      · rcases eval_cover_inner A q mb p v _ acc h with h | ⟨e, he, h1, h2, h3⟩
        · exact Or.inl h
        · rw [Cert.outL_eq] at he
          exact Or.inr ⟨p, e, List.mem_cons_self .., he, h1, h2, h3⟩
      · exact Or.inr ⟨p', e, List.mem_cons_of_mem _ hp, he, h1, h2, h3⟩

theorem cover_spec (A : GAut) (ps : List Nat) (q : Nat) (mb : List Nat) (v : Nat → Bool)
    (h : (cover A ps q mb).eval v = true) :
    ∃ p e, p ∈ ps ∧ e ∈ A.out p ∧ e.dst = q ∧
      dom A.numSets mb (e.marks ++ A.marksOf p) = true ∧ e.label.eval v = true := by
  rcases eval_cover A q mb v ps .ff h with h | h
  · simp [Bdd.eval] at h
  · exact h

theorem lt_of_mem_out {A : GAut} {q : Nat} {e : IEdge} (h : e ∈ A.out q) : q < A.numStates := by
  refine Classical.byContradiction fun hc => ?_
  have : A.out q = [] := by
    simp only [GAut.out, Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_eq_none (by unfold GAut.numStates at hc; omega)]
    rfl
  rw [this] at h
  exact List.not_mem_nil h

/-! ## Dominating paths -/

section Paths

variable (A : GAut) (w : IWord) (Mb : Nat → List Nat)

/-- `l` is a path of `A` from `q` reading the letters from position `i`,
whose step `k` carries every mark below `A.numSets` of `Mb (i + k)`. -/
def Good : Nat → Nat → List IEdge → Prop
  | _, _, [] => True
  | q, i, e :: l => e ∈ A.out q ∧ e.label.eval (w i) = true ∧
      (∀ j, j < A.numSets → j ∈ Mb i → j ∈ e.marks ++ A.marksOf q) ∧ Good e.dst (i + 1) l

/-- The end state of a path from `q`. -/
def endOf : Nat → List IEdge → Nat
  | q, [] => q
  | _, e :: l => endOf e.dst l

theorem good_snoc : ∀ (l : List IEdge) (q i : Nat) (e : IEdge), Good A w Mb q i l →
    e ∈ A.out (endOf q l) → e.label.eval (w (i + l.length)) = true →
    (∀ j, j < A.numSets → j ∈ Mb (i + l.length) → j ∈ e.marks ++ A.marksOf (endOf q l)) →
    Good A w Mb q i (l ++ [e]) ∧ endOf (e.dst) [] = endOf q (l ++ [e])
  | [], q, i, e, _, h1, h2, h3 => ⟨⟨h1, h2, h3, trivial⟩, rfl⟩
  | d :: l, q, i, e, h, h1, h2, h3 => by
      obtain ⟨g1, g2, g3, g4⟩ := h
      have e1 : i + (d :: l).length = i + 1 + l.length := by simp; omega
      rw [e1] at h2 h3
      obtain ⟨r1, r2⟩ := good_snoc l d.dst (i + 1) e g4 h1 h2 h3
      exact ⟨⟨g1, g2, g3, r1⟩, r2⟩

theorem good_take : ∀ (l : List IEdge) (q i k : Nat), Good A w Mb q i l →
    Good A w Mb q i (l.take k)
  | [], _, _, _, _ => by simp [Good]
  | _ :: _, _, _, 0, _ => by simp [Good]
  | e :: l, q, i, k + 1, h => ⟨h.1, h.2.1, h.2.2.1, good_take l e.dst (i + 1) k h.2.2.2⟩

/-- Dominating paths of every length leave `q` at position `i`. -/
def GoodExt (q i : Nat) : Prop := ∀ m, ∃ l, l.length = m ∧ Good A w Mb q i l

/-- König's lemma for the tree of dominating paths: an edge keeps the
property. -/
theorem ext_step (q i : Nat) (h : GoodExt A w Mb q i) :
    ∃ e, e ∈ A.out q ∧ e.label.eval (w i) = true ∧
      (∀ j, j < A.numSets → j ∈ Mb i → j ∈ e.marks ++ A.marksOf q) ∧
      GoodExt A w Mb e.dst (i + 1) := by
  refine Classical.byContradiction fun hc => ?_
  -- a common length beyond which no edge of `q` extends
  have bound : ∀ L : List IEdge, (∀ e, e ∈ L → e ∈ A.out q) →
      ∃ M, ∀ e, e ∈ L → e.label.eval (w i) = true →
        (∀ j, j < A.numSets → j ∈ Mb i → j ∈ e.marks ++ A.marksOf q) →
        ∀ l, l.length = M → ¬ Good A w Mb e.dst (i + 1) l := by
    intro L
    induction L with
    | nil => intro _; exact ⟨0, fun e he => absurd he List.not_mem_nil⟩
    | cons e L ih =>
        intro hL
        obtain ⟨M, hM⟩ := ih fun d hd => hL d (List.mem_cons_of_mem _ hd)
        by_cases hx : e.label.eval (w i) = true ∧
            (∀ j, j < A.numSets → j ∈ Mb i → j ∈ e.marks ++ A.marksOf q)
        · have hne : ¬ GoodExt A w Mb e.dst (i + 1) := fun hE =>
            hc ⟨e, hL e (List.mem_cons_self ..), hx.1, hx.2, hE⟩
          obtain ⟨m, hm⟩ : ∃ m, ∀ l, l.length = m → ¬ Good A w Mb e.dst (i + 1) l := by
            refine Classical.byContradiction fun hc' => hne fun m => ?_
            refine Classical.byContradiction fun hc'' => hc' ⟨m, fun l hl hg => hc'' ⟨l, hl, hg⟩⟩
          refine ⟨max M m, fun d hd h1 h2 l hl hg => ?_⟩
          rcases List.mem_cons.mp hd with rfl | hd
          · have := good_take A w Mb l d.dst (i + 1) m hg
            exact hm _ (by simp [hl]; omega) this
          · have := good_take A w Mb l d.dst (i + 1) M hg
            exact hM d hd h1 h2 _ (by simp [hl]; omega) this
        · refine ⟨M, fun d hd h1 h2 => ?_⟩
          rcases List.mem_cons.mp hd with rfl | hd
          · exact absurd ⟨h1, h2⟩ hx
          · exact hM d hd h1 h2
  obtain ⟨M, hM⟩ := bound (A.out q) fun _ h => h
  obtain ⟨l, hl, hg⟩ := h (M + 1)
  cases l with
  | nil => simp at hl
  | cons e l =>
      obtain ⟨g1, g2, g3, g4⟩ := hg
      exact hM e g1 g2 g3 l (by simp at hl; omega) g4

private theorem dite_pos' {p : Prop} [Decidable p] {α : Sort _} {a : p → α} {b : ¬ p → α}
    (h : p) : (if h : p then a h else b h) = a h := by simp [h]

/-- An infinite dominating run from the start state. -/
theorem run_of_ext (h : GoodExt A w Mb A.start 0) :
    ∃ q e, A.IsRun w q e ∧
      ∀ i j, j < A.numSets → j ∈ Mb i → j ∈ (e i).marks ++ A.marksOf (q i) := by
  classical
  have hstep : ∀ i q, GoodExt A w Mb q i → ∃ e : IEdge, e ∈ A.out q ∧ e.label.eval (w i) = true ∧
      (∀ j, j < A.numSets → j ∈ Mb i → j ∈ e.marks ++ A.marksOf q) ∧
      GoodExt A w Mb e.dst (i + 1) := fun i q hq => ext_step A w Mb q i hq
  let nxt : Nat → Nat → IEdge := fun i q =>
    if h : GoodExt A w Mb q i then Classical.choose (hstep i q h) else default
  let S : Nat → Nat := fun k => Nat.rec (motive := fun _ => Nat) A.start
    (fun i q => (nxt i q).dst) k
  have hS : ∀ i, GoodExt A w Mb (S i) i := by
    intro i
    induction i with
    | zero => exact h
    | succ i ih =>
        have hspec := Classical.choose_spec (hstep i (S i) ih)
        show GoodExt A w Mb (nxt i (S i)).dst (i + 1)
        simp only [nxt]; rw [dite_pos' ih]
        exact hspec.2.2.2
  have hE : ∀ i, nxt i (S i) ∈ A.out (S i) ∧ (nxt i (S i)).label.eval (w i) = true ∧
      (∀ j, j < A.numSets → j ∈ Mb i → j ∈ (nxt i (S i)).marks ++ A.marksOf (S i)) := by
    intro i
    have hspec := Classical.choose_spec (hstep i (S i) (hS i))
    simp only [nxt]; rw [dite_pos' (hS i)]
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
  exact ⟨S, fun i => nxt i (S i), ⟨rfl, fun i => ⟨(hE i).1, rfl, (hE i).2.1⟩⟩,
    fun i => (hE i).2.2⟩

end Paths

end RevSim

open RevSim in
/-- A checked reverse-simulation certificate proves language inclusion. -/
theorem checkBwd_sound (B A : GAut) (R : List (List Nat)) (h : checkBwd B A R = true) :
    ∀ w, B.Accepts w → A.Accepts w := by
  simp only [checkBwd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hs⟩, hC⟩ := h
  rintro w ⟨qb, eb, ⟨h0, hrun⟩, hacc⟩
  let Mb : Nat → List Nat := fun i => (eb i).marks ++ B.marksOf (qb i)
  have hok : ∀ i, stateOk B A R (qb i) = true := fun i =>
    List.all_eq_true.mp hC _ (List.mem_range.mpr (lt_of_mem_out (hrun i).1))
  -- every listed state ends a dominating path
  have hpre : ∀ n q, q ∈ get R (qb n) →
      ∃ l, l.length = n ∧ Good A w Mb A.start 0 l ∧ endOf A.start l = q := by
    intro n
    induction n with
    | zero =>
        intro q hq
        rw [h0] at hq
        have := List.all_eq_true.mp hs q hq
        simp only [decide_eq_true_eq] at this
        exact ⟨[], rfl, trivial, this.symm⟩
    | succ n ih =>
        intro q hq
        have hk := hok n
        simp only [stateOk, Bool.and_eq_true] at hk
        rw [← (hrun n).2.1] at hq
        have hf := List.all_eq_true.mp
          (List.all_eq_true.mp hk.2 (eb n) (by rw [Cert.outL_eq]; exact (hrun n).1)) q hq
        rw [Cert.marksL_eq] at hf
        have hc := Cert.implies_spec (w n) _ _ [] hf (Cert.consistent_nil _) (hrun n).2.2
        obtain ⟨p, e, hp, he, hd, hm, hl⟩ := cover_spec A _ q _ (w n) hc
        obtain ⟨l, hlen, hg, hlast⟩ := ih p hp
        have hd' : ∀ j, j < A.numSets → j ∈ Mb (0 + l.length) →
            j ∈ e.marks ++ A.marksOf (endOf A.start l) := by
          intro j hj hjm
          rw [hlast]
          rw [hlen, Nat.zero_add] at hjm
          exact dom_spec hm j hjm hj
        obtain ⟨g, hlast'⟩ := good_snoc A w Mb l A.start 0 e hg (hlast ▸ he)
          (by rw [hlen, Nat.zero_add]; exact hl) hd'
        exact ⟨l ++ [e], by simp [hlen], g, by rw [← hlast']; exact hd⟩
  have hext : GoodExt A w Mb A.start 0 := by
    intro m
    have hk := hok m
    simp only [stateOk, Bool.and_eq_true] at hk
    cases hq : get R (qb m) with
    | nil => rw [hq] at hk; simp at hk
    | cons q _ =>
        obtain ⟨l, hl, hg, _⟩ := hpre m q (by rw [hq]; exact List.mem_cons_self ..)
        exact ⟨l, hl, hg⟩
  obtain ⟨qa, ea, hra, hdom⟩ := run_of_ext A w Mb hext
  refine ⟨qa, ea, hra, fun j hj N => ?_⟩
  obtain ⟨m, hm, hb⟩ := hacc j (by rw [hn]; exact hj) N
  exact ⟨m, hm, List.mem_append.mp (hdom m j hj (List.mem_append.mpr hb))⟩

namespace RevSim

theorem implies_of_andNot {f g : Bdd} (h : f.andNot g = .ff) {v : Nat → Bool}
    (hf : f.eval v = true) : g.eval v = true := by
  have := congrArg (Bdd.eval v) h
  simp only [Bdd.eval_andNot, hf, Bool.true_and] at this
  simpa [Bdd.eval] using this

theorem memRow_spec (n : Nat) (p : Nat) :
    ∀ (l : List Nat) (a : Array Bool), (l.foldl (fun a p => a.set! p true) a).getD p false = true →
      p ∈ l ∨ a.getD p false = true
  | [], _, h => Or.inr h
  | x :: xs, a, h => by
      rw [List.foldl_cons] at h
      rcases memRow_spec n p xs _ h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · by_cases hx : x = p
        · exact Or.inl (hx ▸ List.mem_cons_self ..)
        · right
          simpa [Array.getD_eq_getD_getElem?, Array.set!, Array.getElem?_setIfInBounds, hx] using h

theorem mem_of_memRow {n p : Nat} {l : List Nat} (h : (memRow n l).getD p false = true) : p ∈ l := by
  rcases memRow_spec n p l _ h with h | h
  · exact h
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
    split at h <;> simp at h

theorem mem_inEdges {A : GAut} {q p : Nat} {e : IEdge} (h : (p, e) ∈ (inEdges A).getD q []) :
    e ∈ A.out p ∧ e.dst = q := by
  unfold inEdges at h
  by_cases hq : q < A.numStates
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hq,
      ↓reduceIte, Option.map_some, Option.getD_some] at h
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq] at h
    obtain ⟨_, _, e', ⟨he', hd⟩, hpe⟩ := h
    cases hpe
    exact ⟨he', hd⟩
  · simp [Array.getD_eq_getD_getElem?, hq] at h

theorem coverF_spec (A : GAut) (mem : Array Bool) (q : Nat) (mb : List Nat) (v : Nat → Bool)
    (h : (coverF A (inEdges A) mem q mb).eval v = true) :
    ∃ p e, mem.getD p false = true ∧ e ∈ A.out p ∧ e.dst = q ∧
      dom A.numSets mb (e.marks ++ A.marksOf p) = true ∧ e.label.eval v = true := by
  unfold coverF at h
  have key : ∀ (l : List (Nat × IEdge)) (acc : Bdd), (∀ x, x ∈ l → x ∈ (inEdges A).getD q []) →
      (l.foldl (fun acc (x : Nat × IEdge) =>
        if mem.getD x.1 false && dom A.numSets mb (x.2.marks ++ A.marksOf x.1) then
          acc.or x.2.label else acc) acc).eval v = true →
      acc.eval v = true ∨ ∃ p e, mem.getD p false = true ∧ e ∈ A.out p ∧ e.dst = q ∧
        dom A.numSets mb (e.marks ++ A.marksOf p) = true ∧ e.label.eval v = true := by
    intro l
    induction l with
    | nil => intro acc _ h; exact Or.inl h
    | cons x xs ih =>
        intro acc hl h
        rw [List.foldl_cons] at h
        rcases ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h with h | h
        · split at h
          · rename_i hc
            rw [Bdd.eval_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl h
            · simp only [Bool.and_eq_true] at hc
              obtain ⟨he, hd⟩ := mem_inEdges (hl x (List.mem_cons_self ..))
              exact Or.inr ⟨x.1, x.2, hc.1, he, hd, hc.2, h⟩
          · exact Or.inl h
        · exact Or.inr h
  rcases key _ .ff (fun _ h => h) h with h | h
  · simp [Bdd.eval] at h
  · exact h

end RevSim

open RevSim in
/-- A certificate checked by `checkBwdF` proves language inclusion. -/
theorem checkBwdF_sound (B A : GAut) (R : List (List Nat)) (h : checkBwdF B A R = true) :
    ∀ w, B.Accepts w → A.Accepts w := by
  simp only [checkBwdF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hs⟩, hC⟩ := h
  rintro w ⟨qb, eb, ⟨h0, hrun⟩, hacc⟩
  let Mb : Nat → List Nat := fun i => (eb i).marks ++ B.marksOf (qb i)
  have hok : ∀ i, stateOkF B A (inEdges A) R (qb i) = true := fun i =>
    List.all_eq_true.mp hC _ (List.mem_range.mpr (lt_of_mem_out (hrun i).1))
  have hpre : ∀ n q, q ∈ get R (qb n) →
      ∃ l, l.length = n ∧ Good A w Mb A.start 0 l ∧ endOf A.start l = q := by
    intro n
    induction n with
    | zero =>
        intro q hq
        rw [h0] at hq
        have := List.all_eq_true.mp hs q hq
        simp only [decide_eq_true_eq] at this
        exact ⟨[], rfl, trivial, this.symm⟩
    | succ n ih =>
        intro q hq
        have hk := hok n
        simp only [stateOkF, Bool.and_eq_true] at hk
        rw [← (hrun n).2.1] at hq
        have hf := List.all_eq_true.mp (List.all_eq_true.mp hk.2 (eb n) (hrun n).1) q hq
        have hc : (coverF A (inEdges A) (memRow A.numStates (get R (qb n))) q
            ((eb n).marks ++ B.marksOf (qb n))).eval (w n) = true := by
          have := congrArg (fun b => Bdd.eval (w n) b) (of_decide_eq_true hf)
          simp only [Bdd.eval_andNot, (hrun n).2.2, Bool.true_and] at this
          simpa [Bdd.eval] using this
        obtain ⟨p, e, hp, he, hd, hm, hl⟩ := coverF_spec A _ q _ (w n) hc
        obtain ⟨l, hlen, hg, hlast⟩ := ih p (mem_of_memRow hp)
        have hd' : ∀ j, j < A.numSets → j ∈ Mb (0 + l.length) →
            j ∈ e.marks ++ A.marksOf (endOf A.start l) := by
          intro j hj hjm
          rw [hlast]
          rw [hlen, Nat.zero_add] at hjm
          exact dom_spec hm j hjm hj
        obtain ⟨g, hlast'⟩ := good_snoc A w Mb l A.start 0 e hg (hlast ▸ he)
          (by rw [hlen, Nat.zero_add]; exact hl) hd'
        exact ⟨l ++ [e], by simp [hlen], g, by rw [← hlast']; exact hd⟩
  have hext : GoodExt A w Mb A.start 0 := by
    intro m
    have hk := hok m
    simp only [stateOkF, Bool.and_eq_true] at hk
    cases hq : get R (qb m) with
    | nil => rw [hq] at hk; simp at hk
    | cons q _ =>
        obtain ⟨l, hl, hg, _⟩ := hpre m q (by rw [hq]; exact List.mem_cons_self ..)
        exact ⟨l, hl, hg⟩
  obtain ⟨qa, ea, hra, hdom⟩ := run_of_ext A w Mb hext
  refine ⟨qa, ea, hra, fun j hj N => ?_⟩
  obtain ⟨m, hm, hb⟩ := hacc j (by rw [hn]; exact hj) N
  exact ⟨m, hm, List.mem_append.mp (hdom m j hj (List.mem_append.mpr hb))⟩

namespace RevSim

/-- An accepted candidate has the language of the input. -/
theorem accept_spec (A B : GAut) (h : accept A B = true) : ∀ w, B.Accepts w ↔ A.Accepts w := by
  simp only [accept, Bool.and_eq_true] at h
  exact fun w => ⟨checkBwd_sound B A _ h.1.2 w, checkBwd_sound A B _ h.2 w⟩

/-- An accepted candidate has the language of the input. -/
theorem acceptWith_spec (A B : GAut) (R : Rel) (sts : Array Nat) (h : acceptWith A B R sts = true) :
    ∀ w, B.Accepts w ↔ A.Accepts w := by
  simp only [acceptWith, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨_, h1⟩, h2⟩ := h
  intro w
  constructor
  · intro hb
    rcases h1 with h1 | h1
    · exact checkBwdF_sound B A _ h1 w hb
    · exact checkBwdF_sound B A _ h1 w hb
  · intro ha
    rcases h2 with h2 | h2
    · exact checkBwdF_sound A B _ h2 w ha
    · exact checkBwdF_sound A B _ h2 w ha

end RevSim

/-- The reverse-simulation reduction keeps the language, well-formedness,
the number of sets and the kind of acceptance, whatever the relation. -/
theorem revRedWith_spec (R : RevSim.Rel) (A : GAut) (hwf : A.WF) :
    (∀ w, (revRedWith R A).Accepts w ↔ A.Accepts w) ∧ (revRedWith R A).WF ∧
      (revRedWith R A).numSets = A.numSets ∧ (revRedWith R A).stateBased = A.stateBased := by
  unfold revRedWith
  split
  · simp only
    split
    · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩
    · split
      · rename_i ha
        exact ⟨RevSim.acceptWith_spec A _ _ _ ha, ValRed.quotD_spec A _ hwf⟩
      · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩
  · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩

theorem revRed_spec (A : GAut) (hwf : A.WF) :
    (∀ w, (revRed A).Accepts w ↔ A.Accepts w) ∧ (revRed A).WF ∧
      (revRed A).numSets = A.numSets ∧ (revRed A).stateBased = A.stateBased := by
  unfold revRed
  split
  · exact revRedWith_spec _ A hwf
  · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩

/-- Alternating reverse and direct simulation keeps the language,
well-formedness, the number of sets and the kind of acceptance. -/
theorem revIter_spec (limit : Nat) : ∀ (k : Nat) (A : GAut), A.WF →
    (∀ w, (revIter limit k A).Accepts w ↔ A.Accepts w) ∧ (revIter limit k A).WF ∧
      (revIter limit k A).numSets = A.numSets ∧
      (revIter limit k A).stateBased = A.stateBased
  | 0, A, hwf => ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩
  | k + 1, A, hwf => by
      obtain ⟨l1, w1, n1, b1⟩ := revRed_spec A hwf
      simp only [revIter]
      split
      · split
        · rename_i C hC
          obtain ⟨l2, w2, n2, b2⟩ := simReduce_spec _ limit C w1 hC
          obtain ⟨l3, w3, n3, b3⟩ := revIter_spec limit k C w2
          exact ⟨fun w => (l3 w).trans ((l2 w).trans (l1 w)), w3, n3.trans (n2.trans n1),
            b3.trans (b2.trans b1)⟩
        · exact ⟨l1, w1, n1, b1⟩
      · exact ⟨fun _ => Iff.rfl, hwf, rfl, rfl⟩

end Ltl2tgba
