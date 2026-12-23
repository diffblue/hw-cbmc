/-
Module: Proof — `and_rec`, `xor_rec`, `ite_rec` and the Boolean operators

For well-formed arguments and a computed table whose entries are all
correct (`CacheInv`), each operation returns a well-formed edge that
denotes the specified function, and leaves a table whose entries are all
correct.  The recursion terminates: that is Lean's acceptance of the
definitions in `Impl/Apply.lean`.  The branch on the terminal level that the
model adds is never taken (it would contradict the terminal cases).
-/

import HwBdd.Proof.Mk
import HwBdd.Impl.Apply

namespace HwBdd

open Edge

variable {C : Type}

/-- The result of an operation is well-formed, denotes `F`, and leaves a
correct computed table. -/
def OpOK (M : Mgr C) (F : BoolFun) (p : Edge × C) : Prop :=
  WF M.O p.1 ∧ (∀ a, p.1.eval a = F a) ∧ CacheInv M.O M.maps M.K p.2

theorem OpOK.congr {M : Mgr C} {F G : BoolFun} {p : Edge × C} (h : OpOK M F p)
    (e : ∀ a, F a = G a) : OpOK M G p :=
  ⟨h.1, fun a => (h.2.1 a).trans (e a), h.2.2⟩

/-- Negating the result edge negates the function. -/
theorem OpOK.neg {M : Mgr C} {F : BoolFun} {p : Edge × C} (h : OpOK M F p) :
    OpOK M (fun a => !F a) (p.1.neg, p.2) :=
  ⟨h.1.neg, fun a => by simp [h.2.1 a], h.2.2⟩

theorem OpOK.cx {M : Mgr C} {F : BoolFun} {p : Edge × C} (h : OpOK M F p) (b : Bool) :
    OpOK M (fun a => b ^^ F a) (p.1.cx b, p.2) :=
  ⟨h.1.cx b, fun a => by simp [h.2.1 a], h.2.2⟩

theorem OpOK.of_edge {M : Mgr C} {F : BoolFun} {e : Edge} {c : C} (w : WF M.O e)
    (he : ∀ a, e.eval a = F a) (hc : CacheInv M.O M.maps M.K c) : OpOK M F (e, c) :=
  ⟨w, he, hc⟩

theorem ne_const_of {f g : Edge} (h3 : f ≠ Edge.tt) (h4 : g ≠ Edge.tt)
    (h5 : ¬(f = Edge.ff ∨ g = Edge.ff)) (p : Edge × Edge)
    (hp : p = (f, g) ∨ p = (g, f)) :
    (p.1 ≠ Edge.tt ∧ p.1 ≠ Edge.ff) ∧ (p.2 ≠ Edge.tt ∧ p.2 ≠ Edge.ff) := by
  rcases hp with e | e <;> subst e <;> simp_all

/-! ### `and_rec` -/

theorem andRec_spec (M : Mgr C) (hT : M.K.Transparent) : ∀ (n : Nat) (f g : Edge)
    (c : C), f.size + g.size < n → WF M.O f → WF M.O g → CacheInv M.O M.maps M.K c →
    OpOK M (fun a => f.eval a && g.eval a) (andRec M c f g)
  | 0, _, _, _, hs, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, f, g, c, hs, wf, wg, hc => by
    rw [andRec.eq_def]
    by_cases h1 : f = g
    · rw [itePos h1]; subst h1; exact ⟨wf, fun a => by simp, hc⟩
    rw [iteNeg h1]
    by_cases h2 : f = g.neg
    · rw [itePos h2]; subst h2; exact ⟨trivial, fun a => by simp, hc⟩
    rw [iteNeg h2]
    by_cases h3 : f = Edge.tt
    · rw [itePos h3]; subst h3; exact ⟨wg, fun a => by simp, hc⟩
    rw [iteNeg h3]
    by_cases h4 : g = Edge.tt
    · rw [itePos h4]; subst h4; exact ⟨wf, fun a => by simp, hc⟩
    rw [iteNeg h4]
    by_cases h5 : f = Edge.ff ∨ g = Edge.ff
    · rw [itePos h5]
      rcases h5 with h5 | h5 <;> subst h5 <;> exact ⟨trivial, fun a => by simp, hc⟩
    rw [iteNeg h5]
    have hp := order2_cases M.gt f g
    have wp1 : WF M.O (order2 M.gt f g).1 := by
      rcases hp with e | e <;> rw [e] <;> assumption
    have wp2 : WF M.O (order2 M.gt f g).2 := by
      rcases hp with e | e <;> rw [e] <;> assumption
    have ep : ∀ a, ((order2 M.gt f g).1.eval a && (order2 M.gt f g).2.eval a) =
        (f.eval a && g.eval a) := by
      intro a; rcases hp with e | e <;> rw [e]; simp [Bool.and_comm]
    have sp := order2_size M.gt f g
    obtain ⟨⟨n1, n1'⟩, _⟩ := ne_const_of h3 h4 h5 _ hp
    obtain ⟨k1, hk1⟩ := top_some (O := M.O) n1 n1'
    dsimp only
    split
    · rename_i r hr
      obtain ⟨w, e⟩ := hc _ _ hr wp1 wp2
      exact ⟨w, fun a => (e a).trans (ep a), hc⟩
    · split
      · rename_i hl; exfalso; rw [hk1] at hl; exact lvMin_ne_none_left hl
      · rename_i l hl
        obtain ⟨w, e, ci⟩ := mk_step2 M hT (· && ·) (andRec M)
          ⟨.conj, (order2 M.gt f g).1, (order2 M.gt f g).2, Edge.tt⟩ _ _ l c wp1 wp2 hl hc
          (fun x y c' hxy wx wy hc' => andRec_spec M hT n x y c' (by omega) wx wy hc')
          (fun r wr er => fun _ _ => ⟨wr, er⟩)
        exact ⟨w, fun a => (e a).trans (ep a), ci⟩

/-- **`and_rec`** computes the conjunction. -/
theorem andRec_correct (M : Mgr C) (hT : M.K.Transparent) {c : C} {f g : Edge}
    (wf : WF M.O f) (wg : WF M.O g) (hc : CacheInv M.O M.maps M.K c) :
    OpOK M (fun a => f.eval a && g.eval a) (andRec M c f g) :=
  andRec_spec M hT _ f g c (Nat.lt_succ_self _) wf wg hc

/-! ### `xor_rec` -/

theorem xorRec_spec (M : Mgr C) (hT : M.K.Transparent) : ∀ (n : Nat) (f g : Edge)
    (c : C), f.size + g.size < n → WF M.O f → WF M.O g → CacheInv M.O M.maps M.K c →
    OpOK M (fun a => f.eval a ^^ g.eval a) (xorRec M c f g)
  | 0, _, _, _, hs, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, f, g, c, hs, wf, wg, hc => by
    rw [xorRec.eq_def]
    by_cases h1 : f = g
    · rw [itePos h1]; subst h1; exact ⟨trivial, fun a => by simp, hc⟩
    rw [iteNeg h1]
    by_cases h2 : f = g.neg
    · rw [itePos h2]; subst h2; exact ⟨trivial, fun a => by simp, hc⟩
    rw [iteNeg h2]
    by_cases h3 : f = Edge.ff
    · rw [itePos h3]; subst h3; exact ⟨wg, fun a => by simp, hc⟩
    rw [iteNeg h3]
    by_cases h4 : g = Edge.ff
    · rw [itePos h4]; subst h4; exact ⟨wf, fun a => by simp, hc⟩
    rw [iteNeg h4]
    by_cases h5 : f = Edge.tt
    · rw [itePos h5]; subst h5; exact ⟨wg.neg, fun a => by simp, hc⟩
    rw [iteNeg h5]
    by_cases h6 : g = Edge.tt
    · rw [itePos h6]; subst h6; exact ⟨wf.neg, fun a => by simp, hc⟩
    rw [iteNeg h6]
    have hp := order2_cases M.gt f.reg g.reg
    have wp1 : WF M.O (order2 M.gt f.reg g.reg).1 := by
      rcases hp with e | e <;> rw [e]
      · exact wf.reg
      · exact wg.reg
    have wp2 : WF M.O (order2 M.gt f.reg g.reg).2 := by
      rcases hp with e | e <;> rw [e]
      · exact wg.reg
      · exact wf.reg
    have ep : ∀ a, ((f.compl ^^ g.compl) ^^ ((order2 M.gt f.reg g.reg).1.eval a ^^
        (order2 M.gt f.reg g.reg).2.eval a)) = (f.eval a ^^ g.eval a) := by
      intro a; rcases hp with e | e <;> rw [e] <;> simp only [eval_reg] <;>
        cases f.compl <;> cases g.compl <;> cases f.eval a <;> cases g.eval a <;> rfl
    have nt : ∀ e : Edge, e ≠ Edge.tt → e ≠ Edge.ff → ∃ k, top M.O e.reg = some k :=
      fun e a b => by rw [top_reg]; exact top_some a b
    have hk1 : ∃ k, top M.O (order2 M.gt f.reg g.reg).1 = some k := by
      rcases hp with e | e <;> rw [e]
      · exact nt f h5 h3
      · exact nt g h6 h4
    obtain ⟨k1, hk1⟩ := hk1
    dsimp only
    split
    · rename_i r hr
      obtain ⟨w, e⟩ := hc _ _ hr wp1 wp2
      exact ⟨w.cx _, fun a => by rw [eval_cx, e a]; exact ep a, hc⟩
    · split
      · rename_i hl; exfalso; rw [hk1] at hl; exact lvMin_ne_none_left hl
      · rename_i l hl
        have sp := order2_size M.gt f.reg g.reg
        have := Edge.size_reg f
        have := Edge.size_reg g
        obtain ⟨w, e, ci⟩ := mk_step2 M hT (· ^^ ·) (xorRec M)
          ⟨.xor, (order2 M.gt f.reg g.reg).1, (order2 M.gt f.reg g.reg).2, Edge.tt⟩
          _ _ l c wp1 wp2 hl hc
          (fun x y c' hxy wx wy hc' => xorRec_spec M hT n x y c' (by omega) wx wy hc')
          (fun r wr er => fun _ _ => ⟨wr, er⟩)
        exact ⟨w.cx _, fun a => by rw [eval_cx, e a]; exact ep a, ci⟩

/-- **`xor_rec`** computes the exclusive or. -/
theorem xorRec_correct (M : Mgr C) (hT : M.K.Transparent) {c : C} {f g : Edge}
    (wf : WF M.O f) (wg : WF M.O g) (hc : CacheInv M.O M.maps M.K c) :
    OpOK M (fun a => f.eval a ^^ g.eval a) (xorRec M c f g) :=
  xorRec_spec M hT _ f g c (Nat.lt_succ_self _) wf wg hc

/-! ### `ite_rec` -/

theorem iteG_spec {O : Order} {f g : Edge} (wg : WF O g) :
    WF O (iteG f g) ∧ ∀ a, f.eval a = true → (iteG f g).eval a = g.eval a := by
  unfold iteG
  split
  · rename_i h; subst h; exact ⟨trivial, fun a ha => by simp [ha]⟩
  · split
    · rename_i _ h; subst h; exact ⟨trivial, fun a ha => by simp [ha]⟩
    · exact ⟨wg, fun _ _ => rfl⟩

theorem iteH_spec {O : Order} {f h : Edge} (wh : WF O h) :
    WF O (iteH f h) ∧ ∀ a, f.eval a = false → (iteH f h).eval a = h.eval a := by
  unfold iteH
  split
  · rename_i e; subst e; exact ⟨trivial, fun a ha => by simp [ha]⟩
  · split
    · rename_i _ e; subst e; exact ⟨trivial, fun a ha => by simp [ha]⟩
    · exact ⟨wh, fun _ _ => rfl⟩

theorem iteNorm_spec {O : Order} {f g h : Edge} (wf : WF O f) (wg : WF O g)
    (wh : WF O h) :
    WF O (iteNorm f g h).1 ∧ WF O (iteNorm f g h).2.1 ∧ WF O (iteNorm f g h).2.2.1 ∧
    top O (iteNorm f g h).1 = top O f ∧
    ∀ a, ((iteNorm f g h).2.2.2 ^^
        (if (iteNorm f g h).1.eval a then (iteNorm f g h).2.1.eval a
          else (iteNorm f g h).2.2.1.eval a)) =
      (if f.eval a then g.eval a else h.eval a) := by
  unfold iteNorm
  cases hf : f.compl <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split
  · exact ⟨wf, wg.neg, wh.neg, rfl, fun a => by
      cases hfa : f.eval a <;> simp⟩
  · exact ⟨wf, wg, wh, rfl, fun a => by simp⟩
  · exact ⟨wf.neg, wh.neg, wg.neg, top_neg _ _, fun a => by
      cases hfa : f.eval a <;> simp [hfa]⟩
  · exact ⟨wf.neg, wh, wg, top_neg _ _, fun a => by
      cases hfa : f.eval a <;> simp [hfa]⟩

theorem iteRec_spec (M : Mgr C) (hT : M.K.Transparent) : ∀ (n : Nat) (f g h : Edge)
    (c : C), f.size + g.size + h.size < n → WF M.O f → WF M.O g → WF M.O h →
    CacheInv M.O M.maps M.K c →
    OpOK M (fun a => if f.eval a then g.eval a else h.eval a) (iteRec M c f g h)
  | 0, _, _, _, _, hs, _, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, f, g0, h0, c, hs, wf, wg0, wh0, hc => by
    rw [iteRec.eq_def]
    by_cases h1 : f = Edge.tt
    · rw [itePos h1]; subst h1; exact ⟨wg0, fun a => by simp, hc⟩
    rw [iteNeg h1]
    by_cases h2 : f = Edge.ff
    · rw [itePos h2]; subst h2; exact ⟨wh0, fun a => by simp, hc⟩
    rw [iteNeg h2]
    dsimp only
    obtain ⟨wg, eg⟩ := iteG_spec (f := f) wg0
    obtain ⟨wh, eh⟩ := iteH_spec (f := f) wh0
    -- the target, in terms of the normalised `g` and `h`
    have key : ∀ a, (if f.eval a then (iteG f g0).eval a else (iteH f h0).eval a) =
        (if f.eval a then g0.eval a else h0.eval a) := by
      intro a
      cases hfa : f.eval a
      · simp [eh a hfa]
      · simp [eg a hfa]
    refine OpOK.congr ?_ key
    generalize hg : iteG f g0 = g at wg ⊢
    generalize hh : iteH f h0 = h at wh ⊢
    have hsz : g.size + h.size ≤ g0.size + h0.size := by
      have := iteG_size f g0; have := iteH_size f h0; subst hg hh; omega
    clear hg hh eg eh
    by_cases c1 : g = h
    · rw [itePos c1]; subst c1; exact ⟨wg, fun a => by simp, hc⟩
    rw [iteNeg c1]
    by_cases c2 : g = Edge.tt ∧ h = Edge.ff
    · rw [itePos c2]; obtain ⟨e1, e2⟩ := c2; subst e1 e2
      exact ⟨wf, fun a => by cases hfa : f.eval a <;> simp [hfa], hc⟩
    rw [iteNeg c2]
    by_cases c3 : g = Edge.ff ∧ h = Edge.tt
    · rw [itePos c3]; obtain ⟨e1, e2⟩ := c3; subst e1 e2
      exact ⟨wf.neg, fun a => by cases hfa : f.eval a <;> simp [hfa], hc⟩
    rw [iteNeg c3]
    by_cases c4 : g = Edge.tt
    · rw [itePos c4]; subst c4
      exact (andRec_correct M hT wf.neg wh.neg hc).neg.congr fun a => by
        cases hfa : f.eval a <;> simp [hfa]
    rw [iteNeg c4]
    by_cases c5 : g = Edge.ff
    · rw [itePos c5]; subst c5
      exact (andRec_correct M hT wf.neg wh hc).congr fun a => by
        cases hfa : f.eval a <;> simp [hfa]
    rw [iteNeg c5]
    by_cases c6 : h = Edge.ff
    · rw [itePos c6]; subst c6
      exact (andRec_correct M hT wf wg hc).congr fun a => by
        cases hfa : f.eval a <;> simp
    rw [iteNeg c6]
    by_cases c7 : h = Edge.tt
    · rw [itePos c7]; subst c7
      exact (andRec_correct M hT wf wg.neg hc).neg.congr fun a => by
        cases hfa : f.eval a <;> simp
    rw [iteNeg c7]
    by_cases c8 : g = h.neg
    · rw [itePos c8]; subst c8
      exact (xorRec_correct M hT wf wh hc).congr fun a => by
        cases hfa : f.eval a <;> simp
    rw [iteNeg c8]
    obtain ⟨wn1, wn2, wn3, tn, en⟩ := iteNorm_spec wf wg wh
    obtain ⟨k1, hk1⟩ := top_some (O := M.O) h1 h2
    split
    · rename_i r hr
      obtain ⟨w, e⟩ := hc _ _ hr wn1 wn2 wn3
      exact ⟨w.cx _, fun a => by rw [eval_cx, e a]; exact en a, hc⟩
    · split
      · rename_i hl; exfalso; rw [tn, hk1] at hl; exact lvMin_ne_none_left hl
      · rename_i l hl
        have := iteNorm_size f g h
        obtain ⟨w, e, ci⟩ := mk_step3 M hT (fun x y z => if x then y else z) (iteRec M)
          ⟨.ite, (iteNorm f g h).1, (iteNorm f g h).2.1, (iteNorm f g h).2.2.1⟩
          _ _ _ l c wn1 wn2 wn3 hl hc
          (fun x y z c' hxyz wx wy wz hc' =>
            iteRec_spec M hT n x y z c' (by omega) wx wy wz hc')
          (fun r wr er => fun _ _ _ => ⟨wr, er⟩)
        exact ⟨w.cx _, fun a => by rw [eval_cx, e a]; exact en a, ci⟩

/-- **`ite_rec`** computes if-then-else. -/
theorem iteRec_correct (M : Mgr C) (hT : M.K.Transparent) {c : C} {f g h : Edge}
    (wf : WF M.O f) (wg : WF M.O g) (wh : WF M.O h) (hc : CacheInv M.O M.maps M.K c) :
    OpOK M (fun a => if f.eval a then g.eval a else h.eval a) (iteRec M c f g h) :=
  iteRec_spec M hT _ f g h c (Nat.lt_succ_self _) wf wg wh hc

/-! ### The public operators -/

/-- **`operator!`**: complementing the edge negates the function, and keeps
it well-formed. -/
theorem bddNot_correct {O : Order} {f : Edge} (wf : WF O f) :
    WF O (bddNot f) ∧ ∀ a, (bddNot f).eval a = !f.eval a :=
  ⟨wf.neg, fun a => by simp [bddNot]⟩

theorem bddAnd_correct (M : Mgr C) (hT : M.K.Transparent) {c : C} {f g : Edge}
    (wf : WF M.O f) (wg : WF M.O g) (hc : CacheInv M.O M.maps M.K c) :
    OpOK M (fun a => f.eval a && g.eval a) (bddAnd M c f g) :=
  andRec_correct M hT wf wg hc

/-- **`operator|`**, by De Morgan. -/
theorem bddOr_correct (M : Mgr C) (hT : M.K.Transparent) {c : C} {f g : Edge}
    (wf : WF M.O f) (wg : WF M.O g) (hc : CacheInv M.O M.maps M.K c) :
    OpOK M (fun a => f.eval a || g.eval a) (bddOr M c f g) :=
  (andRec_correct M hT wf.neg wg.neg hc).neg.congr fun a => by simp

theorem bddXor_correct (M : Mgr C) (hT : M.K.Transparent) {c : C} {f g : Edge}
    (wf : WF M.O f) (wg : WF M.O g) (hc : CacheInv M.O M.maps M.K c) :
    OpOK M (fun a => f.eval a ^^ g.eval a) (bddXor M c f g) :=
  xorRec_correct M hT wf wg hc

/-- **`operator==`**: the equivalence. -/
theorem bddEquiv_correct (M : Mgr C) (hT : M.K.Transparent) {c : C} {f g : Edge}
    (wf : WF M.O f) (wg : WF M.O g) (hc : CacheInv M.O M.maps M.K c) :
    OpOK M (fun a => f.eval a == g.eval a) (bddEquiv M c f g) :=
  (xorRec_correct M hT wf wg hc).neg.congr fun a => by
    cases f.eval a <;> cases g.eval a <;> rfl

theorem bddIte_correct (M : Mgr C) (hT : M.K.Transparent) {c : C} {f g h : Edge}
    (wf : WF M.O f) (wg : WF M.O g) (wh : WF M.O h) (hc : CacheInv M.O M.maps M.K c) :
    OpOK M (fun a => if f.eval a then g.eval a else h.eval a) (bddIte M c f g h) :=
  iteRec_correct M hT wf wg wh hc

/-- **`var_bdd`**: the BDD of a variable. -/
theorem varBdd_correct (O : Order) (v : Nat) :
    WF O (varBdd v) ∧ ∀ a, (varBdd v).eval a = a v :=
  ⟨mk_wf trivial trivial rfl rfl, fun a => by
    rw [varBdd, mk_eval]; cases a v <;> rfl⟩

end HwBdd
