/-
Module: Proof — quantification: `exists_rec`, `and_exists_rec`, `cube`

For well-formed `f`, `g`, a cube `cube` and a correct computed table:

* `existsRec_correct`: `exists_rec(f, cube)` denotes `∃ vars(cube). f`;
* `andExistsRec_correct`: `and_exists_rec(f, g, cube)` denotes
  `∃ vars(cube). f ∧ g` (the relational product), including the early cut
  `r0 == 0`;
* `bddForall_correct`: `forall` denotes `∀ vars(cube). f`;
* `cubeOf_isCube`: the loop of `cube()` builds a cube of the given
  variables.

Each result is well-formed, and the table stays correct.  `exQ_iff`
(`Proof/Basic.lean`) shows that `exQ (cubeVars cube)` is quantification over
the *set* of variables of the cube.
-/

import HwBdd.Proof.Apply
import HwBdd.Impl.Quant

namespace HwBdd

open Edge

variable {C : Type}

/-! ### Cubes -/

theorem IsCube.compl {O : Order} : ∀ {e : Edge}, IsCube O e → e.compl = false
  | .term _, h => h
  | .node _ _ _ _, h => h.1

theorem IsCube.ne_ff {O : Order} {e : Edge} (h : IsCube O e) : e ≠ Edge.ff := by
  intro he; subst he; exact absurd h (by simp [IsCube, Edge.ff])

theorem IsCube.wf {O : Order} : ∀ {e : Edge}, IsCube O e → WF O e
  | .term _, _ => trivial
  | .node _ _ _ _, ⟨_, hlo, hhi, hlt⟩ => by
    subst hlo
    exact ⟨trivial, hhi.wf, hhi.compl, fun h => hhi.ne_ff h.symm, rfl, hlt⟩

/-- The variables of a cube are below its top. -/
theorem cubeVars_lt {O : Order} : ∀ {e : Edge}, IsCube O e → ∀ {n w : Nat},
    lvLt (some n) (top O e) = true → w ∈ cubeVars e → n < O.lv w
  | .term _, _, _, _, _, hw => by simp [cubeVars] at hw
  | .node _ v _ hi, ⟨_, _, hhi, hlt⟩, n, w, hn, hw => by
    simp only [cubeVars, List.mem_cons] at hw
    rcases hw with e | e
    · subst e; exact lvLt_some_some.1 hn
    · exact cubeVars_lt hhi (lvLt_trans hn hlt) e

theorem skipCube_spec {O : Order} {lf : Option Nat} {F : BoolFun}
    (hF : ∀ v, lvLt (some (O.lv v)) lf = true → Indep F v) :
    ∀ {cube : Edge}, IsCube O cube →
      IsCube O (skipCube O lf cube) ∧
      (∀ a, exQ (cubeVars cube) F a = exQ (cubeVars (skipCube O lf cube)) F a) ∧
      lvLt (top O (skipCube O lf cube)) lf = false
  | .term c, h => ⟨h, fun _ => rfl, rfl⟩
  | .node c v lo hi, h => by
    simp only [skipCube]
    split
    · rename_i hv
      obtain ⟨h1, h2, h3⟩ := skipCube_spec hF h.2.2.1
      refine ⟨h1, fun a => ?_, h3⟩
      simp only [cubeVars]
      rw [exQ_cons_of_indep (hF v hv)]; exact h2 a
    · rename_i hv
      exact ⟨h, fun _ => rfl, by simpa [top] using hv⟩

/-- Shannon expansion under quantification of other variables. -/
theorem exQ_shannon {vs : List Nat} {v : Nat} (hv : v ∉ vs) {F F0 F1 : BoolFun}
    (h0 : ∀ x, F0 x = F (upd x v false)) (h1 : ∀ x, F1 x = F (upd x v true))
    (a : Assign) : exQ vs F a = if a v then exQ vs F1 a else exQ vs F0 a := by
  have e0 : F0 = fun x => F (upd x v false) := funext h0
  have e1 : F1 = fun x => F (upd x v true) := funext h1
  subst e0 e1
  conv => lhs; rw [← upd_self a v]
  rw [exQ_upd _ vs hv]
  cases a v <;> rfl

/-- Quantification of the top variable. -/
theorem exQ_cons_shannon {vs : List Nat} {v : Nat} (hv : v ∉ vs) {F F0 F1 : BoolFun}
    (h0 : ∀ x, F0 x = F (upd x v false)) (h1 : ∀ x, F1 x = F (upd x v true))
    (a : Assign) : exQ (v :: vs) F a = (exQ vs F0 a || exQ vs F1 a) := by
  have e0 : F0 = fun x => F (upd x v false) := funext h0
  have e1 : F1 = fun x => F (upd x v true) := funext h1
  subst e0 e1
  simp only [exQ, exists1]
  rw [exQ_upd _ vs hv, exQ_upd _ vs hv]

theorem exQ_tt (F : BoolFun) (a : Assign) : exQ (cubeVars Edge.tt) F a = F a := rfl

/-- `r0 == 0` cut, and `and_rec(r0 ^ 1, r1 ^ 1) ^ 1`: the disjunction. -/
theorem OpOK.or_cut {M : Mgr C} (hT : M.K.Transparent) {F0 F1 : BoolFun} {k : Key}
    {q0 : Edge × C} (h0 : OpOK M F0 q0)
    (q1 : C → Edge × C) (h1 : ∀ c', CacheInv M.O M.maps M.K c' → OpOK M F1 (q1 c'))
    (hk : ∀ r, WF M.O r → (∀ a, r.eval a = (F0 a || F1 a)) → EntryOK M.O M.maps k r) :
    OpOK M (fun a => F0 a || F1 a)
      (if q0.1 = Edge.tt then (Edge.tt, M.K.insert q0.2 k Edge.tt)
       else ((andRec M (q1 q0.2).2 q0.1.neg (q1 q0.2).1.neg).1.neg,
         M.K.insert (andRec M (q1 q0.2).2 q0.1.neg (q1 q0.2).1.neg).2 k
           (andRec M (q1 q0.2).2 q0.1.neg (q1 q0.2).1.neg).1.neg)) := by
  obtain ⟨w0, e0, c0⟩ := h0
  split
  · rename_i ht
    have e : ∀ a, Edge.tt.eval a = (F0 a || F1 a) := fun a => by
      rw [← e0 a, ht]; rfl
    exact ⟨trivial, e, CacheInv.insert hT c0 (hk _ trivial e)⟩
  · obtain ⟨w1, e1, c1⟩ := h1 _ c0
    obtain ⟨w, e, c⟩ := (andRec_correct M hT w0.neg w1.neg c1).neg
    have e' : ∀ a, (andRec M (q1 q0.2).2 q0.1.neg (q1 q0.2).1.neg).1.neg.eval a =
        (F0 a || F1 a) := fun a => by
      rw [e a]; simp [e0 a, e1 a]
    exact ⟨w, e', CacheInv.insert hT c (hk _ w e')⟩

/-! ### `exists_rec` -/

theorem existsRec_spec (M : Mgr C) (hT : M.K.Transparent) : ∀ (n : Nat) (f cube0 : Edge)
    (c : C), f.size < n → WF M.O f → IsCube M.O cube0 → CacheInv M.O M.maps M.K c →
    OpOK M (exQ (cubeVars cube0) f.eval) (existsRec M c f cube0)
  | 0, _, _, _, hs, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, f, cube0, c, hs, wf, hcube, hc => by
    rw [existsRec.eq_def]
    by_cases h1 : f.isTerm ∨ cube0 = Edge.tt
    · rw [itePos h1]
      refine ⟨wf, fun a => ?_, hc⟩
      rcases h1 with h1 | h1
      · cases f with
        | term b => exact (exQ_const (!b) _ a).symm
        | node _ _ _ _ => simp [isTerm] at h1
      · subst h1; rfl
    rw [iteNeg h1]
    obtain ⟨b, v0, lo0, hi0, hf⟩ : ∃ b v lo hi, f = .node b v lo hi := by
      cases f with
      | term _ => simp [isTerm] at h1
      | node b v lo hi => exact ⟨b, v, lo, hi, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l, top M.O f = some l := ⟨_, by rw [hf]; rfl⟩
    have hF : ∀ v, lvLt (some (M.O.lv v)) (top M.O f) = true → Indep f.eval v :=
      fun v hv => indep_of_lt (Nat.le_refl _) wf hv
    obtain ⟨sc, se, ss⟩ := skipCube_spec hF hcube
    dsimp only
    generalize skipCube M.O (top M.O f) cube0 = cube at sc se ss ⊢
    refine OpOK.congr ?_ (fun a => (se a).symm)
    by_cases h2 : cube = Edge.tt
    · rw [itePos h2]; subst h2; exact ⟨wf, fun _ => rfl, hc⟩
    rw [iteNeg h2]
    split
    · rename_i r hr
      obtain ⟨w, e⟩ := hc _ _ hr wf sc
      exact ⟨w, e, hc⟩
    split
    · rename_i hn; rw [hl] at hn; cases hn
    rename_i l' hl'
    rw [hl] at hl'; cases hl'
    have af : AtOrAbove M.O l f := Or.inl hl
    have fs := cof_size_lt M.O l f hl
    have ih : ∀ x cube' c', x.size < f.size → WF M.O x → IsCube M.O cube' →
        CacheInv M.O M.maps M.K c' → OpOK M (exQ (cubeVars cube') x.eval)
          (existsRec M c' x cube') :=
      fun x cube' c' hx wx hcb hc' => existsRec_spec M hT n x cube' c' (by omega) wx hcb hc'
    obtain ⟨wf0, wf1, _, _, _⟩ := cof_spec wf af
    have fix0 := fun x => (cof_fix wf af x).1
    have fix1 := fun x => (cof_fix wf af x).2
    -- the cube is a node, at or below level `l`
    obtain ⟨w, rest, hcn⟩ : ∃ w rest, cube = .node false w Edge.ff rest := by
      cases cube with
      | term b => simp [IsCube] at sc; subst sc; exact absurd rfl h2
      | node b w lo rest =>
        obtain ⟨e1, e2, _⟩ := sc; subst e1 e2; exact ⟨w, rest, rfl⟩
    subst hcn
    have sc' := sc
    obtain ⟨_, _, hrest, hlt⟩ := sc
    split
    · -- quantify the top variable
      rename_i htop
      have hw : M.O.var l = w := by
        simp only [top, Option.some.injEq] at htop; rw [← htop, M.O.var_lv]
      subst hw
      have hnot : M.O.var l ∉ cubeVars rest := fun hm => by
        have := cubeVars_lt hrest hlt hm; omega
      have key := fun a => exQ_cons_shannon (F := f.eval) hnot fix0 fix1 a
      refine OpOK.congr ?_ (fun a => (key a).symm)
      exact OpOK.or_cut hT (ih _ _ c (by omega) wf0 hrest hc)
        (fun c' => existsRec M c' (cof M.O (some l) f).2 rest)
        (fun c' hc' => ih _ _ c' (by omega) wf1 hrest hc')
        (fun r wr er => fun _ _ => ⟨wr, fun a => (er a).trans (key a).symm⟩)
    · -- the top variable of `f` is not quantified
      rename_i htop
      have hbelow : lvLt (some l) (top M.O (.node false w Edge.ff rest)) = true := by
        rw [hl] at ss
        simp only [top] at htop ss ⊢
        simp only [lvLt, decide_eq_true_eq, decide_eq_false_iff_not] at ss ⊢
        simp only [Option.some.injEq] at htop
        omega
      have hnot : M.O.var l ∉ cubeVars (.node false w Edge.ff rest) := fun hm => by
        have := cubeVars_lt sc' hbelow hm
        rw [M.O.lv_var] at this; omega
      obtain ⟨w1, e1, c1⟩ := ih _ (.node false w Edge.ff rest) c (by omega) wf1
        sc' hc
      obtain ⟨w0, e0, c0⟩ := ih _ (.node false w Edge.ff rest) _ (by omega) wf0
        sc' c1
      obtain ⟨wr, er⟩ := mk_step (O := M.O) (l := l) w0 w1 e0 e1
        (fun v hv => exQ_indep (cof_indep wf af hv).1 _)
        (fun v hv => exQ_indep (cof_indep wf af hv).2 _)
      have er' := fun a => (er a).trans (exQ_shannon hnot fix0 fix1 a).symm
      exact ⟨wr, er', CacheInv.insert hT c0 (fun _ _ => ⟨wr, er'⟩)⟩

/-- **`exists_rec`** computes existential quantification over the variables
of the cube. -/
theorem existsRec_correct (M : Mgr C) (hT : M.K.Transparent) {c : C} {f cube : Edge}
    (wf : WF M.O f) (hcube : IsCube M.O cube) (hc : CacheInv M.O M.maps M.K c) :
    OpOK M (exQ (cubeVars cube) f.eval) (existsRec M c f cube) :=
  existsRec_spec M hT _ f cube c (Nat.lt_succ_self _) wf hcube hc

/-- **`exists`**. -/
theorem bddExists_correct (M : Mgr C) (hT : M.K.Transparent) {c : C} {f cube : Edge}
    (wf : WF M.O f) (hcube : IsCube M.O cube) (hc : CacheInv M.O M.maps M.K c) :
    OpOK M (exQ (cubeVars cube) f.eval) (bddExists M c f cube) :=
  existsRec_correct M hT wf hcube hc

/-- **`forall`** computes universal quantification. -/
theorem bddForall_correct (M : Mgr C) (hT : M.K.Transparent) {c : C} {f cube : Edge}
    (wf : WF M.O f) (hcube : IsCube M.O cube) (hc : CacheInv M.O M.maps M.K c) :
    OpOK M (fun a => !exQ (cubeVars cube) (fun b => !f.eval b) a)
      (bddForall M c f cube) :=
  (existsRec_correct M hT wf.neg hcube hc).neg.congr fun a =>
    congrArg (!·) (exQ_congr (fun b => eval_neg f b) _ a)

/-! ### `and_exists_rec` -/

theorem lvLt_lvMin {x a b : Option Nat} (h : lvLt x (lvMin a b) = true) :
    lvLt x a = true ∧ lvLt x b = true := by
  cases x <;> cases a <;> cases b <;> simp_all [lvLt, lvMin, Nat.min_def] <;>
    split at h <;> simp_all <;> omega

theorem lvMin_comm (a b : Option Nat) : lvMin a b = lvMin b a := by
  cases a <;> cases b <;> simp [lvMin, Nat.min_comm]

theorem andExistsRec_spec (M : Mgr C) (hT : M.K.Transparent) :
    ∀ (n : Nat) (f g cube0 : Edge) (c : C), f.size + g.size < n → WF M.O f →
    WF M.O g → IsCube M.O cube0 → CacheInv M.O M.maps M.K c →
    OpOK M (exQ (cubeVars cube0) (fun a => f.eval a && g.eval a))
      (andExistsRec M c f g cube0)
  | 0, _, _, _, _, hs, _, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, f, g, cube0, c, hs, wf, wg, hcube, hc => by
    rw [andExistsRec.eq_def]
    by_cases h1 : f = Edge.ff ∨ g = Edge.ff ∨ f = g.neg
    · rw [itePos h1]
      have : ∀ a, (f.eval a && g.eval a) = false := by
        intro a; rcases h1 with e | e | e <;> subst e <;> simp
      refine ⟨trivial, fun a => ?_, hc⟩
      rw [exQ_congr this, exQ_const]; rfl
    rw [iteNeg h1]
    by_cases h2 : f = Edge.tt ∧ g = Edge.tt
    · rw [itePos h2]; obtain ⟨e1, e2⟩ := h2; subst e1 e2
      have e : ∀ a, Edge.tt.eval a =
          exQ (cubeVars cube0) (fun a => Edge.tt.eval a && Edge.tt.eval a) a := by
        intro a
        rw [exQ_congr (F := fun a => Edge.tt.eval a && Edge.tt.eval a)
          (G := fun _ => true) (fun _ => rfl), exQ_const]; rfl
      exact ⟨trivial, e, hc⟩
    rw [iteNeg h2]
    by_cases h3 : cube0 = Edge.tt
    · rw [itePos h3]; subst h3; exact andRec_correct M hT wf wg hc
    rw [iteNeg h3]
    by_cases h4 : f = Edge.tt
    · rw [itePos h4]; subst h4
      exact (existsRec_correct M hT wg hcube hc).congr fun a =>
        exQ_congr (fun b => by simp) _ a
    rw [iteNeg h4]
    by_cases h5 : g = Edge.tt ∨ f = g
    · rw [itePos h5]
      refine (existsRec_correct M hT wf hcube hc).congr fun a =>
        exQ_congr (fun b => ?_) _ a
      rcases h5 with e | e <;> subst e <;> simp
    rw [iteNeg h5]
    have hF : ∀ v, lvLt (some (M.O.lv v)) (lvMin (top M.O f) (top M.O g)) = true →
        Indep (fun a => f.eval a && g.eval a) v := fun v hv =>
      Indep.map2 (· && ·) (indep_of_lt (Nat.le_refl _) wf (lvLt_lvMin hv).1)
        (indep_of_lt (Nat.le_refl _) wg (lvLt_lvMin hv).2)
    obtain ⟨sc, se, ss⟩ := skipCube_spec hF hcube
    dsimp only
    generalize skipCube M.O (lvMin (top M.O f) (top M.O g)) cube0 = cube at sc se ss ⊢
    refine OpOK.congr ?_ (fun a => (se a).symm)
    by_cases h6 : cube = Edge.tt
    · rw [itePos h6]; subst h6; exact andRec_correct M hT wf wg hc
    rw [iteNeg h6]
    have hp := order2_cases M.gt f g
    have wp1 : WF M.O (order2 M.gt f g).1 := by
      rcases hp with e | e <;> rw [e] <;> assumption
    have wp2 : WF M.O (order2 M.gt f g).2 := by
      rcases hp with e | e <;> rw [e] <;> assumption
    have ep : ∀ a, ((order2 M.gt f g).1.eval a && (order2 M.gt f g).2.eval a) =
        (f.eval a && g.eval a) := by
      intro a; rcases hp with e | e <;> rw [e]; simp [Bool.and_comm]
    have epx : ∀ vs a, exQ vs (fun a => (order2 M.gt f g).1.eval a &&
        (order2 M.gt f g).2.eval a) a = exQ vs (fun a => f.eval a && g.eval a) a :=
      fun vs a => exQ_congr ep vs a
    have hmin : lvMin (top M.O (order2 M.gt f g).1) (top M.O (order2 M.gt f g).2) =
        lvMin (top M.O f) (top M.O g) := by
      rcases hp with e | e <;> rw [e]; exact lvMin_comm _ _
    have sp := order2_size M.gt f g
    have hf' : f ≠ Edge.ff := fun e => h1 (Or.inl e)
    obtain ⟨kf, hkf⟩ := top_some (O := M.O) h4 hf'
    split
    · rename_i r hr
      obtain ⟨w, e⟩ := hc _ _ hr wp1 wp2 sc
      exact ⟨w, fun a => (e a).trans (epx _ a), hc⟩
    split
    · rename_i hn; rw [hmin, hkf] at hn; exact absurd hn lvMin_ne_none_left
    rename_i l hl
    have hl2 := hl
    rw [hmin] at hl2
    rw [hl2] at ss
    refine OpOK.congr ?_ (fun a => epx _ a)
    have af := atOrAbove_left hl
    have ag := atOrAbove_right hl
    have hd := cof_dec2 M.O _ _ l hl
    have ih : ∀ x y cube' c', x.size + y.size < f.size + g.size → WF M.O x → WF M.O y →
        IsCube M.O cube' → CacheInv M.O M.maps M.K c' →
        OpOK M (exQ (cubeVars cube') (fun a => x.eval a && y.eval a))
          (andExistsRec M c' x y cube') :=
      fun x y cube' c' hx wx wy hcb hc' =>
        andExistsRec_spec M hT n x y cube' c' (by omega) wx wy hcb hc'
    obtain ⟨wf0, wf1, _, _, _⟩ := cof_spec wp1 af
    obtain ⟨wg0, wg1, _, _, _⟩ := cof_spec wp2 ag
    have fix0 : ∀ x, ((cof M.O (some l) (order2 M.gt f g).1).1.eval x &&
        (cof M.O (some l) (order2 M.gt f g).2).1.eval x) =
        ((order2 M.gt f g).1.eval (upd x (M.O.var l) false) &&
          (order2 M.gt f g).2.eval (upd x (M.O.var l) false)) := fun x => by
      rw [(cof_fix wp1 af x).1, (cof_fix wp2 ag x).1]
    have fix1 : ∀ x, ((cof M.O (some l) (order2 M.gt f g).1).2.eval x &&
        (cof M.O (some l) (order2 M.gt f g).2).2.eval x) =
        ((order2 M.gt f g).1.eval (upd x (M.O.var l) true) &&
          (order2 M.gt f g).2.eval (upd x (M.O.var l) true)) := fun x => by
      rw [(cof_fix wp1 af x).2, (cof_fix wp2 ag x).2]
    obtain ⟨w, rest, hcn⟩ : ∃ w rest, cube = .node false w Edge.ff rest := by
      cases cube with
      | term b => simp [IsCube] at sc; subst sc; exact absurd rfl h6
      | node b w lo rest =>
        obtain ⟨e1, e2, _⟩ := sc; subst e1 e2; exact ⟨w, rest, rfl⟩
    subst hcn
    have sc' := sc
    obtain ⟨_, _, hrest, hlt⟩ := sc
    split
    · rename_i htop
      have hw : M.O.var l = w := by
        simp only [top, Option.some.injEq] at htop; rw [← htop, M.O.var_lv]
      subst hw
      have hnot : M.O.var l ∉ cubeVars rest := fun hm => by
        have := cubeVars_lt hrest hlt hm; omega
      have key := fun a => exQ_cons_shannon (F := fun x => (order2 M.gt f g).1.eval x &&
        (order2 M.gt f g).2.eval x) hnot fix0 fix1 a
      refine OpOK.congr ?_ (fun a => (key a).symm)
      exact OpOK.or_cut hT (ih _ _ _ c (by have := hd.1; omega) wf0 wg0 hrest hc)
        (fun c' => andExistsRec M c' (cof M.O (some l) (order2 M.gt f g).1).2
          (cof M.O (some l) (order2 M.gt f g).2).2 rest)
        (fun c' hc' => ih _ _ _ c' (by have := hd.2; omega) wf1 wg1 hrest hc')
        (fun r wr er => fun _ _ _ => ⟨wr, fun a => (er a).trans (key a).symm⟩)
    · rename_i htop
      have hbelow : lvLt (some l) (top M.O (.node false w Edge.ff rest)) = true := by
        simp only [top] at htop ss ⊢
        simp only [lvLt, decide_eq_true_eq, decide_eq_false_iff_not] at ss ⊢
        simp only [Option.some.injEq] at htop
        omega
      have hnot : M.O.var l ∉ cubeVars (.node false w Edge.ff rest) := fun hm => by
        have := cubeVars_lt sc' hbelow hm
        rw [M.O.lv_var] at this; omega
      obtain ⟨w1, e1, c1⟩ := ih _ _ (.node false w Edge.ff rest) c (by have := hd.2; omega) wf1 wg1
        sc' hc
      obtain ⟨w0, e0, c0⟩ := ih _ _ (.node false w Edge.ff rest) _ (by have := hd.1; omega) wf0 wg0
        sc' c1
      obtain ⟨wr, er⟩ := mk_step (O := M.O) (l := l) w0 w1 e0 e1
        (fun v hv => exQ_indep (Indep.map2 (· && ·) (cof_indep wp1 af hv).1
          (cof_indep wp2 ag hv).1) _)
        (fun v hv => exQ_indep (Indep.map2 (· && ·) (cof_indep wp1 af hv).2
          (cof_indep wp2 ag hv).2) _)
      have er' := fun a => (er a).trans (exQ_shannon (F := fun x =>
        (order2 M.gt f g).1.eval x && (order2 M.gt f g).2.eval x) hnot fix0 fix1 a).symm
      exact ⟨wr, er', CacheInv.insert hT c0 (fun _ _ _ => ⟨wr, er'⟩)⟩

/-- **`and_exists_rec`** computes the relational product. -/
theorem andExistsRec_correct (M : Mgr C) (hT : M.K.Transparent) {c : C}
    {f g cube : Edge} (wf : WF M.O f) (wg : WF M.O g) (hcube : IsCube M.O cube)
    (hc : CacheInv M.O M.maps M.K c) :
    OpOK M (exQ (cubeVars cube) (fun a => f.eval a && g.eval a))
      (andExistsRec M c f g cube) :=
  andExistsRec_spec M hT _ f g cube c (Nat.lt_succ_self _) wf wg hcube hc

/-- **`and_exists`**. -/
theorem bddAndExists_correct (M : Mgr C) (hT : M.K.Transparent) {c : C}
    {f g cube : Edge} (wf : WF M.O f) (wg : WF M.O g) (hcube : IsCube M.O cube)
    (hc : CacheInv M.O M.maps M.K c) :
    OpOK M (exQ (cubeVars cube) (fun a => f.eval a && g.eval a))
      (bddAndExists M c f g cube) :=
  andExistsRec_correct M hT wf wg hcube hc

/-! ### `cube` -/

/-- Levels strictly decreasing along the list, as `std::sort` with
`var_level[a] > var_level[b]` and `std::unique` leave it. -/
def Decreasing (O : Order) : List Nat → Prop
  | [] => True
  | [_] => True
  | v :: w :: vs => O.lv w < O.lv v ∧ Decreasing O (w :: vs)

theorem Decreasing.lt {O : Order} : ∀ {v : Nat} {vs : List Nat},
    Decreasing O (v :: vs) → ∀ x ∈ vs, O.lv x < O.lv v
  | _, [], _, _, hx => absurd hx List.not_mem_nil
  | _, _ :: _, ⟨h1, h2⟩, x, hx => by
    rcases List.mem_cons.1 hx with e | e
    · subst e; exact h1
    · exact Nat.lt_trans (Decreasing.lt h2 x e) h1

theorem cubeOf_aux (O : Order) : ∀ (vs : List Nat) (r : Edge), IsCube O r →
    (∀ v ∈ vs, lvLt (some (O.lv v)) (top O r) = true) → Decreasing O vs →
    IsCube O (vs.foldl (fun r v => mk v Edge.ff r) r) ∧
      cubeVars (vs.foldl (fun r v => mk v Edge.ff r) r) = vs.reverse ++ cubeVars r
  | [], r, hr, _, _ => ⟨hr, rfl⟩
  | v :: vs, r, hr, hlt, hd => by
    have hne : Edge.ff ≠ r := fun e => hr.ne_ff e.symm
    have hm : mk v Edge.ff r = .node false v Edge.ff r := by
      simp [mk, hne, hr.compl]
    have hmc : IsCube O (mk v Edge.ff r) := by
      rw [hm]; exact ⟨rfl, rfl, hr, hlt v (List.mem_cons_self ..)⟩
    have hlt' : ∀ w ∈ vs, lvLt (some (O.lv w)) (top O (mk v Edge.ff r)) = true := by
      intro w hw; rw [hm]
      simp only [top, lvLt, decide_eq_true_eq]
      exact Decreasing.lt hd w hw
    have hd' : Decreasing O vs := by
      cases vs with
      | nil => trivial
      | cons _ _ => exact hd.2
    obtain ⟨h1, h2⟩ := cubeOf_aux O vs _ hmc hlt' hd'
    refine ⟨h1, ?_⟩
    simp only [List.foldl_cons] at h1 ⊢
    rw [h2, hm]; simp [cubeVars]

/-- **`cube`**: on a list sorted by strictly decreasing level, the loop
builds a cube whose variables are those of the list. -/
theorem cubeOf_isCube (O : Order) (vs : List Nat) (hd : Decreasing O vs) :
    IsCube O (cubeOf vs) ∧ cubeVars (cubeOf vs) = vs.reverse := by
  have := cubeOf_aux O vs Edge.tt rfl (fun _ _ => rfl) hd
  simpa [cubeOf, cubeVars, Edge.tt] using this

end HwBdd
