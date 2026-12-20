/-
Module: Proof — `restrict_rec`

`restrictRec_correct`: for well-formed `f`, `c` and a correct computed
table, `restrict_rec(f, c)` returns a well-formed edge that

* agrees with `f` wherever `c` holds, and
* depends on no variable that `f` does not depend on (`SuppSub`),

and the table stays correct.  The model's guard on the `lc < lf` recursion
(see `Impl/Restrict.lean`) always holds.

The specification does not determine the result outside the care set, so
it does not by itself show that `substitute` (which uses
`restrict_care(where, v)` as the cofactor `where[v := 1]`) is correct: that
needs the additional fact that for a literal care set the result does not
depend on the literal's variable.  This is not proved here.
-/

import HwBdd.Proof.Apply
import HwBdd.Impl.Restrict

namespace HwBdd

open Edge

variable {C : Type}

/-- What `restrict_rec(f, c)` must return. -/
def RestrictOK (M : Mgr C) (f c : Edge) (p : Edge × C) : Prop :=
  WF M.O p.1 ∧ (∀ a, c.eval a = true → p.1.eval a = f.eval a) ∧ SuppSub f p.1 ∧
    CacheInv M.O M.maps M.K p.2

theorem indep_ite_var {F0 F1 : BoolFun} {v w : Nat} (hvw : w ≠ v) (h0 : Indep F0 w)
    (h1 : Indep F1 w) : Indep (fun a => if a v then F1 a else F0 a) w := by
  intro a b; simp only [upd_ne a b (Ne.symm hvw), h0 a b, h1 a b]

/-- The cofactors of `f` depend only on variables `f` depends on. -/
theorem cof_suppSub {O : Order} {l : Nat} {f : Edge} (w : WF O f) (h : AtOrAbove O l f)
    {u : Nat} (hu : Indep f.eval u) :
    Indep (cof O (some l) f).1.eval u ∧ Indep (cof O (some l) f).2.eval u :=
  ⟨Indep.congr (fun a => (cof_fix w h a).1.symm) (hu.fix false),
   Indep.congr (fun a => (cof_fix w h a).2.symm) (hu.fix true)⟩

theorem restrictRec_spec (M : Mgr C) (hT : M.K.Transparent) :
    ∀ (n m : Nat) (f c : Edge) (cc : C), f.size < n →
    gap (top M.O f) (top M.O c) < m → WF M.O f → WF M.O c →
    CacheInv M.O M.maps M.K cc → RestrictOK M f c (restrictRec M cc f c) := by
  intro n
  induction n with
  | zero => intro m f c cc hs; exact absurd hs (Nat.not_lt_zero _)
  | succ n ihn =>
  intro m
  induction m with
  | zero => intro f c cc _ hg; exact absurd hg (Nat.not_lt_zero _)
  | succ m ihm =>
  intro f c cc hs hg wf wc hcc
  rw [restrictRec.eq_def]
  by_cases h1 : c = Edge.tt ∨ f.isTerm
  · rw [itePos h1]; exact ⟨wf, fun _ _ => rfl, fun _ h => h, hcc⟩
  rw [iteNeg h1]
  by_cases h2 : c = Edge.ff
  · rw [itePos h2]; exact ⟨wf, fun _ _ => rfl, fun _ h => h, hcc⟩
  rw [iteNeg h2]
  by_cases h3 : f = c
  · rw [itePos h3]; subst h3
    exact ⟨trivial, fun a ha => ha.symm, fun _ _ => Indep.const true _, hcc⟩
  rw [iteNeg h3]
  by_cases h4 : f = c.neg
  · rw [itePos h4]; subst h4
    exact ⟨trivial, fun a ha => by simp [ha], fun _ _ => Indep.const false _, hcc⟩
  rw [iteNeg h4]
  obtain ⟨b, v0, lo0, hi0, hf⟩ : ∃ b v lo hi, f = .node b v lo hi := by
    cases f with
    | term _ => simp [isTerm] at h1
    | node b v lo hi => exact ⟨b, v, lo, hi, rfl⟩
  obtain ⟨lf, hlf⟩ : ∃ l, top M.O f = some l := ⟨_, by rw [hf]; rfl⟩
  obtain ⟨lc, hlc⟩ := top_some (O := M.O) (fun e => h1 (Or.inl e)) h2
  split
  rotate_left
  · rename_i hno; exact absurd hlc (hno lf lc hlf)
  rename_i lf' lc' hlf' hlc'
  rw [hlf] at hlf'; cases hlf'
  rw [hlc] at hlc'; cases hlc'
  split
  · -- `lc < lf`: quantify the top variable of `c`
    rename_i hlt
    have ac : AtOrAbove M.O lc c := Or.inl hlc
    obtain ⟨wc0, wc1, _, _, ec⟩ := cof_spec wc ac
    obtain ⟨wq, eq, cq⟩ := (andRec_correct M hT wc0.neg wc1.neg hcc).neg
    have eor : ∀ a, (andRec M cc (cof M.O (some lc) c).1.neg
        (cof M.O (some lc) c).2.neg).1.neg.eval a =
        ((cof M.O (some lc) c).1.eval a || (cof M.O (some lc) c).2.eval a) := by
      intro a; rw [eq a]; simp
    have hguard := lt_top_of_eval wq eor (fun v hv =>
      Indep.map2 (· || ·) (cof_indep wc ac hv).1 (cof_indep wc ac hv).2)
    dsimp only
    rw [ditePos hguard]
    have hgap : gap (top M.O f) (top M.O (andRec M cc (cof M.O (some lc) c).1.neg
        (cof M.O (some lc) c).2.neg).1.neg) < m := by
      rw [hlf]; rw [hlf, hlc] at hg; simp only [gap] at hg
      revert hguard
      cases top M.O (andRec M cc (cof M.O (some lc) c).1.neg
        (cof M.O (some lc) c).2.neg).1.neg with
      | none => intro; simp [gap]; omega
      | some k => intro hk; simp [gap, lvLt] at hk ⊢; omega
    obtain ⟨wr, er, sr, cr⟩ := ihm f _ _ hs hgap wf wq cq
    refine ⟨wr, fun a ha => er a ?_, sr, cr⟩
    rw [eor a]
    rw [ec a] at ha
    revert ha; split <;> simp_all
  · rename_i hlt
    dsimp only
    split
    · rename_i r hr
      obtain ⟨w, e, s⟩ := hcc _ _ hr wf wc
      exact ⟨w, e, s, hcc⟩
    rename_i hmiss
    have af : AtOrAbove M.O lf f := Or.inl hlf
    have ac : AtOrAbove M.O lf c := by
      by_cases e : lc = lf
      · subst e; exact Or.inl hlc
      · right; rw [hlc]; simp [lvLt]; omega
    have fs := cof_size_lt M.O lf f hlf
    obtain ⟨wf0, wf1, _, _, ef⟩ := cof_spec wf af
    obtain ⟨wc0, wc1, _, _, ec⟩ := cof_spec wc ac
    have ihf : ∀ x y cc', x.size < f.size → WF M.O x → WF M.O y →
        CacheInv M.O M.maps M.K cc' → RestrictOK M x y (restrictRec M cc' x y) :=
      fun x y cc' hx wx wy hc' => ihn _ x y cc' (by omega) (Nat.lt_succ_self _) wx wy hc'
    -- `f` depends on its top variable
    have hdep : ∀ u, Indep f.eval u → u ≠ M.O.var lf := by
      intro u hu e; subst e
      subst hf
      simp only [top, Option.some.injEq] at hlf
      subst hlf
      rw [M.O.var_lv] at hu
      exact top_essential wf hu
    split
    · rename_i h0
      obtain ⟨wq, eq, sq, cq⟩ := ihf _ _ cc fs.2 wf1 wc1 hcc
      have agree : ∀ a, c.eval a = true → (restrictRec M cc (cof M.O (some lf) f).2
          (cof M.O (some lf) c).2).1.eval a = f.eval a := by
        intro a ha
        rw [ec a, h0] at ha
        rw [ef a]
        cases hv : a (M.O.var lf)
        · simp [hv] at ha
        · simp only [hv, ite_true] at ha ⊢; exact eq a ha
      have supp : SuppSub f (restrictRec M cc (cof M.O (some lf) f).2
          (cof M.O (some lf) c).2).1 :=
        fun u hu => sq u (cof_suppSub wf af hu).2
      exact ⟨wq, agree, supp, CacheInv.insert hT cq (fun _ _ => ⟨wq, agree, supp⟩)⟩
    split
    · rename_i _ h1'
      obtain ⟨wq, eq, sq, cq⟩ := ihf _ _ cc fs.1 wf0 wc0 hcc
      have agree : ∀ a, c.eval a = true → (restrictRec M cc (cof M.O (some lf) f).1
          (cof M.O (some lf) c).1).1.eval a = f.eval a := by
        intro a ha
        rw [ec a, h1'] at ha
        rw [ef a]
        cases hv : a (M.O.var lf)
        · simp only [hv, Bool.false_eq_true, ite_false] at ha ⊢; exact eq a ha
        · simp [hv] at ha
      have supp : SuppSub f (restrictRec M cc (cof M.O (some lf) f).1
          (cof M.O (some lf) c).1).1 :=
        fun u hu => sq u (cof_suppSub wf af hu).1
      exact ⟨wq, agree, supp, CacheInv.insert hT cq (fun _ _ => ⟨wq, agree, supp⟩)⟩
    · obtain ⟨w1, e1, s1, c1⟩ := ihf _ _ cc fs.2 wf1 wc1 hcc
      obtain ⟨w0, e0, s0, c0⟩ := ihf _ _ _ fs.1 wf0 wc0 c1
      have i0 : ∀ u, M.O.lv u ≤ lf → Indep (restrictRec M (restrictRec M cc
          (cof M.O (some lf) f).2 (cof M.O (some lf) c).2).2 (cof M.O (some lf) f).1
          (cof M.O (some lf) c).1).1.eval u :=
        fun u hu => s0 u (cof_indep wf af hu).1
      have i1 : ∀ u, M.O.lv u ≤ lf → Indep (restrictRec M cc (cof M.O (some lf) f).2
          (cof M.O (some lf) c).2).1.eval u :=
        fun u hu => s1 u (cof_indep wf af hu).2
      obtain ⟨wr, er⟩ := mk_step (O := M.O) (l := lf) w0 w1 (fun _ => rfl) (fun _ => rfl)
        i0 i1
      have agree : ∀ a, c.eval a = true → (mk (M.O.var lf) (restrictRec M (restrictRec M cc
          (cof M.O (some lf) f).2 (cof M.O (some lf) c).2).2 (cof M.O (some lf) f).1
          (cof M.O (some lf) c).1).1 (restrictRec M cc (cof M.O (some lf) f).2
          (cof M.O (some lf) c).2).1).eval a = f.eval a := by
        intro a ha
        rw [er a, ef a]
        rw [ec a] at ha
        cases hv : a (M.O.var lf)
        · simp only [hv, Bool.false_eq_true, ite_false] at ha ⊢; exact e0 a ha
        · simp only [hv, ite_true] at ha ⊢; exact e1 a ha
      have supp : SuppSub f (mk (M.O.var lf) (restrictRec M (restrictRec M cc
          (cof M.O (some lf) f).2 (cof M.O (some lf) c).2).2 (cof M.O (some lf) f).1
          (cof M.O (some lf) c).1).1 (restrictRec M cc (cof M.O (some lf) f).2
          (cof M.O (some lf) c).2).1) := by
        intro u hu
        exact Indep.congr (fun a => (er a).symm)
          (indep_ite_var (hdep u hu) (s0 u (cof_suppSub wf af hu).1)
            (s1 u (cof_suppSub wf af hu).2))
      exact ⟨wr, agree, supp, CacheInv.insert hT c0 (fun _ _ => ⟨wr, agree, supp⟩)⟩

/-- **`restrict_rec`** (Coudert–Madre restrict) agrees with `f` on the care
set, introduces no variable, and returns a well-formed edge. -/
theorem restrictRec_correct (M : Mgr C) (hT : M.K.Transparent) {cc : C} {f c : Edge}
    (wf : WF M.O f) (wc : WF M.O c) (hcc : CacheInv M.O M.maps M.K cc) :
    RestrictOK M f c (restrictRec M cc f c) :=
  restrictRec_spec M hT _ _ f c cc (Nat.lt_succ_self _) (Nat.lt_succ_self _) wf wc hcc

/-- **`restrict_care`**. -/
theorem bddRestrict_correct (M : Mgr C) (hT : M.K.Transparent) {cc : C} {f c : Edge}
    (wf : WF M.O f) (wc : WF M.O c) (hcc : CacheInv M.O M.maps M.K cc) :
    RestrictOK M f c (bddRestrict M cc f c) :=
  restrictRec_correct M hT wf wc hcc

end HwBdd
