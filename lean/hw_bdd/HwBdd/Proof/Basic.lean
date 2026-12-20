/-
Module: Proof — basic lemmas

Assignments, independence, quantification, complement edges, levels.
-/

import HwBdd.Impl.Mgr

namespace HwBdd

/-! ### `if` -/

theorem itePos {c : Prop} [Decidable c] (h : c) {α : Sort _} {t e : α} :
    (if c then t else e) = t := by simp [h]

theorem iteNeg {c : Prop} [Decidable c] (h : ¬c) {α : Sort _} {t e : α} :
    (if c then t else e) = e := by simp [h]

theorem ditePos {c : Prop} [Decidable c] (h : c) {α : Sort _} {t : c → α}
    {e : ¬c → α} : dite c t e = t h := by simp [h]

theorem diteNeg {c : Prop} [Decidable c] (h : ¬c) {α : Sort _} {t : c → α}
    {e : ¬c → α} : dite c t e = e h := by simp [h]

/-! ### Assignments -/

@[simp] theorem upd_same (a : Assign) (v : Nat) (b : Bool) : upd a v b v = b := by
  simp [upd]

theorem upd_ne (a : Assign) {v w : Nat} (b : Bool) (h : w ≠ v) :
    upd a v b w = a w := by
  simp [upd, h]

@[simp] theorem upd_upd (a : Assign) (v : Nat) (b b' : Bool) :
    upd (upd a v b) v b' = upd a v b' := by
  funext w; simp only [upd]; split <;> rfl

theorem upd_comm (a : Assign) {v w : Nat} (b b' : Bool) (h : v ≠ w) :
    upd (upd a v b) w b' = upd (upd a w b') v b := by
  funext x; simp only [upd]
  by_cases hw : x = w <;> by_cases hv : x = v
  · exact absurd (hv ▸ hw) h
  · subst hw; simp [hv]
  · subst hv; simp [hw]
  · simp [hw, hv]

@[simp] theorem upd_self (a : Assign) (v : Nat) : upd a v (a v) = a := by
  funext w; simp only [upd]; split <;> simp_all

/-! ### Independence -/

theorem Indep.const (b : Bool) (v : Nat) : Indep (fun _ => b) v :=
  fun _ _ => rfl

theorem Indep.map2 {F G : BoolFun} {v : Nat} (op : Bool → Bool → Bool)
    (hF : Indep F v) (hG : Indep G v) : Indep (fun a => op (F a) (G a)) v := by
  intro a b; simp only [hF a b, hG a b]

theorem Indep.map3 {F G H : BoolFun} {v : Nat} (op : Bool → Bool → Bool → Bool)
    (hF : Indep F v) (hG : Indep G v) (hH : Indep H v) :
    Indep (fun a => op (F a) (G a) (H a)) v := by
  intro a b; simp only [hF a b, hG a b, hH a b]

theorem Indep.congr {F G : BoolFun} {v : Nat} (h : ∀ a, F a = G a)
    (hF : Indep F v) : Indep G v := by
  intro a b; rw [← h, ← h]; exact hF a b

theorem Indep.upd_any {F : BoolFun} {v : Nat} (hF : Indep F v) (a : Assign)
    (b b' : Bool) : F (upd a v b) = F (upd a v b') := by
  rw [hF, hF]

/-- `F` with `w` fixed to `b` is still independent of `v`. -/
theorem Indep.fix {F : BoolFun} {v w : Nat} (hF : Indep F v) (b : Bool) :
    Indep (fun a => F (upd a w b)) v := by
  intro a b'
  by_cases h : v = w
  · subst h; simp
  · simp only; rw [upd_comm a b' b h, hF]

/-- The function with `v` fixed does not depend on `v`. -/
theorem Indep.fixed (F : BoolFun) (v : Nat) (b : Bool) :
    Indep (fun a => F (upd a v b)) v := by
  intro a b'; simp

/-! ### Quantification -/

theorem exists1_of_indep {F : BoolFun} {v : Nat} (h : Indep F v) (a : Assign) :
    exists1 v F a = F a := by
  simp [exists1, h a]

theorem exists1_indep_self (F : BoolFun) (v : Nat) : Indep (exists1 v F) v := by
  intro a b; simp [exists1]

theorem exists1_indep {F : BoolFun} {v w : Nat} (h : Indep F v) :
    Indep (exists1 w F) v := by
  by_cases hvw : v = w
  · subst hvw; exact exists1_indep_self F v
  · intro a b
    simp only [exists1]
    rw [upd_comm a b false hvw, upd_comm a b true hvw, h, h]

theorem exQ_indep {F : BoolFun} {v : Nat} (h : Indep F v) :
    ∀ vs, Indep (exQ vs F) v
  | [] => h
  | _ :: vs => exists1_indep (exQ_indep h vs)

theorem exQ_congr {F G : BoolFun} (h : ∀ a, F a = G a) (vs : List Nat) (a : Assign) :
    exQ vs F a = exQ vs G a := by
  have : F = G := funext h
  subst this; rfl

theorem exQ_const (b : Bool) : ∀ (vs : List Nat) (a : Assign),
    exQ vs (fun _ => b) a = b
  | [], _ => rfl
  | v :: vs, a => by simp [exQ, exists1, exQ_const b vs]

/-- Fixing a variable that is not quantified commutes with quantification. -/
theorem exQ_upd {v : Nat} (b : Bool) : ∀ (vs : List Nat), v ∉ vs →
    ∀ (F : BoolFun) (a : Assign),
    exQ vs F (upd a v b) = exQ vs (fun x => F (upd x v b)) a
  | [], _, _, _ => rfl
  | w :: vs, hv, F, a => by
    have hvw : v ≠ w := fun h => hv (h ▸ List.mem_cons_self ..)
    have hvs : v ∉ vs := fun h => hv (List.mem_cons_of_mem _ h)
    simp only [exQ, exists1]
    rw [upd_comm a b false hvw, upd_comm a b true hvw,
      exQ_upd b vs hvs F, exQ_upd b vs hvs F]

/-- Quantifying a variable the function does not depend on changes nothing. -/
theorem exQ_cons_of_indep {F : BoolFun} {v : Nat} (h : Indep F v) (vs : List Nat)
    (a : Assign) : exQ (v :: vs) F a = exQ vs F a :=
  exists1_of_indep (exQ_indep h vs) a

/-- `exQ` is quantification over the set of the listed variables, so the
order and repetitions of the list do not matter. -/
theorem exQ_iff (vs : List Nat) (F : BoolFun) (a : Assign) :
    exQ vs F a = true ↔ ExSet (· ∈ vs) F a := by
  induction vs generalizing a with
  | nil =>
    constructor
    · intro h; exact ⟨a, fun _ _ => rfl, h⟩
    · rintro ⟨b, hb, hF⟩
      have : b = a := funext fun v => hb v (List.not_mem_nil)
      subst this; exact hF
  | cons v vs ih =>
    simp only [exQ, exists1, Bool.or_eq_true]
    constructor
    · intro h
      have key : ∀ c, exQ vs F (upd a v c) = true → ExSet (· ∈ v :: vs) F a := by
        intro c hc
        obtain ⟨b, hb, hF⟩ := (ih _).1 hc
        refine ⟨b, fun w hw => ?_, hF⟩
        have hw1 : w ≠ v := fun e => hw (e ▸ List.mem_cons_self ..)
        have hw2 : w ∉ vs := fun e => hw (List.mem_cons_of_mem _ e)
        rw [hb w hw2, upd_ne a _ hw1]
      rcases h with h | h
      · exact key false h
      · exact key true h
    · rintro ⟨b, hb, hF⟩
      have hext : ExSet (· ∈ vs) F (upd a v (b v)) := by
        refine ⟨b, fun w hw => ?_, hF⟩
        by_cases hwv : w = v
        · subst hwv; simp
        · rw [upd_ne a _ hwv]
          exact hb w (fun hm => by
            rcases List.mem_cons.1 hm with e | e
            · exact hwv e
            · exact hw e)
      have := (ih _).2 hext
      cases hbv : b v
      · left; rw [hbv] at this; exact this
      · right; rw [hbv] at this; exact this

/-! ### Complement edges -/

namespace Edge

@[simp] theorem eval_cx (e : Edge) (b : Bool) (a : Assign) :
    (e.cx b).eval a = (b ^^ e.eval a) := by
  cases e with
  | term c => cases c <;> cases b <;> rfl
  | node c v lo hi =>
    simp only [cx, eval]; cases b <;> cases c <;> simp

@[simp] theorem eval_neg (e : Edge) (a : Assign) : e.neg.eval a = !e.eval a := by
  simp [neg]

@[simp] theorem compl_cx (e : Edge) (b : Bool) : (e.cx b).compl = (e.compl ^^ b) := by
  cases e <;> rfl

@[simp] theorem cx_cx (e : Edge) (b b' : Bool) : (e.cx b).cx b' = e.cx (b ^^ b') := by
  cases e <;> simp [cx]

@[simp] theorem cx_false (e : Edge) : e.cx false = e := by
  cases e <;> simp [cx]

theorem cx_inj {e e' : Edge} {b : Bool} (h : e.cx b = e'.cx b) : e = e' := by
  have := congrArg (fun x => x.cx b) h
  simpa using this

@[simp] theorem neg_neg (e : Edge) : e.neg.neg = e := by simp [neg]

theorem neg_ne_self (e : Edge) : e.neg ≠ e := by
  cases e with
  | term c => cases c <;> simp [neg, cx]
  | node c v lo hi => cases c <;> simp [neg, cx]

@[simp] theorem eval_reg (e : Edge) (a : Assign) : e.reg.eval a = (e.compl ^^ e.eval a) := by
  simp [reg]

@[simp] theorem compl_reg (e : Edge) : e.reg.compl = false := by
  simp [reg]

@[simp] theorem eval_tt (a : Assign) : Edge.tt.eval a = true := rfl
@[simp] theorem eval_ff (a : Assign) : Edge.ff.eval a = false := rfl

end Edge

@[simp] theorem top_cx (O : Order) (e : Edge) (b : Bool) : top O (e.cx b) = top O e := by
  cases e <;> rfl

@[simp] theorem top_neg (O : Order) (e : Edge) : top O e.neg = top O e := top_cx O e true

@[simp] theorem top_reg (O : Order) (e : Edge) : top O e.reg = top O e := top_cx O e _

theorem WF.cx {O : Order} {e : Edge} (h : WF O e) (b : Bool) : WF O (e.cx b) := by
  cases e with
  | term c => trivial
  | node c v lo hi => exact h

theorem WF.neg {O : Order} {e : Edge} (h : WF O e) : WF O e.neg := h.cx true

theorem WF.reg {O : Order} {e : Edge} (h : WF O e) : WF O e.reg := h.cx _

@[simp] theorem WF_tt (O : Order) : WF O Edge.tt := trivial
@[simp] theorem WF_ff (O : Order) : WF O Edge.ff := trivial

/-! ### Levels -/

theorem Order.lv_inj (O : Order) {v w : Nat} (h : O.lv v = O.lv w) : v = w := by
  rw [← O.var_lv v, ← O.var_lv w, h]

theorem lvLt_trans {a b c : Option Nat} (h1 : lvLt a b = true) (h2 : lvLt b c = true) :
    lvLt a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [lvLt] <;> omega

theorem lvLt_some_some {a b : Nat} : lvLt (some a) (some b) = true ↔ a < b := by
  simp [lvLt]

@[simp] theorem lvLt_none (a : Nat) : lvLt (some a) none = true := rfl

theorem lvLt_irrefl (a : Option Nat) : lvLt a a = false := by
  cases a <;> simp [lvLt]

theorem lvLt_of_le_of_lt {n m : Nat} {b : Option Nat} (h1 : n ≤ m)
    (h2 : lvLt (some m) b = true) : lvLt (some n) b = true := by
  cases b <;> simp_all [lvLt]; omega

/-- From `l = min(top f, top g)`: the top of `f` is at `l` or below. -/
theorem lvMin_le_left {a b : Option Nat} {n : Nat} (h : lvMin a b = some n) :
    a = some n ∨ lvLt (some n) a = true := by
  cases a with
  | none => right; rfl
  | some x =>
    cases b with
    | none => left; exact h
    | some y =>
      simp only [lvMin, Option.some.injEq] at h
      subst h
      by_cases hxy : x ≤ y
      · left; simp [hxy]
      · right; simp [lvLt, Nat.min_def, hxy]; omega

theorem lvMin_le_right {a b : Option Nat} {n : Nat} (h : lvMin a b = some n) :
    b = some n ∨ lvLt (some n) b = true := by
  cases a with
  | none => left; exact h
  | some x =>
    cases b with
    | none => right; rfl
    | some y =>
      simp only [lvMin, Option.some.injEq] at h
      subst h
      by_cases hxy : x ≤ y
      · by_cases hyx : y ≤ x
        · left; simp [hxy]; omega
        · right; simp [lvLt, hxy]; omega
      · left; simp [Nat.min_def, hxy]

end HwBdd
