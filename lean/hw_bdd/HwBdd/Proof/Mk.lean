/-
Module: Proof — `mk`, `COFACTORS`, and the computed table

* `mk_eval`: `mk(v, lo, hi)` denotes `ite(v, hi, lo)`, unconditionally;
* `mk_wf`: it is well-formed if `lo` and `hi` are, and both are below the
  level of `v` (the precondition every caller establishes);
* `cof_spec`: the cofactors with respect to a level at or above the top of a
  well-formed edge are well-formed, below that level, and give the Shannon
  expansion;
* `mk_step2`, `mk_step3`: the common recursive step of `and_rec`, `xor_rec`
  and `ite_rec`;
* `CacheInv.insert`: inserting a correct entry keeps every entry correct
  (this uses assumption C1, `Transparent`).
-/

import HwBdd.Proof.Canon

namespace HwBdd

open Edge

/-! ### `mk` -/

theorem mk_eval (v : Nat) (lo hi : Edge) (a : Assign) :
    (mk v lo hi).eval a = if a v then hi.eval a else lo.eval a := by
  unfold mk
  split
  · rename_i h; subst h; split <;> rfl
  · simp only [eval, eval_cx]
    split <;> cases hi.compl <;> simp

theorem mk_wf {O : Order} {v : Nat} {lo hi : Edge} (wl : WF O lo) (wh : WF O hi)
    (ll : lvLt (some (O.lv v)) (top O lo) = true)
    (lh : lvLt (some (O.lv v)) (top O hi) = true) : WF O (mk v lo hi) := by
  unfold mk
  split
  · exact wl
  · rename_i hne
    refine ⟨wl.cx _, wh.cx _, by simp, fun h => hne (cx_inj h), ?_, ?_⟩
    · rw [top_cx]; exact ll
    · rw [top_cx]; exact lh

theorem mk_compl {v : Nat} {lo hi : Edge} (h : hi.compl = false) :
    (mk v lo hi).compl = false := by
  unfold mk
  split
  · rename_i e; subst e; exact h
  · show hi.compl = false; exact h

theorem mk_top_ne {O : Order} {v : Nat} {lo hi : Edge} (h : lo ≠ hi) :
    top O (mk v lo hi) = some (O.lv v) := by
  simp [mk, h, top]

theorem mk_eq_of_eq {v : Nat} {lo hi : Edge} (h : lo = hi) : mk v lo hi = lo := by
  simp [mk, h]

/-! ### `COFACTORS` -/

/-- The level `l` is at or above the top of `f`. -/
def AtOrAbove (O : Order) (l : Nat) (f : Edge) : Prop :=
  top O f = some l ∨ lvLt (some l) (top O f) = true

theorem cof_spec {O : Order} {l : Nat} {f : Edge} (w : WF O f) (h : AtOrAbove O l f) :
    WF O (cof O (some l) f).1 ∧ WF O (cof O (some l) f).2 ∧
    lvLt (some l) (top O (cof O (some l) f).1) = true ∧
    lvLt (some l) (top O (cof O (some l) f).2) = true ∧
    ∀ a, f.eval a =
      if a (O.var l) then (cof O (some l) f).2.eval a else (cof O (some l) f).1.eval a := by
  by_cases ht : top O f = some l
  · cases f with
    | term _ => simp [top] at ht
    | node c v lo hi =>
      simp only [top, Option.some.injEq] at ht
      have hv : O.var l = v := by rw [← ht, O.var_lv]
      have hc : cof O (some l) (.node c v lo hi) = (lo.cx c, hi.cx c) := by
        simp [cof, top, ht]
      rw [hc]
      obtain ⟨wl, wh, _, _, ll, lh⟩ := w
      refine ⟨wl.cx c, wh.cx c, ?_, ?_, ?_⟩
      · rw [top_cx, ← ht]; exact ll
      · rw [top_cx, ← ht]; exact lh
      · intro a; rw [hv]; simp only [eval, eval_cx]; split <;> rfl
  · have hlt : lvLt (some l) (top O f) = true := h.resolve_left ht
    simp only [cof, ht, ite_false]
    exact ⟨w, w, hlt, hlt, fun a => by split <;> rfl⟩

theorem cof_indep {O : Order} {l : Nat} {f : Edge} (w : WF O f) (h : AtOrAbove O l f)
    {v : Nat} (hv : O.lv v ≤ l) :
    Indep (cof O (some l) f).1.eval v ∧ Indep (cof O (some l) f).2.eval v := by
  obtain ⟨w0, w1, l0, l1, _⟩ := cof_spec w h
  exact ⟨indep_of_lt hv w0 l0, indep_of_lt hv w1 l1⟩

/-- The cofactors are `f` with the variable at level `l` fixed. -/
theorem cof_fix {O : Order} {l : Nat} {f : Edge} (w : WF O f) (h : AtOrAbove O l f)
    (a : Assign) :
    (cof O (some l) f).1.eval a = f.eval (upd a (O.var l) false) ∧
    (cof O (some l) f).2.eval a = f.eval (upd a (O.var l) true) := by
  obtain ⟨_, _, _, _, he⟩ := cof_spec w h
  obtain ⟨i0, i1⟩ := cof_indep w h (Nat.le_of_eq (O.lv_var l))
  rw [he, he]; simp [i0 a, i1 a]

theorem atOrAbove_left {O : Order} {f g : Edge} {l : Nat}
    (h : lvMin (top O f) (top O g) = some l) : AtOrAbove O l f := lvMin_le_left h

theorem atOrAbove_right {O : Order} {f g : Edge} {l : Nat}
    (h : lvMin (top O f) (top O g) = some l) : AtOrAbove O l g := lvMin_le_right h

theorem lvMin_none {a b : Option Nat} (h : lvMin a b = none) : a = none ∧ b = none := by
  cases a <;> cases b <;> simp_all [lvMin]

theorem ge_trans {l : Nat} {x y : Option Nat}
    (h1 : x = some l ∨ lvLt (some l) x = true)
    (h2 : ∀ m, x = some m → y = some m ∨ lvLt (some m) y = true)
    (h3 : x = none → y = none) :
    y = some l ∨ lvLt (some l) y = true := by
  cases hx : x with
  | none => right; rw [h3 hx]; rfl
  | some m =>
    rcases h2 m hx with e | e
    · rw [hx] at h1; rw [e]
      rcases h1 with e1 | e1
      · left; exact e1.symm ▸ rfl
      · right; exact e1
    · rw [hx] at h1
      rcases h1 with e1 | e1
      · simp at e1; subst e1; right; exact e
      · right; exact lvLt_trans e1 e

theorem atOrAbove_of_min3 {O : Order} {f g h : Edge} {l : Nat}
    (hl : lvMin (top O f) (lvMin (top O g) (top O h)) = some l) :
    AtOrAbove O l f ∧ AtOrAbove O l g ∧ AtOrAbove O l h := by
  have hr := lvMin_le_right hl
  refine ⟨lvMin_le_left hl, ?_, ?_⟩
  · exact ge_trans hr (fun m hm => lvMin_le_left hm) (fun hn => (lvMin_none hn).1)
  · exact ge_trans hr (fun m hm => lvMin_le_right hm) (fun hn => (lvMin_none hn).2)

/-- An edge that is neither constant has a top level. -/
theorem top_some {O : Order} {f : Edge} (h1 : f ≠ Edge.tt) (h2 : f ≠ Edge.ff) :
    ∃ k, top O f = some k := by
  cases f with
  | term c => cases c <;> simp_all [Edge.tt, Edge.ff]
  | node c v _ _ => exact ⟨_, rfl⟩

theorem lvMin_ne_none_left {a : Nat} {b : Option Nat} : lvMin (some a) b ≠ none := by
  cases b <;> simp [lvMin]

/-! ### The recursive step -/

/-- The result of `mk` in the recursive step of an operation. -/
theorem mk_step {O : Order} {l : Nat} {r0 r1 : Edge} {H0 H1 : BoolFun}
    (w0 : WF O r0) (w1 : WF O r1) (e0 : ∀ a, r0.eval a = H0 a)
    (e1 : ∀ a, r1.eval a = H1 a) (i0 : ∀ v, O.lv v ≤ l → Indep H0 v)
    (i1 : ∀ v, O.lv v ≤ l → Indep H1 v) :
    WF O (mk (O.var l) r0 r1) ∧
      ∀ a, (mk (O.var l) r0 r1).eval a = if a (O.var l) then H1 a else H0 a := by
  have l0 := lt_top_of_eval w0 e0 i0
  have l1 := lt_top_of_eval w1 e1 i1
  rw [← O.lv_var l] at l0 l1
  exact ⟨mk_wf w0 w1 l0 l1, fun a => by rw [mk_eval, e0, e1]⟩

/-! ### The computed table -/

variable {C : Type}

theorem CacheInv.insert {O : Order} {maps : Nat → Nat → Nat} {K : CacheOps C}
    (hT : K.Transparent) {c : C} (hc : CacheInv O maps K c) {k : Key} {r : Edge}
    (hk : EntryOK O maps k r) : CacheInv O maps K (K.insert c k r) := by
  intro k' r' h
  rcases hT c k r k' r' h with ⟨e1, e2⟩ | h'
  · subst e1; subst e2; exact hk
  · exact hc k' r' h'

/-- The empty table (as after `clear_cache`) is correct. -/
theorem CacheInv.empty {O : Order} {maps : Nat → Nat → Nat} {K : CacheOps C} {c : C}
    (h : ∀ k, K.lookup c k = none) : CacheInv O maps K c := by
  intro k r hr; rw [h k] at hr; cases hr

theorem order2_cases (gt : Edge → Edge → Bool) (f g : Edge) :
    order2 gt f g = (f, g) ∨ order2 gt f g = (g, f) := by
  unfold order2; split
  · right; rfl
  · left; rfl

/-- The common recursive step of the binary operations: with the cofactors
computed correctly by the recursive calls, `mk` gives the right result, and
the table stays correct. -/
theorem mk_step2 (M : Mgr C) (hT : M.K.Transparent) (op : Bool → Bool → Bool)
    (R : C → Edge → Edge → Edge × C) (key : Key) (f g : Edge) (l : Nat) (c : C)
    (wf : WF M.O f) (wg : WF M.O g) (hl : lvMin (top M.O f) (top M.O g) = some l)
    (hc : CacheInv M.O M.maps M.K c)
    (ih : ∀ x y c', x.size + y.size < f.size + g.size → WF M.O x → WF M.O y →
      CacheInv M.O M.maps M.K c' →
      WF M.O (R c' x y).1 ∧ (∀ a, (R c' x y).1.eval a = op (x.eval a) (y.eval a)) ∧
        CacheInv M.O M.maps M.K (R c' x y).2)
    (hkey : ∀ r, WF M.O r → (∀ a, r.eval a = op (f.eval a) (g.eval a)) →
      EntryOK M.O M.maps key r) :
    let fc := cof M.O (some l) f
    let gc := cof M.O (some l) g
    let q1 := R c fc.2 gc.2
    let q0 := R q1.2 fc.1 gc.1
    let r := mk (M.O.var l) q0.1 q1.1
    WF M.O r ∧ (∀ a, r.eval a = op (f.eval a) (g.eval a)) ∧
      CacheInv M.O M.maps M.K (M.K.insert q0.2 key r) := by
  intro fc gc q1 q0 r
  have hd := cof_dec2 M.O f g l hl
  obtain ⟨wf0, wf1, _, _, ef⟩ := cof_spec wf (atOrAbove_left hl)
  obtain ⟨wg0, wg1, _, _, eg⟩ := cof_spec wg (atOrAbove_right hl)
  obtain ⟨w1, e1, c1⟩ := ih fc.2 gc.2 c hd.2 wf1 wg1 hc
  obtain ⟨w0, e0, c0⟩ := ih fc.1 gc.1 q1.2 hd.1 wf0 wg0 c1
  have i : ∀ (x : Edge), WF M.O x → AtOrAbove M.O l x → ∀ v, M.O.lv v ≤ l →
      Indep (cof M.O (some l) x).1.eval v ∧ Indep (cof M.O (some l) x).2.eval v :=
    fun x wx hx v hv => cof_indep wx hx hv
  obtain ⟨wr, er⟩ := mk_step (O := M.O) (l := l) w0 w1 e0 e1
    (fun v hv => Indep.map2 op (i f wf (atOrAbove_left hl) v hv).1
      (i g wg (atOrAbove_right hl) v hv).1)
    (fun v hv => Indep.map2 op (i f wf (atOrAbove_left hl) v hv).2
      (i g wg (atOrAbove_right hl) v hv).2)
  have er' : ∀ a, r.eval a = op (f.eval a) (g.eval a) := by
    intro a; show (mk (M.O.var l) q0.1 q1.1).eval a = _
    rw [er, ef a, eg a]; split <;> rfl
  exact ⟨wr, er', CacheInv.insert hT c0 (hkey r wr er')⟩

/-- The same, for the ternary `ite_rec`. -/
theorem mk_step3 (M : Mgr C) (hT : M.K.Transparent) (op : Bool → Bool → Bool → Bool)
    (R : C → Edge → Edge → Edge → Edge × C) (key : Key) (f g h : Edge) (l : Nat)
    (c : C) (wf : WF M.O f) (wg : WF M.O g) (wh : WF M.O h)
    (hl : lvMin (top M.O f) (lvMin (top M.O g) (top M.O h)) = some l)
    (hc : CacheInv M.O M.maps M.K c)
    (ih : ∀ x y z c', x.size + y.size + z.size < f.size + g.size + h.size →
      WF M.O x → WF M.O y → WF M.O z → CacheInv M.O M.maps M.K c' →
      WF M.O (R c' x y z).1 ∧
        (∀ a, (R c' x y z).1.eval a = op (x.eval a) (y.eval a) (z.eval a)) ∧
        CacheInv M.O M.maps M.K (R c' x y z).2)
    (hkey : ∀ r, WF M.O r → (∀ a, r.eval a = op (f.eval a) (g.eval a) (h.eval a)) →
      EntryOK M.O M.maps key r) :
    let fc := cof M.O (some l) f
    let gc := cof M.O (some l) g
    let hc := cof M.O (some l) h
    let q1 := R c fc.2 gc.2 hc.2
    let q0 := R q1.2 fc.1 gc.1 hc.1
    let r := mk (M.O.var l) q0.1 q1.1
    WF M.O r ∧ (∀ a, r.eval a = op (f.eval a) (g.eval a) (h.eval a)) ∧
      CacheInv M.O M.maps M.K (M.K.insert q0.2 key r) := by
  intro fc gc hc' q1 q0 r
  have hd := cof_dec3 M.O f g h l hl
  obtain ⟨af, ag, ah⟩ := atOrAbove_of_min3 hl
  obtain ⟨wf0, wf1, _, _, ef⟩ := cof_spec wf af
  obtain ⟨wg0, wg1, _, _, eg⟩ := cof_spec wg ag
  obtain ⟨wh0, wh1, _, _, eh⟩ := cof_spec wh ah
  obtain ⟨w1, e1, c1⟩ := ih fc.2 gc.2 hc'.2 c hd.2 wf1 wg1 wh1 hc
  obtain ⟨w0, e0, c0⟩ := ih fc.1 gc.1 hc'.1 q1.2 hd.1 wf0 wg0 wh0 c1
  obtain ⟨wr, er⟩ := mk_step (O := M.O) (l := l) w0 w1 e0 e1
    (fun v hv => Indep.map3 op (cof_indep wf af hv).1 (cof_indep wg ag hv).1
      (cof_indep wh ah hv).1)
    (fun v hv => Indep.map3 op (cof_indep wf af hv).2 (cof_indep wg ag hv).2
      (cof_indep wh ah hv).2)
  have er' : ∀ a, r.eval a = op (f.eval a) (g.eval a) (h.eval a) := by
    intro a; show (mk (M.O.var l) q0.1 q1.1).eval a = _
    rw [er, ef a, eg a, eh a]; split <;> rfl
  exact ⟨wr, er', CacheInv.insert hT c0 (hkey r wr er')⟩

end HwBdd
