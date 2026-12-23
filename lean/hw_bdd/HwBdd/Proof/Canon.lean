/-
Module: Proof — canonicity

`canonicity`: two well-formed edges (reduced, ordered, high edges regular,
for the same variable order) with the same denotation are equal.  Together
with assumption H (the unique table hash-conses, so that equal trees are
equal edges) this is assumption M1 of `lean/bdd_engine`: `f == g` on edges
decides the equality of the functions, and `is_true()`/`is_false()` decide
validity and unsatisfiability.

The essential lemmas:

* `indep_of_lt`: an edge does not depend on any variable above its top
  level;
* `regular_eval_true`: a well-formed regular edge is true on the all-true
  assignment (this is what makes the complement flag of a node canonical);
* `top_essential`: the function of a well-formed node depends on its top
  variable;
* `lt_top_of_indep`: if the function of a well-formed edge depends on no
  variable at level `≤ n`, then its top node is below level `n`.  This is
  how the recursive operations know that `mk` is called with children
  below the new node.
* `occurs_essential`: every variable that occurs in a well-formed edge is
  essential, so `support()` is exact (assumption M3 of `lean/bdd_engine`).
-/

import HwBdd.Proof.Basic

namespace HwBdd

open Edge

theorem indep_of_lt {O : Order} {n : Nat} {v : Nat} (hv : O.lv v ≤ n) :
    ∀ {e : Edge}, WF O e → lvLt (some n) (top O e) = true → Indep e.eval v
  | .term _, _, _ => fun _ _ => rfl
  | .node c w lo hi, ⟨hlo, hhi, _, _, llo, lhi⟩, ht => by
    have hn : n < O.lv w := lvLt_some_some.1 ht
    have hvw : w ≠ v := fun e => by subst e; omega
    have ilo := indep_of_lt hv hlo (lvLt_trans ht llo)
    have ihi := indep_of_lt hv hhi (lvLt_trans ht lhi)
    intro a b
    simp only [eval, upd_ne a b hvw, ilo a b, ihi a b]

/-- The variable at the top of a well-formed edge's children is not the
node's own variable. -/
theorem indep_children {O : Order} {c : Bool} {v : Nat} {lo hi : Edge}
    (h : WF O (.node c v lo hi)) : Indep lo.eval v ∧ Indep hi.eval v :=
  ⟨indep_of_lt (Nat.le_refl _) h.1 h.2.2.2.2.1,
   indep_of_lt (Nat.le_refl _) h.2.1 h.2.2.2.2.2⟩

theorem regular_eval_true {O : Order} :
    ∀ {e : Edge}, WF O e → e.compl = false → e.eval (fun _ => true) = true
  | .term c, _, h => by simp [compl] at h; subst h; rfl
  | .node c v lo hi, ⟨_, hhi, hreg, _⟩, h => by
    simp [compl] at h; subst h
    simp [eval, regular_eval_true hhi hreg]

theorem node_dep {O : Order} {c : Bool} {v : Nat} {lo hi : Edge}
    (h : WF O (.node c v lo hi)) (hd : ∃ a, lo.eval a ≠ hi.eval a) :
    ¬ Indep (Edge.node c v lo hi).eval v := by
  intro hi'
  obtain ⟨a, ha⟩ := hd
  obtain ⟨ilo, ihi⟩ := indep_children h
  have h1 := hi' a true
  have h0 := hi' a false
  simp only [eval, upd_same, ilo a, ihi a] at h1 h0
  rw [← h0] at h1
  cases c <;> simp at h1 <;> exact ha h1.symm

theorem canon_aux (O : Order) : ∀ (n : Nat) (e1 e2 : Edge), e1.size + e2.size < n →
    WF O e1 → WF O e2 → (∀ a, e1.eval a = e2.eval a) → e1 = e2
  | 0, _, _, hs, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, e1, e2, hs, w1, w2, he => by
    -- a node whose children are canonical depends on its variable
    have dep : ∀ c v lo hi, WF O (.node c v lo hi) → lo.size + hi.size < n →
        ¬ Indep (Edge.node c v lo hi).eval v := by
      intro c v lo hi hw hsz
      apply node_dep hw
      apply Classical.byContradiction
      intro hne
      have heq : ∀ a, lo.eval a = hi.eval a := fun a =>
        Classical.byContradiction fun h => hne ⟨a, h⟩
      exact hw.2.2.2.1 (canon_aux O n lo hi hsz hw.1 hw.2.1 heq)
    match e1, e2, w1, w2 with
    | .term c1, .term c2, _, _ =>
      have := he (fun _ => true)
      simp [eval] at this; rw [this]
    | .term c1, .node c2 v lo hi, _, w2 =>
      exfalso
      have h1 := dep c2 v lo hi w2 (by simp [size] at hs; omega)
      apply h1; intro a b
      rw [← he, ← he]; rfl
    | .node c1 v lo hi, .term c2, w1, _ =>
      exfalso
      have h1 := dep c1 v lo hi w1 (by simp [size] at hs; omega)
      apply h1; intro a b
      rw [he, he]; rfl
    | .node c1 v1 lo1 hi1, .node c2 v2 lo2 hi2, w1, w2 =>
      have d1 := dep c1 v1 lo1 hi1 w1 (by simp [size] at hs; omega)
      have d2 := dep c2 v2 lo2 hi2 w2 (by simp [size] at hs; omega)
      by_cases hlt : O.lv v1 < O.lv v2
      · exfalso; apply d1
        have := indep_of_lt (v := v1) (Nat.le_refl _) w2 (lvLt_some_some.2 hlt)
        intro a b; rw [he, he]; exact this a b
      by_cases hgt : O.lv v2 < O.lv v1
      · exfalso; apply d2
        have := indep_of_lt (v := v2) (Nat.le_refl _) w1 (lvLt_some_some.2 hgt)
        intro a b; rw [← he, ← he]; exact this a b
      have hv : v1 = v2 := O.lv_inj (by omega)
      subst hv
      obtain ⟨ilo1, ihi1⟩ := indep_children w1
      obtain ⟨ilo2, ihi2⟩ := indep_children w2
      -- the complement flags agree, by the all-true assignment
      have hc : c1 = c2 := by
        have := he (fun _ => true)
        simp only [eval, ite_true] at this
        rw [regular_eval_true w1.2.1 w1.2.2.1, regular_eval_true w2.2.1 w2.2.2.1]
          at this
        cases c1 <;> cases c2 <;> simp_all
      subst hc
      have hhi : ∀ a, hi1.eval a = hi2.eval a := by
        intro a
        have := he (upd a v1 true)
        simp only [eval, upd_same, ite_true, ihi1 a, ihi2 a] at this
        cases c1 <;> simpa using this
      have hlo : ∀ a, lo1.eval a = lo2.eval a := by
        intro a
        have := he (upd a v1 false)
        simp only [eval, upd_same, ilo1 a, ilo2 a] at this
        cases c1 <;> simpa using this
      simp [size] at hs
      rw [canon_aux O n lo1 lo2 (by omega) w1.1 w2.1 hlo,
        canon_aux O n hi1 hi2 (by omega) w1.2.1 w2.2.1 hhi]

/-- **Canonicity.** Two well-formed edges with the same denotation are
equal. -/
theorem canonicity {O : Order} {e1 e2 : Edge} (w1 : WF O e1) (w2 : WF O e2)
    (he : ∀ a, e1.eval a = e2.eval a) : e1 = e2 :=
  canon_aux O _ e1 e2 (Nat.lt_succ_self _) w1 w2 he

/-- `is_true()` decides validity. -/
theorem eq_tt_iff {O : Order} {e : Edge} (w : WF O e) :
    e = Edge.tt ↔ ∀ a, e.eval a = true :=
  ⟨fun h a => by subst h; rfl, fun h => canonicity w trivial h⟩

/-- `is_false()` decides unsatisfiability. -/
theorem eq_ff_iff {O : Order} {e : Edge} (w : WF O e) :
    e = Edge.ff ↔ ∀ a, e.eval a = false :=
  ⟨fun h a => by subst h; rfl, fun h => canonicity w trivial h⟩

/-- The children of a well-formed node denote different functions. -/
theorem children_differ {O : Order} {c : Bool} {v : Nat} {lo hi : Edge}
    (h : WF O (.node c v lo hi)) : ∃ a, lo.eval a ≠ hi.eval a :=
  Classical.byContradiction fun hne =>
    h.2.2.2.1 (canonicity h.1 h.2.1 fun a =>
      Classical.byContradiction fun hn => hne ⟨a, hn⟩)

/-- The function of a well-formed node depends on its top variable. -/
theorem top_essential {O : Order} {c : Bool} {v : Nat} {lo hi : Edge}
    (h : WF O (.node c v lo hi)) : ¬ Indep (Edge.node c v lo hi).eval v :=
  node_dep h (children_differ h)

/-- If the function of a well-formed edge depends on no variable at level
`≤ n`, its top node is below level `n`. -/
theorem lt_top_of_indep {O : Order} {e : Edge} {n : Nat} (w : WF O e)
    (h : ∀ v, O.lv v ≤ n → Indep e.eval v) : lvLt (some n) (top O e) = true := by
  cases e with
  | term _ => rfl
  | node c v lo hi =>
    simp only [top, lvLt, decide_eq_true_eq]
    apply Classical.byContradiction
    intro hn
    exact top_essential w (h v (by omega))

/-- The same, for an edge given by its denotation. -/
theorem lt_top_of_eval {O : Order} {e : Edge} {n : Nat} {H : BoolFun} (w : WF O e)
    (he : ∀ a, e.eval a = H a) (h : ∀ v, O.lv v ≤ n → Indep H v) :
    lvLt (some n) (top O e) = true :=
  lt_top_of_indep w fun v hv => Indep.congr (fun a => (he a).symm) (h v hv)

/-- A variable that does not occur does not matter (for any tree). -/
theorem indep_of_not_mem {v : Nat} : ∀ {e : Edge}, v ∉ e.vars → Indep e.eval v
  | .term _, _ => fun _ _ => rfl
  | .node c w lo hi, h => by
    simp only [vars, List.mem_cons, List.mem_append, not_or] at h
    obtain ⟨hvw, hlo, hhi⟩ := h
    intro a b
    simp only [eval, upd_ne a b (Ne.symm hvw), indep_of_not_mem hlo a b,
      indep_of_not_mem hhi a b]

/-- Every variable occurring in a well-formed edge is essential. -/
theorem occurs_essential {O : Order} {v : Nat} :
    ∀ {e : Edge}, WF O e → v ∈ e.vars → ¬ Indep e.eval v
  | .term _, _, h => by simp [vars] at h
  | .node c w lo hi, hw, h => by
    simp only [vars, List.mem_cons, List.mem_append] at h
    obtain ⟨ilo, ihi⟩ := indep_children hw
    rcases h with h | h | h
    · subst h; exact top_essential hw
    · -- `v` occurs in the low child: fix `w` to false
      have hne : v ≠ w := fun e => by subst e; exact occurs_essential hw.1 h ilo
      intro hind; apply occurs_essential hw.1 h
      intro a b
      have := hind (upd a w false) b
      rw [← upd_comm a b _ hne] at this
      simp only [eval, upd_same, Bool.false_eq_true, ite_false] at this
      rw [ilo, ilo] at this
      cases c <;> simpa using this
    · have hne : v ≠ w := fun e => by subst e; exact occurs_essential hw.2.1 h ihi
      intro hind; apply occurs_essential hw.2.1 h
      intro a b
      have := hind (upd a w true) b
      rw [← upd_comm a b _ hne] at this
      simp only [eval, upd_same, ite_true] at this
      rw [ihi, ihi] at this
      cases c <;> simpa using this

/-- `support()` is exact: for a well-formed edge, a variable occurs iff the
function depends on it. -/
theorem support_exact {O : Order} {e : Edge} (w : WF O e) (v : Nat) :
    v ∈ e.vars ↔ ¬ Indep e.eval v :=
  ⟨occurs_essential w, fun h => Classical.byContradiction fun hn =>
    h (indep_of_not_mem hn)⟩

end HwBdd
