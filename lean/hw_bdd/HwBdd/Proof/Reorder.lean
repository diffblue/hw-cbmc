/-
Module: Proof — reordering

* `swapNode_eval`: `swap_levels` preserves the denotation of every node,
  including the ones it rewrites in place (for any tree);
* `swapLevel_wf`: a well-formed edge stays well-formed with respect to the
  new order; in particular the new `y`-node is reduced (`A ≠ B`) and its high
  edge `B` is regular (the `INVARIANT` in `swap_levels`);
* `swapSeq_correct`: hence any sequence of `swap_levels` calls — which is all
  that `swap_groups`, `sift_group` and `reorder` do to the nodes and the
  order — preserves every function and well-formedness;
* `swapGroupsSeq_lv`, `swapGroups_contig`: `swap_groups` exchanges two
  adjacent blocks of levels, keeping the order within each block, and leaves
  all other levels alone; so variables of a group stay adjacent, in their
  relative order.
-/

import HwBdd.Proof.Canon
import HwBdd.Proof.Mk
import HwBdd.Impl.Reorder

namespace HwBdd

open Edge

/-! ### Denotation -/

theorem ycof_eval (y : Nat) (e : Edge) (a : Assign) :
    e.eval a = if a y then (ycof y e).2.eval a else (ycof y e).1.eval a := by
  cases e with
  | term c => simp [ycof]
  | node c v lo hi =>
    by_cases h : v = y
    · subst h; simp only [ycof, ite_true, eval, eval_cx]; split <;> rfl
    · simp only [ycof, h, ite_false]; split <;> rfl

theorem swapNode_eval (x y : Nat) : ∀ (e : Edge) (a : Assign),
    (swapNode x y e).eval a = e.eval a
  | .term _, _ => rfl
  | .node c v lo hi, a => by
    simp only [swapNode]
    split
    · rename_i h
      obtain ⟨hv, _⟩ := h
      subst hv
      simp only [eval, mk_eval]
      rw [ycof_eval y lo a, ycof_eval y hi a]
      cases a v <;> cases a y <;> rfl
    · simp only [eval, swapNode_eval x y lo a, swapNode_eval x y hi a]

theorem swapNode_compl (x y : Nat) (e : Edge) : (swapNode x y e).compl = e.compl := by
  cases e with
  | term _ => rfl
  | node c v lo hi => simp only [swapNode]; split <;> rfl

/-! ### Well-formedness under the new order -/

section Swap

variable (O : Order) (l : Nat)

theorem swap_lv_x : (O.swap l).lv (O.var l) = l + 1 := by simp [Order.swap]

theorem var_succ_ne : O.var (l + 1) ≠ O.var l := fun e => by
  have := congrArg O.lv e; rw [O.lv_var, O.lv_var] at this; omega

theorem swap_lv_y : (O.swap l).lv (O.var (l + 1)) = l := by
  simp [Order.swap, var_succ_ne O l]

theorem swap_lv_other {v : Nat} (h1 : O.lv v ≠ l) (h2 : O.lv v ≠ l + 1) :
    (O.swap l).lv v = O.lv v := by
  have hx : v ≠ O.var l := fun e => h1 (by rw [e, O.lv_var])
  have hy : v ≠ O.var (l + 1) := fun e => h2 (by rw [e, O.lv_var])
  simp [Order.swap, hx, hy]

/-- Below level `l + 1`, nothing changes. -/
theorem wf_deep : ∀ {e : Edge}, WF O e → lvLt (some (l + 1)) (top O e) = true →
    WF (O.swap l) e ∧ top (O.swap l) e = top O e
  | .term _, _, _ => ⟨trivial, rfl⟩
  | .node c v lo hi, ⟨wl, wh, hr, hne, ll, lh⟩, ht => by
    have hv : l + 1 < O.lv v := lvLt_some_some.1 ht
    have e1 := swap_lv_other O l (v := v) (by omega) (by omega)
    obtain ⟨wl', tl⟩ := wf_deep wl (lvLt_trans ht ll)
    obtain ⟨wh', th⟩ := wf_deep wh (lvLt_trans ht lh)
    refine ⟨⟨wl', wh', hr, hne, ?_, ?_⟩, by simp [top, e1]⟩
    · rw [e1, tl]; exact ll
    · rw [e1, th]; exact lh

/-- Below level `l`, there is no `x`-node, so `swap_levels` changes nothing. -/
theorem swapNode_deep : ∀ {e : Edge}, WF O e → lvLt (some l) (top O e) = true →
    swapNode (O.var l) (O.var (l + 1)) e = e
  | .term _, _, _ => rfl
  | .node c v lo hi, ⟨wl, wh, _, _, ll, lh⟩, ht => by
    have hv : l < O.lv v := lvLt_some_some.1 ht
    have hvx : ¬(v = O.var l) := fun e => by rw [e, O.lv_var] at hv; omega
    simp only [swapNode, hvx, false_and, ite_false]
    rw [swapNode_deep wl (lvLt_trans ht ll), swapNode_deep wh (lvLt_trans ht lh)]

/-- A node below level `l` that is not a `y`-node is below level `l + 1`. -/
theorem below_succ {e : Edge} (ht : lvLt (some l) (top O e) = true)
    (hy : isYNode (O.var (l + 1)) e = false) : lvLt (some (l + 1)) (top O e) = true := by
  cases e with
  | term _ => rfl
  | node c v lo hi =>
    simp only [top, lvLt, decide_eq_true_eq] at ht ⊢
    simp only [isYNode, beq_eq_false_iff_ne] at hy
    have : O.lv v ≠ l + 1 := fun e => hy (by rw [← e, O.var_lv])
    omega

theorem ycof_spec {e : Edge} (w : WF O e) (ht : lvLt (some l) (top O e) = true) :
    WF O (ycof (O.var (l + 1)) e).1 ∧ WF O (ycof (O.var (l + 1)) e).2 ∧
    lvLt (some (l + 1)) (top O (ycof (O.var (l + 1)) e).1) = true ∧
    lvLt (some (l + 1)) (top O (ycof (O.var (l + 1)) e).2) = true ∧
    (e.compl = false → (ycof (O.var (l + 1)) e).2.compl = false) ∧
    (isYNode (O.var (l + 1)) e = true →
      (ycof (O.var (l + 1)) e).1 ≠ (ycof (O.var (l + 1)) e).2) := by
  cases hy : isYNode (O.var (l + 1)) e
  · have hb := below_succ O l ht hy
    have : ycof (O.var (l + 1)) e = (e, e) := by
      cases e with
      | term _ => rfl
      | node c v lo hi =>
        simp only [isYNode, beq_eq_false_iff_ne] at hy
        simp [ycof, hy]
    rw [this]
    exact ⟨w, w, hb, hb, id, fun h => by cases h⟩
  · cases e with
    | term _ => simp [isYNode] at hy
    | node c v lo hi =>
      simp only [isYNode, beq_iff_eq] at hy
      subst hy
      obtain ⟨wl, wh, hr, hne, ll, lh⟩ := w
      simp only [ycof, ite_true]
      rw [O.lv_var] at ll lh
      refine ⟨wl.cx c, wh.cx c, by rw [top_cx]; exact ll, by rw [top_cx]; exact lh,
        fun hc => ?_, fun _ e => hne (cx_inj e)⟩
      simp only [compl] at hc; subst hc; simp [hr]

theorem top_mk (O : Order) (v : Nat) (lo hi : Edge) :
    top O (mk v lo hi) = top O lo ∨ top O (mk v lo hi) = some (O.lv v) := by
  unfold mk; split
  · left; rfl
  · right; rfl

theorem swapLevel_wf_aux : ∀ {e : Edge}, WF O e →
    WF (O.swap l) (swapNode (O.var l) (O.var (l + 1)) e) ∧
    ∀ n, n < l → lvLt (some n) (top O e) = true →
      lvLt (some n) (top (O.swap l) (swapNode (O.var l) (O.var (l + 1)) e)) = true
  | .term _, _ => ⟨trivial, fun _ _ _ => rfl⟩
  | .node c v lo hi, w => by
    obtain ⟨wl, wh, hr, hne, ll, lh⟩ := w
    have hxy := var_succ_ne O l
    simp only [swapNode]
    split
    · -- an `x`-node with a `y`-child: the rewrite
      rename_i hcond
      obtain ⟨hv, hyc⟩ := hcond
      subst hv
      rw [O.lv_var] at ll lh
      have hl0 : lvLt (some l) (top O lo) = true := ll
      have hh0 : lvLt (some l) (top O hi) = true := lh
      obtain ⟨w00, w01, t00, t01, _, d0⟩ := ycof_spec O l wl hl0
      obtain ⟨w10, w11, t10, t11, r1, d1⟩ := ycof_spec O l wh hh0
      obtain ⟨w00', e00⟩ := wf_deep O l w00 t00
      obtain ⟨w01', e01⟩ := wf_deep O l w01 t01
      obtain ⟨w10', e10⟩ := wf_deep O l w10 t10
      obtain ⟨w11', e11⟩ := wf_deep O l w11 t11
      have lx := swap_lv_x O l
      have wA : WF (O.swap l) (mk (O.var l) (ycof (O.var (l + 1)) lo).1
          (ycof (O.var (l + 1)) hi).1) :=
        mk_wf w00' w10' (by rw [lx, e00]; exact t00) (by rw [lx, e10]; exact t10)
      have wB : WF (O.swap l) (mk (O.var l) (ycof (O.var (l + 1)) lo).2
          (ycof (O.var (l + 1)) hi).2) :=
        mk_wf w01' w11' (by rw [lx, e01]; exact t01) (by rw [lx, e11]; exact t11)
      have tA : lvLt (some l) (top (O.swap l) (mk (O.var l) (ycof (O.var (l + 1)) lo).1
          (ycof (O.var (l + 1)) hi).1)) = true := by
        rcases top_mk (O.swap l) (O.var l) (ycof (O.var (l + 1)) lo).1
          (ycof (O.var (l + 1)) hi).1 with e | e <;> rw [e]
        · rw [e00]; exact lvLt_trans (by simp [lvLt]) t00
        · rw [lx]; simp [lvLt]
      have tB : lvLt (some l) (top (O.swap l) (mk (O.var l) (ycof (O.var (l + 1)) lo).2
          (ycof (O.var (l + 1)) hi).2)) = true := by
        rcases top_mk (O.swap l) (O.var l) (ycof (O.var (l + 1)) lo).2
          (ycof (O.var (l + 1)) hi).2 with e | e <;> rw [e]
        · rw [e01]; exact lvLt_trans (by simp [lvLt]) t01
        · rw [lx]; simp [lvLt]
      -- `A ≠ B`, by canonicity of the cofactors
      have hAB : mk (O.var l) (ycof (O.var (l + 1)) lo).1 (ycof (O.var (l + 1)) hi).1 ≠
          mk (O.var l) (ycof (O.var (l + 1)) lo).2 (ycof (O.var (l + 1)) hi).2 := by
        intro hAB
        have ix : ∀ (f : Edge), WF O f → lvLt (some (l + 1)) (top O f) = true →
            Indep f.eval (O.var l) :=
          fun f wf hf => indep_of_lt (by rw [O.lv_var]; omega) wf hf
        have hev := fun a => congrArg (fun e => e.eval a) hAB
        simp only [mk_eval] at hev
        have q0 : ∀ a, (ycof (O.var (l + 1)) lo).1.eval a =
            (ycof (O.var (l + 1)) lo).2.eval a := by
          intro a
          have := hev (upd a (O.var l) false)
          simp only [upd_same, Bool.false_eq_true, ite_false] at this
          rwa [ix _ w00 t00, ix _ w01 t01] at this
        have q1 : ∀ a, (ycof (O.var (l + 1)) hi).1.eval a =
            (ycof (O.var (l + 1)) hi).2.eval a := by
          intro a
          have := hev (upd a (O.var l) true)
          simp only [upd_same, ite_true] at this
          rwa [ix _ w10 t10, ix _ w11 t11] at this
        simp only [Bool.or_eq_true] at hyc
        rcases hyc with hy | hy
        · exact d0 hy (canonicity w00 w01 q0)
        · exact d1 hy (canonicity w10 w11 q1)
      have hBr := mk_compl (v := O.var l) (lo := (ycof (O.var (l + 1)) lo).2) (r1 hr)
      refine ⟨⟨wA, wB, hBr, hAB, ?_, ?_⟩, fun n hn _ => ?_⟩
      · rw [swap_lv_y]; exact tA
      · rw [swap_lv_y]; exact tB
      · simp [top, swap_lv_y, lvLt]; omega
    · rename_i hcond
      by_cases hvx : v = O.var l
      · -- an `x`-node without a `y`-child: unchanged, now at level `l + 1`
        subst hvx
        have hyc : isYNode (O.var (l + 1)) lo = false ∧ isYNode (O.var (l + 1)) hi = false := by
          simp only [true_and, Bool.or_eq_true, not_or, Bool.not_eq_true] at hcond
          exact hcond
        rw [O.lv_var] at ll lh
        have bl := below_succ O l ll hyc.1
        have bh := below_succ O l lh hyc.2
        rw [swapNode_deep O l wl ll, swapNode_deep O l wh lh]
        obtain ⟨wl', tl⟩ := wf_deep O l wl bl
        obtain ⟨wh', th⟩ := wf_deep O l wh bh
        refine ⟨⟨wl', wh', hr, hne, ?_, ?_⟩, fun n hn _ => ?_⟩
        · rw [swap_lv_x, tl]; exact bl
        · rw [swap_lv_x, th]; exact bh
        · simp [top, swap_lv_x, lvLt]; omega
      by_cases hvy : v = O.var (l + 1)
      · -- a `y`-node: unchanged, now at level `l`
        subst hvy
        rw [O.lv_var] at ll lh
        have bl : lvLt (some l) (top O lo) = true := lvLt_trans (by simp [lvLt]) ll
        have bh : lvLt (some l) (top O hi) = true := lvLt_trans (by simp [lvLt]) lh
        rw [swapNode_deep O l wl bl, swapNode_deep O l wh bh]
        obtain ⟨wl', tl⟩ := wf_deep O l wl ll
        obtain ⟨wh', th⟩ := wf_deep O l wh lh
        refine ⟨⟨wl', wh', hr, hne, ?_, ?_⟩, fun n hn _ => ?_⟩
        · rw [swap_lv_y, tl]; exact bl
        · rw [swap_lv_y, th]; exact bh
        · simp [top, swap_lv_y, lvLt]; omega
      -- another variable: its level does not change
      have h1 : O.lv v ≠ l := fun e => hvx (by rw [← e, O.var_lv])
      have h2 : O.lv v ≠ l + 1 := fun e => hvy (by rw [← e, O.var_lv])
      have ev := swap_lv_other O l h1 h2
      by_cases hlt : O.lv v < l
      · obtain ⟨wl', tl⟩ := swapLevel_wf_aux wl
        obtain ⟨wh', th⟩ := swapLevel_wf_aux wh
        have hne' : swapNode (O.var l) (O.var (l + 1)) lo ≠
            swapNode (O.var l) (O.var (l + 1)) hi := by
          intro e
          apply hne
          apply canonicity wl wh
          intro a
          rw [← swapNode_eval (O.var l) (O.var (l + 1)) lo a,
            ← swapNode_eval (O.var l) (O.var (l + 1)) hi a, e]
        refine ⟨⟨wl', wh', by rw [swapNode_compl]; exact hr, hne', ?_, ?_⟩,
          fun n hn hn' => ?_⟩
        · rw [ev]; exact tl _ hlt ll
        · rw [ev]; exact th _ hlt lh
        · simp only [top, ev]; exact hn'
      · have hgt : l + 1 < O.lv v := by omega
        have bl : lvLt (some l) (top O lo) = true :=
          lvLt_trans (lvLt_some_some.2 (by omega)) ll
        have bh : lvLt (some l) (top O hi) = true :=
          lvLt_trans (lvLt_some_some.2 (by omega)) lh
        rw [swapNode_deep O l wl bl, swapNode_deep O l wh bh]
        obtain ⟨w', t'⟩ := wf_deep O l
          (show WF O (.node c v lo hi) from ⟨wl, wh, hr, hne, ll, lh⟩)
          (lvLt_some_some.2 hgt)
        exact ⟨w', fun n _ hn' => by rw [t']; exact hn'⟩

/-- **`swap_levels`** keeps every well-formed edge well-formed, for the new
order. -/
theorem swapLevel_wf {e : Edge} (w : WF O e) : WF (O.swap l) (swapLevel O l e) :=
  (swapLevel_wf_aux O l w).1

/-- **`swap_levels`** preserves the denotation of every edge. -/
theorem swapLevel_eval (e : Edge) (a : Assign) : (swapLevel O l e).eval a = e.eval a :=
  swapNode_eval _ _ e a

end Swap

/-- **Reordering** (any sequence of `swap_levels`, hence `swap_groups`,
`sift_group` and `reorder`) preserves every function, and well-formedness
for the final order. -/
theorem swapSeq_correct : ∀ (ls : List Nat) (O : Order) (e : Edge), WF O e →
    WF (swapSeq O ls e).1 (swapSeq O ls e).2 ∧ ∀ a, (swapSeq O ls e).2.eval a = e.eval a
  | [], _, _, w => ⟨w, fun _ => rfl⟩
  | l :: ls, O, e, w => by
    obtain ⟨w', e'⟩ := swapSeq_correct ls (O.swap l) (swapLevel O l e) (swapLevel_wf O l w)
    exact ⟨w', fun a => (e' a).trans (swapLevel_eval O l e a)⟩

/-! ### Levels: `swap_groups` exchanges two adjacent blocks -/

/-- The transposition of levels `l` and `l + 1`. -/
def tau (l p : Nat) : Nat := if p = l then l + 1 else if p = l + 1 then l else p

theorem swap_lv (O : Order) (l v : Nat) : (O.swap l).lv v = tau l (O.lv v) := by
  by_cases h1 : O.lv v = l
  · have : v = O.var l := by rw [← h1, O.var_lv]
    subst this; rw [swap_lv_x]; simp [tau, O.lv_var]
  · by_cases h2 : O.lv v = l + 1
    · have : v = O.var (l + 1) := by rw [← h2, O.var_lv]
      subst this; rw [swap_lv_y]; simp [tau, O.lv_var]
    · rw [swap_lv_other O l h1 h2]; simp [tau, h1, h2]

theorem swapSeq_lv : ∀ (ls : List Nat) (O : Order) (e : Edge) (v : Nat),
    (swapSeq O ls e).1.lv v = ls.foldl (fun p l => tau l p) (O.lv v)
  | [], _, _, _ => rfl
  | l :: ls, O, e, v => by
    simp only [swapSeq, List.foldl_cons]
    rw [swapSeq_lv ls (O.swap l) _ v, swap_lv]

/-- The new level of a variable at level `p` after `swap_groups(l)`, for
blocks of `size1` and `size2` levels. -/
def blockSwap (l size1 size2 p : Nat) : Nat :=
  if l ≤ p ∧ p < l + size1 then p + size2
  else if l + size1 ≤ p ∧ p < l + size1 + size2 then p - size1
  else p

/-- The inner loop moves the variable at level `t` up by `m` levels. -/
theorem bubble (t : Nat) : ∀ (m p : Nat), m ≤ t →
    ((List.range m).map (fun j => t - j - 1)).foldl (fun p l => tau l p) p =
      (if p = t then t - m else if t - m ≤ p ∧ p < t then p + 1 else p)
  | 0, p, _ => by
    simp only [List.range_zero, List.map_nil, List.foldl_nil]
    repeat' split
    all_goals omega
  | m + 1, p, hm => by
    rw [List.range_succ, List.map_append, List.foldl_append, bubble t m p (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, tau]
    repeat' split
    all_goals omega

theorem swapGroupsSeq_lv_aux (l size1 : Nat) : ∀ (k p : Nat),
    ((List.range k).flatMap fun k =>
      (List.range size1).map fun j => l + size1 + k - j - 1).foldl
        (fun p l => tau l p) p =
      (if l ≤ p ∧ p < l + size1 then p + k
       else if l + size1 ≤ p ∧ p < l + size1 + k then p - size1
       else p)
  | 0, p => by
    simp only [List.range_zero, List.flatMap_nil, List.foldl_nil]
    repeat' split
    all_goals omega
  | k + 1, p => by
    rw [List.range_succ, List.flatMap_append, List.foldl_append,
      swapGroupsSeq_lv_aux l size1 k p]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [bubble (l + size1 + k) size1 _ (by omega)]
    repeat' split
    all_goals omega

/-- **`swap_groups(l)`** exchanges the block of `size1` levels at `l` with the
block of `size2` levels after it. -/
theorem swapGroupsSeq_lv (O : Order) (e : Edge) (l size1 size2 v : Nat) :
    (swapSeq O (swapGroupsSeq l size1 size2) e).1.lv v =
      blockSwap l size1 size2 (O.lv v) := by
  rw [swapSeq_lv, swapGroupsSeq, swapGroupsSeq_lv_aux]; rfl

/-- A group: the variables `first, …, first + size - 1` at the adjacent
levels `start, …, start + size - 1`, in this order (`make_group`). -/
def Contig (O : Order) (first size start : Nat) : Prop :=
  ∀ i, i < size → O.lv (first + i) = start + i

/-- **Groups stay adjacent.** After `swap_groups(l)`, with the group `g1`
at level `l` and the group `g2` right after it, `g2` is at level `l` and
`g1` right after it, each in its own order; every variable outside the two
blocks keeps its level (so every other group stays where it was). -/
theorem swapGroups_contig (O : Order) (e : Edge) (l size1 size2 g1 g2 : Nat)
    (h1 : Contig O g1 size1 l) (h2 : Contig O g2 size2 (l + size1)) :
    Contig (swapSeq O (swapGroupsSeq l size1 size2) e).1 g2 size2 l ∧
    Contig (swapSeq O (swapGroupsSeq l size1 size2) e).1 g1 size1 (l + size2) ∧
    ∀ v, (O.lv v < l ∨ l + size1 + size2 ≤ O.lv v) →
      (swapSeq O (swapGroupsSeq l size1 size2) e).1.lv v = O.lv v := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun v hv => ?_⟩
  · rw [swapGroupsSeq_lv, h2 i hi, blockSwap]
    repeat' split
    all_goals omega
  · rw [swapGroupsSeq_lv, h1 i hi, blockSwap]
    repeat' split
    all_goals omega
  · rw [swapGroupsSeq_lv, blockSwap]
    repeat' split
    all_goals omega

end HwBdd
