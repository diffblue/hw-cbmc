/-
Module: Proofs — one step of the proved determinization

The facts about `PSafra.step` (`Impl/PSafra.lean`) that the two
directions of the correctness proof use, for a set `sel` of edges that is
exactly the set of items enabled on a letter (`Exact`):

* `build` keeps, for every destination, a best candidate (`build_spec`);
* every entry of the successor comes from an edge of an entry of the
  tree, and every enabled edge leads to an entry (`step_origin`,
  `step_exists`);
* the colour is the least of the red and green braces (`colour_some`,
  `colour_none`);
* the renaming `rank` keeps the braces below a brace that has not been
  removed, and keeps the order of the braces that remain.
-/

import Ltl2tgba.Proof.PSafraOrder
import Ltl2tgba.Proof.Monitor

namespace Ltl2tgba
namespace PSafra

/-! ## The best candidates -/

/-- The entries of a tree are sorted by state. -/
def Sorted (t : Tree) : Prop := t.Pairwise fun x y => x.1 < y.1

theorem keys_insertMin (d : Nat) (p : List Nat) : ∀ (t : Tree) (x : Nat × List Nat),
    x ∈ insertMin d p t → x.1 = d ∨ x ∈ t
  | [], x, h => by simp [insertMin] at h; exact Or.inl (by rw [h])
  | (q, r) :: ts, x, h => by
      simp only [insertMin] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl rfl
        · exact Or.inr h
      · split at h
        · rename_i hdq
          rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl hdq.symm
          · exact Or.inr (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inr List.mem_cons_self
          · rcases keys_insertMin d p ts x h with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_cons_of_mem _ h)

theorem sorted_insertMin (d : Nat) (p : List Nat) : ∀ t : Tree, Sorted t → Sorted (insertMin d p t)
  | [], _ => List.pairwise_singleton _ _
  | (q, r) :: ts, h => by
      have h' := List.pairwise_cons.mp h
      simp only [insertMin]
      split
      · rename_i hdq
        refine List.Pairwise.cons (fun y hy => ?_) h
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hdq
        · exact Nat.lt_trans hdq (h'.1 y hy)
      · split
        · rename_i _ hdq
          subst hdq
          exact List.Pairwise.cons (fun y hy => h'.1 y hy) h'.2
        · rename_i h1 h2
          refine List.Pairwise.cons (fun y hy => ?_) (sorted_insertMin d p ts h'.2)
          rcases keys_insertMin d p ts y hy with hy | hy
          · show q < y.1; omega
          · exact h'.1 y hy

theorem sorted_unique {t : Tree} (h : Sorted t) {a : Nat} {r r' : List Nat} (h1 : (a, r) ∈ t)
    (h2 : (a, r') ∈ t) : r = r' := by
  induction t with
  | nil => simp at h1
  | cons x ts ih =>
      have h' := List.pairwise_cons.mp h
      rcases List.mem_cons.mp h1 with e1 | e1 <;> rcases List.mem_cons.mp h2 with e2 | e2
      · rw [← e1] at e2; exact (Prod.mk.inj e2).2.symm
      · have := h'.1 _ e2; rw [← e1] at this; simp at this
      · have := h'.1 _ e1; rw [← e2] at this; simp at this
      · exact ih h'.2 e1 e2

theorem mem_insertMin_keep (d : Nat) (p : List Nat) : ∀ (t : Tree) (a : Nat) (r : List Nat),
    (a, r) ∈ t → a ≠ d → (a, r) ∈ insertMin d p t
  | [], _, _, h, _ => by simp at h
  | (q, r0) :: ts, a, r, h, had => by
      simp only [insertMin]
      split
      · exact List.mem_cons_of_mem _ h
      · split
        · rename_i _ hdq
          subst hdq
          rcases List.mem_cons.mp h with e | e
          · cases e; exact absurd rfl had
          · exact List.mem_cons_of_mem _ e
        · rcases List.mem_cons.mp h with e | e
          · rw [e]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (mem_insertMin_keep d p ts a r e had)

theorem mem_insertMin_new (d : Nat) (p : List Nat) : ∀ t : Tree, ∃ r, (d, r) ∈ insertMin d p t
  | [] => ⟨p, by simp [insertMin]⟩
  | (q, r0) :: ts => by
      simp only [insertMin]
      split
      · exact ⟨p, List.mem_cons_self⟩
      · split
        · rename_i _ hdq
          subst hdq
          exact ⟨_, List.mem_cons_self⟩
        · obtain ⟨r, hr⟩ := mem_insertMin_new d p ts
          exact ⟨r, List.mem_cons_of_mem _ hr⟩

theorem mem_insertMin_fwd (d : Nat) (p : List Nat) : ∀ (t : Tree), Sorted t → ∀ (r : List Nat),
    (d, r) ∈ insertMin d p t →
      ((∀ r', (d, r') ∉ t) ∧ r = p) ∨ ∃ r', (d, r') ∈ t ∧ r = if better p r' then p else r'
  | [], _, r, h => by simp [insertMin] at h; exact Or.inl ⟨fun _ h => by simp at h, h⟩
  | (q, r0) :: ts, hs, r, h => by
      have h' := List.pairwise_cons.mp hs
      simp only [insertMin] at h
      split at h
      · rename_i hdq
        rcases List.mem_cons.mp h with e | e
        · refine Or.inl ⟨fun r' hr' => ?_, (Prod.mk.inj e).2⟩
          rcases List.mem_cons.mp hr' with e' | e'
          · cases e'; omega
          · have := h'.1 _ e'; simp at this; omega
        · rcases List.mem_cons.mp e with e | e
          · cases e; omega
          · have := h'.1 _ e; simp at this; omega
      · split at h
        · rename_i _ hdq
          subst hdq
          rcases List.mem_cons.mp h with e | e
          · exact Or.inr ⟨r0, List.mem_cons_self, (Prod.mk.inj e).2⟩
          · have := h'.1 _ e; simp at this
        · rename_i h1 h2
          rcases List.mem_cons.mp h with e | e
          · cases e; exact absurd rfl h2
          · rcases mem_insertMin_fwd d p ts h'.2 r e with ⟨hn, hr⟩ | ⟨r', hr', hr⟩
            · refine Or.inl ⟨fun r' hr' => ?_, hr⟩
              rcases List.mem_cons.mp hr' with e' | e'
              · cases e'; exact h2 rfl
              · exact hn r' e'
            · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', hr⟩

theorem mem_insertMin_other (d : Nat) (p : List Nat) (t : Tree) (a : Nat) (r : List Nat)
    (h : (a, r) ∈ insertMin d p t) (had : a ≠ d) : (a, r) ∈ t := by
  rcases keys_insertMin d p t _ h with h | h
  · exact absurd h had
  · exact h

/-- The invariant of `build`: sorted, every entry a best candidate, every
candidate's destination present. -/
def BInv (t : Tree) (done : List (Nat × List Nat)) : Prop :=
  Sorted t ∧ (∀ a r, (a, r) ∈ t → (a, r) ∈ done ∧ ∀ r', (a, r') ∈ done → better r' r = false) ∧
    (∀ a r, (a, r) ∈ done → ∃ r', (a, r') ∈ t)

theorem bInv_insert (t : Tree) (done : List (Nat × List Nat)) (d : Nat) (p : List Nat)
    (h : BInv t done) : BInv (insertMin d p t) (done ++ [(d, p)]) := by
  obtain ⟨hs, hb, he⟩ := h
  refine ⟨sorted_insertMin d p t hs, fun a r har => ?_, fun a r har => ?_⟩
  · by_cases had : a = d
    · subst had
      rcases mem_insertMin_fwd a p t hs r har with ⟨hn, rfl⟩ | ⟨r', hr', hr⟩
      · refine ⟨List.mem_append_right _ (List.mem_singleton_self _), fun r'' hr'' => ?_⟩
        rcases List.mem_append.mp hr'' with hr'' | hr''
        · obtain ⟨r3, hr3⟩ := he a r'' hr''
          exact absurd hr3 (hn r3)
        · simp at hr''; rw [hr'']; exact better_irrefl _
      · obtain ⟨hr'd, hr'b⟩ := hb a r' hr'
        by_cases hpr : better r r' = true
        · -- a new best candidate
          have hrp : better p r' = true := by
            by_cases hp : better p r' = true
            · exact hp
            · simp only [hp, Bool.false_eq_true, ite_false] at hr
              subst hr; rw [better_irrefl] at hpr; cases hpr
          simp only [hrp, ite_true] at hr
          subst hr
          refine ⟨List.mem_append_right _ (List.mem_singleton_self _), fun r'' hr'' => ?_⟩
          rcases List.mem_append.mp hr'' with hr'' | hr''
          · cases h3 : better r'' r
            · rfl
            · have := better_trans r'' r r' h3 hrp
              rw [hr'b r'' hr''] at this; cases this
          · simp at hr''; rw [hr'']; exact better_irrefl _
        · have hpr' : better p r' = false := by
            cases hp : better p r'
            · rfl
            · simp only [hp, ite_true] at hr; subst hr; exact absurd hp hpr
          simp only [hpr', Bool.false_eq_true, ite_false] at hr
          subst hr
          refine ⟨List.mem_append_left _ hr'd, fun r'' hr'' => ?_⟩
          rcases List.mem_append.mp hr'' with hr'' | hr''
          · exact hr'b r'' hr''
          · simp at hr''; rw [hr'']; exact hpr'
    · have := mem_insertMin_other d p t a r har had
      obtain ⟨h1, h2⟩ := hb a r this
      refine ⟨List.mem_append_left _ h1, fun r' hr' => ?_⟩
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact h2 r' hr'
      · simp at hr'; exact absurd hr'.1 had
  · rcases List.mem_append.mp har with har | har
    · by_cases had : a = d
      · subst had; exact mem_insertMin_new a p t
      · obtain ⟨r', hr'⟩ := he a r har
        exact ⟨r', mem_insertMin_keep d p t a r' hr' had⟩
    · simp at har
      obtain ⟨rfl, -⟩ := har
      exact mem_insertMin_new a p t

theorem bInv_foldl : ∀ (cs : List (Nat × List Nat)) (t : Tree) (done : List (Nat × List Nat)),
    BInv t done → BInv (cs.foldl (fun t c => insertMin c.1 c.2 t) t) (done ++ cs)
  | [], t, done, h => by simpa using h
  | c :: cs, t, done, h => by
      have := bInv_foldl cs _ _ (bInv_insert t done c.1 c.2 h)
      simpa using this

/-- What `build` computes. -/
theorem build_spec (cs : List (Nat × List Nat)) : BInv (build cs) cs := by
  have := bInv_foldl cs [] [] ⟨List.Pairwise.nil, fun _ _ h => by simp at h,
    fun _ _ h => by simp at h⟩
  simpa [build] using this

/-! ## Paths and braces -/

theorem lt_pmax : ∀ (p : List Nat) (b : Nat), b ∈ p → b < pmax p
  | [], _, h => by simp at h
  | x :: xs, b, h => by
      simp only [pmax]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := lt_pmax xs b h; omega

theorem pmax_le_topOf : ∀ (T : Tree) (x : Nat × List Nat), x ∈ T → pmax x.2 ≤ topOf T
  | [], _, h => by simp at h
  | y :: ts, x, h => by
      simp only [topOf]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := pmax_le_topOf ts x h; omega

/-- Every brace of a tree is below its `topOf`. -/
theorem lt_topOf (T : Tree) (q : Nat) (p : List Nat) (h : (q, p) ∈ T) (b : Nat) (hb : b ∈ p) :
    b < topOf T :=
  Nat.lt_of_lt_of_le (lt_pmax p b hb) (pmax_le_topOf T (q, p) h)

theorem mem_used (S : Tree) (b : Nat) : b ∈ used S ↔ ∃ x, x ∈ S ∧ b ∈ x.2 := by
  simp [used]

theorem mem_cut (g : Nat → Bool) : ∀ (l : List Nat) (x : Nat), x ∈ cut g l → x ∈ l
  | [], _, h => h
  | y :: ys, x, h => by
      simp only [cut] at h
      split at h
      · simp at h; subst h; exact List.mem_cons_self
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_cut g ys x h)

/-- `b` occurs before the end of the path. -/
def Deep (b : Nat) : List Nat → Prop
  | [] => False
  | x :: xs => (x = b ∧ xs ≠ []) ∨ Deep b xs

theorem deep_mem (b : Nat) : ∀ l : List Nat, Deep b l → b ∈ l
  | [], h => h.elim
  | x :: xs, h => by
      rcases h with ⟨rfl, -⟩ | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (deep_mem b xs h)

theorem deep_of_cut (b : Nat) (g : Nat → Bool) : ∀ l : List Nat, Deep b (cut g l) → Deep b l
  | [], h => h
  | x :: xs, h => by
      simp only [cut] at h
      split at h
      · rcases h with ⟨_, h⟩ | h
        · exact absurd rfl h
        · exact h.elim
      · rcases h with ⟨rfl, h⟩ | h
        · refine Or.inl ⟨rfl, fun hx => ?_⟩
          subst hx; exact h rfl
        · exact Or.inr (deep_of_cut b g xs h)

theorem deep_of_map (b : Nat) (f : Nat → Nat) : ∀ l : List Nat, (∀ x, x ∈ l → f x = b → x = b) →
    Deep b (l.map f) → Deep b l
  | [], _, h => h
  | x :: xs, hf, h => by
      simp only [List.map_cons] at h
      rcases h with ⟨hx, h⟩ | h
      · refine Or.inl ⟨hf x List.mem_cons_self hx, fun he => ?_⟩
        subst he; exact h rfl
      · exact Or.inr (deep_of_map b f xs (fun y hy => hf y (List.mem_cons_of_mem _ hy)) h)

theorem deep_append (b n : Nat) : ∀ l : List Nat, Deep b (l ++ [n]) → b ∈ l
  | [], h => by simp [Deep] at h
  | x :: xs, h => by
      rcases h with ⟨rfl, -⟩ | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (deep_append b n xs h)

theorem deep_of_not_last (b : Nat) : ∀ l : List Nat, b ∈ l → l.getLast? ≠ some b → Deep b l
  | [], h, _ => by simp at h
  | x :: xs, h, hl => by
      by_cases hxs : xs = []
      · subst hxs
        simp at h hl; exact absurd h.symm hl
      · rw [List.getLast?_cons_of_ne_nil hxs] at hl
        rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl ⟨rfl, hxs⟩
        · exact Or.inr (deep_of_not_last b xs h hl)

/-- A path cut at a green brace `b` that it contains ends at `b`. -/
theorem not_deep_cut (b : Nat) (g : Nat → Bool) (hg : g b = true) :
    ∀ l : List Nat, ¬ Deep b (cut g l)
  | [], h => h
  | x :: xs, h => by
      simp only [cut] at h
      split at h
      · rcases h with ⟨_, h⟩ | h
        · exact h rfl
        · exact h
      · rename_i hx
        rcases h with ⟨rfl, -⟩ | h
        · exact hx hg
        · exact not_deep_cut b g hg xs h

/-! ## Renaming the braces -/

theorem rank_zero (us : List Nat) : rank us 0 = 0 := rfl

theorem rank_succ (us : List Nat) (b : Nat) :
    rank us (b + 1) = rank us b + (if b ∈ us then 1 else 0) := by
  unfold rank
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases hb : b ∈ us
  · simp [hb]
  · simp [hb]

theorem rank_le (us : List Nat) : ∀ b, rank us b ≤ b
  | 0 => Nat.le_refl _
  | b + 1 => by rw [rank_succ]; have := rank_le us b; split <;> omega

theorem rank_eq (us : List Nat) : ∀ b, (∀ c, c < b → c ∈ us) → rank us b = b
  | 0, _ => rfl
  | b + 1, h => by
      rw [rank_succ, rank_eq us b (fun c hc => h c (by omega))]
      simp [h b (by omega)]

theorem rank_ge (us : List Nat) (a : Nat) (ha : ∀ c, c < a → c ∈ us) : ∀ b, a ≤ b → a ≤ rank us b
  | b, hab => by
      induction b with
      | zero => rw [Nat.le_zero.mp hab]; exact Nat.le_refl _
      | succ b ih =>
          rcases Nat.lt_or_ge b a with hlt | hge
          · have : a = b + 1 := by omega
            subst this; rw [rank_eq us (b + 1) ha]; exact Nat.le_refl _
          · rw [rank_succ]; have := ih hge; split <;> omega

theorem rank_lt (us : List Nat) (c : Nat) (hc : c ∉ us) : ∀ b, c < b → rank us b < b
  | b, hcb => by
      induction b with
      | zero => omega
      | succ b ih =>
          rw [rank_succ]
          rcases Nat.lt_or_ge c b with hlt | hge
          · have := ih hlt; split <;> omega
          · have : c = b := by omega
            subst this
            simp only [hc, ite_false]
            have := rank_le us c; omega

theorem rank_mono (us : List Nat) (a : Nat) (ha : a ∈ us) : ∀ b, a < b → rank us a < rank us b
  | b, hab => by
      induction b with
      | zero => omega
      | succ b ih =>
          rw [rank_succ]
          rcases Nat.lt_or_ge a b with hlt | hge
          · have := ih hlt; split <;> omega
          · have : a = b := by omega
            subst this; simp [ha]

/-- The only brace of `us` that `rank` maps to `b`, when `b` is in `us`
and keeps its number, is `b`. -/
theorem rank_inj (us : List Nat) (b : Nat) (hb : b ∈ us) (hr : rank us b = b) (x : Nat)
    (hx : x ∈ us) (h : rank us x = b) : x = b := by
  rcases Nat.lt_trichotomy x b with hlt | heq | hgt
  · have := rank_mono us x hx b hlt; omega
  · exact heq
  · have := rank_mono us b hb x hgt; omega

/-! ## The colour -/

theorem find?_range_some (p : Nat → Bool) : ∀ (n b : Nat), (List.range n).find? p = some b →
    b < n ∧ p b = true ∧ ∀ c, c < b → p c = false
  | 0, _, h => by simp at h
  | n + 1, b, h => by
      rw [List.range_succ, List.find?_append] at h
      cases h1 : (List.range n).find? p with
      | some b' =>
          rw [h1] at h
          simp only [Option.some_or, Option.some.injEq] at h
          subst h
          obtain ⟨a, b, c⟩ := find?_range_some p n b' h1
          exact ⟨by omega, b, c⟩
      | none =>
          rw [h1] at h
          simp only [Option.none_or] at h
          have h1' := List.find?_eq_none.mp h1
          by_cases hp : p n = true
          · simp [hp] at h
            subst h
            refine ⟨by omega, hp, fun c hc => ?_⟩
            have := h1' c (List.mem_range.mpr hc)
            simpa using this
          · simp [hp] at h

theorem find?_range_none (p : Nat → Bool) (n : Nat) (h : (List.range n).find? p = none) :
    ∀ c, c < n → p c = false := by
  intro c hc
  have := List.find?_eq_none.mp h c (List.mem_range.mpr hc)
  simpa using this

/-- A colour is that of the least brace below `top` that is red or green. -/
theorem colour_some (top : Nat) (g : Nat → Bool) (us : List Nat) (c : Nat)
    (h : colour top g us = some c) :
    ∃ b, b < top ∧ (b ∉ us ∨ g b = true) ∧ (∀ b', b' < b → b' ∈ us ∧ g b' = false) ∧
      c = if b ∈ us then 2 * b + 1 else 2 * b := by
  unfold colour at h
  cases hf : (List.range top).find? (fun b => !us.contains b || g b) with
  | none => rw [hf] at h; cases h
  | some b =>
      rw [hf] at h
      simp only [Option.map_some, Option.some.injEq] at h
      obtain ⟨h1, h2, h3⟩ := find?_range_some _ top b hf
      refine ⟨b, h1, ?_, fun b' hb' => ?_, ?_⟩
      · simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at h2
        exact h2
      · have := h3 b' hb'
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.contains_eq_mem,
          decide_eq_true_eq] at this
        exact this
      · rw [← h]
        by_cases hb : b ∈ us
        · simp [hb]
        · simp [hb]

theorem colour_none (top : Nat) (g : Nat → Bool) (us : List Nat) (h : colour top g us = none) :
    ∀ b, b < top → b ∈ us ∧ g b = false := by
  unfold colour at h
  cases hf : (List.range top).find? (fun b => !us.contains b || g b) with
  | some b => rw [hf] at h; cases h
  | none =>
      intro b hb
      have := find?_range_none _ top hf b hb
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.contains_eq_mem,
        decide_eq_true_eq] at this
      exact this

/-- The colours are below `2 top`. -/
theorem colour_lt (top : Nat) (g : Nat → Bool) (us : List Nat) (c : Nat)
    (h : colour top g us = some c) : c < 2 * top := by
  obtain ⟨b, hb, -, -, rfl⟩ := colour_some top g us c h
  split <;> omega

/-- The colour is at least `m`. -/
def ColGe (col : Option Nat) (m : Nat) : Prop := ∀ c, col = some c → m ≤ c

/-- No colour below `2b`: the braces below `b` remain and are not green. -/
theorem colGe_even (top : Nat) (g : Nat → Bool) (us : List Nat) (b : Nat)
    (h : ColGe (colour top g us) (2 * b)) : ∀ c, c < b → c < top → c ∈ us ∧ g c = false := by
  intro c hcb hct
  cases hc : colour top g us with
  | none => exact colour_none top g us hc c hct
  | some k =>
      obtain ⟨b', -, -, hmin, hk⟩ := colour_some top g us k hc
      have := h k hc
      have hb' : b ≤ b' := by split at hk <;> omega
      exact hmin c (by omega)

/-- No colour below `2b + 1`: moreover `b` remains. -/
theorem colGe_odd (top : Nat) (g : Nat → Bool) (us : List Nat) (b : Nat)
    (h : ColGe (colour top g us) (2 * b + 1)) (hb : b < top) : b ∈ us := by
  cases hc : colour top g us with
  | none => exact (colour_none top g us hc b hb).1
  | some k =>
      obtain ⟨b', -, hrg, hmin, hk⟩ := colour_some top g us k hc
      have := h k hc
      rcases Nat.lt_or_ge b b' with hlt | hge
      · exact (hmin b hlt).1
      · by_cases hu : b' ∈ us
        · simp only [hu, ite_true] at hk
          have : b' = b := by omega
          subst this; exact hu
        · simp only [hu, ite_false] at hk; omega

theorem colGe_of_odd (top : Nat) (g : Nat → Bool) (us : List Nat) (b : Nat)
    (h : ColGe (colour top g us) (2 * b + 1)) : ColGe (colour top g us) (2 * b) :=
  fun c hc => by have := h c hc; omega

/-- Colour `2b + 1`: `b` is green and remains. -/
theorem colour_odd (top : Nat) (g : Nat → Bool) (us : List Nat) (b : Nat)
    (h : colour top g us = some (2 * b + 1)) : b < top ∧ g b = true ∧ b ∈ us := by
  obtain ⟨b', hb', hrg, -, hk⟩ := colour_some top g us _ h
  by_cases hu : b' ∈ us
  · simp only [hu, ite_true] at hk
    have : b' = b := by omega
    subst this
    rcases hrg with hrg | hrg
    · exact absurd hu hrg
    · exact ⟨hb', hrg, hu⟩
  · simp only [hu, ite_false] at hk; omega

/-- Colour `2b`: `b` was a brace and is removed. -/
theorem colour_even (top : Nat) (g : Nat → Bool) (us : List Nat) (b : Nat)
    (h : colour top g us = some (2 * b)) : b < top ∧ b ∉ us := by
  obtain ⟨b', hb', -, -, hk⟩ := colour_some top g us _ h
  by_cases hu : b' ∈ us
  · simp only [hu, ite_true] at hk; omega
  · simp only [hu, ite_false] at hk
    have : b' = b := by omega
    subst this; exact ⟨hb', hu⟩

end PSafra
end Ltl2tgba
