/-
Module: Proofs — the number of states of the tableau

`stateCands ψ` lists, without duplicates, the obligations a state of the
tableau of `ψ` can hold: the members of the closure (`tabCl`,
`Proof/TableauFinite.lean`) other than `true` and conjunctions.

* With SEREs, a state is a list without duplicates over `stateCands ψ`:
  at most `arrCount (stateCands ψ).length` states (`tableau_closed`).
* Without SERE operators (`Nnf.noSere`), the comparison `Nnf.cmp` that
  puts states in canonical order never reaches its fallback on hash
  values: it is a strict total order (`cmp_eq_iff`, `cmp_swap`,
  `cmp_lt_trans`).  So `canon` sorts strictly (`canon_sorted`), a state
  is determined by the set of its obligations, and there are at most
  `2 ^ (stateCands ψ).length` states (`tableau_closed_sorted`).

With SEREs the comparison falls back to hash values, which this
development does not show to be injective, so two orders of the same
obligations are not excluded and the bound counts lists.
-/

import Ltl2tgba.Proof.TableauFinite

namespace Ltl2tgba

/-! ## The comparison on formulas without SEREs -/

namespace Nnf

/-- No SERE operator occurs. -/
def noSere : Nnf → Bool
  | .tt | .ff | .lit _ _ => true
  | .and a b | .or a b | .U a b | .R a b => a.noSere && b.noSere
  | .next a => a.noSere
  | _ => false

/-- The position of the constructor in `cmp`'s order. -/
def rank : Nnf → Nat
  | .tt => 0
  | .ff => 1
  | .lit _ _ => 2
  | .next _ => 3
  | .and _ _ => 4
  | .or _ _ => 5
  | .U _ _ => 6
  | .R _ _ => 7
  | _ => 8

end Nnf

open Nnf

theorem cmp_rank : ∀ (a b : Nnf), a.noSere = true → b.noSere = true → a.rank ≠ b.rank →
    Nnf.cmp a b = compare a.rank b.rank := by
  intro a b ha hb hr
  cases a <;> cases b <;> first | rfl | simp_all [rank, noSere]

theorem rank_next {b : Nnf} (h : b.rank = 3) : ∃ b1, b = .next b1 := by
  cases b <;> simp_all [rank]
theorem rank_lit {b : Nnf} (h : b.rank = 2) : ∃ p x, b = .lit p x := by
  cases b <;> simp_all [rank]
theorem rank_tt {b : Nnf} (h : b.rank = 0) : b = .tt := by
  cases b <;> simp_all [rank]
theorem rank_ff {b : Nnf} (h : b.rank = 1) : b = .ff := by
  cases b <;> simp_all [rank]
theorem rank_and {b : Nnf} (h : b.rank = 4) : ∃ b1 b2, b = .and b1 b2 := by
  cases b <;> simp_all [rank]
theorem rank_or {b : Nnf} (h : b.rank = 5) : ∃ b1 b2, b = .or b1 b2 := by
  cases b <;> simp_all [rank]
theorem rank_U {b : Nnf} (h : b.rank = 6) : ∃ b1 b2, b = .U b1 b2 := by
  cases b <;> simp_all [rank]
theorem rank_R {b : Nnf} (h : b.rank = 7) : ∃ b1 b2, b = .R b1 b2 := by
  cases b <;> simp_all [rank]

/-! ### Lexicographic combination -/

theorem lex_eq {α β : Type} {f : α → α → Ordering} {g : β → β → Ordering} {a1 b1 : α}
    {a2 b2 : β} (E1 : f a1 b1 = .eq → a1 = b1) (E2 : g a2 b2 = .eq → a2 = b2)
    (h : (f a1 b1).then (g a2 b2) = .eq) : a1 = b1 ∧ a2 = b2 := by
  rw [Ordering.then_eq_eq] at h
  exact ⟨E1 h.1, E2 h.2⟩

theorem lex_lt_trans {α β : Type} {f : α → α → Ordering} {g : β → β → Ordering}
    {a1 b1 c1 : α} {a2 b2 c2 : β} (Eab : f a1 b1 = .eq → a1 = b1) (Ebc : f b1 c1 = .eq → b1 = c1)
    (T1 : f a1 b1 = .lt → f b1 c1 = .lt → f a1 c1 = .lt)
    (T2 : g a2 b2 = .lt → g b2 c2 = .lt → g a2 c2 = .lt)
    (h : (f a1 b1).then (g a2 b2) = .lt) (h' : (f b1 c1).then (g b2 c2) = .lt) :
    (f a1 c1).then (g a2 c2) = .lt := by
  rw [Ordering.then_eq_lt] at h h' ⊢
  rcases h with h | ⟨he, h⟩ <;> rcases h' with h' | ⟨he', h'⟩
  · exact Or.inl (T1 h h')
  · have := Ebc he'; subst this; exact Or.inl h
  · have := Eab he; subst this; exact Or.inl h'
  · have := Ebc he'; subst this; exact Or.inr ⟨he, T2 h h'⟩

theorem nat_cmp_eq {a b : Nat} (h : compare a b = .eq) : a = b := Nat.compare_eq_eq.mp h

theorem nat_cmp_trans {a b c : Nat} (h : compare a b = .lt) (h' : compare b c = .lt) :
    compare a c = .lt := by
  rw [Nat.compare_eq_lt] at h h' ⊢; omega

theorem bool_cmp_eq {a b : Bool} (h : compare a b = .eq) : a = b := by
  cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))

theorem bool_cmp_trans {a b c : Bool} (h : compare a b = .lt) (h' : compare b c = .lt) :
    compare a c = .lt := by
  cases a <;> cases b <;> cases c <;> first | rfl | (exact absurd h (by decide)) |
    (exact absurd h' (by decide))

theorem bool_cmp_swap (a b : Bool) : compare b a = (compare a b).swap := by
  cases a <;> cases b <;> rfl

/-! ### The order properties -/

theorem noSere_bin {a b : Nnf} (h : (a.noSere && b.noSere) = true) :
    a.noSere = true ∧ b.noSere = true := by simpa using h

theorem eq_of_rank {a b : Nnf} (ha : a.noSere = true) (hb : b.noSere = true)
    (h : Nnf.cmp a b = .eq) (hsame : a.rank = b.rank → a = b) : a = b := by
  by_cases hr : a.rank = b.rank
  · exact hsame hr
  · rw [cmp_rank _ _ ha hb hr, Nat.compare_eq_eq] at h; exact absurd h hr

theorem cmp_eq : ∀ (a b : Nnf), a.noSere = true → b.noSere = true → Nnf.cmp a b = .eq → a = b := by
  intro a
  induction a with
  | tt => intro b ha hb h; exact eq_of_rank ha hb h fun hr => (rank_tt hr.symm).symm
  | ff => intro b ha hb h; exact eq_of_rank ha hb h fun hr => (rank_ff hr.symm).symm
  | lit p x =>
    intro b ha hb h
    refine eq_of_rank ha hb h fun hr => ?_
    obtain ⟨q, y, rfl⟩ := rank_lit hr.symm
    obtain ⟨h1, h2⟩ := lex_eq nat_cmp_eq bool_cmp_eq h
    rw [h1, h2]
  | next a1 ih =>
    intro b ha hb h
    refine eq_of_rank ha hb h fun hr => ?_
    obtain ⟨b1, rfl⟩ := rank_next hr.symm
    rw [ih b1 ha hb h]
  | and a1 a2 ih1 ih2 =>
    intro b ha hb h
    refine eq_of_rank ha hb h fun hr => ?_
    obtain ⟨b1, b2, rfl⟩ := rank_and hr.symm
    obtain ⟨h1, h2⟩ := lex_eq (ih1 b1 (noSere_bin ha).1 (noSere_bin hb).1)
      (ih2 b2 (noSere_bin ha).2 (noSere_bin hb).2) h
    rw [h1, h2]
  | or a1 a2 ih1 ih2 =>
    intro b ha hb h
    refine eq_of_rank ha hb h fun hr => ?_
    obtain ⟨b1, b2, rfl⟩ := rank_or hr.symm
    obtain ⟨h1, h2⟩ := lex_eq (ih1 b1 (noSere_bin ha).1 (noSere_bin hb).1)
      (ih2 b2 (noSere_bin ha).2 (noSere_bin hb).2) h
    rw [h1, h2]
  | U a1 a2 ih1 ih2 =>
    intro b ha hb h
    refine eq_of_rank ha hb h fun hr => ?_
    obtain ⟨b1, b2, rfl⟩ := rank_U hr.symm
    obtain ⟨h1, h2⟩ := lex_eq (ih1 b1 (noSere_bin ha).1 (noSere_bin hb).1)
      (ih2 b2 (noSere_bin ha).2 (noSere_bin hb).2) h
    rw [h1, h2]
  | R a1 a2 ih1 ih2 =>
    intro b ha hb h
    refine eq_of_rank ha hb h fun hr => ?_
    obtain ⟨b1, b2, rfl⟩ := rank_R hr.symm
    obtain ⟨h1, h2⟩ := lex_eq (ih1 b1 (noSere_bin ha).1 (noSere_bin hb).1)
      (ih2 b2 (noSere_bin ha).2 (noSere_bin hb).2) h
    rw [h1, h2]
  | econcat | uconcat | closure | nclosure => intro b ha; simp [noSere] at ha

theorem cmp_self : ∀ a : Nnf, Nnf.cmp a a = .eq
  | .tt | .ff => rfl
  | .lit p x => by
      show (compare p p).then (compare x x) = .eq
      rw [Ordering.then_eq_eq]
      exact ⟨Nat.compare_eq_eq.mpr rfl, by cases x <;> rfl⟩
  | .next a => cmp_self a
  | .and a b | .or a b | .U a b | .R a b => by
      show (Nnf.cmp a a).then (Nnf.cmp b b) = .eq
      rw [cmp_self a, cmp_self b]; rfl
  | .econcat _ _ _ | .uconcat _ _ | .closure _ | .nclosure _ _ => by
      simp [Nnf.cmp, compare, compareOfLessAndEq]

theorem cmp_eq_iff (a b : Nnf) (ha : a.noSere = true) (hb : b.noSere = true) :
    Nnf.cmp a b = .eq ↔ a = b :=
  ⟨cmp_eq a b ha hb, fun h => h ▸ cmp_self a⟩

theorem swap_of_rank {a b : Nnf} (ha : a.noSere = true) (hb : b.noSere = true)
    (hsame : a.rank = b.rank → Nnf.cmp b a = (Nnf.cmp a b).swap) :
    Nnf.cmp b a = (Nnf.cmp a b).swap := by
  by_cases hr : a.rank = b.rank
  · exact hsame hr
  · rw [cmp_rank _ _ hb ha (Ne.symm hr), cmp_rank _ _ ha hb hr, Nat.compare_swap]

theorem lex_swap {a1 a2 b1 b2 : Nnf}
    (h1 : Nnf.cmp b1 a1 = (Nnf.cmp a1 b1).swap) (h2 : Nnf.cmp b2 a2 = (Nnf.cmp a2 b2).swap) :
    (Nnf.cmp b1 a1).then (Nnf.cmp b2 a2) = ((Nnf.cmp a1 b1).then (Nnf.cmp a2 b2)).swap := by
  rw [Ordering.swap_then, h1, h2]

theorem cmp_swap : ∀ (a b : Nnf), a.noSere = true → b.noSere = true →
    Nnf.cmp b a = (Nnf.cmp a b).swap := by
  intro a
  induction a with
  | tt => intro b ha hb; exact swap_of_rank ha hb fun hr => by rw [rank_tt hr.symm]; rfl
  | ff => intro b ha hb; exact swap_of_rank ha hb fun hr => by rw [rank_ff hr.symm]; rfl
  | lit p x =>
    intro b ha hb
    refine swap_of_rank ha hb fun hr => ?_
    obtain ⟨q, y, rfl⟩ := rank_lit hr.symm
    show (compare q p).then (compare y x) = ((compare p q).then (compare x y)).swap
    rw [Ordering.swap_then, Nat.compare_swap, ← bool_cmp_swap]
  | next a1 ih =>
    intro b ha hb
    refine swap_of_rank ha hb fun hr => ?_
    obtain ⟨b1, rfl⟩ := rank_next hr.symm
    exact ih b1 ha hb
  | and a1 a2 ih1 ih2 =>
    intro b ha hb
    refine swap_of_rank ha hb fun hr => ?_
    obtain ⟨b1, b2, rfl⟩ := rank_and hr.symm
    exact lex_swap (ih1 b1 (noSere_bin ha).1 (noSere_bin hb).1)
      (ih2 b2 (noSere_bin ha).2 (noSere_bin hb).2)
  | or a1 a2 ih1 ih2 =>
    intro b ha hb
    refine swap_of_rank ha hb fun hr => ?_
    obtain ⟨b1, b2, rfl⟩ := rank_or hr.symm
    exact lex_swap (ih1 b1 (noSere_bin ha).1 (noSere_bin hb).1)
      (ih2 b2 (noSere_bin ha).2 (noSere_bin hb).2)
  | U a1 a2 ih1 ih2 =>
    intro b ha hb
    refine swap_of_rank ha hb fun hr => ?_
    obtain ⟨b1, b2, rfl⟩ := rank_U hr.symm
    exact lex_swap (ih1 b1 (noSere_bin ha).1 (noSere_bin hb).1)
      (ih2 b2 (noSere_bin ha).2 (noSere_bin hb).2)
  | R a1 a2 ih1 ih2 =>
    intro b ha hb
    refine swap_of_rank ha hb fun hr => ?_
    obtain ⟨b1, b2, rfl⟩ := rank_R hr.symm
    exact lex_swap (ih1 b1 (noSere_bin ha).1 (noSere_bin hb).1)
      (ih2 b2 (noSere_bin ha).2 (noSere_bin hb).2)
  | econcat | uconcat | closure | nclosure => intro b ha; simp [noSere] at ha

theorem rank_le_of_lt {a b : Nnf} (ha : a.noSere = true) (hb : b.noSere = true)
    (h : Nnf.cmp a b = .lt) : a.rank ≤ b.rank := by
  by_cases hr : a.rank = b.rank
  · omega
  · rw [cmp_rank _ _ ha hb hr, Nat.compare_eq_lt] at h; omega

theorem trans_of_rank {a b c : Nnf} (ha : a.noSere = true) (hb : b.noSere = true)
    (hc : c.noSere = true) (h : Nnf.cmp a b = .lt) (h' : Nnf.cmp b c = .lt)
    (hsame : a.rank = b.rank → b.rank = c.rank → Nnf.cmp a c = .lt) : Nnf.cmp a c = .lt := by
  have r1 := rank_le_of_lt ha hb h
  have r2 := rank_le_of_lt hb hc h'
  by_cases hac : a.rank = c.rank
  · exact hsame (by omega) (by omega)
  · rw [cmp_rank _ _ ha hc hac, Nat.compare_eq_lt]; omega

theorem lex_trans' {a1 a2 b1 b2 c1 c2 : Nnf}
    (ha : (a1.noSere && a2.noSere) = true) (hb : (b1.noSere && b2.noSere) = true)
    (hc : (c1.noSere && c2.noSere) = true)
    (ih1 : ∀ b c, a1.noSere = true → b.noSere = true → c.noSere = true →
      Nnf.cmp a1 b = .lt → Nnf.cmp b c = .lt → Nnf.cmp a1 c = .lt)
    (ih2 : ∀ b c, a2.noSere = true → b.noSere = true → c.noSere = true →
      Nnf.cmp a2 b = .lt → Nnf.cmp b c = .lt → Nnf.cmp a2 c = .lt)
    (h : (Nnf.cmp a1 b1).then (Nnf.cmp a2 b2) = .lt)
    (h' : (Nnf.cmp b1 c1).then (Nnf.cmp b2 c2) = .lt) :
    (Nnf.cmp a1 c1).then (Nnf.cmp a2 c2) = .lt :=
  lex_lt_trans (cmp_eq _ _ (noSere_bin ha).1 (noSere_bin hb).1)
    (cmp_eq _ _ (noSere_bin hb).1 (noSere_bin hc).1)
    (ih1 b1 c1 (noSere_bin ha).1 (noSere_bin hb).1 (noSere_bin hc).1)
    (ih2 b2 c2 (noSere_bin ha).2 (noSere_bin hb).2 (noSere_bin hc).2) h h'

theorem cmp_lt_trans : ∀ (a b c : Nnf), a.noSere = true → b.noSere = true → c.noSere = true →
    Nnf.cmp a b = .lt → Nnf.cmp b c = .lt → Nnf.cmp a c = .lt := by
  intro a
  induction a with
  | tt =>
    intro b c ha hb hc h h'
    refine trans_of_rank ha hb hc h h' fun hab _ => ?_
    rw [← rank_tt hab.symm, cmp_self] at h; cases h
  | ff =>
    intro b c ha hb hc h h'
    refine trans_of_rank ha hb hc h h' fun hab _ => ?_
    rw [← rank_ff hab.symm, cmp_self] at h; cases h
  | lit p x =>
    intro b c ha hb hc h h'
    refine trans_of_rank ha hb hc h h' fun hab hbc => ?_
    obtain ⟨q, y, rfl⟩ := rank_lit hab.symm
    obtain ⟨q', y', rfl⟩ := rank_lit hbc.symm
    exact lex_lt_trans nat_cmp_eq nat_cmp_eq nat_cmp_trans bool_cmp_trans h h'
  | next a1 ih =>
    intro b c ha hb hc h h'
    refine trans_of_rank ha hb hc h h' fun hab hbc => ?_
    obtain ⟨b1, rfl⟩ := rank_next hab.symm
    obtain ⟨c1, rfl⟩ := rank_next hbc.symm
    exact ih b1 c1 ha hb hc h h'
  | and a1 a2 ih1 ih2 =>
    intro b c ha hb hc h h'
    refine trans_of_rank ha hb hc h h' fun hab hbc => ?_
    obtain ⟨b1, b2, rfl⟩ := rank_and hab.symm
    obtain ⟨c1, c2, rfl⟩ := rank_and hbc.symm
    exact lex_trans' ha hb hc ih1 ih2 h h'
  | or a1 a2 ih1 ih2 =>
    intro b c ha hb hc h h'
    refine trans_of_rank ha hb hc h h' fun hab hbc => ?_
    obtain ⟨b1, b2, rfl⟩ := rank_or hab.symm
    obtain ⟨c1, c2, rfl⟩ := rank_or hbc.symm
    exact lex_trans' ha hb hc ih1 ih2 h h'
  | U a1 a2 ih1 ih2 =>
    intro b c ha hb hc h h'
    refine trans_of_rank ha hb hc h h' fun hab hbc => ?_
    obtain ⟨b1, b2, rfl⟩ := rank_U hab.symm
    obtain ⟨c1, c2, rfl⟩ := rank_U hbc.symm
    exact lex_trans' ha hb hc ih1 ih2 h h'
  | R a1 a2 ih1 ih2 =>
    intro b c ha hb hc h h'
    refine trans_of_rank ha hb hc h h' fun hab hbc => ?_
    obtain ⟨b1, b2, rfl⟩ := rank_R hab.symm
    obtain ⟨c1, c2, rfl⟩ := rank_R hbc.symm
    exact lex_trans' ha hb hc ih1 ih2 h h'
  | econcat | uconcat | closure | nclosure => intro b c ha; simp [noSere] at ha

/-! ## Canonical order -/

/-- The order `canon` sorts by. -/
def cle (a b : Nnf) : Bool := Nnf.cmp a b != .gt

theorem cle_iff (a b : Nnf) : cle a b = true ↔ Nnf.cmp a b ≠ .gt := by
  simp [cle]

theorem cle_trans {a b c : Nnf} (ha : a.noSere = true) (hb : b.noSere = true)
    (hc : c.noSere = true) (h : cle a b = true) (h' : cle b c = true) : cle a c = true := by
  rw [cle_iff] at h h' ⊢
  cases hab : Nnf.cmp a b
  · cases hbc : Nnf.cmp b c
    · rw [cmp_lt_trans a b c ha hb hc hab hbc]; simp
    · rw [← cmp_eq b c hb hc hbc]; rw [hab]; simp
    · exact absurd hbc h'
  · rw [cmp_eq a b ha hb hab]; exact h'
  · exact absurd hab h

theorem cle_total {a b : Nnf} (ha : a.noSere = true) (hb : b.noSere = true) :
    (cle a b || cle b a) = true := by
  simp only [Bool.or_eq_true, cle_iff]
  by_cases h : Nnf.cmp a b = .gt
  · right; rw [cmp_swap a b ha hb, h]; simp [Ordering.swap]
  · exact Or.inl h

/-- `canon` sorts a list of formulas without SEREs. -/
theorem canon_sorted (l : List Nnf) (h : ∀ x, x ∈ l → x.noSere = true) :
    (canon l).Pairwise (fun a b => cle a b = true) := by
  unfold canon
  have hm : l.mergeSort (fun a b => Nnf.cmp a b != .gt) =
      (l.attach.mergeSort (fun a b => cle a.1 b.1)).map Subtype.val := by
    have := List.map_mergeSort (r := fun (a b : {x // x ∈ l}) => cle a.1 b.1)
      (s := fun a b => Nnf.cmp a b != .gt) (f := Subtype.val) (l := l.attach)
      (fun _ _ _ _ => rfl)
    rw [List.attach_map_subtype_val] at this
    exact this.symm
  rw [hm]
  refine List.Pairwise.sublist (dedupAdj_sublist _) ?_
  rw [List.pairwise_map]
  exact List.pairwise_mergeSort
    (fun (a b c : {x // x ∈ l}) h1 h2 => cle_trans (h _ a.2) (h _ b.2) (h _ c.2) h1 h2)
    (fun (a b : {x // x ∈ l}) => cle_total (h _ a.2) (h _ b.2)) _

/-- Strictly sorted. -/
def StrictSorted (l : List Nnf) : Prop := l.Pairwise fun a b => Nnf.cmp a b = .lt

theorem strict_of_sorted {l : List Nnf} (hs : l.Pairwise (fun a b => cle a b = true))
    (hn : l.Nodup) (h : ∀ x, x ∈ l → x.noSere = true) : StrictSorted l := by
  have := List.Pairwise.and hs hn
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) this
  obtain ⟨h1, h2⟩ := hab
  rw [cle_iff] at h1
  cases hc : Nnf.cmp a b
  · rfl
  · exact absurd (cmp_eq a b (h a ha) (h b hb) hc) h2
  · exact absurd hc h1

/-- A strictly sorted list whose members are in a strictly sorted list is
a sublist of it. -/
theorem strict_sublist : ∀ (C Y : List Nnf), StrictSorted C → StrictSorted Y →
    (∀ x, x ∈ C → x.noSere = true) → (∀ y, y ∈ Y → y ∈ C) → Y.Sublist C
  | [], Y, _, _, _, hsub => by
      cases Y with
      | nil => exact List.Sublist.slnil
      | cons y _ => exact absurd (hsub y (List.mem_cons_self ..)) List.not_mem_nil
  | c :: cs, Y, hC, hY, hn, hsub => by
      have hC' := List.pairwise_cons.mp hC
      cases Y with
      | nil => exact List.nil_sublist _
      | cons y ys =>
        have hY' := List.pairwise_cons.mp hY
        by_cases hyc : y = c
        · subst hyc
          refine (strict_sublist cs ys hC'.2 hY'.2 (fun x hx => hn x (List.mem_cons_of_mem _ hx))
            fun z hz => ?_).cons_cons y
          rcases List.mem_cons.mp (hsub z (List.mem_cons_of_mem _ hz)) with rfl | hz'
          · have := hY'.1 z hz; rw [cmp_self] at this; cases this
          · exact hz'
        · refine (strict_sublist cs (y :: ys) hC'.2 hY
            (fun x hx => hn x (List.mem_cons_of_mem _ hx))
            fun z hz => ?_).cons c
          have hy : y ∈ cs := by
            rcases List.mem_cons.mp (hsub y (List.mem_cons_self ..)) with h | h
            · exact absurd h hyc
            · exact h
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hy
          · rcases List.mem_cons.mp (hsub z (List.mem_cons_of_mem _ hz)) with rfl | hz'
            · -- `y < z = c`, but `c < y`
              have h1 := hY'.1 z hz
              have h2 := hC'.1 y hy
              have hzs := hn z (List.mem_cons_self ..)
              have hys := hn y (List.mem_cons_of_mem _ hy)
              rw [cmp_swap z y hzs hys, h2] at h1
              cases h1
            · exact hz'

/-! ## The states of the tableau -/

/-- Remove duplicates, keeping last occurrences. -/
def nubN : List Nnf → List Nnf
  | [] => []
  | x :: xs => if x ∈ xs then nubN xs else x :: nubN xs

theorem mem_nubN (x : Nnf) : ∀ l, x ∈ nubN l ↔ x ∈ l
  | [] => by simp [nubN]
  | y :: l => by
      unfold nubN
      split
      · rename_i h
        rw [mem_nubN x l, List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (rfl | h')
          · exact h
          · exact h'
      · simp [mem_nubN x l]

theorem nodup_nubN : ∀ l : List Nnf, (nubN l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
      unfold nubN
      split
      · exact nodup_nubN xs
      · rename_i h
        exact List.nodup_cons.mpr ⟨fun hm => h ((mem_nubN x xs).mp hm), nodup_nubN xs⟩

/-- A conjunction. -/
def isConj : Nnf → Bool
  | .and _ _ => true
  | _ => false

/-- The obligations a state of the tableau of `ψ` can hold: the members
of the closure other than `true` and conjunctions, without duplicates. -/
def stateCands (ψ : Nnf) : List Nnf :=
  nubN ((tabCl ψ).filter fun g => g != .tt && !isConj g)

/-- The sorted sublists of `stateCands ψ`. -/
def sortedStates (ψ : Nnf) : List (List Nnf) := (subLists (stateCands ψ)).map canon

theorem conjuncts_not_conj : ∀ (f h : Nnf), h ∈ conjuncts f → isConj h = false
  | .and a b, h, hh => by
      simp only [conjuncts, List.mem_append] at hh
      rcases hh with hh | hh
      · exact conjuncts_not_conj a h hh
      · exact conjuncts_not_conj b h hh
  | .tt, h, hh | .ff, h, hh | .lit _ _, h, hh | .or _ _, h, hh | .next _, h, hh
  | .U _ _, h, hh | .R _ _, h, hh | .econcat _ _ _, h, hh | .uconcat _ _, h, hh
  | .closure _, h, hh | .nclosure _ _, h, hh => by
      simp only [conjuncts, List.mem_singleton] at hh; subst hh; rfl

theorem reduceState_ne_tt (l : List Nnf) (g : Nnf) (h : g ∈ reduceState l) : g ≠ .tt := by
  unfold reduceState at h
  rw [mem_canon, keepUnimplied_eq] at h
  rcases keep_sub _ [] g h with h | h
  · exact absurd h List.not_mem_nil
  · rw [List.mem_mergeSort, mem_canon, List.mem_filter] at h
    simpa using h.2

theorem tabCl_noSere : ∀ (ψ : Nnf), ψ.noSere = true → ∀ g, g ∈ tabCl ψ → g.noSere = true
  | .tt, _, g, hg | .ff, _, g, hg | .lit _ _, _, g, hg => by
      simp only [tabCl, List.mem_singleton] at hg; subst hg; rfl
  | .and a b, hψ, g, hg | .or a b, hψ, g, hg | .U a b, hψ, g, hg | .R a b, hψ, g, hg => by
      simp only [tabCl, List.mem_cons, List.mem_append] at hg
      rcases hg with rfl | hg | hg
      · exact hψ
      · exact tabCl_noSere a (noSere_bin hψ).1 g hg
      · exact tabCl_noSere b (noSere_bin hψ).2 g hg
  | .next a, hψ, g, hg => by
      simp only [tabCl, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact hψ
      · exact tabCl_noSere a hψ g hg
  | .econcat _ _ _, hψ, _, _ | .uconcat _ _, hψ, _, _ | .closure _, hψ, _, _
  | .nclosure _ _, hψ, _, _ => by simp [noSere] at hψ

theorem mem_stateCands {ψ g : Nnf} :
    g ∈ stateCands ψ ↔ g ∈ tabCl ψ ∧ g ≠ .tt ∧ isConj g = false := by
  simp [stateCands, mem_nubN]

theorem seres_nil_of_noSere : ∀ {ψ : Nnf}, ψ.noSere = true → seres ψ = []
  | .tt, _ | .ff, _ | .lit _ _, _ => rfl
  | .and a b, h | .or a b, h | .U a b, h | .R a b, h => by
      simp only [seres, seres_nil_of_noSere (noSere_bin h).1, seres_nil_of_noSere (noSere_bin h).2,
        List.append_nil]
  | .next a, h => by simp only [seres, seres_nil_of_noSere (ψ := a) h]
  | .econcat _ _ _, h | .uconcat _ _, h | .closure _, h | .nclosure _ _, h => by simp [noSere] at h

theorem seresOk_of_noSere {ψ : Nnf} (h : ψ.noSere = true) : SeresOk ψ := by
  intro r hr
  rw [seres_nil_of_noSere h] at hr
  exact absurd hr List.not_mem_nil

/-- A next state whose obligations are in the closure of a formula without
SEREs is the sorted list of a sublist of `stateCands ψ`: the sublist of
the obligations it holds. -/
theorem reduceState_mem (ψ : Nnf) (hψ : ψ.noSere = true) (l : List Nnf)
    (hl : ∀ g, g ∈ reduceState l → g ∈ tabCl ψ) : reduceState l ∈ sortedStates ψ := by
  have hn : ∀ x, x ∈ reduceState l → x.noSere = true := fun x hx => tabCl_noSere ψ hψ x (hl x hx)
  have hs : StrictSorted (reduceState l) := by
    refine strict_of_sorted ?_ (reduceState_nodup l) hn
    unfold reduceState
    exact canon_sorted _ fun x hx => hn x (by unfold reduceState; exact (mem_canon x _).mpr hx)
  have hY : ∀ g, g ∈ reduceState l → g ∈ stateCands ψ := fun g hg => by
    refine mem_stateCands.mpr ⟨hl g hg, reduceState_ne_tt l g hg, ?_⟩
    obtain ⟨f, _, hgf⟩ := reduceState_sub l g hg
    exact conjuncts_not_conj f g hgf
  let L := (stateCands ψ).filter fun x => decide (x ∈ reduceState l)
  have hLn : ∀ x, x ∈ canon L → x.noSere = true := fun x hx =>
    tabCl_noSere ψ hψ x (mem_stateCands.mp (List.mem_filter.mp ((mem_canon x L).mp hx)).1).1
  have hL : StrictSorted (canon L) :=
    strict_of_sorted (canon_sorted L fun x hx => hLn x ((mem_canon x L).mpr hx))
      (canon_nodup ((nodup_nubN _).filter _)) hLn
  have h1 : (reduceState l).Sublist (canon L) := strict_sublist _ _ hL hs hLn fun y hy =>
    (mem_canon y L).mpr (List.mem_filter.mpr ⟨hY y hy, by simpa using hy⟩)
  have h2 : (canon L).Sublist (reduceState l) := strict_sublist _ _ hs hL hn fun y hy => by
    simpa [L] using (List.mem_filter.mp ((mem_canon y L).mp hy)).2
  rw [h1.eq_of_length (Nat.le_antisymm h1.length_le h2.length_le)]
  exact List.mem_map.mpr ⟨L, mem_subLists List.filter_sublist, rfl⟩

/-- A next state whose obligations are in the closure is a list without
duplicates over `stateCands ψ`. -/
theorem reduceState_mem_nodup (ψ : Nnf) (l : List Nnf) (hl : ∀ g, g ∈ reduceState l → g ∈ tabCl ψ) :
    reduceState l ∈ nodupLists (stateCands ψ) := by
  refine mem_nodupLists _ _ (reduceState_nodup l) fun g hg => ?_
  refine mem_stateCands.mpr ⟨hl g hg, reduceState_ne_tt l g hg, ?_⟩
  obtain ⟨f, _, hgf⟩ := reduceState_sub l g hg
  exact conjuncts_not_conj f g hgf

/-- With SEREs (whose groups `extOk` checks), the states of the tableau
are among the `arrCount (stateCands ψ).length` lists without duplicates
over `stateCands ψ`. -/
theorem tableau_closed (live : NSere → Bool) (ψ : Nnf) (accs : List Nnf) (bp : Bool)
    (hok : SeresOk ψ) :
    (tableauSAut live ψ accs bp).init ∈ nodupLists (stateCands ψ) ∧
    ∀ Y, Y ∈ nodupLists (stateCands ψ) → ∀ x, x ∈ (tableauSAut live ψ accs bp).succ Y →
      x.1 ∈ nodupLists (stateCands ψ) := by
  refine ⟨reduceState_mem_nodup ψ _ fun h hh => ?_, fun Y hY x hx => ?_⟩
  · obtain ⟨f, hf, hh⟩ := reduceState_sub _ h hh
    rw [List.mem_singleton.mp hf] at hh
    exact conjuncts_tabCl ψ h hh
  · simp only [tableauSAut, succsFast_eq, List.mem_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    have hY' : ∀ g, g ∈ Y → g ∈ tabCl ψ := fun g hg =>
      (mem_stateCands.mp (sub_of_mem_nodupLists hY g hg)).1
    rw [succs_eq] at hc
    obtain ⟨d, hd, he⟩ := mergeChoices_next hc
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    rw [he]
    refine reduceState_mem_nodup ψ _ fun h hh => ?_
    have hc' : c ∈ succs live Y := by rw [succs_eq]; exact hc
    obtain ⟨g, hg, f, hf, hh'⟩ := succs_next live Y c hc' h (by rw [he]; exact hh)
    exact tabCl_next ψ hok g (hY' g hg) f hf h hh'

theorem mem_sortedStates {ψ : Nnf} {Y : List Nnf} (hY : Y ∈ sortedStates ψ) :
    ∀ g, g ∈ Y → g ∈ tabCl ψ := by
  intro g hg
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hY
  exact (mem_stateCands.mp ((sublist_of_mem_subLists hL).subset ((mem_canon g L).mp hg))).1

theorem length_sortedStates (ψ : Nnf) : (sortedStates ψ).length = 2 ^ (stateCands ψ).length := by
  simp [sortedStates, length_subLists]

/-- For a formula without SEREs, the states of the tableau are among the
`2 ^ (stateCands ψ).length` sorted sublists of `stateCands ψ`. -/
theorem tableau_closed_sorted (live : NSere → Bool) (ψ : Nnf) (accs : List Nnf) (bp : Bool)
    (hψ : ψ.noSere = true) :
    (tableauSAut live ψ accs bp).init ∈ sortedStates ψ ∧
    ∀ Y, Y ∈ sortedStates ψ → ∀ x, x ∈ (tableauSAut live ψ accs bp).succ Y →
      x.1 ∈ sortedStates ψ := by
  refine ⟨reduceState_mem ψ hψ _ fun h hh => ?_, fun Y hY x hx => ?_⟩
  · obtain ⟨f, hf, hh⟩ := reduceState_sub _ h hh
    rw [List.mem_singleton.mp hf] at hh
    exact conjuncts_tabCl ψ h hh
  · simp only [tableauSAut, succsFast_eq, List.mem_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    have hY' : ∀ g, g ∈ Y → g ∈ tabCl ψ := mem_sortedStates hY
    rw [succs_eq] at hc
    obtain ⟨d, hd, he⟩ := mergeChoices_next hc
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    rw [he]
    refine reduceState_mem ψ hψ _ fun h hh => ?_
    have hc' : c ∈ succs live Y := by rw [succs_eq]; exact hc
    obtain ⟨g, hg, f, hf, hh'⟩ := succs_next live Y c hc' h (by rw [he]; exact hh)
    exact tabCl_next ψ (seresOk_of_noSere hψ) g (hY' g hg) f hf h hh'

end Ltl2tgba
