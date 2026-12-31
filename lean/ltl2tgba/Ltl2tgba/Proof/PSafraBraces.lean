/-
Module: Proofs — what one step of the determinization does to the braces

For a tree `T` and the set `sel` of its items enabled on a letter `v`
(`Exact`), the successor `T'` of `PSafra.step`:

* `step_origin`: every entry of `T'` comes from an enabled edge of an
  entry of `T`; `step_pre`: every enabled edge leads to an entry whose
  path, up to its first brace `≥ b`, is not worse than that of the source
  when no colour below `2b` is emitted, and better when the edge is
  accepting and the source has no brace `≥ b`, or when brace `b` is red
  and the source has one;
* `step_keep`: without colour below `2b + 1`, brace `b` keeps its number,
  the states in `b` come from states in `b`, and a state deep in `b`
  (`Deep`) comes from one deep in `b` or by an accepting edge; when `b`
  is green (colour `2b + 1`) every state in it comes so, and afterwards
  none is deep in it.
-/

import Ltl2tgba.Proof.PSafraStep

namespace Ltl2tgba
namespace PSafra

/-- `sel` is the set of the items of `its` enabled on letter `v`. -/
def Exact (its : List (Nat × List Nat × IEdge)) (v : Nat → Bool) (sel : List Nat) : Prop :=
  ∀ j, j ∈ sel ↔ ∃ y, its[j]? = some y ∧ y.2.2.label.eval v = true

theorem mem_items (B : GAut) (T : Tree) (y : Nat × List Nat × IEdge) :
    y ∈ items B T ↔ ∃ x, x ∈ T ∧ ∃ e, e ∈ B.out x.1 ∧ y = (x.1, x.2, e) := by
  simp only [items, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x, hx, e, he, rfl⟩; exact ⟨x, hx, e, he, rfl⟩
  · rintro ⟨x, hx, e, he, rfl⟩; exact ⟨x, hx, e, he, rfl⟩

theorem mem_cands (B : GAut) (K : Comps) (top : Nat) (its : List (Nat × List Nat × IEdge))
    (sel : List Nat) (c : Nat × List Nat) :
    c ∈ cands B K top its sel ↔ ∃ j, j ∈ sel ∧ ∃ y, its[j]? = some y ∧ candOf B K top j y = c := by
  simp only [cands, List.mem_filterMap, Option.map_eq_some_iff]

theorem better_of_better_notWorse (a b c : List Nat) (h1 : better a b = true)
    (h2 : better c b = false) : better a c = true := by
  cases h3 : better b c
  · rw [better_total b c h3 h2] at h1; exact h1
  · exact better_trans a b c h1 h3

theorem better_of_notWorse_better (a b c : List Nat) (h1 : better b a = false)
    (h2 : better b c = true) : better a c = true := by
  cases h3 : better a b
  · rw [better_total a b h3 h1]; exact h2
  · exact better_trans a b c h3 h2

theorem pre_append_of_lt (b n : Nat) : ∀ l : List Nat, (∀ x, x ∈ l → x < b) → b ≤ n →
    pre b (l ++ [n]) = l ++ [n]
  | [], _, _ => by simp [pre]
  | x :: xs, h, hn => by
      show pre b (x :: (xs ++ [n])) = x :: (xs ++ [n])
      simp only [pre, h x List.mem_cons_self, ite_true,
        pre_append_of_lt b n xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) hn]

section Step

variable (B : GAut) (K : Comps) (T : Tree) (its : List (Nat × List Nat × IEdge)) (sel : List Nat)
  (v : Nat → Bool)

/-- The best candidates of the step. -/
abbrev bS : Tree := build (cands B K (topOf T) its sel)

/-- The braces that remain after the cut. -/
abbrev bU : List Nat :=
  used ((bS B K T its sel).map fun x => (x.1, cut (green (bS B K T its sel)) x.2))

theorem step_fst (d : Nat) (π' : List Nat) :
    (d, π') ∈ (step B K T its sel).1 ↔
      ∃ p', (d, p') ∈ bS B K T its sel ∧
        π' = (cut (green (bS B K T its sel)) p').map (rank (bU B K T its sel)) := by
  simp only [step, List.map_map, List.mem_map, Function.comp_def, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨d', p'⟩, hm, rfl, rfl⟩; exact ⟨p', hm, rfl⟩
  · rintro ⟨p', hm, rfl⟩; exact ⟨(d, p'), hm, rfl, rfl⟩

theorem step_snd : (step B K T its sel).2 =
    colour (topOf T) (green (bS B K T its sel)) (bU B K T its sel) := rfl

theorem mem_bU (x : Nat) : x ∈ bU B K T its sel ↔
    ∃ d p', (d, p') ∈ bS B K T its sel ∧ x ∈ cut (green (bS B K T its sel)) p' := by
  simp only [bU, mem_used, List.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨d, p'⟩, hm, rfl⟩, hx⟩; exact ⟨d, p', hm, hx⟩
  · rintro ⟨d, p', hm, hx⟩; exact ⟨_, ⟨(d, p'), hm, rfl⟩, hx⟩

variable {B K T its sel v}

/-- Every best candidate comes from an enabled edge of an entry. -/
theorem bS_origin (hE : Exact its v sel) (hits : its = items B T) (d : Nat) (p' : List Nat)
    (h : (d, p') ∈ bS B K T its sel) :
    ∃ j y, its[j]? = some y ∧ (y.1, y.2.1) ∈ T ∧ y.2.2 ∈ B.out y.1 ∧
      y.2.2.label.eval v = true ∧ candOf B K (topOf T) j y = (d, p') := by
  obtain ⟨hc, -⟩ := (build_spec _).2.1 d p' h
  obtain ⟨j, hj, y, hy, hcy⟩ := (mem_cands _ _ _ _ _ _).mp hc
  obtain ⟨y', hy', hv⟩ := (hE j).mp hj
  rw [hy] at hy'; cases hy'
  have hmem : y ∈ items B T := by rw [← hits]; exact List.mem_of_getElem? hy
  obtain ⟨x, hx, e, he, rfl⟩ := (mem_items B T y).mp hmem
  exact ⟨j, _, hy, hx, he, hv, hcy⟩

theorem candOf_fst (top j : Nat) (y : Nat × List Nat × IEdge) :
    (candOf B K top j y).1 = y.2.2.dst := by
  unfold candOf; split <;> rfl

/-- A best candidate is not worse than any candidate for its state. -/
theorem bS_min (d : Nat) (p' : List Nat) (h : (d, p') ∈ bS B K T its sel) (j : Nat) (hj : j ∈ sel)
    (y : Nat × List Nat × IEdge) (hy : its[j]? = some y) (hd : y.2.2.dst = d) :
    better (candOf B K (topOf T) j y).2 p' = false := by
  have hc : (d, (candOf B K (topOf T) j y).2) ∈ cands B K (topOf T) its sel := by
    refine (mem_cands _ _ _ _ _ _).mpr ⟨j, hj, y, hy, Prod.ext ?_ rfl⟩
    rw [candOf_fst, hd]
  exact (build_spec _).2.1 d p' h |>.2 _ hc

/-- The braces of a candidate below `top` are those of its source, or
there are none; it may end with one new brace. -/
theorem candOf_shape (top j : Nat) (y : Nat × List Nat × IEdge) :
    (candOf B K top j y).2 = y.2.1 ∨
      (Safra.accEdge B y.1 y.2.2 = true ∧ (candOf B K top j y).2 = y.2.1 ++ [top + j]) ∨
      (candOf B K top j y).2 = [] ∨ (candOf B K top j y).2 = [top + j] := by
  unfold candOf
  split
  · split
    · rename_i _ h
      simp only [Bool.and_eq_true] at h
      exact Or.inr (Or.inl ⟨h.1, rfl⟩)
    · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))

/-- Inside a component, the candidate is the path of the source, with a
new brace on an accepting edge of a component with accepting edges. -/
theorem candOf_same (top j : Nat) (y : Nat × List Nat × IEdge) (h : K.of y.1 = K.of y.2.2.dst) :
    (candOf B K top j y).2 =
      if Safra.accEdge B y.1 y.2.2 && K.accOf (K.of y.1) then y.2.1 ++ [top + j] else y.2.1 := by
  unfold candOf
  split
  · rfl
  · contradiction

/-- Green braces are old ones. -/
theorem green_lt (hE : Exact its v sel) (hits : its = items B T) (x : Nat)
    (hg : green (bS B K T its sel) x = true) : x < topOf T := by
  simp only [green, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true',
    List.any_eq_false, beq_iff_eq] at hg
  obtain ⟨hu, hl⟩ := hg
  obtain ⟨⟨d, p'⟩, hm, hx⟩ := (mem_used _ x).mp hu
  obtain ⟨j, y, hy, hT, -, -, hc⟩ := bS_origin hE hits d p' hm
  have hp : (candOf B K (topOf T) j y).2 = p' := by rw [hc]
  rcases candOf_shape (B := B) (K := K) (topOf T) j y with h1 | ⟨-, h1⟩ | h1 | h1
  · rw [hp] at h1; subst h1; exact lt_topOf T _ _ hT x hx
  · rw [hp] at h1; subst h1
    rcases List.mem_append.mp hx with hx | hx
    · exact lt_topOf T _ _ hT x hx
    · simp at hx; subst hx
      exact absurd (by simp) (hl _ hm)
  · rw [hp] at h1; subst h1; simp at hx
  · rw [hp] at h1; subst h1
    simp at hx; subst hx
    exact absurd (by simp) (hl _ hm)

/-- Every entry of the successor comes from an enabled edge of an entry. -/
theorem step_origin (hE : Exact its v sel) (hits : its = items B T) (d : Nat) (π' : List Nat)
    (h : (d, π') ∈ (step B K T its sel).1) :
    ∃ q π e, (q, π) ∈ T ∧ e ∈ B.out q ∧ e.label.eval v = true ∧ e.dst = d := by
  obtain ⟨p', hm, -⟩ := (step_fst B K T its sel d π').mp h
  obtain ⟨j, y, -, hT, he, hv, hc⟩ := bS_origin hE hits d p' hm
  exact ⟨y.1, y.2.1, y.2.2, hT, he, hv, by
    have := congrArg Prod.fst hc; rwa [candOf_fst] at this⟩

/-- Every enabled edge leads to an entry. -/
theorem step_exists (hE : Exact its v sel) (hits : its = items B T) (q : Nat) (π : List Nat)
    (e : IEdge) (hq : (q, π) ∈ T) (he : e ∈ B.out q) (hv : e.label.eval v = true) :
    ∃ π', (e.dst, π') ∈ (step B K T its sel).1 := by
  have hmem : (q, π, e) ∈ its := by
    rw [hits]; exact (mem_items B T _).mpr ⟨(q, π), hq, e, he, rfl⟩
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem
  have hjs : j ∈ sel := (hE j).mpr ⟨_, hj, hv⟩
  have hc : (e.dst, (candOf B K (topOf T) j (q, π, e)).2) ∈ cands B K (topOf T) its sel :=
    (mem_cands _ _ _ _ _ _).mpr ⟨j, hjs, _, hj, Prod.ext (candOf_fst _ _ _) rfl⟩
  obtain ⟨p', hp'⟩ := (build_spec _).2.2 _ _ hc
  exact ⟨_, (step_fst B K T its sel _ _).mpr ⟨p', hp', rfl⟩⟩

/-! ## The measure of the completeness proof -/

/-- Every enabled edge leads to an entry whose path, up to its first brace
`≥ b`, is not worse than that of its source, when no colour below `2b` is
emitted, `b ≤ top` and the edge stays in its component; it is better
when the edge is accepting (in a component with accepting edges) and the
source has no brace `≥ b`, or when `b` is red and the source has one. -/
theorem step_pre (hE : Exact its v sel) (hits : its = items B T) (b : Nat)
    (hcol : ColGe (step B K T its sel).2 (2 * b)) (hbt : b ≤ topOf T)
    (q : Nat) (π : List Nat) (e : IEdge) (hq : (q, π) ∈ T) (he : e ∈ B.out q)
    (hv : e.label.eval v = true) (hsame : K.of q = K.of e.dst) :
    ∃ π', (e.dst, π') ∈ (step B K T its sel).1 ∧ better (pre b π) (pre b π') = false ∧
      (Safra.accEdge B q e = true → K.accOf (K.of q) = true → (∀ x, x ∈ π → x < b) →
        better (pre b π') (pre b π) = true) ∧
      ((step B K T its sel).2 = some (2 * b) → (∃ x, x ∈ π ∧ b ≤ x) →
        better (pre b π') (pre b π) = true) := by
  rw [step_snd] at hcol ⊢
  have hlow := colGe_even _ _ _ b hcol
  -- the item of the edge
  have hmem : (q, π, e) ∈ its := by
    rw [hits]; exact (mem_items B T _).mpr ⟨(q, π), hq, e, he, rfl⟩
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem
  have hjs : j ∈ sel := (hE j).mpr ⟨_, hj, hv⟩
  have hc : (e.dst, (candOf B K (topOf T) j (q, π, e)).2) ∈ cands B K (topOf T) its sel :=
    (mem_cands _ _ _ _ _ _).mpr ⟨j, hjs, _, hj, Prod.ext (candOf_fst _ _ _) rfl⟩
  obtain ⟨p', hp'⟩ := (build_spec _).2.2 _ _ hc
  have hmin := bS_min e.dst p' hp' j hjs _ hj rfl
  generalize hx : (candOf B K (topOf T) j (q, π, e)).2 = x at hmin
  let g := green (bS B K T its sel)
  let us := bU B K T its sel
  let l := cut g p'
  have hπ' : (e.dst, l.map (rank us)) ∈ (step B K T its sel).1 :=
    (step_fst B K T its sel _ _).mpr ⟨p', hp', rfl⟩
  refine ⟨l.map (rank us), hπ', ?_⟩
  -- the cut keeps `pre b`
  have hcut : pre b l = pre b p' := by
    refine pre_cut b g p' (fun y _ hgy => ?_)
    have hyt := green_lt hE hits y hgy
    rcases Nat.lt_or_ge y b with hyb | hyb
    · have h2 := (hlow y hyb hyt).2
      simp only [g] at hgy
      rw [h2] at hgy; cases hgy
    · exact hyb
  -- the renaming does not make it worse
  have hmap := pre_map b (rank us) l
    (fun y _ hyb => rank_eq us y (fun c hc => (hlow c (by omega) (by omega)).1))
    (fun y _ hyb => ⟨rank_ge us b (fun c hc => (hlow c hc (by omega)).1) y hyb, rank_le us y⟩)
  have A1 : better (pre b l) (pre b (l.map (rank us))) = false := hmap.1
  have A2 : better (pre b x) (pre b p') = false := pre_mono b x p' hmin
  have A12 : better (pre b x) (pre b (l.map (rank us))) = false := by
    rw [← hcut] at A2; exact notWorse_trans _ _ _ A1 A2
  -- `pre b x` against `pre b π`
  have hshape : (x = π ∧ ¬ (Safra.accEdge B q e = true ∧ K.accOf (K.of q) = true)) ∨
      (Safra.accEdge B q e = true ∧ K.accOf (K.of q) = true ∧ x = π ++ [topOf T + j]) := by
    rw [← hx, candOf_same (B := B) (K := K) (topOf T) j (q, π, e) hsame]
    by_cases h : Safra.accEdge B q e = true ∧ K.accOf (K.of q) = true
    · exact Or.inr ⟨h.1, h.2, by simp [h.1, h.2]⟩
    · exact Or.inl ⟨by simp only [Bool.and_eq_true, h, ite_false], h⟩
  have A3 : better (pre b π) (pre b x) = false ∧
      (Safra.accEdge B q e = true → K.accOf (K.of q) = true → (∀ y, y ∈ π → y < b) →
        better (pre b x) (pre b π) = true) ∧
      ((∃ y, y ∈ π ∧ b ≤ y) → pre b x = pre b π) := by
    rcases hshape with ⟨h1, hno⟩ | ⟨-, -, h1⟩
    · rw [h1]
      exact ⟨better_irrefl _, fun hacc hacc2 _ => absurd ⟨hacc, hacc2⟩ hno, fun _ => rfl⟩
    · subst h1
      by_cases hge : ∃ y, y ∈ π ∧ b ≤ y
      · have := pre_append_of_ge b (topOf T + j) π hge
        refine ⟨by rw [this]; exact better_irrefl _, fun _ _ hlt => ?_, fun _ => this⟩
        obtain ⟨y, hy, hby⟩ := hge; have := hlt y hy; omega
      · have hlt : ∀ y, y ∈ π → y < b := fun y hy => by
          rcases Nat.lt_or_ge y b with h | h
          · exact h
          · exact absurd ⟨y, hy, h⟩ hge
        have e1 := pre_append_of_lt b (topOf T + j) π hlt (by omega)
        have e2 := pre_of_lt b π hlt
        have hb : better (pre b (π ++ [topOf T + j])) (pre b π) = true := by
          rw [e1, e2]; exact better_append π _ (by simp)
        exact ⟨better_asymm _ _ hb, fun _ _ _ => hb, fun h => absurd h hge⟩
  refine ⟨notWorse_trans _ _ _ A12 A3.1, fun hacc hacc2 hlt => ?_, fun hred hge => ?_⟩
  · exact better_of_notWorse_better _ _ _ A12 (A3.2.1 hacc hacc2 hlt)
  · obtain ⟨hbt', hbu⟩ := colour_even _ _ _ b hred
    have hxπ : pre b x = pre b π := A3.2.2 hge
    rw [hxπ] at A2
    cases hs : better (pre b p') (pre b π)
    · -- the same `pre b`: its last brace `≥ b` is renamed lower
      have heq := better_total _ _ hs A2
      have hge' : ∃ y, y ∈ l ∧ b ≤ y := by
        have h1 := (exists_ge_pre b π).mpr hge
        rw [← heq, ← hcut] at h1
        exact (exists_ge_pre b l).mp h1
      have hstrict := hmap.2 (fun y hy hby => by
        have hyu : y ∈ us := (mem_bU B K T its sel y).mpr ⟨e.dst, p', hp', hy⟩
        have hyb : b < y := by
          rcases Nat.lt_or_ge b y with h | h
          · exact h
          · have : y = b := by omega
            subst this; exact absurd hyu hbu
        exact rank_lt us b hbu y hyb) hge'
      rw [hcut, heq] at hstrict
      exact hstrict
    · rw [← hcut] at hs
      exact better_of_notWorse_better _ _ _ A1 hs

/-- Without colour below `2b`, the braces below `b` stay, so `b ≤ top`
stays true. -/
theorem step_top (b : Nat) (hcol : ColGe (step B K T its sel).2 (2 * b)) (hbt : b ≤ topOf T) :
    b ≤ topOf (step B K T its sel).1 := by
  rw [step_snd] at hcol
  cases b with
  | zero => exact Nat.zero_le _
  | succ c =>
      have hc := colGe_even _ _ _ (c + 1) hcol c (by omega) (by omega)
      obtain ⟨d, p', hp', hcu⟩ := (mem_bU B K T its sel c).mp hc.1
      have hmem := (step_fst B K T its sel d _).mpr ⟨p', hp', rfl⟩
      have hr : rank (bU B K T its sel) c = c :=
        rank_eq _ c (fun c' hc' => (colGe_even _ _ _ (c + 1) hcol c' (by omega) (by omega)).1)
      have := lt_topOf _ _ _ hmem (rank (bU B K T its sel) c) (List.mem_map_of_mem hcu)
      omega

/-! ## Brace `b` in the soundness proof -/

/-- Without colour below `2b + 1`, an old brace `b` stays, with the same
number: it is in the successor, every state in it comes by an enabled
edge from a state in it, and a state deep in it comes from one deep in
it or by an accepting edge; after colour `2b + 1` (green) every state in
it comes so, and none is deep in it. -/
theorem step_keep (hE : Exact its v sel) (hits : its = items B T) (b : Nat)
    (hcol : ColGe (step B K T its sel).2 (2 * b + 1)) (hbt : b < topOf T) :
    b ∈ used (step B K T its sel).1 ∧
    (∀ d π', (d, π') ∈ (step B K T its sel).1 → b ∈ π' →
      ∃ q π e, (q, π) ∈ T ∧ e ∈ B.out q ∧ e.label.eval v = true ∧ e.dst = d ∧ b ∈ π ∧
        ((Deep b π' ∨ (step B K T its sel).2 = some (2 * b + 1)) →
          Deep b π ∨ Safra.accEdge B q e = true)) ∧
    ((step B K T its sel).2 = some (2 * b + 1) →
      ∀ d π', (d, π') ∈ (step B K T its sel).1 → ¬ Deep b π') := by
  rw [step_snd] at hcol ⊢
  let g := green (bS B K T its sel)
  let us := bU B K T its sel
  have hbu : b ∈ us := colGe_odd _ _ _ b hcol hbt
  have hr : rank us b = b :=
    rank_eq _ b (fun c hc => (colGe_even _ _ _ b (colGe_of_odd _ _ _ b hcol) c hc (by omega)).1)
  refine ⟨?_, fun d π' hm hb => ?_, fun hgr d π' hm hd => ?_⟩
  · obtain ⟨d, p', hp', hbc⟩ := (mem_bU B K T its sel b).mp hbu
    have hmem := (step_fst B K T its sel d _).mpr ⟨p', hp', rfl⟩
    refine (mem_used _ b).mpr ⟨_, hmem, ?_⟩
    have := List.mem_map_of_mem (f := rank us) hbc
    rw [hr] at this; exact this
  · obtain ⟨p', hp', rfl⟩ := (step_fst B K T its sel d π').mp hm
    have hpre : ∀ x, x ∈ cut g p' → rank us x = b → x = b := fun x hx hxr =>
      rank_inj us b hbu hr x ((mem_bU B K T its sel x).mpr ⟨d, p', hp', hx⟩) hxr
    have hbc : b ∈ cut g p' := by
      obtain ⟨x, hx, hxr⟩ := List.mem_map.mp hb
      rw [← hpre x hx hxr]; exact hx
    have hbp : b ∈ p' := mem_cut g p' b hbc
    obtain ⟨j, y, -, hT, he, hv, hc⟩ := bS_origin hE hits d p' hp'
    have hp : (candOf B K (topOf T) j y).2 = p' := by rw [hc]
    have hd : y.2.2.dst = d := by have := congrArg Prod.fst hc; rwa [candOf_fst] at this
    have hbt' : b ∈ y.2.1 := by
      rcases candOf_shape (B := B) (K := K) (topOf T) j y with h1 | ⟨-, h1⟩ | h1 | h1
      · rw [hp] at h1; rw [← h1]; exact hbp
      · rw [hp] at h1; rw [h1] at hbp
        rcases List.mem_append.mp hbp with h | h
        · exact h
        · simp at h; omega
      · rw [hp] at h1; rw [h1] at hbp; simp at hbp
      · rw [hp] at h1; rw [h1] at hbp; simp at hbp; omega
    refine ⟨y.1, y.2.1, y.2.2, hT, he, hv, hd, hbt', fun hdeep => ?_⟩
    · have hdp : Deep b p' := by
        rcases hdeep with hdeep | hgr
        · exact deep_of_cut b g p' (deep_of_map b (rank us) _ hpre hdeep)
        · obtain ⟨-, hg, -⟩ := colour_odd _ _ _ b hgr
          refine deep_of_not_last b p' hbp (fun hl => ?_)
          simp only [green, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
            beq_iff_eq] at hg
          exact hg.2 _ hp' hl
      rcases candOf_shape (B := B) (K := K) (topOf T) j y with h1 | ⟨hacc, -⟩ | h1 | h1
      · rw [hp] at h1; rw [← h1]; exact Or.inl hdp
      · exact Or.inr hacc
      · rw [hp] at h1; rw [h1] at hbp; simp at hbp
      · rw [hp] at h1; rw [h1] at hbp; simp at hbp; omega
  · obtain ⟨p', hp', rfl⟩ := (step_fst B K T its sel d π').mp hm
    obtain ⟨-, hg, -⟩ := colour_odd _ _ _ b hgr
    have hpre : ∀ x, x ∈ cut g p' → rank us x = b → x = b := fun x hx hxr =>
      rank_inj us b hbu hr x ((mem_bU B K T its sel x).mpr ⟨d, p', hp', hx⟩) hxr
    exact not_deep_cut b g hg p' (deep_of_map b (rank us) _ hpre hd)

end Step

end PSafra
end Ltl2tgba
