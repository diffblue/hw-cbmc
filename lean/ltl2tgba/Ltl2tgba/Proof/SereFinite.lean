/-
Module: Proofs — finitely many derivatives, and the liveness search ends

`dc r` is a finite list of SEREs that contains `r` (`self_mem_dc`) and
every residual of a partial derivative of each of its members
(`dc_closed`).  So the SEREs reachable from `r` by derivatives are among
the `dcSize r` members of `dc r` (`length_dc`).  For the operators of
classical regular expressions this is Antimirov's bound (linear in `r`);
`r & s` multiplies the bounds, a bounded repetition `r[*lo..hi]` counts
each pair of remaining bounds, and the first-match operator (`fm`), whose
derivatives are first matches of disjunctions of derivatives, costs one
entry per list without duplicates of derivatives of `r` (`arrCount`,
`Proof/Count.lean`).

`isLive_isSome`: the liveness search of `NSere.isLive` explores at most
one SERE per member of a closed list, so it answers (does not give up)
for every member of a closed list of fewer than 200000 SEREs; in
particular for every derivative `q` of `r` when `dcSize r < 200000`
(`isLive_isSome_of_dc`).
-/

import Ltl2tgba.Proof.Sere
import Ltl2tgba.Proof.Count

namespace Ltl2tgba

namespace NSere

/-- The upper bounds a repetition can reach while it is unrolled. -/
def hiVals : Option Nat → List (Option Nat)
  | none => [none]
  | some h => (List.range (h + 1)).map some

/-- The number of `hiVals`. -/
def hiCount : Option Nat → Nat
  | none => 1
  | some h => h + 1

/-- The repetitions of `r` that unrolling `r[*lo..hi]` can reach. -/
def starSet (r : NSere) (lo : Nat) (hi : Option Nat) : List NSere :=
  (List.range (lo + 1)).flatMap fun l => (hiVals hi).map (NSere.star r l)

/-- A list of SEREs closed under derivatives that contains `r`. -/
def dc : NSere → List NSere
  | .atom b => [.atom b, .eps]
  | .eps => [.eps]
  | .or r s => .or r s :: (dc r ++ dc s)
  | .andLM r s => (dc r).flatMap fun a => (dc s).map (NSere.andLM a)
  | .andNLM r s => ((dc r).flatMap fun a => (dc s).map (NSere.andNLM a)) ++ (dc r ++ dc s)
  | .concat r s => .concat r s :: ((dc r).map (mkConcat · s) ++ dc s)
  | .fusion r s => (dc r).map (NSere.fusion · s) ++ dc s
  | .star r lo hi => starSet r lo hi ++ (dc r).flatMap fun a => (starSet r lo hi).map (mkConcat a)
  | .fm r => .fm r :: (nodupLists (dc r)).map fun L => .fm (orList L)
  | .fplus r => .fplus r :: (dc r ++ (dc r).map (NSere.fusion · (.fplus r)))

/-- The length of `dc r`, computed without building the list. -/
def dcSize : NSere → Nat
  | .atom _ => 2
  | .eps => 1
  | .or r s => dcSize r + dcSize s + 1
  | .andLM r s => dcSize r * dcSize s
  | .andNLM r s => dcSize r * dcSize s + (dcSize r + dcSize s)
  | .concat r s => dcSize r + dcSize s + 1
  | .fusion r s => dcSize r + dcSize s
  | .star r lo hi => (lo + 1) * hiCount hi + dcSize r * ((lo + 1) * hiCount hi)
  | .fm r => arrCount (dcSize r) + 1
  | .fplus r => dcSize r + dcSize r + 1

end NSere

open NSere

/-! ## The size of `dc r` -/

theorem length_hiVals : ∀ hi, (hiVals hi).length = hiCount hi
  | none => rfl
  | some h => by simp [hiVals, hiCount]

theorem length_starSet (r : NSere) (lo : Nat) (hi : Option Nat) :
    (starSet r lo hi).length = (lo + 1) * hiCount hi := by
  unfold starSet
  rw [length_flatMap_const _ (hiCount hi) _ fun _ _ => by rw [List.length_map, length_hiVals],
    List.length_range]

theorem length_dc : ∀ r : NSere, (dc r).length = dcSize r
  | .atom _ => rfl
  | .eps => rfl
  | .or r s => by simp [dc, dcSize, length_dc r, length_dc s]
  | .andLM r s => by
      simp only [dc, dcSize]
      rw [length_flatMap_const _ (dcSize s) _ fun _ _ => by rw [List.length_map, length_dc s],
        length_dc r]
  | .andNLM r s => by
      simp only [dc, dcSize, List.length_append]
      rw [length_flatMap_const _ (dcSize s) _ fun _ _ => by rw [List.length_map, length_dc s],
        length_dc r, length_dc s]
  | .concat r s => by simp [dc, dcSize, length_dc r, length_dc s]
  | .fusion r s => by simp [dc, dcSize, length_dc r, length_dc s]
  | .star r lo hi => by
      simp only [dc, dcSize, List.length_append]
      rw [length_flatMap_const _ ((lo + 1) * hiCount hi) _ fun _ _ => by
        rw [List.length_map, length_starSet], length_starSet, length_dc r]
  | .fm r => by simp [dc, dcSize, length_nodupLists, length_dc r]
  | .fplus r => by simp [dc, dcSize, length_dc r]

/-! ## Membership -/

theorem mem_hiVals_self : ∀ hi, hi ∈ hiVals hi
  | none => List.mem_singleton.mpr rfl
  | some h => List.mem_map.mpr ⟨h, List.mem_range.mpr (Nat.lt_succ_self h), rfl⟩

theorem mem_hiVals_pred : ∀ (hi h : Option Nat), h ∈ hiVals hi → h.map (· - 1) ∈ hiVals hi
  | none, h, hh => by
      simp only [hiVals, List.mem_singleton] at hh; subst hh; exact List.mem_singleton.mpr rfl
  | some k, h, hh => by
      simp only [hiVals, List.mem_map, List.mem_range] at hh ⊢
      obtain ⟨j, hj, rfl⟩ := hh
      exact ⟨j - 1, by omega, rfl⟩

theorem mem_starSet {r : NSere} {lo l : Nat} {hi h : Option Nat} (hl : l ≤ lo)
    (hh : h ∈ hiVals hi) : NSere.star r l h ∈ starSet r lo hi :=
  List.mem_flatMap.mpr ⟨l, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨h, hh, rfl⟩⟩

theorem of_mem_starSet {r s : NSere} {lo : Nat} {hi : Option Nat} (hs : s ∈ starSet r lo hi) :
    ∃ l h, l ≤ lo ∧ h ∈ hiVals hi ∧ s = NSere.star r l h := by
  obtain ⟨l, hl, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hs
  exact ⟨l, h, by have := List.mem_range.mp hl; omega, hh, rfl⟩

theorem self_mem_dc : ∀ r : NSere, r ∈ dc r
  | .atom _ => List.mem_cons_self ..
  | .eps => List.mem_cons_self ..
  | .or _ _ => List.mem_cons_self ..
  | .andLM r s => List.mem_flatMap.mpr ⟨r, self_mem_dc r, List.mem_map.mpr ⟨s, self_mem_dc s, rfl⟩⟩
  | .andNLM r s => List.mem_append_left _
      (List.mem_flatMap.mpr ⟨r, self_mem_dc r, List.mem_map.mpr ⟨s, self_mem_dc s, rfl⟩⟩)
  | .concat _ _ => List.mem_cons_self ..
  | .fusion r _ => List.mem_append_left _ (List.mem_map.mpr ⟨r, self_mem_dc r, rfl⟩)
  | .star _ _ hi => List.mem_append_left _ (mem_starSet (Nat.le_refl _) (mem_hiVals_self hi))
  | .fm _ => List.mem_cons_self ..
  | .fplus _ => List.mem_cons_self ..

theorem sub_of_mem_arrangements {α : Type} [DecidableEq α] :
    ∀ (n : Nat) (xs L : List α), L ∈ arrangements n xs → ∀ y, y ∈ L → y ∈ xs
  | 0, _, L, hL, y, hy => by
      simp only [arrangements, List.mem_singleton] at hL; subst hL; exact absurd hy List.not_mem_nil
  | n + 1, xs, L, hL, y, hy => by
      simp only [arrangements, List.mem_cons, List.mem_flatMap, List.mem_map] at hL
      rcases hL with rfl | ⟨x, hx, L', hL', rfl⟩
      · exact absurd hy List.not_mem_nil
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact List.mem_of_mem_erase (sub_of_mem_arrangements n _ L' hL' y hy)

theorem sub_of_mem_nodupLists {α : Type} [DecidableEq α] {xs L : List α}
    (h : L ∈ nodupLists xs) : ∀ y, y ∈ L → y ∈ xs :=
  sub_of_mem_arrangements _ xs L h

theorem nodup_dedup : ∀ l : List NSere, (NSere.dedup l).Nodup
  | [] => List.nodup_nil
  | r :: rs => by
      unfold NSere.dedup
      split
      · exact nodup_dedup rs
      · rename_i h
        exact List.nodup_cons.mpr ⟨fun hm => h ((mem_dedup r rs).mp hm), nodup_dedup rs⟩

theorem mem_partitions_sub : ∀ (xs : List (Bdd × NSere)) (l : Bdd) (S : List NSere),
    (l, S) ∈ NSere.partitions xs → ∀ s, s ∈ S → ∃ x, x ∈ xs ∧ s = x.2
  | [], l, S, h, s, hs => by
      simp only [NSere.partitions, List.mem_singleton, Prod.mk.injEq] at h
      rw [h.2] at hs; exact absurd hs List.not_mem_nil
  | x :: xs, l, S, h, s, hs => by
      obtain ⟨l', S', hm, (⟨he, _⟩ | ⟨he, _⟩)⟩ := (mem_partitions_cons x xs _).mp h
      · simp only [Prod.mk.injEq] at he
        rw [he.2] at hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨x, List.mem_cons_self .., rfl⟩
        · obtain ⟨y, hy, rfl⟩ := mem_partitions_sub xs l' S' hm s hs
          exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
      · simp only [Prod.mk.injEq] at he
        rw [he.2] at hs
        obtain ⟨y, hy, rfl⟩ := mem_partitions_sub xs l' S' hm s hs
        exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

/-- A derivative of a disjunction is a derivative of a disjunct. -/
theorem pd_orList : ∀ (L : List NSere) (x : Bdd × NSere), x ∈ (orList L).pd →
    ∃ l, l ∈ L ∧ x ∈ l.pd
  | [], x, hx => by simp [orList, NSere.pd] at hx
  | [r], x, hx => ⟨r, List.mem_singleton.mpr rfl, hx⟩
  | r :: s :: rs, x, hx => by
      simp only [orList, NSere.pd, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨r, List.mem_cons_self .., hx⟩
      · obtain ⟨l, hl, hx⟩ := pd_orList (s :: rs) x hx
        exact ⟨l, List.mem_cons_of_mem _ hl, hx⟩

theorem mkConcat_cases (a s : NSere) :
    (a = .eps ∧ mkConcat a s = s) ∨ mkConcat a s = .concat a s := by
  cases a <;> simp [mkConcat]

/-! ## Closure under derivatives -/

/-- A list contains the residuals of the derivatives of its members. -/
def DClosed (D : List NSere) : Prop := ∀ s, s ∈ D → ∀ x, x ∈ s.pd → x.2 ∈ D

/-- The residuals of `a · s` are in `D` when those of `a`, concatenated
with `s`, and those of `s` are. -/
theorem concat_res {D : List NSere} {a s : NSere} (ha : ∀ x, x ∈ a.pd → mkConcat x.2 s ∈ D)
    (hs : ∀ x, x ∈ s.pd → x.2 ∈ D) : ∀ x, x ∈ (NSere.concat a s).pd → x.2 ∈ D := by
  intro x hx
  simp only [NSere.pd, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩ | hx
  · exact ha y hy
  · split at hx
    · exact hs x hx
    · exact absurd hx List.not_mem_nil

/-- The residuals of `first_match t` are first matches of disjunctions
of lists without duplicates of residuals of `t`. -/
theorem fm_res {D : List NSere} {t : NSere} (ht : ∀ x, x ∈ t.pd → x.2 ∈ D) :
    ∀ x, x ∈ (NSere.fm t).pd → x.2 ∈ (nodupLists D).map fun L => NSere.fm (orList L) := by
  intro x hx
  simp only [NSere.pd] at hx
  split at hx
  · exact absurd hx List.not_mem_nil
  · obtain ⟨⟨l, S⟩, hm, he⟩ := List.mem_filterMap.mp hx
    simp only at he
    split at he
    · cases he
    · cases he
      refine List.mem_map.mpr
        ⟨NSere.dedup S, mem_nodupLists _ _ (nodup_dedup S) fun y hy => ?_, rfl⟩
      obtain ⟨z, hz, rfl⟩ := mem_partitions_sub _ l S hm y ((mem_dedup y S).mp hy)
      exact ht z hz

theorem dc_closed : ∀ r : NSere, DClosed (dc r)
  | .atom b => by
      intro s hs x hx
      simp only [dc, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · simp only [NSere.pd] at hx
        split at hx
        · exact absurd hx List.not_mem_nil
        · simp only [List.mem_singleton] at hx; subst hx; simp [dc]
      · simp [NSere.pd] at hx
  | .eps => by
      intro s hs x hx
      simp only [dc, List.mem_singleton] at hs; subst hs; simp [NSere.pd] at hx
  | .or r s => by
      intro t ht x hx
      simp only [dc, List.mem_cons, List.mem_append] at ht ⊢
      rcases ht with rfl | ht | ht
      · simp only [NSere.pd, List.mem_append] at hx
        rcases hx with hx | hx
        · exact Or.inr (Or.inl (dc_closed r r (self_mem_dc r) x hx))
        · exact Or.inr (Or.inr (dc_closed s s (self_mem_dc s) x hx))
      · exact Or.inr (Or.inl (dc_closed r t ht x hx))
      · exact Or.inr (Or.inr (dc_closed s t ht x hx))
  | .andLM r s => by
      intro t ht x hx
      obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
      simp only [NSere.pd] at hx
      obtain ⟨y, hy, z, hz, _, rfl⟩ := (mem_pairs _ _ _ _).mp hx
      exact List.mem_flatMap.mpr ⟨y.2, dc_closed r a ha y hy,
        List.mem_map.mpr ⟨z.2, dc_closed s b hb z hz, rfl⟩⟩
  | .andNLM r s => by
      intro t ht x hx
      simp only [dc, List.mem_append] at ht ⊢
      rcases ht with ht | ht | ht
      · obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
        simp only [NSere.pd, List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · obtain ⟨y, hy, z, hz, _, rfl⟩ := (mem_pairs _ _ _ _).mp hx
          exact Or.inl (List.mem_flatMap.mpr ⟨y.2, dc_closed r a ha y hy,
            List.mem_map.mpr ⟨z.2, dc_closed s b hb z hz, rfl⟩⟩)
        · split at hx
          · exact Or.inr (Or.inl (dc_closed r a ha x hx))
          · exact absurd hx List.not_mem_nil
        · split at hx
          · exact Or.inr (Or.inr (dc_closed s b hb x hx))
          · exact absurd hx List.not_mem_nil
      · exact Or.inr (Or.inl (dc_closed r t ht x hx))
      · exact Or.inr (Or.inr (dc_closed s t ht x hx))
  | .concat r s => by
      -- the residuals of `a · s` for `a` among the derivatives of `r`
      have key : ∀ a, a ∈ dc r → ∀ x, x ∈ (NSere.concat a s).pd →
          x.2 ∈ dc (NSere.concat r s) := fun a ha =>
        concat_res (fun y hy => by
            simp only [dc, List.mem_cons, List.mem_append, List.mem_map]
            exact Or.inr (Or.inl ⟨y.2, dc_closed r a ha y hy, rfl⟩))
          (fun y hy => by
            simp only [dc, List.mem_cons, List.mem_append]
            exact Or.inr (Or.inr (dc_closed s s (self_mem_dc s) y hy)))
      intro t ht x hx
      simp only [dc, List.mem_cons, List.mem_append, List.mem_map] at ht
      rcases ht with rfl | ⟨a, ha, rfl⟩ | ht
      · exact key r (self_mem_dc r) x hx
      · rcases mkConcat_cases a s with ⟨_, he⟩ | he
        · rw [he] at hx
          simp only [dc, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr (dc_closed s s (self_mem_dc s) x hx))
        · rw [he] at hx; exact key a ha x hx
      · simp only [dc, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr (dc_closed s t ht x hx))
  | .fusion r s => by
      intro t ht x hx
      simp only [dc, List.mem_append, List.mem_map] at ht ⊢
      rcases ht with ⟨a, ha, rfl⟩ | ht
      · simp only [NSere.pd, List.mem_append, List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩ | hx
        · exact Or.inl ⟨y.2, dc_closed r a ha y hy, rfl⟩
        · obtain ⟨_, _, z, hz, _, rfl⟩ := (mem_pairs _ _ _ _).mp hx
          exact Or.inr (dc_closed s s (self_mem_dc s) z hz)
      · exact Or.inr (dc_closed s t ht x hx)
  | .star r lo hi => by
      have hstar : ∀ l h, l ≤ lo → h ∈ hiVals hi → ∀ x, x ∈ (NSere.star r l h).pd →
          x.2 ∈ dc (NSere.star r lo hi) := by
        intro l h hl hh x hx
        simp only [NSere.pd] at hx
        split at hx
        · exact absurd hx List.not_mem_nil
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          simp only [dc]
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨y.2,
            dc_closed r r (self_mem_dc r) y hy, List.mem_map.mpr ⟨_, mem_starSet ?_
              (mem_hiVals_pred hi h hh), rfl⟩⟩)
          split <;> omega
      intro t ht x hx
      simp only [dc, List.mem_append] at ht
      rcases ht with ht | ht
      · obtain ⟨l, h, hl, hh, rfl⟩ := of_mem_starSet ht
        exact hstar l h hl hh x hx
      · obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
        obtain ⟨st, hst, rfl⟩ := List.mem_map.mp ht
        obtain ⟨l, h, hl, hh, rfl⟩ := of_mem_starSet hst
        rcases mkConcat_cases a (NSere.star r l h) with ⟨_, he⟩ | he
        · rw [he] at hx; exact hstar l h hl hh x hx
        · rw [he] at hx
          refine concat_res (fun y hy => ?_) (hstar l h hl hh) x hx
          simp only [dc]
          exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨y.2, dc_closed r a ha y hy,
            List.mem_map.mpr ⟨_, hst, rfl⟩⟩)
  | .fm r => by
      intro t ht x hx
      simp only [dc, List.mem_cons] at ht ⊢
      rcases ht with rfl | ht
      · exact Or.inr (fm_res (dc_closed r r (self_mem_dc r)) x hx)
      · obtain ⟨L, hL, rfl⟩ := List.mem_map.mp ht
        refine Or.inr (fm_res (fun y hy => ?_) x hx)
        obtain ⟨l, hl, hy⟩ := pd_orList L y hy
        exact dc_closed r l (sub_of_mem_nodupLists hL l hl) y hy
  | .fplus r => by
      -- the residuals of `r[:+]` itself
      have hp : ∀ x, x ∈ (NSere.fplus r).pd → x.2 ∈ dc (NSere.fplus r) := by
        intro x hx
        simp only [NSere.pd, List.mem_flatMap] at hx
        obtain ⟨y, hy, hx⟩ := hx
        have hy2 := dc_closed r r (self_mem_dc r) y hy
        simp only [dc, List.mem_cons, List.mem_append, List.mem_map]
        split at hx
        · simp only [List.mem_singleton] at hx; subst hx; exact Or.inr (Or.inl hy2)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inr (Or.inl hy2)
          · exact Or.inr (Or.inr ⟨y.2, hy2, rfl⟩)
      intro t ht x hx
      simp only [dc, List.mem_cons, List.mem_append, List.mem_map] at ht
      rcases ht with rfl | ht | ⟨a, ha, rfl⟩
      · exact hp x hx
      · simp only [dc, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl (dc_closed r t ht x hx))
      · simp only [NSere.pd, List.mem_append, List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩ | hx
        · simp only [dc, List.mem_cons, List.mem_append, List.mem_map]
          exact Or.inr (Or.inr ⟨y.2, dc_closed r a ha y hy, rfl⟩)
        · obtain ⟨_, _, z, hz, _, rfl⟩ := (mem_pairs _ _ _ _).mp hx
          exact hp z hz

/-! ## The liveness search answers -/

/-- The search over a closed list `D`: `seen` is the processed SEREs `P`
followed by those waiting, without duplicates and inside `D`; each step
processes one, so `D.length < fuel + P.length` steps suffice. -/
theorem liveSearch_isSome (D : List NSere) (hD : DClosed D) :
    ∀ (fuel : Nat) (todo seen P : List NSere), seen = P ++ todo → seen.Nodup →
      (∀ x, x ∈ seen → x ∈ D) → D.length < fuel + P.length →
      (NSere.liveSearch fuel todo seen).isSome = true
  | 0, todo, seen, P, hs, hnd, hsub, hlen => by
      have h1 := List.Nodup.length_le_of_subset hnd hsub
      have h2 : P.length ≤ seen.length := by rw [hs, List.length_append]; omega
      omega
  | _ + 1, [], _, _, _, _, _, _ => rfl
  | fuel + 1, r :: todo, seen, P, hs, hnd, hsub, hlen => by
      unfold NSere.liveSearch
      split
      · rfl
      · have hr : r ∈ seen := by rw [hs]; exact List.mem_append_right _ (List.mem_cons_self ..)
        refine liveSearch_isSome D hD fuel _ _ (P ++ [r]) (by rw [hs]; simp) ?_ ?_ ?_
        · refine List.nodup_append.mpr ⟨hnd, nodup_dedup _, fun a ha b hb hab => ?_⟩
          subst hab
          have := (List.mem_filter.mp ((mem_dedup a _).mp hb)).2
          simp [ha] at this
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hsub x hx
          · obtain ⟨hx, _⟩ := List.mem_filter.mp ((mem_dedup x _).mp hx)
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact hD r (hsub r hr) y (List.mem_filter.mp hy).1
        · simp only [List.length_append, List.length_singleton]; omega

/-- `isLive` answers for every member of a closed list of fewer than
200000 SEREs. -/
theorem isLive_isSome (D : List NSere) (hD : DClosed D) (r : NSere) (hr : r ∈ D)
    (hlen : D.length < 200000) : r.isLive.isSome = true :=
  liveSearch_isSome D hD 200000 [r] [r] [] rfl
    (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hr) (by simpa using hlen)

/-- `isLive` answers for every SERE reachable from `r` by derivatives when
`dcSize r < 200000`. -/
theorem isLive_isSome_of_dc (r q : NSere) (hq : q ∈ dc r) (hlen : dcSize r < 200000) :
    q.isLive.isSome = true :=
  isLive_isSome (dc r) (dc_closed r) q hq (by rw [length_dc]; exact hlen)

end Ltl2tgba
