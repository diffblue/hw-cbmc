/-
Module: Proofs — the closure of the tableau

A tableau state is a list of obligations.  `tabCl ψ` is a finite list of
formulas (the closure of `ψ`): the subformulas of `ψ`, and for each SERE
operator of `ψ` over a SERE `r`, the same operator over the SEREs that
unrolling `r` can produce, with both values of the breakpoint mark:
`dc r` (`Proof/SereFinite.lean`) for `{r}[]-> f` and `!{r}`, and for
`{r}<>-> f` and `{r}`, which group the residuals that share a label into
one disjunction, `extS r`, the SEREs reachable from `r` by such groups,
found by a search whose result `extOk r` checks to be closed.

* `succs_next`, `tabCl_next`: every obligation of a successor of a state
  whose obligations are in `tabCl ψ` is in `tabCl ψ` (given `extOk` for
  the SEREs of `ψ`);
* `reduceState_nodup`: a state has no duplicate obligations;
* `tabCl_queries`: the SEREs whose liveness a state of the tableau asks
  for are all reachable by derivatives from a SERE of `ψ` (`seres ψ`).

`Proof/TableauSorted.lean` counts the states.
-/

import Ltl2tgba.Proof.Succs
import Ltl2tgba.Proof.SuccsFast
import Ltl2tgba.Proof.SereFinite
import Ltl2tgba.Impl.Post

namespace Ltl2tgba

open NSere

/-! ## What a step can put into a next state -/

/-- `y` is the disjunction of a sublist of the residuals of the
derivatives of `r`, without duplicates, as `byLabel` builds them. -/
def IsGroup (r y : NSere) : Prop :=
  ∃ L : List NSere, L.Sublist (r.pd.map Prod.snd) ∧ y = orList (NSere.dedup L)

/-- `NextOf g h`: expanding `g` may put `h` into the next state. -/
def NextOf : Nnf → Nnf → Prop
  | .tt, _ | .ff, _ | .lit _ _, _ => False
  | .and a b, h | .or a b, h => NextOf a h ∨ NextOf b h
  | .next a, h => h = a
  | .U a b, h => h = .U a b ∨ NextOf a h ∨ NextOf b h
  | .R a b, h => h = .R a b ∨ NextOf a h ∨ NextOf b h
  | .econcat _ r f, h => (∃ m y, IsGroup r y ∧ h = .econcat m y f) ∨ NextOf f h
  | .uconcat r f, h => (∃ x, x ∈ r.pd ∧ h = .uconcat x.2 f) ∨ NextOf f h
  | .closure r, h => ∃ y, IsGroup r y ∧ h = .closure y
  | .nclosure _ r, h => ∃ m, ∃ x, x ∈ r.pd ∧ h = .nclosure m x.2

theorem byLabel_group {r : NSere} {P : Bdd × NSere → Bool} {y : Bdd × NSere}
    (hy : y ∈ byLabel (r.pd.filter P)) : IsGroup r y.2 := by
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hy
  exact ⟨_, (((List.filter_sublist).trans List.filter_sublist).map Prod.snd), rfl⟩

theorem mergeFold_next : ∀ (l acc : List Choice) (c : Choice), c ∈ l.foldl mergeStep acc →
    ∃ d, (d ∈ acc ∨ d ∈ l) ∧ c.next = d.next
  | [], acc, c, h => ⟨c, Or.inl h, rfl⟩
  | x :: l, acc, c, h => by
      obtain ⟨d, hd, he⟩ := mergeFold_next l (insertChoice x acc) c h
      rcases hd with hd | hd
      · rcases mem_insertChoice x d acc hd with hd | rfl | ⟨d', hd', _, _, rfl⟩
        · exact ⟨d, Or.inl hd, he⟩
        · exact ⟨d, Or.inr (List.mem_cons_self ..), he⟩
        · exact ⟨d', Or.inl hd', he⟩
      · exact ⟨d, Or.inr (List.mem_cons_of_mem _ hd), he⟩

theorem mergeChoices_next {l : List Choice} {c : Choice} (h : c ∈ mergeChoices l) :
    ∃ d, d ∈ l ∧ c.next = d.next := by
  rw [mergeChoices_eq] at h
  obtain ⟨d, hd, he⟩ := mergeFold_next l [] c h
  rcases hd with hd | hd
  · exact absurd hd List.not_mem_nil
  · exact ⟨d, hd, he⟩

theorem product_next {l1 l2 : List Choice} {c : Choice} {h : Nnf} (hc : c ∈ product l1 l2)
    (hh : h ∈ c.next) : ∃ c1, c1 ∈ l1 ∧ ∃ c2, c2 ∈ l2 ∧ (h ∈ c1.next ∨ h ∈ c2.next) := by
  obtain ⟨c1, h1, c2, h2, rfl, _⟩ := (mem_product _ _ _).mp hc
  exact ⟨c1, h1, c2, h2, List.mem_append.mp hh⟩

/-- An invariant of a fold of products. -/
theorem foldl_product_inv (Q : Nnf → Prop) {β : Type} (step : β → List Choice) :
    ∀ (xs : List β) (acc : List Choice), (∀ x, x ∈ xs → ∀ c, c ∈ step x → ∀ h, h ∈ c.next → Q h) →
      (∀ c, c ∈ acc → ∀ h, h ∈ c.next → Q h) →
      ∀ c, c ∈ xs.foldl (fun acc x => product acc (step x)) acc → ∀ h, h ∈ c.next → Q h
  | [], _, _, hacc => hacc
  | x :: xs, acc, hs, hacc => by
      refine foldl_product_inv Q step xs _ (fun y hy => hs y (List.mem_cons_of_mem _ hy)) ?_
      intro c hc h hh
      obtain ⟨c1, h1, c2, h2, hh⟩ := product_next hc hh
      rcases hh with hh | hh
      · exact hacc c1 h1 h hh
      · exact hs x (List.mem_cons_self ..) c2 h2 h hh

theorem expand_next (L : NSere → Bool) (ma : Bool) :
    ∀ (g : Nnf) (ch : Choice), ch ∈ expand L ma g → ∀ h, h ∈ ch.next → NextOf g h
  | .tt, ch, hc, h, hh => by
      simp only [expand, List.mem_singleton] at hc; subst hc; exact absurd hh List.not_mem_nil
  | .ff, ch, hc, _, _ => by simp [expand] at hc
  | .lit _ _, ch, hc, h, hh => by
      simp only [expand, List.mem_singleton] at hc; subst hc; exact absurd hh List.not_mem_nil
  | .and a b, ch, hc, h, hh => by
      obtain ⟨c1, h1, c2, h2, hh⟩ := product_next hc hh
      rcases hh with hh | hh
      · exact Or.inl (expand_next L ma a c1 h1 h hh)
      · exact Or.inr (expand_next L ma b c2 h2 h hh)
  | .or a b, ch, hc, h, hh => by
      obtain ⟨d, hd, he⟩ := mergeChoices_next hc
      rw [he] at hh
      rcases List.mem_append.mp hd with hd | hd
      · exact Or.inl (expand_next L ma a d hd h hh)
      · exact Or.inr (expand_next L ma b d hd h hh)
  | .next a, ch, hc, h, hh => by
      simp only [expand, List.mem_singleton] at hc; subst hc
      exact List.mem_singleton.mp hh
  | .U a b, ch, hc, h, hh => by
      rcases (mem_expand_U L ma a b ch).mp hc with hc' | ⟨c, hc', rfl⟩
      · exact Or.inr (Or.inr (expand_next L ma b ch hc' h hh))
      · rcases List.mem_cons.mp hh with rfl | hh
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (expand_next L ma a c hc' h hh))
  | .R a b, ch, hc, h, hh => by
      obtain ⟨c1, h1, c2, h2, hh⟩ := product_next hc hh
      rcases hh with hh | hh
      · exact Or.inr (Or.inr (expand_next L ma b c1 h1 h hh))
      · rcases List.mem_append.mp h2 with h2 | h2
        · exact Or.inr (Or.inl (expand_next L ma a c2 h2 h hh))
        · simp only [List.mem_singleton] at h2; subst h2
          exact Or.inl (List.mem_singleton.mp hh)
  | .econcat m r f, ch, hc, h, hh => by
      simp only [expand, List.mem_append, List.mem_flatMap, List.mem_map] at hc
      rcases hc with ⟨x, _, hc⟩ | ⟨y, hy, rfl⟩
      · split at hc
        · obtain ⟨c1, h1, c2, h2, hh⟩ := product_next hc hh
          simp only [List.mem_singleton] at h1; subst h1
          rcases hh with hh | hh
          · exact absurd hh List.not_mem_nil
          · exact Or.inr (expand_next L ma f c2 h2 h hh)
        · exact absurd hc List.not_mem_nil
      · exact Or.inl ⟨_, y.2, byLabel_group hy, List.mem_singleton.mp hh⟩
  | .uconcat r f, ch, hc, h, hh => by
      refine foldl_product_inv (NextOf (.uconcat r f)) _ r.pd [⟨.tt, [], []⟩] ?_ ?_ ch hc h hh
      · intro x hx c hc h hh
        rcases List.mem_cons.mp hc with rfl | hc
        · exact absurd hh List.not_mem_nil
        · obtain ⟨c1, h1, c2, h2, hh⟩ := product_next hc hh
          simp only [List.mem_singleton] at h1; subst h1
          rcases hh with hh | hh
          · simp only at hh
            split at hh
            · exact Or.inl ⟨x, hx, List.mem_singleton.mp hh⟩
            · exact absurd hh List.not_mem_nil
          · split at h2
            · exact Or.inr (expand_next L ma f c2 h2 h hh)
            · simp only [List.mem_singleton] at h2; subst h2; exact absurd hh List.not_mem_nil
      · intro c hc h hh
        simp only [List.mem_singleton] at hc; subst hc; exact absurd hh List.not_mem_nil
  | .closure r, ch, hc, h, hh => by
      simp only [expand, List.mem_append, List.mem_filterMap, List.mem_map] at hc
      rcases hc with ⟨x, _, hc⟩ | ⟨y, hy, rfl⟩
      · split at hc
        · cases hc; exact absurd hh List.not_mem_nil
        · cases hc
      · exact ⟨y.2, byLabel_group hy, List.mem_singleton.mp hh⟩
  | .nclosure m r, ch, hc, h, hh => by
      refine foldl_product_inv (NextOf (.nclosure m r)) _ r.pd [⟨.tt, [], []⟩] ?_ ?_ ch hc h hh
      · intro x hx c hc h hh
        rcases List.mem_cons.mp hc with rfl | hc
        · exact absurd hh List.not_mem_nil
        · split at hc
          · exact absurd hc List.not_mem_nil
          · split at hc
            · simp only [List.mem_singleton] at hc; subst hc
              exact ⟨_, x, hx, List.mem_singleton.mp hh⟩
            · simp only [List.mem_singleton] at hc; subst hc; exact absurd hh List.not_mem_nil
      · intro c hc h hh
        simp only [List.mem_singleton] at hc; subst hc; exact absurd hh List.not_mem_nil

/-! ## The same for the computed successors -/

theorem subsumeFold_next : ∀ (l kept : List IChoice) (k : IChoice), k ∈ l.foldl subsumeStep kept →
    ∃ d, (d ∈ kept ∨ d ∈ l) ∧ k.next = d.next
  | [], kept, k, h => ⟨k, Or.inl h, rfl⟩
  | x :: l, kept, k, h => by
      obtain ⟨d, hd, he⟩ := subsumeFold_next l (subsumeStep kept x) k h
      rcases hd with hd | hd
      · simp only [subsumeStep] at hd
        split at hd
        · exact ⟨d, Or.inl hd, he⟩
        · rcases mem_insertKey _ d kept hd with hd | rfl | ⟨c, hc, _, rfl⟩
          · exact ⟨d, Or.inl hd, he⟩
          · exact ⟨x, Or.inr (List.mem_cons_self ..), he⟩
          · exact ⟨c, Or.inl hc, he⟩
      · exact ⟨d, Or.inr (List.mem_cons_of_mem _ hd), he⟩

theorem subsume_next {l : List IChoice} {k : IChoice} (h : k ∈ subsume l) :
    ∃ d, d ∈ l ∧ k.next = d.next := by
  obtain ⟨d, hd, he⟩ := subsumeFold_next _ [] k h
  rcases hd with hd | hd
  · exact absurd hd List.not_mem_nil
  · exact ⟨d, List.mem_mergeSort.mp hd, he⟩

/-- The next obligations of the members of a list of computed choices
satisfy `Q`. -/
def KeysIn (tbl : List Nnf) (Q : Nnf → Prop) (l : List IChoice) : Prop :=
  ∀ c, c ∈ l → ∀ h, h ∈ c.next.toList tbl → Q h

theorem keysIn_subsume {tbl : List Nnf} {Q : Nnf → Prop} {l : List IChoice}
    (h : KeysIn tbl Q l) : KeysIn tbl Q (subsume l) := by
  intro c hc f hf
  obtain ⟨d, hd, he⟩ := subsume_next hc
  rw [he] at hf
  exact h d hd f hf

theorem keysIn_restrict {tbl : List Nnf} {Q : Nnf → Prop} {l : List IChoice} (ctx : Bdd)
    (h : KeysIn tbl Q l) : KeysIn tbl Q (restrict ctx l) :=
  fun c hc => h c (List.mem_filter.mp hc).1

theorem keysIn_append {tbl : List Nnf} {Q : Nnf → Prop} {l1 l2 : List IChoice}
    (h1 : KeysIn tbl Q l1) (h2 : KeysIn tbl Q l2) : KeysIn tbl Q (l1 ++ l2) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h1 c hc
  · exact h2 c hc

theorem keysIn_conj {tbl : List Nnf} {Q : Nnf → Prop} {l1 l2 l : List IChoice}
    (hm : ∀ c, c ∈ l → ∃ c1, c1 ∈ l1 ∧ ∃ c2, c2 ∈ l2 ∧ c = c1.conj c2)
    (h1 : KeysIn tbl Q l1) (h2 : KeysIn tbl Q l2) : KeysIn tbl Q l := by
  intro c hc f hf
  obtain ⟨c1, hc1, c2, hc2, rfl⟩ := hm c hc
  rcases (Key.mem_union tbl _ _ f).mp hf with hf | hf
  · exact h1 c1 hc1 f hf
  · exact h2 c2 hc2 f hf

theorem keysIn_mono {tbl : List Nnf} {Q Q' : Nnf → Prop} {l : List IChoice}
    (hq : ∀ h, Q h → Q' h) (h : KeysIn tbl Q l) : KeysIn tbl Q' l :=
  fun c hc f hf => hq f (h c hc f hf)

theorem keysIn_single {tbl : List Nnf} {Q : Nnf → Prop} (l : Bdd) (k p : Key)
    (hk : ∀ h, h ∈ k.toList tbl → Q h) : KeysIn tbl Q [⟨l, k, p⟩] := by
  intro c hc
  simp only [List.mem_singleton] at hc; subst hc
  exact hk

theorem fexpand_next (tbl : List Nnf) (L : NSere → Bool) (ma : Bool) (ctx : Bdd) :
    ∀ g : Nnf, KeysIn tbl (NextOf g) (fexpand tbl L ma ctx g)
  | .tt => keysIn_restrict ctx (keysIn_single _ _ _ fun h hh => absurd hh (Key.mem_empty tbl h))
  | .ff => fun c hc => absurd hc List.not_mem_nil
  | .lit _ _ =>
    keysIn_restrict ctx (keysIn_single _ _ _ fun h hh => absurd hh (Key.mem_empty tbl h))
  | .and a b => by
      have ha := keysIn_mono (Q' := NextOf (.and a b)) (fun _ h => Or.inl h)
        (fexpand_next tbl L ma ctx a)
      have hb := keysIn_mono (Q' := NextOf (.and a b)) (fun _ h => Or.inr h)
        (fexpand_next tbl L ma ctx b)
      have hp := keysIn_conj (l := cproduct ctx (fexpand tbl L ma ctx a) (fexpand tbl L ma ctx b))
        (fun _ hc => mem_cproduct hc) ha hb
      simp only [fexpand]
      split
      · exact hp
      · exact keysIn_subsume hp
  | .or a b => by
      simp only [fexpand]
      exact keysIn_subsume (keysIn_append
        (keysIn_mono (fun _ h => Or.inl h) (fexpand_next tbl L ma ctx a))
        (keysIn_mono (fun _ h => Or.inr h) (fexpand_next tbl L ma ctx b)))
  | .next a => by
      simp only [fexpand]
      refine keysIn_restrict ctx (keysIn_single _ _ _ fun h hh => ?_)
      rcases (Key.mem_add tbl _ a h).mp hh with rfl | hh
      · rfl
      · exact absurd hh (Key.mem_empty tbl h)
  | .U a b => by
      simp only [fexpand]
      refine keysIn_subsume (keysIn_append
        (keysIn_mono (fun _ h => Or.inr (Or.inr h)) (fexpand_next tbl L ma ctx b)) ?_)
      intro c hc f hf
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      rcases (Key.mem_add tbl _ _ f).mp hf with rfl | hf
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (fexpand_next tbl L ma ctx a d hd f hf))
  | .R a b => by
      simp only [fexpand]
      refine keysIn_subsume (keysIn_conj (fun _ hc => mem_cproduct hc)
        (keysIn_mono (fun _ h => Or.inr (Or.inr h)) (fexpand_next tbl L ma ctx b))
        (keysIn_append (keysIn_mono (fun _ h => Or.inr (Or.inl h)) (fexpand_next tbl L ma ctx a))
          (keysIn_restrict ctx (keysIn_single _ _ _ fun h hh => ?_))))
      rcases (Key.mem_add tbl _ _ h).mp hh with rfl | hh
      · exact Or.inl rfl
      · exact absurd hh (Key.mem_empty tbl h)
  | .econcat m r f => by
      simp only [fexpand]
      refine keysIn_subsume (keysIn_restrict ctx fun c hc h hh => ?_)
      obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hc
      exact expand_next L ma _ ch hch h ((Key.mem_ofList tbl _ h).mp hh)
  | .uconcat r f => by
      simp only [fexpand]
      refine keysIn_subsume (keysIn_restrict ctx fun c hc h hh => ?_)
      obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hc
      exact expand_next L ma _ ch hch h ((Key.mem_ofList tbl _ h).mp hh)
  | .closure r => by
      simp only [fexpand]
      refine keysIn_subsume (keysIn_restrict ctx fun c hc h hh => ?_)
      obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hc
      exact expand_next L ma _ ch hch h ((Key.mem_ofList tbl _ h).mp hh)
  | .nclosure m r => by
      simp only [fexpand]
      refine keysIn_subsume (keysIn_restrict ctx fun c hc h hh => ?_)
      obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hc
      exact expand_next L ma _ ch hch h ((Key.mem_ofList tbl _ h).mp hh)

theorem succFold_next (tbl : List Nnf) (L : NSere → Bool) (ma : Bool) (Y : List Nnf) :
    ∀ (Ys : List Nnf) (acc : List IChoice), (∀ g, g ∈ Ys → g ∈ Y) →
      KeysIn tbl (fun h => ∃ g, g ∈ Y ∧ NextOf g h) acc →
      KeysIn tbl (fun h => ∃ g, g ∈ Y ∧ NextOf g h) (Ys.foldl (succStep tbl L ma) acc)
  | [], _, _, h => h
  | g :: Ys, acc, hY, h => by
      refine succFold_next tbl L ma Y Ys _ (fun g' hg => hY g' (List.mem_cons_of_mem _ hg)) ?_
      have he := keysIn_mono (Q' := fun h => ∃ g, g ∈ Y ∧ NextOf g h)
        (fun f hf => ⟨g, hY g (List.mem_cons_self ..), hf⟩)
        (fexpand_next tbl L ma (anyLabel acc) g)
      have hp := keysIn_conj (l := iproduct acc (fexpand tbl L ma (anyLabel acc) g))
        (fun _ hc => mem_iproduct hc) h he
      simp only [succStep]
      split
      · exact hp
      · exact keysIn_subsume hp

/-- Every obligation of a successor of `Y` is a conjunct of a formula that
expanding an obligation of `Y` may put into the next state. -/
theorem succs_next (L : NSere → Bool) (Y : List Nnf) (c : Choice) (hc : c ∈ succs L Y)
    (h : Nnf) (hh : h ∈ c.next) : ∃ g, g ∈ Y ∧ ∃ f, NextOf g f ∧ h ∈ conjuncts f := by
  rw [succs_eq] at hc
  obtain ⟨d, hd, he⟩ := mergeChoices_next hc
  rw [he] at hh
  obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd'
  obtain ⟨f, hf, hhf⟩ := reduceState_sub _ h hh
  have hk := succFold_next (Y.flatMap cands) L (!hasMarked Y) Y Y [⟨.tt, Key.empty, Key.empty⟩]
    (fun _ h => h) (keysIn_single _ _ _ fun h hh => absurd hh (Key.mem_empty _ h))
  obtain ⟨g, hg, hn⟩ := hk r hr f hf
  exact ⟨g, hg, f, hn, hhf⟩

/-! ## States have no duplicates -/

theorem dedupAdj_sublist : ∀ l : List Nnf, (dedupAdj l).Sublist l
  | [] => List.Sublist.slnil
  | [_] => List.Sublist.refl _
  | a :: b :: l => by
      unfold dedupAdj
      split
      · exact (dedupAdj_sublist (b :: l)).cons a
      · exact (dedupAdj_sublist (b :: l)).cons_cons a

theorem canon_nodup {l : List Nnf} (h : l.Nodup) : (canon l).Nodup :=
  (dedupAdj_sublist _).nodup ((List.mergeSort_perm l _).nodup_iff.mpr h)

theorem keepFold_nodup : ∀ (l kept : List Nnf), kept.Nodup → (l.foldl keepStep kept).Nodup
  | [], _, h => h
  | f :: l, kept, h => by
      refine keepFold_nodup l _ ?_
      unfold keepStep
      split
      · exact h
      · rename_i hn
        refine List.nodup_append.mpr ⟨h, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
          fun a ha b hb hab => ?_⟩
        rw [List.mem_singleton] at hb
        subst hb; subst hab
        exact hn (List.any_eq_true.mpr ⟨a, ha, List.contains_iff_mem.mpr (Nnf.self_mem_nowParts a)⟩)

theorem reduceState_nodup (l : List Nnf) : (reduceState l).Nodup := by
  unfold reduceState
  rw [keepUnimplied_eq]
  exact canon_nodup (keepFold_nodup _ [] List.nodup_nil)

/-! ## The closure -/

/-- The disjunctions of sublists of the residuals of `y`: the SEREs that
`byLabel` can build from `y`. -/
def groupsOf (y : NSere) : List NSere :=
  (subLists (y.pd.map Prod.snd)).map fun L => orList (NSere.dedup L)

/-- The most residuals of a SERE whose groups the search below lists
(there are `2 ^ n` sublists of `n` residuals). -/
def groupMax : Nat := 10

/-- Breadth-first search for the SEREs reachable by `groupsOf`, exploring
at most `fuel` of them; it stops at a SERE with more than `groupMax`
residuals, which `extOk` then rejects. -/
def extClose : Nat → List NSere → List NSere → List NSere
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, y :: todo, seen =>
      if groupMax < y.pd.length then seen
      else
        let new := NSere.dedup ((groupsOf y).filter fun z => !(seen.contains z))
        extClose fuel (todo ++ new) (seen ++ new)

/-- The most SEREs `extS` explores. -/
def extFuel : Nat := 2000

/-- The SEREs that `{r}<>-> f` and `{r}` can carry (`extOk` checks that
the search found all of them). -/
def extS (r : NSere) : List NSere := extClose extFuel [r] [r]

/-- `extS r` is closed under `groupsOf`. -/
def extOk (r : NSere) : Bool :=
  (extS r).all fun y => decide (y.pd.length ≤ groupMax) && (groupsOf y).all ((extS r).contains ·)

theorem extClose_inv (P : NSere → Prop) (hP : ∀ y, P y → ∀ z, z ∈ groupsOf y → P z) :
    ∀ (fuel : Nat) (todo seen : List NSere), (∀ y, y ∈ todo → y ∈ seen) →
      (∀ y, y ∈ seen → P y) → ∀ y, y ∈ extClose fuel todo seen → P y
  | 0, _, _, _, hs => hs
  | _ + 1, [], _, _, hs => hs
  | fuel + 1, y :: todo, seen, ht, hs => by
      have hy := hs y (ht y (List.mem_cons_self ..))
      unfold extClose
      split
      · exact hs
      refine extClose_inv P hP fuel _ _ (fun z hz => ?_) (fun z hz => ?_)
      · rcases List.mem_append.mp hz with hz | hz
        · exact List.mem_append_left _ (ht z (List.mem_cons_of_mem _ hz))
        · exact List.mem_append_right _ hz
      · rcases List.mem_append.mp hz with hz | hz
        · exact hs z hz
        · exact hP y hy z (List.mem_filter.mp ((mem_dedup z _).mp hz)).1

theorem extClose_mono : ∀ (fuel : Nat) (todo seen : List NSere) (y : NSere), y ∈ seen →
    y ∈ extClose fuel todo seen
  | 0, _, _, _, h => h
  | _ + 1, [], _, _, h => h
  | fuel + 1, _ :: _, _, y, h => by
      unfold extClose
      split
      · exact h
      · exact extClose_mono fuel _ _ y (List.mem_append_left _ h)

theorem self_mem_extS (r : NSere) : r ∈ extS r :=
  extClose_mono _ _ _ r (List.mem_singleton.mpr rfl)

theorem group_res {r y z : NSere} (hy : ∀ x, x ∈ y.pd → x.2 ∈ dc r) (hz : z ∈ groupsOf y) :
    ∀ x, x ∈ z.pd → x.2 ∈ dc r := by
  intro x hx
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hz
  obtain ⟨l, hl, hx⟩ := pd_orList _ x hx
  obtain ⟨y', hy', rfl⟩ :=
    List.mem_map.mp ((sublist_of_mem_subLists hL).subset ((mem_dedup l L).mp hl))
  exact dc_closed r _ (hy y' hy') x hx

theorem extS_res {r y : NSere} (hy : y ∈ extS r) : ∀ x, x ∈ y.pd → x.2 ∈ dc r :=
  extClose_inv (fun y => ∀ x, x ∈ y.pd → x.2 ∈ dc r) (fun _ hy _ hz => group_res hy hz) _ _ _
    (fun _ h => h) (fun y hy => by
      rw [List.mem_singleton.mp hy]
      exact dc_closed r r (self_mem_dc r)) y hy

theorem extS_group {r y y' : NSere} (hok : extOk r = true) (hy : y ∈ extS r) (hg : IsGroup y y') :
    y' ∈ extS r := by
  obtain ⟨L, hL, rfl⟩ := hg
  have h1 := List.all_eq_true.mp hok y hy
  simp only [Bool.and_eq_true] at h1
  have := List.all_eq_true.mp h1.2 _ (List.mem_map.mpr ⟨L, mem_subLists hL, rfl⟩)
  simpa using this

/-- The closure of a formula: every obligation that a tableau state
reachable from it can contain. -/
def tabCl : Nnf → List Nnf
  | .tt => [.tt]
  | .ff => [.ff]
  | .lit p b => [.lit p b]
  | .and a b => .and a b :: (tabCl a ++ tabCl b)
  | .or a b => .or a b :: (tabCl a ++ tabCl b)
  | .next a => .next a :: tabCl a
  | .U a b => .U a b :: (tabCl a ++ tabCl b)
  | .R a b => .R a b :: (tabCl a ++ tabCl b)
  | .econcat _ r f => ((extS r).flatMap fun y => [.econcat false y f, .econcat true y f]) ++ tabCl f
  | .uconcat r f => (dc r).map (fun y => .uconcat y f) ++ tabCl f
  | .closure r => (extS r).map .closure
  | .nclosure _ r => (dc r).flatMap fun y => [.nclosure false y, .nclosure true y]

/-- The SEREs of a formula. -/
def seres : Nnf → List NSere
  | .and a b | .or a b | .U a b | .R a b => seres a ++ seres b
  | .next a => seres a
  | .econcat _ r f | .uconcat r f => r :: seres f
  | .closure r | .nclosure _ r => [r]
  | _ => []

/-- The SERE parts of `ψ` pass `extOk`. -/
def SeresOk (ψ : Nnf) : Prop := ∀ r, r ∈ seres ψ → extOk r = true

theorem mem_econcat_cl {r y : NSere} {f : Nnf} (m : Bool) (hy : y ∈ extS r) (m' : Bool) :
    Nnf.econcat m y f ∈ tabCl (.econcat m' r f) := by
  simp only [tabCl]
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨y, hy, ?_⟩)
  cases m <;> simp

theorem mem_nclosure_cl {r y : NSere} (m : Bool) (hy : y ∈ dc r) (m' : Bool) :
    Nnf.nclosure m y ∈ tabCl (.nclosure m' r) := by
  simp only [tabCl]
  refine List.mem_flatMap.mpr ⟨y, hy, ?_⟩
  cases m <;> simp

theorem self_mem_tabCl : ∀ ψ : Nnf, ψ ∈ tabCl ψ
  | .tt | .ff | .lit _ _ => List.mem_singleton.mpr rfl
  | .and _ _ | .or _ _ | .next _ | .U _ _ | .R _ _ => List.mem_cons_self ..
  | .econcat m r _ => mem_econcat_cl m (self_mem_extS r) m
  | .uconcat r _ => List.mem_append_left _ (List.mem_map.mpr ⟨r, self_mem_dc r, rfl⟩)
  | .closure r => List.mem_map.mpr ⟨r, self_mem_extS r, rfl⟩
  | .nclosure m r => mem_nclosure_cl m (self_mem_dc r) m

theorem conjuncts_tabCl : ∀ (a h : Nnf), h ∈ conjuncts a → h ∈ tabCl a
  | .and a b, h, hh => by
      simp only [conjuncts, List.mem_append] at hh
      simp only [tabCl, List.mem_cons, List.mem_append]
      rcases hh with hh | hh
      · exact Or.inr (Or.inl (conjuncts_tabCl a h hh))
      · exact Or.inr (Or.inr (conjuncts_tabCl b h hh))
  | .tt, h, hh | .ff, h, hh | .lit _ _, h, hh | .or _ _, h, hh | .next _, h, hh
  | .U _ _, h, hh | .R _ _, h, hh | .econcat _ _ _, h, hh | .uconcat _ _, h, hh
  | .closure _, h, hh | .nclosure _ _, h, hh => by
      simp only [conjuncts, List.mem_singleton] at hh; subst hh; exact self_mem_tabCl _

theorem conjuncts_single {g h : Nnf} (hg : ∀ a b, g ≠ .and a b) (hh : h ∈ conjuncts g) :
    h = g := by
  cases g <;> simp_all [conjuncts]

/-- The closure is closed under the steps of the tableau. -/
theorem tabCl_next : ∀ (ψ : Nnf), SeresOk ψ → ∀ g, g ∈ tabCl ψ → ∀ f, NextOf g f →
    ∀ h, h ∈ conjuncts f → h ∈ tabCl ψ
  | .tt, _, g, hg, f, hf, _, _ | .ff, _, g, hg, f, hf, _, _ | .lit _ _, _, g, hg, f, hf, _, _ => by
      simp only [tabCl, List.mem_singleton] at hg; subst hg; exact absurd hf id
  | .and a b, hok, g, hg, f, hf, h, hh | .or a b, hok, g, hg, f, hf, h, hh => by
      have ha : SeresOk a := fun r hr => hok r (List.mem_append_left _ hr)
      have hb : SeresOk b := fun r hr => hok r (List.mem_append_right _ hr)
      simp only [tabCl, List.mem_cons, List.mem_append] at hg ⊢
      rcases hg with rfl | hg | hg
      · rcases hf with hf | hf
        · exact Or.inr (Or.inl (tabCl_next a ha a (self_mem_tabCl a) f hf h hh))
        · exact Or.inr (Or.inr (tabCl_next b hb b (self_mem_tabCl b) f hf h hh))
      · exact Or.inr (Or.inl (tabCl_next a ha g hg f hf h hh))
      · exact Or.inr (Or.inr (tabCl_next b hb g hg f hf h hh))
  | .U a b, hok, g, hg, f, hf, h, hh | .R a b, hok, g, hg, f, hf, h, hh => by
      have ha : SeresOk a := fun r hr => hok r (List.mem_append_left _ hr)
      have hb : SeresOk b := fun r hr => hok r (List.mem_append_right _ hr)
      simp only [tabCl, List.mem_cons, List.mem_append] at hg ⊢
      rcases hg with rfl | hg | hg
      · rcases hf with rfl | hf | hf
        · exact Or.inl (conjuncts_single (fun _ _ h => by cases h) hh)
        · exact Or.inr (Or.inl (tabCl_next a ha a (self_mem_tabCl a) f hf h hh))
        · exact Or.inr (Or.inr (tabCl_next b hb b (self_mem_tabCl b) f hf h hh))
      · exact Or.inr (Or.inl (tabCl_next a ha g hg f hf h hh))
      · exact Or.inr (Or.inr (tabCl_next b hb g hg f hf h hh))
  | .next a, hok, g, hg, f, hf, h, hh => by
      simp only [tabCl, List.mem_cons] at hg ⊢
      rcases hg with rfl | hg
      · rw [hf] at hh; exact Or.inr (conjuncts_tabCl a h hh)
      · exact Or.inr (tabCl_next a hok g hg f hf h hh)
  | .econcat m r f0, hok, g, hg, f, hf, h, hh => by
      have hf0 : SeresOk f0 := fun r hr => hok r (List.mem_cons_of_mem _ hr)
      have hr : extOk r = true := hok r (List.mem_cons_self ..)
      simp only [tabCl, List.mem_append] at hg
      rcases hg with hg | hg
      · obtain ⟨y, hy, hg⟩ := List.mem_flatMap.mp hg
        have hgy : ∃ m', g = .econcat m' y f0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact ⟨false, rfl⟩
          · exact ⟨true, rfl⟩
        obtain ⟨m', rfl⟩ := hgy
        rcases hf with ⟨m'', y', hg', rfl⟩ | hf
        · rw [conjuncts_single (fun _ _ h => by cases h) hh]
          exact mem_econcat_cl m'' (extS_group hr hy hg') m
        · simp only [tabCl]
          exact List.mem_append_right _ (tabCl_next f0 hf0 f0 (self_mem_tabCl f0) f hf h hh)
      · simp only [tabCl]
        exact List.mem_append_right _ (tabCl_next f0 hf0 g hg f hf h hh)
  | .uconcat r f0, hok, g, hg, f, hf, h, hh => by
      have hf0 : SeresOk f0 := fun r hr => hok r (List.mem_cons_of_mem _ hr)
      simp only [tabCl, List.mem_append, List.mem_map] at hg ⊢
      rcases hg with ⟨y, hy, rfl⟩ | hg
      · rcases hf with ⟨x, hx, rfl⟩ | hf
        · rw [conjuncts_single (fun _ _ h => by cases h) hh]
          exact Or.inl ⟨x.2, dc_closed r y hy x hx, rfl⟩
        · exact Or.inr (tabCl_next f0 hf0 f0 (self_mem_tabCl f0) f hf h hh)
      · exact Or.inr (tabCl_next f0 hf0 g hg f hf h hh)
  | .closure r, hok, g, hg, f, hf, h, hh => by
      have hr : extOk r = true := hok r (List.mem_singleton.mpr rfl)
      simp only [tabCl, List.mem_map] at hg ⊢
      obtain ⟨y, hy, rfl⟩ := hg
      obtain ⟨y', hg', rfl⟩ := hf
      rw [conjuncts_single (fun _ _ h => by cases h) hh]
      exact ⟨y', extS_group hr hy hg', rfl⟩
  | .nclosure m r, _, g, hg, f, hf, h, hh => by
      simp only [tabCl] at hg
      obtain ⟨y, hy, hg⟩ := List.mem_flatMap.mp hg
      have hgy : ∃ m', g = .nclosure m' y := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      obtain ⟨m', rfl⟩ := hgy
      obtain ⟨m'', x, hx, rfl⟩ := hf
      rw [conjuncts_single (fun _ _ h => by cases h) hh]
      exact mem_nclosure_cl m'' (dc_closed r y hy x hx) m

/-- The SEREs whose liveness the expansion of a formula of the closure
asks for are reachable by derivatives from a SERE of `ψ`. -/
theorem tabCl_queries : ∀ (ψ g : Nnf), g ∈ tabCl ψ → ∀ q, q ∈ queries g →
    ∃ r, r ∈ seres ψ ∧ q ∈ dc r
  | .tt, g, hg, q, hq | .ff, g, hg, q, hq | .lit _ _, g, hg, q, hq => by
      simp only [tabCl, List.mem_singleton] at hg; subst hg; simp [queries] at hq
  | .and a b, g, hg, q, hq | .or a b, g, hg, q, hq | .U a b, g, hg, q, hq
  | .R a b, g, hg, q, hq => by
      simp only [tabCl, List.mem_cons, List.mem_append] at hg
      simp only [seres]
      have ha : ∀ g, g ∈ tabCl a → q ∈ queries g → ∃ r, r ∈ seres a ++ seres b ∧ q ∈ dc r :=
        fun g hg hq => by
          obtain ⟨r, hr, hq⟩ := tabCl_queries a g hg q hq
          exact ⟨r, List.mem_append_left _ hr, hq⟩
      have hb : ∀ g, g ∈ tabCl b → q ∈ queries g → ∃ r, r ∈ seres a ++ seres b ∧ q ∈ dc r :=
        fun g hg hq => by
          obtain ⟨r, hr, hq⟩ := tabCl_queries b g hg q hq
          exact ⟨r, List.mem_append_right _ hr, hq⟩
      rcases hg with rfl | hg | hg
      · simp only [queries, List.mem_append] at hq
        rcases hq with hq | hq
        · exact ha a (self_mem_tabCl a) hq
        · exact hb b (self_mem_tabCl b) hq
      · exact ha g hg hq
      · exact hb g hg hq
  | .next a, g, hg, q, hq => by
      simp only [tabCl, List.mem_cons] at hg
      rcases hg with rfl | hg
      · simp [queries] at hq
      · exact tabCl_queries a g hg q hq
  | .econcat m r f, g, hg, q, hq => by
      simp only [tabCl, List.mem_append] at hg
      simp only [seres]
      rcases hg with hg | hg
      · obtain ⟨y, hy, hg⟩ := List.mem_flatMap.mp hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        have hq' : q ∈ y.pd.map Prod.snd ++ queries f := by
          rcases hg with rfl | rfl <;> exact hq
        rcases List.mem_append.mp hq' with hq' | hq'
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq'
          exact ⟨r, List.mem_cons_self .., extS_res hy x hx⟩
        · obtain ⟨r', hr', hq'⟩ := tabCl_queries f f (self_mem_tabCl f) q hq'
          exact ⟨r', List.mem_cons_of_mem _ hr', hq'⟩
      · obtain ⟨r', hr', hq'⟩ := tabCl_queries f g hg q hq
        exact ⟨r', List.mem_cons_of_mem _ hr', hq'⟩
  | .uconcat r f, g, hg, q, hq => by
      simp only [tabCl, List.mem_append, List.mem_map] at hg
      simp only [seres]
      rcases hg with ⟨y, hy, rfl⟩ | hg
      · simp only [queries, List.mem_append, List.mem_map] at hq
        rcases hq with ⟨x, hx, rfl⟩ | hq
        · exact ⟨r, List.mem_cons_self .., dc_closed r y hy x hx⟩
        · obtain ⟨r', hr', hq'⟩ := tabCl_queries f f (self_mem_tabCl f) q hq
          exact ⟨r', List.mem_cons_of_mem _ hr', hq'⟩
      · obtain ⟨r', hr', hq'⟩ := tabCl_queries f g hg q hq
        exact ⟨r', List.mem_cons_of_mem _ hr', hq'⟩
  | .closure r, g, hg, q, hq => by
      simp only [tabCl, List.mem_map] at hg
      obtain ⟨y, hy, rfl⟩ := hg
      simp only [queries, List.mem_map] at hq
      obtain ⟨x, hx, rfl⟩ := hq
      exact ⟨r, List.mem_singleton.mpr rfl, extS_res hy x hx⟩
  | .nclosure m r, g, hg, q, hq => by
      simp only [tabCl] at hg
      obtain ⟨y, hy, hg⟩ := List.mem_flatMap.mp hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      have hq' : q ∈ y.pd.map Prod.snd := by rcases hg with rfl | rfl <;> exact hq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq'
      exact ⟨r, List.mem_singleton.mpr rfl, dc_closed r y hy x hx⟩

end Ltl2tgba
