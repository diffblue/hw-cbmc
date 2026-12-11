/-
Module: Proofs — the tableau, generic part

Facts about states, choices, subformulas, merging and products that the
soundness (`Proof/TableauSound.lean`) and completeness
(`Proof/TableauComplete.lean`) proofs share.
-/

import Ltl2tgba.Impl.Post
import Ltl2tgba.Proof.Bdd
import Ltl2tgba.Proof.Nnf
import Ltl2tgba.Proof.Semantics

namespace Ltl2tgba

/-! ## Lists of obligations -/

theorem mem_dedupAdj (f : Nnf) : ∀ l, f ∈ dedupAdj l ↔ f ∈ l
  | [] => by simp [dedupAdj]
  | [a] => by simp [dedupAdj]
  | a :: b :: l => by
      have ih := mem_dedupAdj f (b :: l)
      by_cases h : a = b
      · subst h
        simp only [dedupAdj, ite_true, ih, List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact h
      · simp only [dedupAdj, h, ite_false, List.mem_cons, ih]

theorem mem_canon (f : Nnf) (l : List Nnf) : f ∈ canon l ↔ f ∈ l := by
  simp [canon, mem_dedupAdj, List.mem_mergeSort]

theorem Nnf.self_mem_nowParts (f : Nnf) : f ∈ Nnf.nowParts f := by
  cases f <;> simp [Nnf.nowParts]

/-- The step of `keepUnimplied`. -/
def keepStep (kept : List Nnf) (f : Nnf) : List Nnf :=
  if kept.any (fun g => (Nnf.nowParts g).contains f) then kept else kept ++ [f]

theorem keepUnimplied_eq (l : List Nnf) : keepUnimplied l = l.foldl keepStep [] := rfl

theorem keep_sub : ∀ (l kept : List Nnf) (g : Nnf), g ∈ l.foldl keepStep kept → g ∈ kept ∨ g ∈ l
  | [], _, _, h => Or.inl h
  | f :: l, kept, g, h => by
      rw [List.foldl_cons] at h
      rcases keep_sub l _ g h with h | h
      · unfold keepStep at h
        split at h
        · exact Or.inl h
        · rcases List.mem_append.mp h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem keep_mono : ∀ (l kept : List Nnf) (g : Nnf), g ∈ kept → g ∈ l.foldl keepStep kept
  | [], _, _, h => h
  | f :: l, kept, g, h => by
      rw [List.foldl_cons]
      apply keep_mono l
      unfold keepStep
      split
      · exact h
      · exact List.mem_append_left _ h

theorem keep_cover : ∀ (l kept : List Nnf) (f : Nnf), f ∈ l →
    ∃ g, g ∈ l.foldl keepStep kept ∧ f ∈ Nnf.nowParts g
  | [], _, _, h => absurd h List.not_mem_nil
  | f' :: l, kept, f, h => by
      rw [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h
      · unfold keepStep
        split
        · rename_i hany
          obtain ⟨g, hg, hc⟩ := List.any_eq_true.mp hany
          exact ⟨g, keep_mono l kept g hg, List.contains_iff_mem.mp hc⟩
        · exact ⟨f, keep_mono l _ f (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
            Nnf.self_mem_nowParts f⟩
      · exact keep_cover l _ f h

theorem mem_conjuncts_self_or (f : Nnf) :
    (∀ a b, f ≠ .and a b) → conjuncts f = [f] := by
  intro h
  cases f with
  | and a b => exact absurd rfl (h a b)
  | _ => rfl

/-- `f` is covered by the obligations `Y`: it is `1`, a conjunction of
covered formulas, or among the `nowParts` of an obligation of `Y`. -/
inductive Cov (Y : List Nnf) : Nnf → Prop
  | tt : Cov Y .tt
  | part {g f : Nnf} : g ∈ Y → f ∈ Nnf.nowParts g → Cov Y f
  | and {a b : Nnf} : Cov Y a → Cov Y b → Cov Y (.and a b)

theorem cov_of_conjuncts (Y : List Nnf) :
    ∀ f, (∀ h, h ∈ conjuncts f → Cov Y h) → Cov Y f
  | .and a b, hall => by
      apply Cov.and
      · exact cov_of_conjuncts Y a fun h hh =>
          hall h (by simp only [conjuncts, List.mem_append]; exact Or.inl hh)
      · exact cov_of_conjuncts Y b fun h hh =>
          hall h (by simp only [conjuncts, List.mem_append]; exact Or.inr hh)
  | .tt, hall => hall _ (by simp [conjuncts])
  | .ff, hall => hall _ (by simp [conjuncts])
  | .lit p b, hall => hall _ (by simp [conjuncts])
  | .or a b, hall => hall _ (by simp [conjuncts])
  | .next a, hall => hall _ (by simp [conjuncts])
  | .U a b, hall => hall _ (by simp [conjuncts])
  | .R a b, hall => hall _ (by simp [conjuncts])
  | .econcat m r f, hall => hall _ (by simp [conjuncts])
  | .uconcat r f, hall => hall _ (by simp [conjuncts])
  | .closure r, hall => hall _ (by simp [conjuncts])
  | .nclosure m r, hall => hall _ (by simp [conjuncts])

theorem sat_conjuncts (w : IWord) (i : Nat) :
    ∀ f h, Nnf.Sat w i f → h ∈ conjuncts f → Nnf.Sat w i h
  | .and a b, h, hs, hh => by
      simp only [conjuncts, List.mem_append] at hh
      rcases hh with hh | hh
      · exact sat_conjuncts w i a h hs.1 hh
      · exact sat_conjuncts w i b h hs.2 hh
  | .tt, h, hs, hh | .ff, h, hs, hh | .lit _ _, h, hs, hh | .or _ _, h, hs, hh
  | .next _, h, hs, hh | .U _ _, h, hs, hh | .R _ _, h, hs, hh
  | .econcat _ _ _, h, hs, hh | .uconcat _ _, h, hs, hh | .closure _, h, hs, hh
  | .nclosure _ _, h, hs, hh => by
      simp only [conjuncts, List.mem_singleton] at hh
      subst hh; exact hs

/-- Every obligation of a reduced state is a conjunct of an input
obligation. -/
theorem reduceState_sub (l : List Nnf) (g : Nnf) (h : g ∈ reduceState l) :
    ∃ f, f ∈ l ∧ g ∈ conjuncts f := by
  unfold reduceState at h
  rw [mem_canon, keepUnimplied_eq] at h
  rcases keep_sub _ [] g h with h | h
  · exact absurd h List.not_mem_nil
  · rw [List.mem_mergeSort, mem_canon, List.mem_filter, List.mem_flatMap] at h
    obtain ⟨⟨f, hf, hg⟩, _⟩ := h
    exact ⟨f, hf, hg⟩

/-- Every input obligation is covered by the reduced state. -/
theorem reduceState_cov (l : List Nnf) (f : Nnf) (hf : f ∈ l) : Cov (reduceState l) f := by
  apply cov_of_conjuncts
  intro h hh
  by_cases htt : h = .tt
  · subst htt; exact Cov.tt
  · have hmem : h ∈ ((canon ((l.flatMap conjuncts).filter (· ≠ .tt))).mergeSort
        fun a b => b.size ≤ a.size) := by
      rw [List.mem_mergeSort, mem_canon, List.mem_filter, List.mem_flatMap]
      exact ⟨⟨f, hf, hh⟩, by simpa using htt⟩
    obtain ⟨g, hg, hp⟩ := keep_cover _ [] h hmem
    refine Cov.part (g := g) ?_ hp
    unfold reduceState
    rw [mem_canon, keepUnimplied_eq]
    exact hg

/-! ## Choices -/

theorem mem_product (l1 l2 : List Choice) (ch : Choice) :
    ch ∈ product l1 l2 ↔
      ∃ c1, c1 ∈ l1 ∧ ∃ c2, c2 ∈ l2 ∧ ch = c1.conj c2 ∧ (c1.conj c2).label ≠ .ff := by
  simp only [product, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨c1, h1, ⟨c2, h2, rfl⟩, hne⟩; exact ⟨c1, h1, c2, h2, rfl, hne⟩
  · rintro ⟨c1, h1, c2, h2, rfl, hne⟩; exact ⟨c1, h1, ⟨c2, h2, rfl⟩, hne⟩

theorem conj_eval (v : Nat → Bool) (c1 c2 : Choice) :
    (c1.conj c2).label.eval v = (c1.label.eval v && c2.label.eval v) := by
  simp [Choice.conj, Bdd.eval_and]

theorem ne_ff_of_eval {b : Bdd} {v : Nat → Bool} (h : b.eval v = true) : b ≠ .ff := by
  rintro rfl; simp [Bdd.eval] at h

theorem conj_mem_product {l1 l2 : List Choice} {c1 c2 : Choice} (h1 : c1 ∈ l1) (h2 : c2 ∈ l2)
    {v : Nat → Bool} (hv1 : c1.label.eval v = true) (hv2 : c2.label.eval v = true) :
    c1.conj c2 ∈ product l1 l2 :=
  (mem_product _ _ _).mpr ⟨c1, h1, c2, h2, rfl,
    ne_ff_of_eval (v := v) (by rw [conj_eval, hv1, hv2]; rfl)⟩

theorem mem_expand_U (L : NSere → Bool) (ma : Bool) (a b : Nnf) (ch : Choice) :
    ch ∈ expand L ma (.U a b) ↔ ch ∈ expand L ma b ∨
      ∃ c, c ∈ expand L ma a ∧ ch = ⟨c.label, .U a b :: c.next, .U a b :: c.pending⟩ := by
  simp only [expand, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨c, hc, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, rfl⟩
  · rintro (h | ⟨c, hc, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, rfl⟩

/-! ## Subformulas -/

theorem Nnf.self_mem_subs (f : Nnf) : f ∈ Nnf.subs f := by
  cases f <;> simp [Nnf.subs]

theorem Nnf.subs_trans : ∀ (g f h : Nnf), f ∈ Nnf.subs g → h ∈ Nnf.subs f → h ∈ Nnf.subs g
  | .tt, f, h, hf, hh | .ff, f, h, hf, hh | .lit _ _, f, h, hf, hh
  | .closure _, f, h, hf, hh | .nclosure _ _, f, h, hf, hh => by
      simp only [Nnf.subs, List.mem_singleton] at hf; subst hf; exact hh
  | .and a b, f, h, hf, hh | .or a b, f, h, hf, hh | .U a b, f, h, hf, hh
  | .R a b, f, h, hf, hh => by
      simp only [Nnf.subs, List.mem_cons, List.mem_append] at hf ⊢
      rcases hf with rfl | hf | hf
      · simpa [Nnf.subs] using hh
      · exact Or.inr (Or.inl (Nnf.subs_trans a f h hf hh))
      · exact Or.inr (Or.inr (Nnf.subs_trans b f h hf hh))
  | .next a, f, h, hf, hh | .econcat _ _ a, f, h, hf, hh | .uconcat _ a, f, h, hf, hh => by
      simp only [Nnf.subs, List.mem_cons] at hf ⊢
      rcases hf with rfl | hf
      · simpa [Nnf.subs] using hh
      · exact Or.inr (Nnf.subs_trans a f h hf hh)

theorem Nnf.mem_subs_left {a b g : Nnf}
    (h : Nnf.and a b ∈ Nnf.subs g ∨ Nnf.or a b ∈ Nnf.subs g ∨ Nnf.U a b ∈ Nnf.subs g ∨
      Nnf.R a b ∈ Nnf.subs g) : a ∈ Nnf.subs g ∧ b ∈ Nnf.subs g := by
  rcases h with h | h | h | h <;>
  exact ⟨Nnf.subs_trans g _ a h (by simp [Nnf.subs, Nnf.self_mem_subs]),
         Nnf.subs_trans g _ b h (by simp [Nnf.subs, Nnf.self_mem_subs])⟩

/-! ## Soundness -/

section Soundness

variable (w : IWord) (Y P : Nat → List Nnf) (L : NSere → Bool)

/-- A choice made at position `i` of a run with states `Y` and postponed
untils `P` is valid. -/
def Valid (i : Nat) (ch : Choice) : Prop :=
  ch.label.eval (w i) = true ∧ (∀ h, h ∈ ch.next → Cov (Y (i + 1)) h) ∧
    (∀ u, u ∈ ch.pending → u ∈ P i)

variable {w Y P L}

theorem valid_conj {i : Nat} {c1 c2 : Choice} (h : Valid w Y P i (c1.conj c2)) :
    Valid w Y P i c1 ∧ Valid w Y P i c2 := by
  obtain ⟨hl, hn, hp⟩ := h
  rw [conj_eval, Bool.and_eq_true] at hl
  exact ⟨⟨hl.1, fun h hh => hn h (List.mem_append_left _ hh),
          fun u hu => hp u (List.mem_append_left _ hu)⟩,
         ⟨hl.2, fun h hh => hn h (List.mem_append_right _ hh),
          fun u hu => hp u (List.mem_append_right _ hu)⟩⟩

theorem valid_of_conj {i : Nat} {c1 c2 : Choice} (h1 : Valid w Y P i c1)
    (h2 : Valid w Y P i c2) : Valid w Y P i (c1.conj c2) := by
  refine ⟨by rw [conj_eval, h1.1, h2.1]; rfl, fun h hh => ?_, fun u hu => ?_⟩
  · rcases List.mem_append.mp hh with hh | hh
    · exact h1.2.1 h hh
    · exact h2.2.1 h hh
  · rcases List.mem_append.mp hu with hu | hu
    · exact h1.2.2 u hu
    · exact h2.2.2 u hu

/-- A valid choice for an obligation gives one for each of its
`nowParts`. -/
theorem valid_nowParts {i : Nat} {ma : Bool} :
    ∀ (g f : Nnf) (ch : Choice), f ∈ Nnf.nowParts g → ch ∈ expand L ma g →
      Valid w Y P i ch → ∃ ch', ch' ∈ expand L ma f ∧ Valid w Y P i ch'
  | .and a b, f, ch, hf, hch, hv => by
      simp only [Nnf.nowParts, List.mem_cons, List.mem_append] at hf
      rcases hf with rfl | hf | hf
      · exact ⟨ch, hch, hv⟩
      · obtain ⟨c1, h1, c2, _, rfl, _⟩ := (mem_product _ _ _).mp hch
        exact valid_nowParts a f c1 hf h1 (valid_conj hv).1
      · obtain ⟨c1, _, c2, h2, rfl, _⟩ := (mem_product _ _ _).mp hch
        exact valid_nowParts b f c2 hf h2 (valid_conj hv).2
  | .R a b, f, ch, hf, hch, hv => by
      simp only [Nnf.nowParts, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact ⟨ch, hch, hv⟩
      · obtain ⟨c1, h1, c2, _, rfl, _⟩ := (mem_product _ _ _).mp hch
        exact valid_nowParts b f c1 hf h1 (valid_conj hv).1
  | .tt, f, ch, hf, hch, hv | .ff, f, ch, hf, hch, hv | .lit _ _, f, ch, hf, hch, hv
  | .or _ _, f, ch, hf, hch, hv | .next _, f, ch, hf, hch, hv | .U _ _, f, ch, hf, hch, hv
  | .econcat _ _ _, f, ch, hf, hch, hv | .uconcat _ _, f, ch, hf, hch, hv
  | .closure _, f, ch, hf, hch, hv | .nclosure _ _, f, ch, hf, hch, hv => by
      simp only [Nnf.nowParts, List.mem_singleton] at hf
      subst hf; exact ⟨ch, hch, hv⟩

/-- The run makes a valid choice for each obligation of each state, marking
all eventualities at states without marked formulas. -/
def RunValid (w : IWord) (Y P : Nat → List Nnf) (L : NSere → Bool) : Prop :=
  ∀ i, ∀ g, g ∈ Y i → ∃ ch, ch ∈ expand L (!hasMarked (Y i)) g ∧ Valid w Y P i ch

theorem cov_valid (HV : RunValid w Y P L) {i : Nat} {f : Nnf} (h : Cov (Y i) f) :
    ∃ ch, ch ∈ expand L (!hasMarked (Y i)) f ∧ Valid w Y P i ch := by
  induction h with
  | tt => exact ⟨⟨.tt, [], []⟩, by simp [expand],
      ⟨rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩⟩
  | part hg hf =>
      obtain ⟨ch, hch, hv⟩ := HV i _ hg
      exact valid_nowParts _ _ ch hf hch hv
  | and _ _ iha ihb =>
      obtain ⟨c1, h1, hv1⟩ := iha
      obtain ⟨c2, h2, hv2⟩ := ihb
      exact ⟨c1.conj c2, conj_mem_product h1 h2 hv1.1 hv2.1, valid_of_conj hv1 hv2⟩

theorem until_step {A B : Nat → Prop} {i : Nat} (ha : A i) (hu : UntilP A B (i + 1)) :
    UntilP A B i := by
  obtain ⟨j, hj, hb, hall⟩ := hu
  refine ⟨j, by omega, hb, fun k hk1 hk2 => ?_⟩
  by_cases hk : k = i
  · subst hk; exact ha
  · exact hall k (by omega) hk2

end Soundness

/-! ## Successors -/

/-- A step of `mergeChoices`. -/
def mergeStep (acc : List Choice) (c : Choice) : List Choice := insertChoice c acc

theorem mergeChoices_eq (l : List Choice) : mergeChoices l = l.foldl mergeStep [] := rfl

theorem mem_insertChoice (c c' : Choice) :
    ∀ acc, c' ∈ insertChoice c acc →
      c' ∈ acc ∨ c' = c ∨
        ∃ d, d ∈ acc ∧ d.next = c.next ∧ d.pending = c.pending ∧
          c' = ⟨d.label.or c.label, d.next, d.pending⟩
  | [], h => by simp only [insertChoice, List.mem_singleton] at h; exact Or.inr (Or.inl h)
  | d :: ds, h => by
      unfold insertChoice at h
      split at h
      · rename_i hk
        rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (Or.inr ⟨d, List.mem_cons_self .., hk.1, hk.2, rfl⟩)
        · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl (List.mem_cons_self ..)
        · rcases mem_insertChoice c c' ds h with h | h | ⟨d', hd', h1, h2, h3⟩
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨d', List.mem_cons_of_mem _ hd', h1, h2, h3⟩)

theorem insertChoice_keeps (c : Choice) (v : Nat → Bool) :
    ∀ acc d, (d ∈ acc ∨ d = c) → ∃ d', d' ∈ insertChoice c acc ∧ d'.next = d.next ∧
      d'.pending = d.pending ∧ (d.label.eval v = true → d'.label.eval v = true)
  | [], d, h => by
      rcases h with h | rfl
      · exact absurd h List.not_mem_nil
      · exact ⟨d, by simp [insertChoice], rfl, rfl, id⟩
  | e :: es, d, h => by
      unfold insertChoice
      split
      · rename_i hk
        rcases h with h | rfl
        · rcases List.mem_cons.mp h with rfl | h
          · exact ⟨⟨d.label.or c.label, d.next, d.pending⟩, List.mem_cons_self ..,
              rfl, rfl, fun hv => by simp [Bdd.eval_or, hv]⟩
          · exact ⟨d, List.mem_cons_of_mem _ h, rfl, rfl, id⟩
        · exact ⟨⟨e.label.or d.label, e.next, e.pending⟩, List.mem_cons_self ..,
            hk.1, hk.2, fun hv => by simp [Bdd.eval_or, hv]⟩
      · rcases h with h | rfl
        · rcases List.mem_cons.mp h with rfl | h
          · exact ⟨d, List.mem_cons_self .., rfl, rfl, id⟩
          · obtain ⟨d', h1, h2, h3, h4⟩ := insertChoice_keeps c v es d (Or.inl h)
            exact ⟨d', List.mem_cons_of_mem _ h1, h2, h3, h4⟩
        · obtain ⟨d', h1, h2, h3, h4⟩ := insertChoice_keeps d v es d (Or.inr rfl)
          exact ⟨d', List.mem_cons_of_mem _ h1, h2, h3, h4⟩

/-- Merged choices are backed by an input choice with the same next state
and postponed untils. -/
theorem merge_sound (v : Nat → Bool) (L0 : List Choice) :
    ∀ (l acc : List Choice), (∀ x, x ∈ l → x ∈ L0) →
      (∀ c, c ∈ acc → c.label.eval v = true →
        ∃ r, r ∈ L0 ∧ r.next = c.next ∧ r.pending = c.pending ∧ r.label.eval v = true) →
      ∀ c, c ∈ l.foldl mergeStep acc → c.label.eval v = true →
        ∃ r, r ∈ L0 ∧ r.next = c.next ∧ r.pending = c.pending ∧ r.label.eval v = true
  | [], _, _, hacc => hacc
  | x :: l, acc, hl, hacc => by
      rw [List.foldl_cons]
      apply merge_sound v L0 l _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      intro c hc hv
      rcases mem_insertChoice x c acc hc with h | rfl | ⟨d, hd, h1, h2, rfl⟩
      · exact hacc c h hv
      · exact ⟨c, hl c (List.mem_cons_self ..), rfl, rfl, hv⟩
      · simp only [Bdd.eval_or, Bool.or_eq_true] at hv
        rcases hv with hv | hv
        · exact hacc d hd hv
        · exact ⟨x, hl x (List.mem_cons_self ..), h1.symm, h2.symm, hv⟩

/-- Every input choice survives merging, with a weaker label. -/
theorem merge_complete (v : Nat → Bool) :
    ∀ (l acc : List Choice) (r : Choice), (r ∈ acc ∨ r ∈ l) → r.label.eval v = true →
      ∃ c, c ∈ l.foldl mergeStep acc ∧ c.next = r.next ∧ c.pending = r.pending ∧
        c.label.eval v = true
  | [], _, r, h, hv => by
      rcases h with h | h
      · exact ⟨r, h, rfl, rfl, hv⟩
      · exact absurd h List.not_mem_nil
  | x :: l, acc, r, h, hv => by
      rw [List.foldl_cons]
      rcases h with h | h
      · obtain ⟨d', h1, h2, h3, h4⟩ := insertChoice_keeps x v acc r (Or.inl h)
        obtain ⟨c, hc, e1, e2, e3⟩ := merge_complete v l _ d' (Or.inl h1) (h4 hv)
        exact ⟨c, hc, e1.trans h2, e2.trans h3, e3⟩
      · rcases List.mem_cons.mp h with rfl | h
        · obtain ⟨d', h1, h2, h3, h4⟩ := insertChoice_keeps r v acc r (Or.inr rfl)
          obtain ⟨c, hc, e1, e2, e3⟩ := merge_complete v l _ d' (Or.inl h1) (h4 hv)
          exact ⟨c, hc, e1.trans h2, e2.trans h3, e3⟩
        · exact merge_complete v l _ r (Or.inr h) hv

/-- A choice of `mergeChoices l` whose label holds at `v` is backed by a
choice of `l` with the same next state and postponed untils whose label
holds at `v`. -/
theorem mergeChoices_sound (v : Nat → Bool) (l : List Choice) (c : Choice)
    (hc : c ∈ mergeChoices l) (hv : c.label.eval v = true) :
    ∃ r, r ∈ l ∧ r.next = c.next ∧ r.pending = c.pending ∧ r.label.eval v = true :=
  merge_sound v l l [] (fun _ hx => hx) (fun _ h => absurd h List.not_mem_nil) c hc hv

/-- A choice of `l` whose label holds at `v` is matched by a choice of
`mergeChoices l` with the same next state and postponed untils whose label
holds at `v`. -/
theorem mergeChoices_complete (v : Nat → Bool) (l : List Choice) (r : Choice)
    (hr : r ∈ l) (hv : r.label.eval v = true) :
    ∃ c, c ∈ mergeChoices l ∧ c.next = r.next ∧ c.pending = r.pending ∧
      c.label.eval v = true :=
  merge_complete v l [] r (Or.inr hr) hv

theorem expand_or (L : NSere → Bool) (ma : Bool) (a b : Nnf) :
    expand L ma (.or a b) = mergeChoices (expand L ma a ++ expand L ma b) := by
  simp [expand]

/-- The `or` case of `expand`, soundness direction. -/
theorem mem_expand_or_sound (L : NSere → Bool) (ma : Bool) (a b : Nnf) (v : Nat → Bool)
    (ch : Choice) (hch : ch ∈ expand L ma (.or a b)) (hv : ch.label.eval v = true) :
    ∃ r, (r ∈ expand L ma a ∨ r ∈ expand L ma b) ∧ r.next = ch.next ∧
      r.pending = ch.pending ∧ r.label.eval v = true := by
  rw [expand_or] at hch
  obtain ⟨r, hr, h1, h2, h3⟩ := mergeChoices_sound v _ ch hch hv
  exact ⟨r, List.mem_append.mp hr, h1, h2, h3⟩

/-- The `or` case of `expand`, completeness direction. -/
theorem mem_expand_or_complete (L : NSere → Bool) (ma : Bool) (a b : Nnf) (v : Nat → Bool)
    (r : Choice) (hr : r ∈ expand L ma a ∨ r ∈ expand L ma b) (hv : r.label.eval v = true) :
    ∃ ch, ch ∈ expand L ma (.or a b) ∧ ch.next = r.next ∧ ch.pending = r.pending ∧
      ch.label.eval v = true := by
  rw [expand_or]
  exact mergeChoices_complete v _ r (List.mem_append.mpr hr) hv

/-- The step of the product over the obligations of a state. -/
def prodStep (L : NSere → Bool) (ma : Bool) (acc : List Choice) (ψ : Nnf) : List Choice :=
  product acc (expand L ma ψ)

theorem prod_sound (L : NSere → Bool) (ma : Bool) (v : Nat → Bool) :
    ∀ (l : List Nnf) (acc : List Choice) (done : List Nnf),
      (∀ r, r ∈ acc → r.label.eval v = true → ∀ ψ, ψ ∈ done →
        ∃ ch, ch ∈ expand L ma ψ ∧ ch.label.eval v = true ∧ (∀ h, h ∈ ch.next → h ∈ r.next) ∧
          (∀ u, u ∈ ch.pending → u ∈ r.pending)) →
      ∀ r, r ∈ l.foldl (prodStep L ma) acc → r.label.eval v = true → ∀ ψ, ψ ∈ done ∨ ψ ∈ l →
        ∃ ch, ch ∈ expand L ma ψ ∧ ch.label.eval v = true ∧ (∀ h, h ∈ ch.next → h ∈ r.next) ∧
          (∀ u, u ∈ ch.pending → u ∈ r.pending)
  | [], acc, done, hacc, r, hr, hv, ψ, hψ => by
      rcases hψ with hψ | hψ
      · exact hacc r hr hv ψ hψ
      · exact absurd hψ List.not_mem_nil
  | φ :: l, acc, done, hacc, r, hr, hv, ψ, hψ => by
      rw [List.foldl_cons] at hr
      refine prod_sound L ma v l (prodStep L ma acc φ) (done ++ [φ]) ?_ r hr hv ψ ?_
      · intro r' hr' hv' ψ' hψ'
        obtain ⟨c1, h1, c2, h2, rfl, _⟩ := (mem_product _ _ _).mp hr'
        rw [conj_eval, Bool.and_eq_true] at hv'
        rcases List.mem_append.mp hψ' with hψ' | hψ'
        · obtain ⟨ch, hch, hcv, hn, hp⟩ := hacc c1 h1 hv'.1 ψ' hψ'
          exact ⟨ch, hch, hcv, fun h hh => List.mem_append_left _ (hn h hh),
            fun u hu => List.mem_append_left _ (hp u hu)⟩
        · simp only [List.mem_singleton] at hψ'
          subst hψ'
          exact ⟨c2, h2, hv'.2, fun h hh => List.mem_append_right _ hh,
            fun u hu => List.mem_append_right _ hu⟩
      · rcases hψ with hψ | hψ
        · exact Or.inl (List.mem_append_left _ hψ)
        · rcases List.mem_cons.mp hψ with rfl | hψ
          · exact Or.inl (List.mem_append_right _ (List.mem_singleton.mpr rfl))
          · exact Or.inr hψ

theorem prod_complete (L : NSere → Bool) (ma : Bool) (v : Nat → Bool) (Good : Choice → Prop)
    (hconj : ∀ c1 c2, Good c1 → Good c2 → Good (c1.conj c2)) :
    ∀ (l : List Nnf) (acc : List Choice), (∃ r, r ∈ acc ∧ r.label.eval v = true ∧ Good r) →
      (∀ ψ, ψ ∈ l → ∃ ch, ch ∈ expand L ma ψ ∧ ch.label.eval v = true ∧ Good ch) →
      ∃ r, r ∈ l.foldl (prodStep L ma) acc ∧ r.label.eval v = true ∧ Good r
  | [], _, hacc, _ => hacc
  | φ :: l, acc, ⟨r, hr, hv, hg⟩, hall => by
      rw [List.foldl_cons]
      apply prod_complete L ma v Good hconj l _ _ (fun ψ hψ => hall ψ (List.mem_cons_of_mem _ hψ))
      obtain ⟨ch, hch, hcv, hcg⟩ := hall φ (List.mem_cons_self ..)
      exact ⟨r.conj ch, conj_mem_product hr hch hv hcv,
        by rw [conj_eval, hv, hcv]; rfl, hconj r ch hg hcg⟩

/-- The normalisation that `succs` applies to each raw choice. -/
def normChoice (c : Choice) : Choice := ⟨c.label, reduceState c.next, canon c.pending⟩

theorem succs_eq (L : NSere → Bool) (Y : List Nnf) :
    succs L Y = mergeChoices
      ((Y.foldl (prodStep L (!hasMarked Y)) [⟨.tt, [], []⟩]).map normChoice) := rfl

/-- Soundness of `succs`: a successor taken on letter `v` makes, for each
obligation, a choice whose label holds, whose next obligations the
successor covers, and whose postponed untils it postpones. -/
theorem succs_sound (L : NSere → Bool) (Y : List Nnf) (c : Choice) (v : Nat → Bool)
    (hc : c ∈ succs L Y) (hv : c.label.eval v = true) :
    ∀ ψ, ψ ∈ Y → ∃ ch, ch ∈ expand L (!hasMarked Y) ψ ∧ ch.label.eval v = true ∧
      (∀ h, h ∈ ch.next → Cov c.next h) ∧ (∀ u, u ∈ ch.pending → u ∈ c.pending) := by
  rw [succs_eq] at hc
  obtain ⟨r', hr', hn, hp, hrv⟩ := mergeChoices_sound v _ c hc hv
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  intro ψ hψ
  obtain ⟨ch, hch, hcv, hcn, hcp⟩ := prod_sound L (!hasMarked Y) v Y _ [] (fun _ _ _ _ h => absurd h List.not_mem_nil) r hr hrv ψ (Or.inr hψ)
  refine ⟨ch, hch, hcv, fun h hh => ?_, fun u hu => ?_⟩
  · rw [← hn]; exact reduceState_cov _ h (hcn h hh)
  · rw [← hp]; exact (mem_canon u _).mpr (hcp u hu)

/-! ## Acceptance marks -/

theorem mem_marksOf (accs pending : List Nnf) (j : Nat) :
    j ∈ marksOf accs pending ↔ ∃ u, accs[j]? = some u ∧ u ∉ pending := by
  simp only [marksOf, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hj, h⟩
    split at h
    · rename_i u hu
      exact ⟨u, hu, fun hm => by simp at h; exact h hm⟩
    · simp at h
  · rintro ⟨u, hu, hn⟩
    refine ⟨?_, ?_⟩
    · exact (List.getElem?_eq_some_iff.mp hu).1
    · simp only [hu]
      simpa using hn

theorem mem_untilsOf (ψ u : Nnf) : u ∈ untilsOf ψ ↔ u ∈ Nnf.subs ψ ∧ u.isUntil = true := by
  simp [untilsOf, mem_canon, List.mem_filter]

end Ltl2tgba
