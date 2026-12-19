/-
Module: Proofs — completeness of the tableau

`tableau_complete`: a word satisfying the formula is accepted by the
tableau automaton, provided the liveness test is correct.

A satisfied state has a successor whose next state is satisfied at the
next position (`succs_complete`); the choices are greedy:

* an until is postponed only when its right side does not hold now, so
  none is postponed forever;
* `{r}<>-> f` follows the shortest match and `!{r}` the earliest position
  from which no derivative can be completed.  Each marked obligation has a
  *deadline* (that position), the deadlines of the marked obligations
  never grow, and a marked obligation is still pending only before its
  deadline.  So every stretch of states with marked formulas ends.

States are *clean*: a marked formula occurs only as a whole obligation,
never inside another one.
-/

import Ltl2tgba.Proof.TableauSound

namespace Ltl2tgba

/-! ## Clean formulas -/

/-- Marked formulas occur only at the top of `f`. -/
def Clean (f : Nnf) : Prop := ∀ g, g ∈ Nnf.subs f → g.isMarked = true → g = f

/-- No marked formula occurs in `f`. -/
def NoMark (f : Nnf) : Prop := ∀ g, g ∈ Nnf.subs f → g.isMarked = false

theorem Nnf.size_pos (f : Nnf) : 0 < f.size := by
  cases f <;> simp [Nnf.size] <;> omega

theorem Nnf.subs_size : ∀ (f g : Nnf), g ∈ Nnf.subs f → g = f ∨ g.size < f.size
  | .tt, g, h | .ff, g, h | .lit _ _, g, h | .closure _, g, h | .nclosure _ _, g, h => by
      simp only [Nnf.subs, List.mem_singleton] at h; exact Or.inl h
  | .and a b, g, h | .or a b, g, h | .U a b, g, h | .R a b, g, h => by
      simp only [Nnf.subs, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact Or.inl rfl
      · right; rcases Nnf.subs_size a g h with rfl | h' <;> simp [Nnf.size] <;> omega
      · right; rcases Nnf.subs_size b g h with rfl | h' <;> simp [Nnf.size] <;> omega
  | .next a, g, h => by
      simp only [Nnf.subs, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl rfl
      · right; rcases Nnf.subs_size a g h with rfl | h' <;> simp [Nnf.size] <;> omega
  | .econcat _ _ a, g, h | .uconcat _ a, g, h => by
      simp only [Nnf.subs, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl rfl
      · right; rcases Nnf.subs_size a g h with rfl | h' <;> simp [Nnf.size] <;> omega

theorem Nnf.subs_size_le (f g : Nnf) (h : g ∈ Nnf.subs f) : g.size ≤ f.size := by
  rcases Nnf.subs_size f g h with rfl | h <;> omega

theorem noMark_of_child {f a : Nnf} (hc : Clean f) (ha : a ∈ Nnf.subs f) (hs : a.size < f.size) :
    NoMark a := by
  intro g hg
  cases hm : g.isMarked
  · rfl
  · have := hc g (Nnf.subs_trans f a g ha hg) hm
    subst this
    have := Nnf.subs_size_le a g hg
    omega

theorem clean_of_noMark {f : Nnf} (h : NoMark f) : Clean f := by
  intro g hg hm; rw [h g hg] at hm; cases hm

theorem not_marked_of_noMark {f : Nnf} (h : NoMark f) : f.isMarked = false :=
  h f (Nnf.self_mem_subs f)

theorem child_mem {f a : Nnf} (h : a ∈ Nnf.subs f) : a ∈ Nnf.subs f := h

/-! ## Least positions -/

private theorem dite_pos' {p : Prop} [Decidable p] {α : Sort _} {a : p → α} {b : ¬ p → α}
    (h : p) : (if h : p then a h else b h) = a h := by simp [h]

open Classical in
/-- The least position at or after `k` satisfying `p`, or `0`. -/
noncomputable def leastAbove (p : Nat → Prop) (k : Nat) : Nat :=
  if h : ∃ n, k ≤ n ∧ p n then Classical.choose (exists_least (fun n => k ≤ n ∧ p n) _
    (Classical.choose_spec h)) else 0

theorem leastAbove_spec (p : Nat → Prop) (k : Nat) (h : ∃ n, k ≤ n ∧ p n) :
    k ≤ leastAbove p k ∧ p (leastAbove p k) ∧ ∀ n, k ≤ n → p n → leastAbove p k ≤ n := by
  have hs := Classical.choose_spec (exists_least (fun n => k ≤ n ∧ p n) _
    (Classical.choose_spec h))
  have he : leastAbove p k = Classical.choose (exists_least (fun n => k ≤ n ∧ p n) _
      (Classical.choose_spec h)) := by
    unfold leastAbove; exact @dite_pos' _ (Classical.propDecidable _) _ _ _ h
  rw [he]
  refine ⟨hs.1.1, hs.1.2, fun n hn hp => ?_⟩
  exact Classical.byContradiction fun hlt => hs.2 n (by omega) ⟨hn, hp⟩

/-- The deadline of an eventuality over a SERE at position `k`: the end of
the shortest match for `{r}<>-> g`, the first position from which no
derivative can be completed for `!{r}`. -/
noncomputable def dl (w : IWord) (k : Nat) : Nnf → Nat
  | .econcat _ r g => leastAbove (fun k' => NSSat w k (k' + 1) r ∧ Nnf.Sat w k' g) k
  | .nclosure _ r => leastAbove (fun K => ¬ PExt w k K r) k
  | _ => 0

theorem dl_ge (w : IWord) (k : Nat) (f : Nnf) (hm : f.isMarked = true) (hs : Nnf.Sat w k f) :
    k ≤ dl w k f := by
  cases f with
  | econcat m r g =>
      obtain ⟨k', hk', h1, h2⟩ := hs
      exact (leastAbove_spec _ k ⟨k', hk', h1, h2⟩).1
  | nclosure m r =>
      have : ∃ K, k ≤ K ∧ ¬ PExt w k K r :=
        Classical.byContradiction fun hn => hs (Or.inr fun K hK =>
          Classical.byContradiction fun he => hn ⟨K, hK, he⟩)
      exact (leastAbove_spec _ k this).1
  | _ => simp [Nnf.isMarked] at hm

/-! ## Greedy choices -/

/-- `u` may be postponed at position `i`: it holds, and if it is an until,
its right side does not hold now. -/
def PendOK (w : IWord) (i : Nat) (u : Nnf) : Prop :=
  Nnf.Sat w i u ∧ ∀ a b, u = .U a b → ¬ Nnf.Sat w i b

/-- A choice that a satisfied obligation can make greedily at position
`i`, in a state whose marked obligations are `Y0`. -/
def GoodChoice (w : IWord) (i : Nat) (ma : Bool) (Y0 : List Nnf) (ch : Choice) : Prop :=
  (∀ h, h ∈ ch.next → Nnf.Sat w (i + 1) h) ∧ (∀ u, u ∈ ch.pending → PendOK w i u) ∧
  (∀ h, h ∈ ch.next → Clean h) ∧
  (ma = false → ∀ h, h ∈ ch.next → h.isMarked = true →
    ∃ g, g ∈ Y0 ∧ g.isMarked = true ∧ Nnf.Sat w i g ∧ dl w (i + 1) h ≤ dl w i g)

/-- `GoodChoice` depends only on the next state and postponed untils. -/
theorem goodChoice_same (w : IWord) (i : Nat) (ma : Bool) (Y0 : List Nnf) (c d : Choice)
    (hn : d.next = c.next) (hp : d.pending = c.pending) (h : GoodChoice w i ma Y0 c) :
    GoodChoice w i ma Y0 d := by
  unfold GoodChoice
  rw [hn, hp]
  exact h

/-- `GoodChoice` holds of a choice that needs fewer obligations. -/
theorem goodChoice_mono (w : IWord) (i : Nat) (ma : Bool) (Y0 : List Nnf) (c d : Choice)
    (hl : Le c d) (h : GoodChoice w i ma Y0 d) : GoodChoice w i ma Y0 c :=
  ⟨fun x hx => h.1 x (hl.1 x hx), fun u hu => h.2.1 u (hl.2 u hu),
    fun x hx => h.2.2.1 x (hl.1 x hx), fun hma x hx hm => h.2.2.2 hma x (hl.1 x hx) hm⟩

theorem goodChoice_conj (w : IWord) (i : Nat) (ma : Bool) (Y0 : List Nnf) (c1 c2 : Choice)
    (h1 : GoodChoice w i ma Y0 c1) (h2 : GoodChoice w i ma Y0 c2) :
    GoodChoice w i ma Y0 (c1.conj c2) := by
  refine ⟨fun h hh => ?_, fun u hu => ?_, fun h hh => ?_, fun hma h hh hm => ?_⟩
  · rcases List.mem_append.mp hh with hh | hh
    · exact h1.1 h hh
    · exact h2.1 h hh
  · rcases List.mem_append.mp hu with hu | hu
    · exact h1.2.1 u hu
    · exact h2.2.1 u hu
  · rcases List.mem_append.mp hh with hh | hh
    · exact h1.2.2.1 h hh
    · exact h2.2.2.1 h hh
  · rcases List.mem_append.mp hh with hh | hh
    · exact h1.2.2.2 hma h hh hm
    · exact h2.2.2.2 hma h hh hm

theorem goodChoice_unit (w : IWord) (i : Nat) (ma : Bool) (Y0 : List Nnf) (l : Bdd) :
    GoodChoice w i ma Y0 ⟨l, [], []⟩ :=
  ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
   fun _ h => absurd h List.not_mem_nil, fun _ _ h => absurd h List.not_mem_nil⟩

/-- A choice with one unmarked next obligation. -/
theorem goodChoice_one (w : IWord) (i : Nat) (ma : Bool) (Y0 : List Nnf) (l : Bdd) (h : Nnf)
    (hs : Nnf.Sat w (i + 1) h) (hc : Clean h) (hm : h.isMarked = false) :
    GoodChoice w i ma Y0 ⟨l, [h], []⟩ := by
  refine ⟨fun h' hh => ?_, fun _ h => absurd h List.not_mem_nil, fun h' hh => ?_,
    fun _ h' hh hm' => ?_⟩
  · simp only [List.mem_singleton] at hh; subst hh; exact hs
  · simp only [List.mem_singleton] at hh; subst hh; exact hc
  · simp only [List.mem_singleton] at hh; subst hh; rw [hm] at hm'; cases hm'

theorem foldProd_complete {α : Type} (alt : α → List Choice) (v : Nat → Bool) (G : Choice → Prop)
    (hG : ∀ c1 c2, G c1 → G c2 → G (c1.conj c2)) :
    ∀ (xs : List α) (acc : List Choice), (∃ c, c ∈ acc ∧ c.label.eval v = true ∧ G c) →
      (∀ x, x ∈ xs → ∃ a, a ∈ alt x ∧ a.label.eval v = true ∧ G a) →
      ∃ ch, ch ∈ xs.foldl (fun acc x => product acc (alt x)) acc ∧ ch.label.eval v = true ∧ G ch
  | [], _, hacc, _ => hacc
  | y :: xs, acc, ⟨c, hc, hv, hg⟩, hall => by
      rw [List.foldl_cons]
      apply foldProd_complete alt v G hG xs _ _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      obtain ⟨a, ha, hav, hag⟩ := hall y (List.mem_cons_self ..)
      exact ⟨c.conj a, conj_mem_product hc ha hv hav, by rw [conj_eval, hv, hav]; rfl,
        hG c a hg hag⟩

section Complete

variable {w : IWord} {L : NSere → Bool}

/-- `{r}` holds at `i` only through an enabled derivative that accepts the
empty word, or that some word completes and whose closure holds next. -/
theorem closure_choice (i : Nat) (r : NSere) (h : NClosureSat w i r) :
    ∃ x, x ∈ r.pd ∧ x.1.eval (w i) = true ∧
      (x.2.nullable = true ∨ (Live x.2 ∧ NClosureSat w (i + 1) x.2)) := by
  refine Classical.byContradiction fun hn => ?_
  refine nclosure_combine i r (fun x hx hv => ?_) h
  have : ¬ (x.2.nullable = true ∨ (Live x.2 ∧ NClosureSat w (i + 1) x.2)) :=
    fun h' => hn ⟨x, hx, hv, h'⟩
  refine ⟨by simpa using fun h' => this (Or.inl h'), ?_⟩
  by_cases hl : Live x.2
  · exact Or.inr fun hc => this (Or.inr ⟨hl, hc⟩)
  · exact Or.inl hl

/-- An enabled live derivative whose closure holds next makes the closure
hold now. -/
theorem closure_of_step (i : Nat) (r : NSere) (x : Bdd × NSere) (hx : x ∈ r.pd)
    (hv : x.1.eval (w i) = true) (hl : Live x.2) (hc : NClosureSat w (i + 1) x.2) :
    NClosureSat w i r := by
  rcases hc with ⟨k, hk, hm⟩ | he
  · exact Or.inl ⟨k, by omega, pd_sound w r x i (k + 1) hx hv hm⟩
  · refine Or.inr fun K hK => ?_
    by_cases hKi : K = i
    · subst hKi; exact ext_of_live hx hv hl
    · exact ext_step hx hv (he K (by omega))

/-- A satisfied clean formula has a greedy choice. -/
theorem expand_complete (hL : ∀ r, L r = true ↔ Live r) (Y0 : List Nnf) (ma : Bool) :
    ∀ (f : Nnf) (i : Nat), Clean f → (f.isMarked = true → f ∈ Y0) → Nnf.Sat w i f →
      ∃ ch, ch ∈ expand L ma f ∧ ch.label.eval (w i) = true ∧ GoodChoice w i ma Y0 ch := by
  intro f
  induction f with
  | tt => intro i _ _ _; exact ⟨⟨.tt, [], []⟩, by simp [expand], rfl, goodChoice_unit ..⟩
  | ff => intro i _ _ h; exact h.elim
  | lit p b =>
      intro i _ _ h
      exact ⟨⟨Bdd.lit p b, [], []⟩, by simp [expand],
        by simp only [Bdd.eval_lit, beq_iff_eq]; exact h, goodChoice_unit ..⟩
  | and a b iha ihb =>
      intro i hc _ h
      have na := noMark_of_child hc (a := a) (by simp [Nnf.subs, Nnf.self_mem_subs])
        (by simp only [Nnf.size]; omega)
      have nb := noMark_of_child hc (a := b) (by simp [Nnf.subs, Nnf.self_mem_subs])
        (by simp only [Nnf.size]; omega)
      obtain ⟨c1, h1, v1, g1⟩ := iha i (clean_of_noMark na)
        (fun h => by rw [not_marked_of_noMark na] at h; cases h) h.1
      obtain ⟨c2, h2, v2, g2⟩ := ihb i (clean_of_noMark nb)
        (fun h => by rw [not_marked_of_noMark nb] at h; cases h) h.2
      exact ⟨c1.conj c2, conj_mem_product h1 h2 v1 v2, by rw [conj_eval, v1, v2]; rfl,
        goodChoice_conj w i ma Y0 c1 c2 g1 g2⟩
  | or a b iha ihb =>
      intro i hc _ h
      have na := noMark_of_child hc (a := a) (by simp [Nnf.subs, Nnf.self_mem_subs])
        (by simp only [Nnf.size]; omega)
      have nb := noMark_of_child hc (a := b) (by simp [Nnf.subs, Nnf.self_mem_subs])
        (by simp only [Nnf.size]; omega)
      rcases h with h | h
      · obtain ⟨c, hc', hv, hg⟩ := iha i (clean_of_noMark na)
          (fun h => by rw [not_marked_of_noMark na] at h; cases h) h
        obtain ⟨d, hd, hn, hp, hdv⟩ := mem_expand_or_complete L ma a b (w i) c (Or.inl hc') hv
        exact ⟨d, hd, hdv, goodChoice_same w i ma Y0 c d hn hp hg⟩
      · obtain ⟨c, hc', hv, hg⟩ := ihb i (clean_of_noMark nb)
          (fun h => by rw [not_marked_of_noMark nb] at h; cases h) h
        obtain ⟨d, hd, hn, hp, hdv⟩ := mem_expand_or_complete L ma a b (w i) c (Or.inr hc') hv
        exact ⟨d, hd, hdv, goodChoice_same w i ma Y0 c d hn hp hg⟩
  | next a _ =>
      intro i hc _ h
      have na := noMark_of_child hc (a := a) (by simp [Nnf.subs, Nnf.self_mem_subs])
        (by simp only [Nnf.size]; omega)
      exact ⟨⟨.tt, [a], []⟩, by simp [expand], rfl,
        goodChoice_one w i ma Y0 _ a h (clean_of_noMark na) (not_marked_of_noMark na)⟩
  | U a b iha ihb =>
      intro i hc _ h
      have na := noMark_of_child hc (a := a) (by simp [Nnf.subs, Nnf.self_mem_subs])
        (by simp only [Nnf.size]; omega)
      have nb := noMark_of_child hc (a := b) (by simp [Nnf.subs, Nnf.self_mem_subs])
        (by simp only [Nnf.size]; omega)
      by_cases hb : Nnf.Sat w i b
      · obtain ⟨c, hc', hv, hg⟩ := ihb i (clean_of_noMark nb)
          (fun h => by rw [not_marked_of_noMark nb] at h; cases h) hb
        exact ⟨c, (mem_expand_U L ma a b c).mpr (Or.inl hc'), hv, hg⟩
      · obtain ⟨j, hj, hbj, hall⟩ := h
        have hij : i < j := by
          rcases Nat.lt_or_ge i j with h | h
          · exact h
          · have : j = i := by omega
            subst this; exact absurd hbj hb
        have ha : Nnf.Sat w i a := hall i (Nat.le_refl _) hij
        obtain ⟨c, hc', hv, hg⟩ := iha i (clean_of_noMark na)
          (fun h => by rw [not_marked_of_noMark na] at h; cases h) ha
        refine ⟨⟨c.label, .U a b :: c.next, .U a b :: c.pending⟩,
          (mem_expand_U L ma a b _).mpr (Or.inr ⟨c, hc', rfl⟩), hv,
          fun h' hh => ?_, fun u hu => ?_, fun h' hh => ?_, fun hma h' hh hm => ?_⟩
        · rcases List.mem_cons.mp hh with rfl | hh
          · exact ⟨j, by omega, hbj, fun k hk1 hk2 => hall k (by omega) hk2⟩
          · exact hg.1 h' hh
        · rcases List.mem_cons.mp hu with rfl | hu
          · refine ⟨⟨j, hj, hbj, hall⟩, fun a' b' he => ?_⟩
            cases he; exact hb
          · exact hg.2.1 u hu
        · rcases List.mem_cons.mp hh with rfl | hh
          · exact hc
          · exact hg.2.2.1 h' hh
        · rcases List.mem_cons.mp hh with rfl | hh
          · simp [Nnf.isMarked] at hm
          · exact hg.2.2.2 hma h' hh hm
  | R a b iha ihb =>
      intro i hc _ h
      have na := noMark_of_child hc (a := a) (by simp [Nnf.subs, Nnf.self_mem_subs])
        (by simp only [Nnf.size]; omega)
      have nb := noMark_of_child hc (a := b) (by simp [Nnf.subs, Nnf.self_mem_subs])
        (by simp only [Nnf.size]; omega)
      have hbi : Nnf.Sat w i b := by
        rcases h i (Nat.le_refl _) with h | ⟨k, hk1, hk2, _⟩
        · exact h
        · omega
      obtain ⟨c1, h1, v1, g1⟩ := ihb i (clean_of_noMark nb)
        (fun h => by rw [not_marked_of_noMark nb] at h; cases h) hbi
      by_cases ha : Nnf.Sat w i a
      · obtain ⟨c2, h2, v2, g2⟩ := iha i (clean_of_noMark na)
          (fun h => by rw [not_marked_of_noMark na] at h; cases h) ha
        exact ⟨c1.conj c2, conj_mem_product h1 (List.mem_append_left _ h2) v1 v2,
          by rw [conj_eval, v1, v2]; rfl, goodChoice_conj w i ma Y0 c1 c2 g1 g2⟩
      · have hnext : Nnf.Sat w (i + 1) (.R a b) := by
          intro j hj
          rcases h j (by omega) with h' | ⟨k, hk1, hk2, hk⟩
          · exact Or.inl h'
          · have : k ≠ i := fun he => ha (he ▸ hk)
            exact Or.inr ⟨k, by omega, hk2, hk⟩
        have g2 := goodChoice_one w i ma Y0 .tt (.R a b) hnext hc (by simp [Nnf.isMarked])
        exact ⟨c1.conj ⟨.tt, [.R a b], []⟩,
          conj_mem_product h1 (List.mem_append_right _ (List.mem_singleton.mpr rfl)) v1 rfl,
          by rw [conj_eval, v1]; rfl, goodChoice_conj w i ma Y0 _ _ g1 g2⟩
  | econcat m r g ih =>
      intro i hc hY0 h
      have ng := noMark_of_child hc (a := g) (by simp [Nnf.subs, Nnf.self_mem_subs])
        (by simp only [Nnf.size]; omega)
      let P := fun k' => NSSat w i (k' + 1) r ∧ Nnf.Sat w k' g
      obtain ⟨k', hk', hm, hgk⟩ := h
      obtain ⟨hks1, ⟨hks2, hks3⟩, hks4⟩ := leastAbove_spec P i ⟨k', hk', hm, hgk⟩
      let ks := leastAbove P i
      by_cases hki : ks = i
      · rw [show leastAbove P i = i from hki] at hks2 hks3
        obtain ⟨x, hx, hv, hrest⟩ := pd_complete w r i (i + 1) hks2 (by omega)
        have hn : x.2.nullable = true := (nullable_iff w (i + 1) x.2).mpr hrest
        obtain ⟨c, hc', hcv, hcg⟩ := ih i (clean_of_noMark ng)
          (fun h => by rw [not_marked_of_noMark ng] at h; cases h) hks3
        refine ⟨(⟨x.1, [], []⟩ : Choice).conj c, ?_, by rw [conj_eval, hcv]; simpa using hv,
          goodChoice_conj w i ma Y0 _ _ (goodChoice_unit ..) hcg⟩
        simp only [expand, List.mem_flatMap, List.mem_append]
        refine Or.inl ⟨x, hx, ?_⟩
        simp only [hn, ite_true]
        exact conj_mem_product (List.mem_singleton.mpr rfl) hc' hv hcv
      · obtain ⟨x, hx, hv, hrest⟩ := pd_complete w r i (ks + 1) hks2 (by omega)
        have hl : L x.2 = true := (hL x.2).mpr ⟨w, _, _, hrest⟩
        obtain ⟨y, hy, hyl, hyx⟩ :=
          byLabel_complete (ys := r.pd.filter fun x => L x.2) (List.mem_filter.mpr ⟨hx, hl⟩)
        let h' : Nnf := .econcat (m || ma) y.2 g
        have hrest' : NSSat w (i + 1) (ks + 1) y.2 := hyx w _ _ hrest
        have hs' : Nnf.Sat w (i + 1) h' := ⟨ks, by omega, hrest', hks3⟩
        have hcl : Clean h' := by
          intro g' hg' hm'
          simp only [h', Nnf.subs, List.mem_cons] at hg'
          rcases hg' with rfl | hg'
          · rfl
          · rw [ng g' hg'] at hm'; cases hm'
        refine ⟨⟨y.1, [h'], []⟩, ?_, by rw [hyl]; exact hv, fun h'' hh => ?_,
          fun _ h => absurd h List.not_mem_nil, fun h'' hh => ?_, fun hma h'' hh hm'' => ?_⟩
        · simp only [expand, List.mem_append, List.mem_map]
          exact Or.inr ⟨y, hy, rfl⟩
        · simp only [List.mem_singleton] at hh; subst hh; exact hs'
        · simp only [List.mem_singleton] at hh; subst hh; exact hcl
        · simp only [List.mem_singleton] at hh
          subst hh
          have hmt : m = true := by
            simp only [h', Nnf.isMarked, hma, Bool.or_false] at hm''
            cases m <;> simp_all
          subst hmt
          refine ⟨.econcat true r g, hY0 rfl, rfl, ⟨k', hk', hm, hgk⟩, ?_⟩
          show leastAbove _ (i + 1) ≤ leastAbove P i
          exact (leastAbove_spec _ (i + 1) ⟨ks, by omega, hrest', hks3⟩).2.2 ks (by omega)
            ⟨hrest', hks3⟩
  | uconcat r g ih =>
      intro i hc _ h
      have ng := noMark_of_child hc (a := g) (by simp [Nnf.subs, Nnf.self_mem_subs])
        (by simp only [Nnf.size]; omega)
      have hcl : ∀ r', Clean (.uconcat r' g) := by
        intro r' g' hg' hm'
        simp only [Nnf.subs, List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · rfl
        · rw [ng g' hg'] at hm'; cases hm'
      simp only [expand]
      refine foldProd_complete _ (w i) (GoodChoice w i ma Y0) (goodChoice_conj w i ma Y0) r.pd _
        ⟨⟨.tt, [], []⟩, List.mem_singleton.mpr rfl, rfl, goodChoice_unit ..⟩ fun x hx => ?_
      cases hev : x.1.eval (w i)
      · exact ⟨⟨x.1.not, [], []⟩, List.mem_cons_self .., by simp [Bdd.eval_not, hev],
          goodChoice_unit ..⟩
      · have hnext : Nnf.Sat w (i + 1) (.uconcat x.2 g) := fun k hk hm =>
          h k (by omega) (pd_sound w r x i (k + 1) hx hev hm)
        have g1 : GoodChoice w i ma Y0
            ⟨x.1, if L x.2 then [.uconcat x.2 g] else [], []⟩ := by
          split
          · exact goodChoice_one w i ma Y0 _ _ hnext (hcl x.2) rfl
          · exact goodChoice_unit ..
        have hf : ∃ c, c ∈ (if x.2.nullable then expand L ma g else [⟨.tt, [], []⟩]) ∧
            c.label.eval (w i) = true ∧ GoodChoice w i ma Y0 c := by
          split
          · rename_i hn
            have hgi : Nnf.Sat w i g := h i (Nat.le_refl _)
              (pd_sound w r x i (i + 1) hx hev ((nullable_iff w (i + 1) x.2).mp hn))
            exact ih i (clean_of_noMark ng)
              (fun h => by rw [not_marked_of_noMark ng] at h; cases h) hgi
          · exact ⟨_, List.mem_singleton.mpr rfl, rfl, goodChoice_unit ..⟩
        obtain ⟨c, hc', hcv, hcg⟩ := hf
        exact ⟨_, List.mem_cons_of_mem _ (conj_mem_product (List.mem_singleton.mpr rfl) hc'
          hev hcv), by rw [conj_eval, hcv]; simpa using hev, goodChoice_conj w i ma Y0 _ _ g1 hcg⟩
  | closure r =>
      intro i _ _ h
      obtain ⟨x, hx, hv, hn | ⟨hl, hc⟩⟩ := closure_choice i r h
      · refine ⟨⟨x.1, [], []⟩, ?_, hv, goodChoice_unit ..⟩
        simp only [expand, List.mem_append, List.mem_filterMap]
        exact Or.inl ⟨x, hx, by simp [hn]⟩
      · by_cases hn : x.2.nullable = true
        · refine ⟨⟨x.1, [], []⟩, ?_, hv, goodChoice_unit ..⟩
          simp only [expand, List.mem_append, List.mem_filterMap]
          exact Or.inl ⟨x, hx, by simp [hn]⟩
        · have hl' : L x.2 = true := (hL x.2).mpr hl
          obtain ⟨y, hy, hyl, hyx⟩ := byLabel_complete (ys := r.pd.filter
            fun x => !x.2.nullable && L x.2) (List.mem_filter.mpr ⟨hx, by simp [hn, hl']⟩)
          have hc' : NClosureSat w (i + 1) y.2 := by
            rcases hc with ⟨k, hk, hm⟩ | he
            · exact Or.inl ⟨k, hk, hyx w _ _ hm⟩
            · refine Or.inr fun K hK => ?_
              obtain ⟨w', j, hag, hKj, hm⟩ := he K hK
              exact ⟨w', j, hag, hKj, hyx w' _ _ hm⟩
          refine ⟨⟨y.1, [.closure y.2], []⟩, ?_, by rw [hyl]; exact hv,
            goodChoice_one w i ma Y0 _ _ hc' (fun g hg hm => by
              simp only [Nnf.subs, List.mem_singleton] at hg; exact hg) rfl⟩
          simp only [expand, List.mem_append, List.mem_map]
          exact Or.inr ⟨y, hy, rfl⟩
  | nclosure m r =>
      intro i hc hY0 h
      simp only [expand]
      refine foldProd_complete _ (w i) (GoodChoice w i ma Y0) (goodChoice_conj w i ma Y0) r.pd _
        ⟨⟨.tt, [], []⟩, List.mem_singleton.mpr rfl, rfl, goodChoice_unit ..⟩ fun x hx => ?_
      cases hev : x.1.eval (w i)
      · exact ⟨⟨x.1.not, [], []⟩, List.mem_cons_self .., by simp [Bdd.eval_not, hev],
          goodChoice_unit ..⟩
      · have hn : x.2.nullable = false := by
          cases hn : x.2.nullable
          · rfl
          · exact absurd (Or.inl ⟨i, Nat.le_refl _, pd_sound w r x i (i + 1) hx hev
              ((nullable_iff w (i + 1) x.2).mp hn)⟩) h
        by_cases hl : L x.2 = true
        · have hlive := (hL x.2).mp hl
          have hnc : ¬ NClosureSat w (i + 1) x.2 := fun hc' =>
            h (closure_of_step i r x hx hev hlive hc')
          let h' : Nnf := .nclosure (m || ma) x.2
          refine ⟨⟨x.1, [h'], []⟩, List.mem_cons_of_mem _ (by simp [hn, hl, h']), hev,
            fun h'' hh => ?_, fun _ h => absurd h List.not_mem_nil, fun h'' hh => ?_,
            fun hma h'' hh hm'' => ?_⟩
          · simp only [List.mem_singleton] at hh; subst hh; exact hnc
          · simp only [List.mem_singleton] at hh; subst hh
            intro g hg _
            simp only [h', Nnf.subs, List.mem_singleton] at hg; exact hg
          · simp only [List.mem_singleton] at hh
            subst hh
            have hmt : m = true := by
              simp only [h', Nnf.isMarked, hma, Bool.or_false] at hm''
              cases m <;> simp_all
            subst hmt
            refine ⟨.nclosure true r, hY0 rfl, rfl, h, ?_⟩
            have hex : ∃ K, i ≤ K ∧ ¬ PExt w i K r :=
              Classical.byContradiction fun hne => h (Or.inr fun K hK =>
                Classical.byContradiction fun he => hne ⟨K, hK, he⟩)
            obtain ⟨hK1, hK2, _⟩ := leastAbove_spec _ i hex
            let K := leastAbove (fun K => ¬ PExt w i K r) i
            have hKi : i + 1 ≤ K := by
              by_cases he : K = i
              · exact absurd (by
                  rw [show leastAbove (fun K => ¬ PExt w i K r) i = i from he]
                  exact ext_of_live hx hev hlive) hK2
              · omega
            show leastAbove _ (i + 1) ≤ K
            exact (leastAbove_spec _ (i + 1) ⟨K, hKi, fun he => hK2 (ext_step hx hev he)⟩).2.2
              K hKi (fun he => hK2 (ext_step hx hev he))
        · refine ⟨⟨x.1, [], []⟩, List.mem_cons_of_mem _ (by simp [hn, hl]), hev,
            goodChoice_unit ..⟩

end Complete

/-! ## Successors -/

theorem conjuncts_sub (f h : Nnf) (hh : h ∈ conjuncts f) : h ∈ Nnf.subs f := by
  induction f with
  | and a b iha ihb =>
      simp only [conjuncts, List.mem_append] at hh
      rcases hh with hh | hh
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (iha hh))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihb hh))
  | _ =>
      simp only [conjuncts, List.mem_singleton] at hh
      subst hh; exact Nnf.self_mem_subs _

theorem conjunct_clean {f h : Nnf} (hc : Clean f) (hh : h ∈ conjuncts f) :
    Clean h ∧ (h.isMarked = true → h = f) := by
  rcases Nnf.subs_size f h (conjuncts_sub f h hh) with rfl | hlt
  · exact ⟨hc, fun _ => rfl⟩
  · have := noMark_of_child hc (conjuncts_sub f h hh) hlt
    exact ⟨clean_of_noMark this, fun hm => by rw [not_marked_of_noMark this] at hm; cases hm⟩

/-- The combined greedy successor of a satisfied clean state. -/
def SuccGood (w : IWord) (i : Nat) (Y : List Nnf) (c : Choice) : Prop :=
  (∀ h, h ∈ c.next → Nnf.Sat w (i + 1) h ∧ Clean h) ∧ (∀ u, u ∈ c.pending → PendOK w i u) ∧
  (hasMarked Y = true → ∀ h, h ∈ c.next → h.isMarked = true →
    ∃ g, g ∈ Y ∧ g.isMarked = true ∧ Nnf.Sat w i g ∧ dl w (i + 1) h ≤ dl w i g)

/-- A state whose obligations hold and are clean has a good successor. -/
theorem succs_complete (L : NSere → Bool) (hL : ∀ r, L r = true ↔ Live r) (w : IWord) (i : Nat)
    (Y : List Nnf) (hY : ∀ ψ, ψ ∈ Y → Nnf.Sat w i ψ) (hc : ∀ ψ, ψ ∈ Y → Clean ψ) :
    ∃ c, c ∈ succs L Y ∧ c.label.eval (w i) = true ∧ SuccGood w i Y c := by
  let ma := !hasMarked Y
  let tbl := Y.flatMap cands
  obtain ⟨r0, hr0, hv, hg⟩ := succFold_complete tbl L ma (w i) (GoodChoice w i ma Y)
    (goodChoice_conj w i ma Y) (goodChoice_mono w i ma Y) Y _
    ⟨_, List.mem_singleton.mpr rfl, rfl, goodChoice_mono w i ma Y _ ⟨.tt, [], []⟩
      (single_le tbl .tt _) (goodChoice_unit ..)⟩
    (fun ψ hψ => expand_complete hL Y ma ψ i (hc ψ hψ) (fun _ => hψ) (hY ψ hψ))
  let r := r0.toChoice tbl
  have hr' : normChoice r ∈ ((succsRaw L Y).map (IChoice.toChoice tbl)).map normChoice :=
    List.mem_map_of_mem (List.mem_map_of_mem hr0)
  obtain ⟨c, hc', hn, hp, hcv⟩ := merge_complete (w i) _ [] _ (Or.inr hr') hv
  refine ⟨c, by rw [succs_eq, mergeChoices_eq]; exact hc', hcv, fun h hh => ?_, fun u hu => ?_,
    fun hm h hh hmh => ?_⟩
  · rw [hn] at hh
    obtain ⟨f, hf, hhf⟩ := reduceState_sub _ h hh
    exact ⟨sat_conjuncts w (i + 1) f h (hg.1 f hf) hhf, (conjunct_clean (hg.2.2.1 f hf) hhf).1⟩
  · rw [hp] at hu
    exact hg.2.1 u ((mem_canon u _).mp hu)
  · rw [hn] at hh
    obtain ⟨f, hf, hhf⟩ := reduceState_sub _ h hh
    have := (conjunct_clean (hg.2.2.1 f hf) hhf).2 hmh
    subst this
    exact hg.2.2.2 (by simp [ma, hm]) h hf hmh

/-! ## The tableau automaton -/

theorem le_foldl_max' {α : Type} (f : α → Nat) (l : List α) (b : Nat) :
    b ≤ l.foldl (fun acc x => max acc (f x)) b ∧
      ∀ x, x ∈ l → f x ≤ l.foldl (fun acc x => max acc (f x)) b :=
  le_foldl_max f l b

theorem foldl_max_le {α : Type} (f : α → Nat) (B : Nat) :
    ∀ (l : List α) (b : Nat), b ≤ B → (∀ x, x ∈ l → f x ≤ B) →
      l.foldl (fun acc x => max acc (f x)) b ≤ B
  | [], _, hb, _ => hb
  | y :: l, b, hb, hall => by
      rw [List.foldl_cons]
      exact foldl_max_le f B l _ (Nat.max_le.mpr ⟨hb, hall y (List.mem_cons_self ..)⟩)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))

theorem hasMarked_elem {Y : List Nnf} (hc : ∀ g, g ∈ Y → Clean g) (h : hasMarked Y = true) :
    ∃ g, g ∈ Y ∧ g.isMarked = true := by
  obtain ⟨g, hg, hany⟩ := List.any_eq_true.mp h
  obtain ⟨g', hg', hm⟩ := List.any_eq_true.mp hany
  have := hc g hg g' hg' hm
  subst this
  exact ⟨g', hg, hm⟩

/-- Completeness: a word satisfying the formula is accepted by the
tableau. -/
theorem tableau_complete (L : NSere → Bool) (hL : ∀ r, L r = true ↔ Live r) (ψ : Nnf)
    (hψ : NoMark ψ) (w : IWord) (h : Nnf.Sat w 0 ψ) :
    (tableauSAut L ψ (untilsOf ψ) (hasSereEv ψ)).Accepts w := by
  classical
  let Inv : Nat → List Nnf → Prop := fun i Y => (∀ φ, φ ∈ Y → Nnf.Sat w i φ) ∧
    (∀ φ, φ ∈ Y → Clean φ)
  let nxt : Nat → List Nnf → Choice := fun i Y =>
    if hY : Inv i Y then Classical.choose (succs_complete L hL w i Y hY.1 hY.2) else default
  let s : Nat → List Nnf := fun n => Nat.rec (reduceState [ψ]) (fun i Y => (nxt i Y).next) n
  have hs0 : s 0 = reduceState [ψ] := rfl
  have hsS : ∀ i, s (i + 1) = (nxt i (s i)).next := fun _ => rfl
  have hinv : ∀ i, Inv i (s i) := by
    intro i
    induction i with
    | zero =>
        refine ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩
        · rw [hs0] at hφ
          obtain ⟨f, hf, hc⟩ := reduceState_sub _ φ hφ
          simp only [List.mem_singleton] at hf
          subst hf
          exact sat_conjuncts w 0 f φ h hc
        · rw [hs0] at hφ
          obtain ⟨f, hf, hc⟩ := reduceState_sub _ φ hφ
          simp only [List.mem_singleton] at hf
          subst hf
          exact (conjunct_clean (clean_of_noMark hψ) hc).1
    | succ i ih =>
        have hspec := Classical.choose_spec (succs_complete L hL w i (s i) ih.1 ih.2)
        refine ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩
        · rw [hsS] at hφ
          simp only [nxt] at hφ
          rw [dite_pos' ih] at hφ
          exact (hspec.2.2.1 φ hφ).1
        · rw [hsS] at hφ
          simp only [nxt] at hφ
          rw [dite_pos' ih] at hφ
          exact (hspec.2.2.1 φ hφ).2
  have hgood : ∀ i, nxt i (s i) ∈ succs L (s i) ∧ (nxt i (s i)).label.eval (w i) = true ∧
      SuccGood w i (s i) (nxt i (s i)) := by
    intro i
    have hspec := Classical.choose_spec (succs_complete L hL w i (s i) (hinv i).1 (hinv i).2)
    simp only [nxt]
    rw [dite_pos' (hinv i)]
    exact hspec
  let e : Nat → List Nnf × Bdd × List Nat := fun i =>
    ((nxt i (s i)).next, (nxt i (s i)).label, choiceMarks (untilsOf ψ) (hasSereEv ψ) (nxt i (s i)))
  refine ⟨s, e, ⟨hs0, fun i => ⟨List.mem_map.mpr ⟨_, succsFast_eq ▸ (hgood i).1, rfl⟩, (hsS i).symm,
    (hgood i).2.1⟩⟩, ?_⟩
  intro j hj n
  simp only [tableauSAut] at hj
  by_cases hju : j < (untilsOf ψ).length
  · -- an until set
    obtain ⟨u, hu⟩ : ∃ u, (untilsOf ψ)[j]? = some u := ⟨_, List.getElem?_eq_getElem hju⟩
    have hut := ((mem_untilsOf ψ u).mp (List.mem_of_getElem? hu)).2
    by_cases hex : ∃ m, n ≤ m ∧ u ∉ (nxt m (s m)).pending
    · obtain ⟨m, hm, hn⟩ := hex
      exact ⟨m, hm, Or.inl ((mem_choiceMarks _ _ _ _).mpr
        (Or.inl ((mem_marksOf _ _ _).mpr ⟨u, hu, hn⟩)))⟩
    · exfalso
      have hall : ∀ m, n ≤ m → u ∈ (nxt m (s m)).pending := fun m hm =>
        Classical.byContradiction fun hn => hex ⟨m, hm, hn⟩
      cases u with
      | U a b =>
          have hp := (hgood n).2.2.2.1 _ (hall n (Nat.le_refl _))
          obtain ⟨j', hj', hb, _⟩ := hp.1
          have hp' := (hgood j').2.2.2.1 _ (hall j' hj')
          exact hp'.2 a b rfl hb
      | _ => simp [Nnf.isUntil] at hut
  · -- the breakpoint set
    have hbp : hasSereEv ψ = true := by
      cases hb : hasSereEv ψ
      · simp [hb] at hj; omega
      · rfl
    have hjl : j = (untilsOf ψ).length := by
      cases hb : hasSereEv ψ
      · rw [hb] at hbp; cases hbp
      · simp [hb] at hj; omega
    by_cases hex : ∃ m, n ≤ m ∧ hasMarked (s (m + 1)) = false
    · obtain ⟨m, hm, hnm⟩ := hex
      refine ⟨m, hm, Or.inl ((mem_choiceMarks _ _ _ _).mpr (Or.inr ⟨hbp, ?_, hjl⟩))⟩
      rw [← hsS]; exact hnm
    · exfalso
      have hall : ∀ m, n + 1 ≤ m → hasMarked (s m) = true := by
        intro m hm
        exact Classical.byContradiction fun (hn : ¬ hasMarked (s m) = true) =>
          hex ⟨m - 1, by omega, by rw [show m - 1 + 1 = m by omega]; simpa using hn⟩
      -- the largest deadline of a marked obligation
      let B : Nat → Nat := fun m =>
        (s m).foldl (fun acc g => max acc (if g.isMarked = true then dl w m g else 0)) 0
      have hBge : ∀ m, n + 1 ≤ m → m ≤ B m := by
        intro m hm
        obtain ⟨g, hg, hgm⟩ := hasMarked_elem (hinv m).2 (hall m hm)
        have h1 := dl_ge w m g hgm ((hinv m).1 g hg)
        have h2 := (le_foldl_max' (fun g => if g.isMarked = true then dl w m g else 0)
          (s m) 0).2 g hg
        simp only [hgm, ite_true] at h2
        exact Nat.le_trans h1 h2
      have hBle : ∀ m, n + 1 ≤ m → B (m + 1) ≤ B m := by
        intro m hm
        refine foldl_max_le _ (B m) (s (m + 1)) 0 (Nat.zero_le _) fun h hh => ?_
        split
        · rename_i hmh
          rw [hsS] at hh
          obtain ⟨g, hg, hgm, _, hle⟩ := (hgood m).2.2.2.2 (hall m hm) h hh hmh
          have h2 := (le_foldl_max' (fun g => if g.isMarked = true then dl w m g else 0)
            (s m) 0).2 g hg
          simp only [hgm, ite_true] at h2
          exact Nat.le_trans hle h2
        · exact Nat.zero_le _
      have hmono : ∀ d, B (n + 1 + d) ≤ B (n + 1) := by
        intro d
        induction d with
        | zero => exact Nat.le_refl _
        | succ d ih =>
            exact Nat.le_trans (hBle (n + 1 + d) (by omega)) ih
      have := hBge (n + 1 + (B (n + 1) + 1)) (by omega)
      have := hmono (B (n + 1) + 1)
      omega

theorem tableau_correct (L : NSere → Bool) (hL : ∀ r, L r = true ↔ Live r) (ψ : Nnf)
    (hψ : NoMark ψ) (w : IWord) :
    (tableauSAut L ψ (untilsOf ψ) (hasSereEv ψ)).Accepts w ↔ Nnf.Sat w 0 ψ :=
  ⟨tableau_sound L hL ψ w, tableau_complete L hL ψ hψ w⟩

end Ltl2tgba
