/-
Module: Proofs — implication-based formula simplification

`simplify_sat`: the rewriter of `Impl/Simplify.lean` keeps the meaning of
a formula at every position of every word.

`impl_sound`: when the syntactic test `impl f g` succeeds, `f` implies
`g` at every position of every word.  Each rule of the implication table
is a lemma (`imp_next_ev` … `imp_or_right`); the budget plays no part in
the argument, only the soundness of each step of `implStep`.

The rewrites are proved over predicates on positions where that is
simpler: the until rules (`untilP_of_imp` …) are proved once, and the
release rules follow by duality, since `a R b = ¬(¬a U ¬b)` and `neg`
is negation (`sat_neg`).
-/

import Ltl2tgba.Impl.Simplify
import Ltl2tgba.Proof.XPush

namespace Ltl2tgba

attribute [local instance] Classical.propDecidable

namespace Nnf

/-! ## Negation -/

theorem sat_neg : ∀ (f : Nnf) (w : IWord) (i : Nat), Sat w i (neg f) ↔ ¬ Sat w i f := by
  intro f
  induction f with
  | tt => intro w i; simp [neg, Sat]
  | ff => intro w i; simp [neg, Sat]
  | lit p b => intro w i; cases b <;> cases h : w i p <;> simp [neg, Sat, h]
  | and a b iha ihb => intro w i; simp only [neg, Sat, iha, ihb]; rw [Classical.not_and_iff_not_or_not]
  | or a b iha ihb => intro w i; simp only [neg, Sat, iha, ihb, not_or]
  | next a ih => intro w i; exact ih w (i + 1)
  | U a b iha ihb =>
      intro w i
      show Sat w i (.R (neg a) (neg b)) ↔ _
      rw [sat_release, sat_until, not_untilP]
      simp only [iha, ihb]
  | R a b iha ihb =>
      intro w i
      show Sat w i (.U (neg a) (neg b)) ↔ _
      rw [sat_release, sat_until, not_releaseP]
      simp only [iha, ihb]
  | econcat m r f ih =>
      intro w i
      simp only [neg, Sat, ih]
      constructor
      · rintro h ⟨k, hk, hr, hf⟩; exact h k hk hr hf
      · intro h k hk hr hf; exact h ⟨k, hk, hr, hf⟩
  | uconcat r f ih =>
      intro w i
      simp only [neg, Sat, ih]
      constructor
      · rintro ⟨k, hk, hr, hf⟩ h; exact hf (h k hk hr)
      · intro h
        apply Classical.byContradiction
        intro hn
        apply h
        intro k hk hr
        apply Classical.byContradiction
        intro hf
        exact hn ⟨k, hk, hr, hf⟩
  | closure r => intro w i; exact Iff.rfl
  | nclosure m r => intro w i; simp [neg, Sat]

/-! ## Implication -/

/-- `f` implies `g` at every position of every word. -/
def Imp (f g : Nnf) : Prop := ∀ w i, Sat w i f → Sat w i g

/-- A budgeted test that succeeds only when `P` holds. -/
def Sound (x : BTest) (P : Prop) : Prop := ∀ n, (x n).1 = true → P

theorem Sound.mono {x : BTest} {P Q : Prop} (h : Sound x P) (hPQ : P → Q) : Sound x Q :=
  fun n hn => hPQ (h n hn)

theorem sound_orT {x y : BTest} {P : Prop} (hx : Sound x P) (hy : Sound y P) :
    Sound (orT x y) P := by
  intro n h
  simp only [orT] at h
  split at h
  · exact hx n (by assumption)
  · exact hy _ h

theorem sound_andT {x y : BTest} {P Q : Prop} (hx : Sound x P) (hy : Sound y Q) :
    Sound (andT x y) (P ∧ Q) := by
  intro n h
  simp only [andT] at h
  split at h
  · exact ⟨hx n (by assumption), hy _ h⟩
  · rename_i hn; exact absurd h hn

theorem sound_constT (b : Bool) : Sound (constT b) (b = true) := fun _ h => h

theorem sound_false (P : Prop) : Sound (constT false) P := by
  intro n h; simp [constT] at h

/-! ### The rules of the table -/

theorem imp_next_ev {a g : Nnf} (hg : isEv g = true) (h : Imp a g) : Imp (.next a) g :=
  fun w i hi => isEv_sound g hg w i (i + 1) (by omega) (h w (i + 1) hi)

theorem imp_next_next {a b : Nnf} (h : Imp a b) : Imp (.next a) (.next b) :=
  fun w i hi => h w (i + 1) hi

theorem imp_until_ev {a b g : Nnf} (hg : isEv g = true) (h : Imp b g) : Imp (.U a b) g := by
  rintro w i ⟨j, hj, hb, _⟩
  exact isEv_sound g hg w i j hj (h w j hb)

theorem imp_until_until {a b c d : Nnf} (hac : Imp a c) (hbd : Imp b d) :
    Imp (.U a b) (.U c d) := by
  rintro w i ⟨j, hj, hb, ha⟩
  exact ⟨j, hj, hbd w j hb, fun k hk1 hk2 => hac w k (ha k hk1 hk2)⟩

theorem imp_until_release {a b c d : Nnf} (had : Imp a d) (hbc : Imp b c) (hbd : Imp b d) :
    Imp (.U a b) (.R c d) := by
  rintro w i ⟨j, hj, hb, ha⟩ m hm
  by_cases h1 : m < j
  · exact Or.inl (had w m (ha m hm h1))
  · by_cases h2 : m = j
    · subst h2; exact Or.inl (hbd w m hb)
    · exact Or.inr ⟨j, hj, by omega, hbc w j hb⟩

theorem imp_until_left {a b g : Nnf} (ha : Imp a g) (hb : Imp b g) : Imp (.U a b) g := by
  rintro w i ⟨j, hj, hbj, haj⟩
  by_cases h : i < j
  · exact ha w i (haj i (Nat.le_refl _) h)
  · have : j = i := by omega
    subst this; exact hb w j hbj

theorem imp_release_release {a b c d : Nnf} (hac : Imp a c) (hbd : Imp b d) :
    Imp (.R a b) (.R c d) := by
  intro w i h j hj
  rcases h j hj with hb | ⟨k, hk1, hk2, ha⟩
  · exact Or.inl (hbd w j hb)
  · exact Or.inr ⟨k, hk1, hk2, hac w k ha⟩

theorem sat_release_now {w : IWord} {i : Nat} {a b : Nnf} (h : Sat w i (.R a b)) : Sat w i b := by
  rcases h i (Nat.le_refl _) with hb | ⟨k, hk1, hk2, _⟩
  · exact hb
  · omega

theorem imp_release_left {a b g : Nnf} (h : Imp b g) : Imp (.R a b) g :=
  fun w i hi => h w i (sat_release_now hi)

theorem imp_until_right {f c d : Nnf} (h : Imp f d) : Imp f (.U c d) :=
  fun w i hi => ⟨i, Nat.le_refl _, h w i hi, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

theorem imp_release_right {f c d : Nnf} (hc : Imp f c) (hd : Imp f d) : Imp f (.R c d) := by
  intro w i hi j hj
  by_cases h : j = i
  · subst h; exact Or.inl (hd w j hi)
  · exact Or.inr ⟨i, Nat.le_refl _, by omega, hc w i hi⟩

theorem imp_release_un {f c d : Nnf} (hf : isUn f = true) (hd : Imp f d) : Imp f (.R c d) :=
  fun w i hi j hj => Or.inl (hd w j (isUn_sound f hf w i j hj hi))

theorem imp_next_un {f c : Nnf} (hf : isUn f = true) (hc : Imp f c) : Imp f (.next c) :=
  fun w i hi => hc w (i + 1) (isUn_sound f hf w i (i + 1) (by omega) hi)

/-! ### Soundness of the test -/

section
variable {rec : Nnf → Nnf → BTest} (hrec : ∀ a b, Sound (rec a b) (Imp a b))
include hrec

theorem sound_implNextNext (a g : Nnf) : Sound (implNextNext rec a g) (Imp (.next a) g) := by
  cases g <;> simp only [implNextNext] <;> try exact sound_false _
  exact (hrec _ _).mono imp_next_next

theorem sound_implUntilTemp (a b g : Nnf) : Sound (implUntilTemp rec a b g) (Imp (.U a b) g) := by
  cases g <;> simp only [implUntilTemp] <;> try exact sound_false _
  · exact (sound_andT (hrec _ _) (hrec _ _)).mono fun h => imp_until_until h.1 h.2
  · exact (sound_andT (hrec _ _) (sound_andT (hrec _ _) (hrec _ _))).mono
      fun h => imp_until_release h.1 h.2.1 h.2.2

theorem sound_implReleaseRelease (a b g : Nnf) :
    Sound (implReleaseRelease rec a b g) (Imp (.R a b) g) := by
  cases g <;> simp only [implReleaseRelease] <;> try exact sound_false _
  exact (sound_andT (hrec _ _) (hrec _ _)).mono fun h => imp_release_release h.1 h.2

theorem sound_implLeft (f g : Nnf) : Sound (implLeft rec f g) (Imp f g) := by
  cases f <;> simp only [implLeft] <;> try exact sound_false _
  case and a b =>
    exact sound_orT ((hrec a g).mono fun h w i hi => h w i hi.1)
      ((hrec b g).mono fun h w i hi => h w i hi.2)
  case or a b =>
    exact (sound_andT (hrec a g) (hrec b g)).mono fun h w i hi => hi.elim (h.1 w i) (h.2 w i)
  case next a =>
    exact sound_orT ((sound_andT (sound_constT _) (hrec a g)).mono fun h => imp_next_ev h.1 h.2)
      (sound_implNextNext hrec a g)
  case U a b =>
    exact sound_orT ((sound_andT (sound_constT _) (hrec b g)).mono fun h => imp_until_ev h.1 h.2)
      (sound_orT (sound_implUntilTemp hrec a b g)
        ((sound_andT (hrec a g) (hrec b g)).mono fun h => imp_until_left h.1 h.2))
  case R a b =>
    exact sound_orT (sound_implReleaseRelease hrec a b g) ((hrec b g).mono imp_release_left)

theorem sound_implRight (f g : Nnf) : Sound (implRight rec f g) (Imp f g) := by
  cases g <;> simp only [implRight] <;> try exact sound_false _
  case and c d =>
    exact (sound_andT (hrec f c) (hrec f d)).mono fun h w i hi => ⟨h.1 w i hi, h.2 w i hi⟩
  case or c d =>
    exact sound_orT ((hrec f c).mono fun h w i hi => Or.inl (h w i hi))
      ((hrec f d).mono fun h w i hi => Or.inr (h w i hi))
  case next c =>
    exact (sound_andT (sound_constT _) (hrec f c)).mono fun h => imp_next_un h.1 h.2
  case U c d => exact (hrec f d).mono imp_until_right
  case R c d =>
    exact sound_orT ((sound_andT (hrec f c) (hrec f d)).mono fun h => imp_release_right h.1 h.2)
      ((sound_andT (sound_constT _) (hrec f d)).mono fun h => imp_release_un h.1 h.2)

theorem sound_implStep (f g : Nnf) : Sound (implStep rec f g) (Imp f g) :=
  sound_orT (sound_implLeft hrec f g) (sound_implRight hrec f g)

end

theorem implBase_sound {f g : Nnf} (h : implBase f g = some true) : Imp f g := by
  unfold implBase at h
  split at h
  · rename_i he; subst he; exact fun _ _ hi => hi
  · split at h
    · exact fun _ _ hi => hi.elim
    · exact fun _ _ _ => trivial
    · simp at h
    · simp at h

theorem implB_sound : ∀ (n : Nat) (f g : Nnf), (implB n f g).1 = true → Imp f g := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro f g h
    rw [implB.eq_def] at h
    split at h
    · simp at h
    · rename_i n
      split at h
      · rename_i b hb
        simp only at h; subst h; exact implBase_sound hb
      · exact sound_implStep (rec := fun a b m => implB (min m n) a b)
          (fun a b m hm => ih (min m n) (by omega) a b hm) f g n h

theorem impl_sound {f g : Nnf} (h : impl f g = true) : Imp f g := by
  unfold impl at h
  split at h
  · exact implB_sound _ _ _ h
  · simp only [decide_eq_true_eq] at h; subst h; exact fun _ _ hi => hi

/-! ## Lists of conjuncts and disjuncts -/

theorem sat_andLeaves (w : IWord) (i : Nat) :
    ∀ f : Nnf, (∀ x ∈ andLeaves f, Sat w i x) ↔ Sat w i f := by
  intro f
  induction f
  case and a b iha ihb =>
      simp only [andLeaves, List.mem_append, Sat, ← iha, ← ihb]
      constructor
      · intro h; exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
      · rintro ⟨h1, h2⟩ x (hx | hx)
        · exact h1 x hx
        · exact h2 x hx
  all_goals simp [andLeaves]

theorem sat_orLeaves (w : IWord) (i : Nat) :
    ∀ f : Nnf, (∃ x ∈ orLeaves f, Sat w i x) ↔ Sat w i f := by
  intro f
  induction f
  case or a b iha ihb =>
      simp only [orLeaves, List.mem_append, Sat, ← iha, ← ihb]
      constructor
      · rintro ⟨x, hx | hx, h⟩
        · exact Or.inl ⟨x, hx, h⟩
        · exact Or.inr ⟨x, hx, h⟩
      · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
        · exact ⟨x, Or.inl hx, h⟩
        · exact ⟨x, Or.inr hx, h⟩
  all_goals simp [orLeaves]

theorem sat_foldl_mkAnd (w : IWord) (i : Nat) : ∀ (l : List Nnf) (acc : Nnf),
    Sat w i (l.foldl mkAnd acc) ↔ Sat w i acc ∧ ∀ x ∈ l, Sat w i x
  | [], acc => by simp
  | x :: l, acc => by
      rw [List.foldl_cons, sat_foldl_mkAnd w i l, sat_mkAnd]
      simp only [List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem sat_foldl_mkOr (w : IWord) (i : Nat) : ∀ (l : List Nnf) (acc : Nnf),
    Sat w i (l.foldl mkOr acc) ↔ Sat w i acc ∨ ∃ x ∈ l, Sat w i x
  | [], acc => by simp
  | x :: l, acc => by
      rw [List.foldl_cons, sat_foldl_mkOr w i l, sat_mkOr]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem sat_conj (w : IWord) (i : Nat) : ∀ l : List Nnf, Sat w i (conj l) ↔ ∀ x ∈ l, Sat w i x
  | [] => by simp [conj, Sat]
  | a :: l => by rw [conj, sat_foldl_mkAnd]; simp

theorem sat_disj (w : IWord) (i : Nat) : ∀ l : List Nnf, Sat w i (disj l) ↔ ∃ x ∈ l, Sat w i x
  | [] => by simp [disj, Sat]
  | a :: l => by rw [disj, sat_foldl_mkOr]; simp

theorem all_flatMap_andLeaves (w : IWord) (i : Nat) (l : List Nnf) :
    (∀ x ∈ l.flatMap andLeaves, Sat w i x) ↔ ∀ x ∈ l, Sat w i x := by
  simp only [List.mem_flatMap]
  constructor
  · intro h x hx; exact (sat_andLeaves w i x).mp fun y hy => h y ⟨x, hx, hy⟩
  · rintro h y ⟨x, hx, hy⟩; exact (sat_andLeaves w i x).mpr (h x hx) y hy

theorem any_flatMap_orLeaves (w : IWord) (i : Nat) (l : List Nnf) :
    (∃ x ∈ l.flatMap orLeaves, Sat w i x) ↔ ∃ x ∈ l, Sat w i x := by
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨y, ⟨x, hx, hy⟩, h⟩; exact ⟨x, hx, (sat_orLeaves w i x).mp ⟨y, hy, h⟩⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy, h'⟩ := (sat_orLeaves w i x).mpr h
    exact ⟨y, ⟨x, hx, hy⟩, h'⟩

theorem all_filter_split (P : Nnf → Prop) (p : Nnf → Bool) (l : List Nnf) :
    (∀ x ∈ l, P x) ↔ (∀ x ∈ l.filter p, P x) ∧ (∀ x ∈ l.filter (fun x => !p x), P x) := by
  simp only [List.mem_filter, Bool.not_eq_true']
  constructor
  · intro h; exact ⟨fun x hx => h x hx.1, fun x hx => h x hx.1⟩
  · rintro ⟨h1, h2⟩ x hx
    cases hp : p x
    · exact h2 x ⟨hx, hp⟩
    · exact h1 x ⟨hx, hp⟩

theorem any_filter_split (P : Nnf → Prop) (p : Nnf → Bool) (l : List Nnf) :
    (∃ x ∈ l, P x) ↔ (∃ x ∈ l.filter p, P x) ∨ (∃ x ∈ l.filter (fun x => !p x), P x) := by
  simp only [List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨x, hx, h⟩
    cases hp : p x
    · exact Or.inr ⟨x, ⟨hx, hp⟩, h⟩
    · exact Or.inl ⟨x, ⟨hx, hp⟩, h⟩
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, hx.1, h⟩
    · exact ⟨x, hx.1, h⟩

/-! ### Implication among conjuncts and disjuncts -/

theorem addConj_iff (w : IWord) (i : Nat) (kept : List Nnf) (x : Nnf) :
    (∀ y ∈ addConj kept x, Sat w i y) ↔ (∀ y ∈ kept, Sat w i y) ∧ Sat w i x := by
  unfold addConj
  split
  · rename_i h
    obtain ⟨k, hk, hkx⟩ := List.any_eq_true.mp h
    constructor
    · intro hall; exact ⟨hall, impl_sound hkx w i (hall k hk)⟩
    · exact fun h => h.1
  · simp only [List.mem_append, List.mem_filter, List.mem_singleton, Bool.not_eq_true']
    constructor
    · intro hall
      have hx := hall x (Or.inr rfl)
      refine ⟨fun k hk => ?_, hx⟩
      cases hi : impl x k
      · exact hall k (Or.inl ⟨hk, hi⟩)
      · exact impl_sound hi w i hx
    · rintro ⟨hk, hx⟩ y (⟨hy, _⟩ | rfl)
      · exact hk y hy
      · exact hx

theorem addDisj_iff (w : IWord) (i : Nat) (kept : List Nnf) (x : Nnf) :
    (∃ y ∈ addDisj kept x, Sat w i y) ↔ (∃ y ∈ kept, Sat w i y) ∨ Sat w i x := by
  unfold addDisj
  split
  · rename_i h
    obtain ⟨k, hk, hxk⟩ := List.any_eq_true.mp h
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · exact ⟨k, hk, impl_sound hxk w i h⟩
  · simp only [List.mem_append, List.mem_filter, List.mem_singleton, Bool.not_eq_true']
    constructor
    · rintro ⟨y, ⟨hy, _⟩ | rfl, h⟩
      · exact Or.inl ⟨y, hy, h⟩
      · exact Or.inr h
    · rintro (⟨k, hk, h⟩ | h)
      · cases hi : impl k x
        · exact ⟨k, Or.inl ⟨hk, hi⟩, h⟩
        · exact ⟨x, Or.inr rfl, impl_sound hi w i h⟩
      · exact ⟨x, Or.inr rfl, h⟩

theorem foldl_addConj (w : IWord) (i : Nat) : ∀ (l acc : List Nnf),
    (∀ y ∈ l.foldl addConj acc, Sat w i y) ↔ (∀ y ∈ acc, Sat w i y) ∧ ∀ y ∈ l, Sat w i y
  | [], acc => by simp
  | x :: l, acc => by
      rw [List.foldl_cons, foldl_addConj w i l, addConj_iff]
      simp only [List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem foldl_addDisj (w : IWord) (i : Nat) : ∀ (l acc : List Nnf),
    (∃ y ∈ l.foldl addDisj acc, Sat w i y) ↔ (∃ y ∈ acc, Sat w i y) ∨ ∃ y ∈ l, Sat w i y
  | [], acc => by simp
  | x :: l, acc => by
      rw [List.foldl_cons, foldl_addDisj w i l, addDisj_iff]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem implConj_iff (w : IWord) (i : Nat) (l : List Nnf) :
    (∀ y ∈ implConj l, Sat w i y) ↔ ∀ y ∈ l, Sat w i y := by
  unfold implConj
  split
  · split
    · rename_i _ h
      obtain ⟨x, hx, h⟩ := List.any_eq_true.mp h
      obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp h
      simp only [List.mem_singleton, forall_eq, Sat, false_iff]
      intro hall
      exact (sat_neg y w i).mp (impl_sound hxy w i (hall x hx)) (hall y hy)
    · rw [foldl_addConj]; simp
  · exact Iff.rfl

theorem implDisj_iff (w : IWord) (i : Nat) (l : List Nnf) :
    (∃ y ∈ implDisj l, Sat w i y) ↔ ∃ y ∈ l, Sat w i y := by
  unfold implDisj
  split
  · split
    · rename_i _ h
      obtain ⟨x, hx, h⟩ := List.any_eq_true.mp h
      obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp h
      simp only [List.mem_singleton, exists_eq_left, Sat, true_iff]
      by_cases hs : Sat w i x
      · exact ⟨x, hx, hs⟩
      · exact ⟨y, hy, impl_sound hxy w i ((sat_neg x w i).mpr hs)⟩
    · rw [foldl_addDisj]; simp
  · exact Iff.rfl

/-! ## `F`, `G` and grouping -/

theorem sat_F (w : IWord) (i : Nat) (a : Nnf) :
    Sat w i (.U .tt a) ↔ ∃ j, i ≤ j ∧ Sat w j a := by
  constructor
  · rintro ⟨j, hj, h, _⟩; exact ⟨j, hj, h⟩
  · rintro ⟨j, hj, h⟩; exact ⟨j, hj, h, fun _ _ _ => trivial⟩

theorem sat_G (w : IWord) (i : Nat) (a : Nnf) :
    Sat w i (.R .ff a) ↔ ∀ j, i ≤ j → Sat w j a := by
  constructor
  · intro h j hj
    rcases h j hj with h | ⟨_, _, _, h⟩
    · exact h
    · exact h.elim
  · intro h j hj; exact Or.inl (h j hj)

theorem sat_mkF (w : IWord) (i : Nat) (a : Nnf) :
    Sat w i (mkUntil .tt a) ↔ ∃ j, i ≤ j ∧ Sat w j a := by
  rw [sat_mkUntil, sat_F]

theorem sat_mkG (w : IWord) (i : Nat) (a : Nnf) :
    Sat w i (mkRelease .ff a) ↔ ∀ j, i ≤ j → Sat w j a := by
  rw [sat_mkRelease, sat_G]

/-- `F G (a & b) = F G a & F G b`. -/
theorem fg_and {A B : Nat → Prop} (i : Nat) :
    (∃ j, i ≤ j ∧ ∀ k, j ≤ k → A k ∧ B k) ↔
      (∃ j, i ≤ j ∧ ∀ k, j ≤ k → A k) ∧ (∃ j, i ≤ j ∧ ∀ k, j ≤ k → B k) := by
  constructor
  · rintro ⟨j, hj, h⟩; exact ⟨⟨j, hj, fun k hk => (h k hk).1⟩, ⟨j, hj, fun k hk => (h k hk).2⟩⟩
  · rintro ⟨⟨j1, hj1, h1⟩, ⟨j2, hj2, h2⟩⟩
    exact ⟨max j1 j2, by omega, fun k hk => ⟨h1 k (by omega), h2 k (by omega)⟩⟩

/-- `G F (a | b) = G F a | G F b`. -/
theorem gf_or {A B : Nat → Prop} (i : Nat) :
    (∀ j, i ≤ j → ∃ k, j ≤ k ∧ (A k ∨ B k)) ↔
      (∀ j, i ≤ j → ∃ k, j ≤ k ∧ A k) ∨ (∀ j, i ≤ j → ∃ k, j ≤ k ∧ B k) := by
  constructor
  · intro h
    by_cases ha : ∀ j, i ≤ j → ∃ k, j ≤ k ∧ A k
    · exact Or.inl ha
    · right
      obtain ⟨j0, hj0⟩ := Classical.not_forall.mp ha
      have hj0' : i ≤ j0 ∧ ∀ k, j0 ≤ k → ¬ A k := by
        refine ⟨Classical.byContradiction fun hn => hj0 fun h' => absurd h' hn, ?_⟩
        intro k hk hak
        exact hj0 fun _ => ⟨k, hk, hak⟩
      intro j hj
      obtain ⟨k, hk, hab⟩ := h (max j j0) (by omega)
      rcases hab with ha' | hb
      · exact absurd ha' (hj0'.2 k (by omega))
      · exact ⟨k, by omega, hb⟩
  · rintro (h | h) j hj
    · obtain ⟨k, hk, h⟩ := h j hj; exact ⟨k, hk, Or.inl h⟩
    · obtain ⟨k, hk, h⟩ := h j hj; exact ⟨k, hk, Or.inr h⟩

/-- `(a U b) & (c U b) = (a & c) U b`. -/
theorem untilP_and_left {A B C : Nat → Prop} (i : Nat) :
    UntilP A B i ∧ UntilP C B i ↔ UntilP (fun k => A k ∧ C k) B i := by
  constructor
  · rintro ⟨⟨j1, hj1, hb1, ha1⟩, ⟨j2, hj2, hb2, ha2⟩⟩
    by_cases h : j1 ≤ j2
    · exact ⟨j1, hj1, hb1, fun k hk1 hk2 => ⟨ha1 k hk1 hk2, ha2 k hk1 (by omega)⟩⟩
    · exact ⟨j2, hj2, hb2, fun k hk1 hk2 => ⟨ha1 k hk1 (by omega), ha2 k hk1 hk2⟩⟩
  · rintro ⟨j, hj, hb, ha⟩
    exact ⟨⟨j, hj, hb, fun k hk1 hk2 => (ha k hk1 hk2).1⟩, ⟨j, hj, hb, fun k hk1 hk2 => (ha k hk1 hk2).2⟩⟩

/-- `(a U b) | (a U c) = a U (b | c)`. -/
theorem untilP_or_right {A B C : Nat → Prop} (i : Nat) :
    UntilP A B i ∨ UntilP A C i ↔ UntilP A (fun k => B k ∨ C k) i := by
  constructor
  · rintro (⟨j, hj, hb, ha⟩ | ⟨j, hj, hb, ha⟩)
    · exact ⟨j, hj, Or.inl hb, ha⟩
    · exact ⟨j, hj, Or.inr hb, ha⟩
  · rintro ⟨j, hj, hb | hb, ha⟩
    · exact Or.inl ⟨j, hj, hb, ha⟩
    · exact Or.inr ⟨j, hj, hb, ha⟩

/-- `(a R b) & (a R c) = a R (b & c)`. -/
theorem releaseP_and_right {A B C : Nat → Prop} (i : Nat) :
    ReleaseP A B i ∧ ReleaseP A C i ↔ ReleaseP A (fun k => B k ∧ C k) i := by
  constructor
  · rintro ⟨h1, h2⟩ j hj
    rcases h1 j hj with hb | ha
    · rcases h2 j hj with hc | ha
      · exact Or.inl ⟨hb, hc⟩
      · exact Or.inr ha
    · exact Or.inr ha
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rcases h j hj with hb | ha
      · exact Or.inl hb.1
      · exact Or.inr ha
    · rcases h j hj with hb | ha
      · exact Or.inl hb.2
      · exact Or.inr ha

theorem untilP_congr {A B A' B' : Nat → Prop} (hA : ∀ k, A k ↔ A' k) (hB : ∀ k, B k ↔ B' k)
    (i : Nat) : UntilP A B i ↔ UntilP A' B' i := by
  unfold UntilP; simp only [hA, hB]

theorem releaseP_congr {A B A' B' : Nat → Prop} (hA : ∀ k, A k ↔ A' k)
    (hB : ∀ k, B k ↔ B' k) (i : Nat) : ReleaseP A B i ↔ ReleaseP A' B' i := by
  unfold ReleaseP; simp only [hA, hB]

/-- Release as the negation of an until. -/
theorem releaseP_iff_not_untilP (A B : Nat → Prop) (i : Nat) :
    ReleaseP A B i ↔ ¬ UntilP (fun k => ¬ A k) (fun k => ¬ B k) i := by
  rw [not_untilP]; simp only [Classical.not_not]

/-- `(a R b) | (c R b) = (a | c) R b`. -/
theorem releaseP_or_left {A B C : Nat → Prop} (i : Nat) :
    ReleaseP A B i ∨ ReleaseP C B i ↔ ReleaseP (fun k => A k ∨ C k) B i := by
  rw [releaseP_iff_not_untilP, releaseP_iff_not_untilP, releaseP_iff_not_untilP,
    ← Classical.not_and_iff_not_or_not, untilP_and_left]
  exact not_congr (untilP_congr (fun k => by rw [not_or]) (fun _ => Iff.rfl) i)

theorem combAnd_sat {y x z : Nnf} (h : combAnd y x = some z) (w : IWord) (i : Nat) :
    Sat w i z ↔ Sat w i y ∧ Sat w i x := by
  unfold combAnd at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp only [sat_mkG, sat_G, sat_mkAnd]
    constructor
    · intro h; exact ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩
    · rintro ⟨h1, h2⟩ j hj; exact ⟨h1 j hj, h2 j hj⟩
  · simp only [Option.some.injEq] at h; subst h
    simp only [sat_mkF, sat_F, sat_mkG, sat_G, sat_mkAnd]; exact fg_and i
  · simp only [Option.some.injEq] at h; subst h; simp only [sat_mkNext, sat_mkAnd]; exact Iff.rfl
  · split at h
    · rename_i hbd; simp only [Option.some.injEq] at h; subst h; subst hbd
      rw [sat_mkUntil, sat_until, sat_until, sat_until, untilP_and_left]
      exact untilP_congr (fun k => sat_mkAnd w k _ _) (fun _ => Iff.rfl) i
    · simp at h
  · split at h
    · rename_i hac; simp only [Option.some.injEq] at h; subst h; subst hac
      rw [sat_mkRelease, sat_release, sat_release, sat_release, releaseP_and_right]
      exact releaseP_congr (fun _ => Iff.rfl) (fun k => sat_mkAnd w k _ _) i
    · simp at h
  · simp at h

theorem combOr_sat {y x z : Nnf} (h : combOr y x = some z) (w : IWord) (i : Nat) :
    Sat w i z ↔ Sat w i y ∨ Sat w i x := by
  unfold combOr at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp only [sat_mkF, sat_F, sat_mkOr]
    constructor
    · rintro ⟨j, hj, h | h⟩
      · exact Or.inl ⟨j, hj, h⟩
      · exact Or.inr ⟨j, hj, h⟩
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact ⟨j, hj, Or.inl h⟩
      · exact ⟨j, hj, Or.inr h⟩
  · simp only [Option.some.injEq] at h; subst h
    simp only [sat_mkF, sat_F, sat_mkG, sat_G, sat_mkOr]; exact gf_or i
  · simp only [Option.some.injEq] at h; subst h; simp only [sat_mkNext, sat_mkOr]; exact Iff.rfl
  · split at h
    · rename_i hac; simp only [Option.some.injEq] at h; subst h; subst hac
      rw [sat_mkUntil, sat_until, sat_until, sat_until, untilP_or_right]
      exact untilP_congr (fun _ => Iff.rfl) (fun k => sat_mkOr w k _ _) i
    · simp at h
  · split at h
    · rename_i hbd; simp only [Option.some.injEq] at h; subst h; subst hbd
      rw [sat_mkRelease, sat_release, sat_release, sat_release, releaseP_or_left]
      exact releaseP_congr (fun k => sat_mkOr w k _ _) (fun _ => Iff.rfl) i
    · simp at h
  · simp at h

theorem insComb_and (w : IWord) (i : Nat) : ∀ (l : List Nnf) (x : Nnf),
    (∀ y ∈ insComb combAnd l x, Sat w i y) ↔ (∀ y ∈ l, Sat w i y) ∧ Sat w i x
  | [], x => by simp [insComb]
  | y :: l, x => by
      simp only [insComb]
      split
      · rename_i z hz
        simp only [List.mem_cons, forall_eq_or_imp, combAnd_sat hz w i]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
        · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · simp only [List.mem_cons, forall_eq_or_imp, insComb_and w i l x]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

theorem insComb_or (w : IWord) (i : Nat) : ∀ (l : List Nnf) (x : Nnf),
    (∃ y ∈ insComb combOr l x, Sat w i y) ↔ (∃ y ∈ l, Sat w i y) ∨ Sat w i x
  | [], x => by simp [insComb]
  | y :: l, x => by
      simp only [insComb]
      split
      · rename_i z hz
        simp only [List.mem_cons, exists_eq_or_imp, combOr_sat hz w i]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
        · rintro ((h | h) | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
      · simp only [List.mem_cons, exists_eq_or_imp, insComb_or w i l x]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)

theorem foldl_insComb_and (w : IWord) (i : Nat) : ∀ (l acc : List Nnf),
    (∀ y ∈ l.foldl (insComb combAnd) acc, Sat w i y) ↔
      (∀ y ∈ acc, Sat w i y) ∧ ∀ y ∈ l, Sat w i y
  | [], acc => by simp
  | x :: l, acc => by
      rw [List.foldl_cons, foldl_insComb_and w i l, insComb_and]
      simp only [List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem foldl_insComb_or (w : IWord) (i : Nat) : ∀ (l acc : List Nnf),
    (∃ y ∈ l.foldl (insComb combOr) acc, Sat w i y) ↔
      (∃ y ∈ acc, Sat w i y) ∨ ∃ y ∈ l, Sat w i y
  | [], acc => by simp
  | x :: l, acc => by
      rw [List.foldl_cons, foldl_insComb_or w i l, insComb_or]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

/-! ### Suspendable formulas joining `G` and `F` -/

/-- The conjunction of suspendable formulas is suspendable. -/
theorem conj_susp {l : List Nnf} (h : ∀ x ∈ l, isSusp x = true) (w : IWord) (i j : Nat) :
    Sat w i (conj l) ↔ Sat w j (conj l) := by
  rw [sat_conj, sat_conj]
  constructor
  · intro hl x hx; exact (isSusp_sat (h x hx) w i j).mp (hl x hx)
  · intro hl x hx; exact (isSusp_sat (h x hx) w i j).mpr (hl x hx)

theorem unG_some {x h : Nnf} (hx : unG x = some h) : x = .R .ff h := by
  unfold unG at hx; split at hx <;> simp_all

theorem putG_sat {q : Nnf} (hq : ∀ w i j, Sat w i q ↔ Sat w j q) (w : IWord) (i : Nat) :
    ∀ (l l' : List Nnf), putG q l = some l' →
      ((∀ y ∈ l', Sat w i y) ↔ (∀ y ∈ l, Sat w i y) ∧ Sat w i q)
  | [], _, h => by simp [putG] at h
  | x :: l, l', h => by
      simp only [putG] at h
      cases hu : unG x with
      | some a =>
        rw [hu] at h
        simp only [Option.some.injEq] at h; subst h
        rw [unG_some hu]
        simp only [List.mem_cons, forall_eq_or_imp, sat_mkG, sat_G, sat_mkAnd]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨fun j hj => (h1 j hj).1, h2⟩, (h1 i (Nat.le_refl _)).2⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨fun j hj => ⟨h1 j hj, (hq w i j).mp h3⟩, h2⟩
      | none =>
        rw [hu] at h
        obtain ⟨l'', hl'', rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [List.mem_cons, forall_eq_or_imp, putG_sat hq w i l l'' hl'']
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

theorem joinG_sat (w : IWord) (i : Nat) (l : List Nnf) :
    (∀ y ∈ joinG l, Sat w i y) ↔ ∀ y ∈ l, Sat w i y := by
  unfold joinG
  simp only
  split
  · exact Iff.rfl
  · cases hp : putG (conj (l.filter joinsG)) (l.filter fun x => !joinsG x) with
    | none => exact Iff.rfl
    | some l' =>
      simp only [Option.getD_some]
      have hq : ∀ w i j, Sat w i (conj (l.filter joinsG)) ↔ Sat w j (conj (l.filter joinsG)) :=
        conj_susp fun x hx => by
          simp only [List.mem_filter, joinsG, Bool.and_eq_true] at hx; exact hx.2.1
      rw [putG_sat hq w i _ _ hp, sat_conj, all_filter_split (Sat w i) joinsG l]
      exact And.comm

theorem unF_some {x h : Nnf} (hx : unF x = some h) : x = .U .tt h := by
  unfold unF at hx; split at hx <;> simp_all

theorem joinF_sat (w : IWord) (i : Nat) (l : List Nnf) :
    (∃ y ∈ joinF l, Sat w i y) ↔ ∃ y ∈ l, Sat w i y := by
  unfold joinF
  split
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hc
    simp only [List.mem_singleton, exists_eq_left, sat_mkF, sat_disj, List.mem_map]
    constructor
    · rintro ⟨j, hj, _, ⟨x, hx, rfl⟩, hs⟩
      refine ⟨x, hx, ?_⟩
      cases hu : unF x with
      | none =>
          rw [hu] at hs
          rcases hc.2 x hx with h | h
          · simp [hu] at h
          · exact isEv_sound x (by simp only [isSusp, Bool.and_eq_true] at h; exact h.1) w i j hj hs
      | some h =>
          rw [hu] at hs; rw [unF_some hu]; exact ⟨j, hj, hs, fun _ _ _ => trivial⟩
    · rintro ⟨x, hx, hs⟩
      cases hu : unF x with
      | none => exact ⟨i, Nat.le_refl _, _, ⟨x, hx, rfl⟩, by rw [hu]; exact hs⟩
      | some h =>
          rw [unF_some hu] at hs
          obtain ⟨j, hj, hs, _⟩ := hs
          exact ⟨j, hj, _, ⟨x, hx, rfl⟩, by rw [hu]; exact hs⟩
  · exact Iff.rfl

theorem sat_sAnd (w : IWord) (i : Nat) (l : List Nnf) :
    Sat w i (sAnd l) ↔ ∀ y ∈ l, Sat w i y := by
  unfold sAnd
  simp only
  rw [sat_conj, implConj_iff, all_flatMap_andLeaves, joinG_sat, foldl_insComb_and,
    all_flatMap_andLeaves]
  simp

theorem sat_sOr (w : IWord) (i : Nat) (l : List Nnf) :
    Sat w i (sOr l) ↔ ∃ y ∈ l, Sat w i y := by
  unfold sOr
  simp only
  rw [sat_disj, implDisj_iff, any_flatMap_orLeaves, joinF_sat, foldl_insComb_or,
    any_flatMap_orLeaves]
  simp

/-! ## The rules for `F` and `G` -/

/-- `F G (a | u) = F G a | F u` for a universal `u`. -/
theorem fg_or_un {P Q : Nat → Prop} (hQ : ∀ j k, j ≤ k → Q j → Q k) (i : Nat) :
    (∃ j, i ≤ j ∧ ∀ k, j ≤ k → P k ∨ Q k) ↔
      (∃ j, i ≤ j ∧ ∀ k, j ≤ k → P k) ∨ ∃ j, i ≤ j ∧ Q j := by
  constructor
  · rintro ⟨j, hj, h⟩
    by_cases hq : ∃ k, j ≤ k ∧ Q k
    · obtain ⟨k, hk, hq⟩ := hq; exact Or.inr ⟨k, by omega, hq⟩
    · refine Or.inl ⟨j, hj, fun k hk => ?_⟩
      rcases h k hk with hp | hq'
      · exact hp
      · exact absurd ⟨k, hk, hq'⟩ hq
  · rintro (⟨j, hj, h⟩ | ⟨j, hj, hq⟩)
    · exact ⟨j, hj, fun k hk => Or.inl (h k hk)⟩
    · exact ⟨j, hj, fun k hk => Or.inr (hQ j k hk hq)⟩

/-- `G F (a & e) = G F a & G e` for an eventual `e`. -/
theorem gf_and_ev {P E : Nat → Prop} (hE : ∀ j k, j ≤ k → E k → E j) (i : Nat) :
    (∀ j, i ≤ j → ∃ k, j ≤ k ∧ P k ∧ E k) ↔
      (∀ j, i ≤ j → ∃ k, j ≤ k ∧ P k) ∧ ∀ j, i ≤ j → E j := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · obtain ⟨k, hk, hp, _⟩ := h j hj; exact ⟨k, hk, hp⟩
    · obtain ⟨k, hk, _, he⟩ := h j hj; exact hE j k hk he
  · rintro ⟨h1, h2⟩ j hj
    obtain ⟨k, hk, hp⟩ := h1 j hj
    exact ⟨k, hk, hp, h2 k (by omega)⟩

/-- `G F (a & u) = G F a & F u` for a universal `u`. -/
theorem gf_and_un {P U : Nat → Prop} (hU : ∀ j k, j ≤ k → U j → U k) (i : Nat) :
    (∀ j, i ≤ j → ∃ k, j ≤ k ∧ P k ∧ U k) ↔
      (∀ j, i ≤ j → ∃ k, j ≤ k ∧ P k) ∧ ∃ j, i ≤ j ∧ U j := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain ⟨k, hk, hp, _⟩ := h j hj; exact ⟨k, hk, hp⟩
    · obtain ⟨k, hk, _, hu⟩ := h i (Nat.le_refl _); exact ⟨k, hk, hu⟩
  · rintro ⟨h1, ⟨m, hm, hu⟩⟩ j hj
    obtain ⟨k, hk, hp⟩ := h1 (max j m) (by omega)
    exact ⟨k, by omega, hp, hU m k (by omega) hu⟩

/-- `G (a | q) = G a | q` for a suspendable `q`. -/
theorem g_or_susp {P Q : Nat → Prop} (hQ : ∀ j k, Q j ↔ Q k) (i : Nat) :
    (∀ j, i ≤ j → P j ∨ Q j) ↔ (∀ j, i ≤ j → P j) ∨ Q i := by
  constructor
  · intro h
    by_cases hq : Q i
    · exact Or.inr hq
    · refine Or.inl fun j hj => ?_
      rcases h j hj with hp | hq'
      · exact hp
      · exact absurd ((hQ j i).mp hq') hq
  · rintro (h | h) j hj
    · exact Or.inl (h j hj)
    · exact Or.inr ((hQ i j).mp h)

/-- `F G e = G e` for an eventual `e`. -/
theorem fg_ev {E : Nat → Prop} (hE : ∀ j k, j ≤ k → E k → E j) (i : Nat) :
    (∃ j, i ≤ j ∧ ∀ k, j ≤ k → E k) ↔ ∀ j, i ≤ j → E j := by
  constructor
  · rintro ⟨j, hj, h⟩ m hm; exact hE m (max j m) (by omega) (h _ (by omega))
  · intro h; exact ⟨i, Nat.le_refl _, h⟩

/-- `F G` of a conjunction of a list. -/
theorem fg_all {w : IWord} (i : Nat) : ∀ l : List Nnf,
    (∃ j, i ≤ j ∧ ∀ k, j ≤ k → ∀ x ∈ l, Sat w k x) ↔
      ∀ x ∈ l, ∃ j, i ≤ j ∧ ∀ k, j ≤ k → Sat w k x
  | [] => by simp only [List.not_mem_nil, false_implies, implies_true, iff_true]; exact ⟨i, Nat.le_refl _, trivial⟩
  | x :: l => by
      simp only [List.mem_cons, forall_eq_or_imp]
      rw [← fg_all i l, ← fg_and]

/-- `G F` of a disjunction of a list. -/
theorem gf_any {w : IWord} (i : Nat) : ∀ l : List Nnf,
    (∀ j, i ≤ j → ∃ k, j ≤ k ∧ ∃ x ∈ l, Sat w k x) ↔
      ∃ x ∈ l, ∀ j, i ≤ j → ∃ k, j ≤ k ∧ Sat w k x
  | [] => by
      simp only [List.not_mem_nil, false_and, exists_false, and_false, iff_false]
      intro h; obtain ⟨_, _, h⟩ := h i (Nat.le_refl _)
  | x :: l => by
      simp only [List.mem_cons, exists_eq_or_imp]
      rw [← gf_any i l, ← gf_or]

theorem conj_ev {l : List Nnf} (h : ∀ x ∈ l, isEv x = true) (w : IWord) (j k : Nat)
    (hjk : j ≤ k) (hk : Sat w k (conj l)) : Sat w j (conj l) := by
  rw [sat_conj] at hk ⊢
  intro x hx; exact isEv_sound x (h x hx) w j k hjk (hk x hx)

theorem conj_un {l : List Nnf} (h : ∀ x ∈ l, isUn x = true) (w : IWord) (j k : Nat)
    (hjk : j ≤ k) (hj : Sat w j (conj l)) : Sat w k (conj l) := by
  rw [sat_conj] at hj ⊢
  intro x hx; exact isUn_sound x (h x hx) w j k hjk (hj x hx)

theorem disj_un {l : List Nnf} (h : ∀ x ∈ l, isUn x = true) (w : IWord) (j k : Nat)
    (hjk : j ≤ k) (hj : Sat w j (disj l)) : Sat w k (disj l) := by
  rw [sat_disj] at hj ⊢
  obtain ⟨x, hx, hs⟩ := hj; exact ⟨x, hx, isUn_sound x (h x hx) w j k hjk hs⟩

theorem disj_susp {l : List Nnf} (h : ∀ x ∈ l, isSusp x = true) (w : IWord) (j k : Nat) :
    Sat w j (disj l) ↔ Sat w k (disj l) := by
  rw [sat_disj, sat_disj]
  constructor
  · rintro ⟨x, hx, hs⟩; exact ⟨x, hx, (isSusp_sat (h x hx) w j k).mp hs⟩
  · rintro ⟨x, hx, hs⟩; exact ⟨x, hx, (isSusp_sat (h x hx) w j k).mpr hs⟩

/-- A list split by a test, as a conjunction. -/
theorem sat_split_conj (w : IWord) (k : Nat) (p : Nnf → Bool) (f : Nnf) :
    Sat w k f ↔ Sat w k (conj ((andLeaves f).filter fun y => !p y)) ∧
      Sat w k (conj ((andLeaves f).filter p)) := by
  rw [sat_conj, sat_conj, ← sat_andLeaves, all_filter_split (Sat w k) p]
  exact And.comm

/-- A list split by a test, as a disjunction. -/
theorem sat_split_disj (w : IWord) (k : Nat) (p : Nnf → Bool) (f : Nnf) :
    Sat w k f ↔ Sat w k (disj ((orLeaves f).filter fun y => !p y)) ∨
      Sat w k (disj ((orLeaves f).filter p)) := by
  rw [sat_disj, sat_disj, ← sat_orLeaves, any_filter_split (Sat w k) p]
  exact Or.comm

theorem filter_mem {p : Nnf → Bool} {l : List Nnf} {x : Nnf} (hx : x ∈ l.filter p) :
    p x = true := (List.mem_filter.mp hx).2

theorem g_stripX (w : IWord) (x : Nnf) (hx : isEv x = true) : ∀ i : Nat,
    (∀ j, i ≤ j → Sat w j (stripX x)) ↔ ∀ j, i ≤ j → Sat w j x := by
  induction x
  case next a ih =>
    intro i
    have ha : isEv a = true := hx
    refine (ih ha i).trans ⟨fun h j hj => h (j + 1) (by omega), fun h j hj => ?_⟩
    exact isEv_sound a ha w j (j + 1) (by omega) (h j hj)
  all_goals intro i; exact Iff.rfl

theorem f_stripX (w : IWord) (x : Nnf) (hx : isUn x = true) : ∀ i : Nat,
    (∃ j, i ≤ j ∧ Sat w j (stripX x)) ↔ ∃ j, i ≤ j ∧ Sat w j x := by
  induction x
  case next a ih =>
    intro i
    have ha : isUn a = true := hx
    refine (ih ha i).trans ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, isUn_sound a ha w j (j + 1) (by omega) h⟩,
      fun ⟨j, hj, h⟩ => ⟨j + 1, by omega, h⟩⟩
  all_goals intro i; exact Iff.rfl

theorem inF_sat (w : IWord) (i : Nat) (x : Nnf) :
    (∃ y ∈ inF x, ∃ j, i ≤ j ∧ Sat w j y) ↔ ∃ j, i ≤ j ∧ Sat w j x := by
  unfold inF
  split
  · rename_i h
    simp only [List.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨j, hj, hs⟩; exact ⟨j, hj, (sat_F w j h).mpr ⟨j, Nat.le_refl _, hs⟩⟩
    · rintro ⟨j, hj, hs⟩; obtain ⟨m, hm, hs⟩ := (sat_F w j h).mp hs; exact ⟨m, by omega, hs⟩
  · rename_i u
    split
    · rename_i hu
      simp only [List.mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨j, hj, hs⟩; exact ⟨j, hj, isUn_sound u hu w j (j + 1) (by omega) hs⟩
      · rintro ⟨j, hj, hs⟩; exact ⟨j + 1, by omega, hs⟩
    · simp
  · rename_i g
    simp only
    split
    · simp
    · simp only [List.mem_cons, exists_eq_or_imp, sat_mkG]
      have hun : ∀ y ∈ (orLeaves g).filter isUn, isUn y = true := fun y hy => filter_mem hy
      have key := fg_or_un (P := fun k => Sat w k (disj ((orLeaves g).filter fun y => !isUn y)))
        (Q := fun k => Sat w k (disj ((orLeaves g).filter isUn)))
        (fun j k hjk h => disj_un hun w j k hjk h) i
      have hR : (∃ j, i ≤ j ∧ Sat w j (.R .ff g)) ↔ ∃ j, i ≤ j ∧ ∀ k, j ≤ k →
          Sat w k (disj ((orLeaves g).filter fun y => !isUn y)) ∨
            Sat w k (disj ((orLeaves g).filter isUn)) := by
        simp only [sat_G]
        exact exists_congr fun j => and_congr_right fun _ =>
          forall_congr' fun k => imp_congr_right fun _ => sat_split_disj w k isUn g
      rw [hR, key]
      refine or_congr Iff.rfl ?_
      simp only [sat_disj]
      constructor
      · rintro ⟨y, hy, hs⟩
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
        obtain ⟨j, hj, hs⟩ := (f_stripX w u (hun u hu) i).mp hs
        exact ⟨j, hj, u, hu, hs⟩
      · rintro ⟨j, hj, u, hu, hs⟩
        exact ⟨_, List.mem_map.mpr ⟨u, hu, rfl⟩, (f_stripX w u (hun u hu) i).mpr ⟨j, hj, hs⟩⟩
  · simp

theorem inG_sat (w : IWord) (i : Nat) (x : Nnf) :
    (∀ y ∈ inG x, ∀ j, i ≤ j → Sat w j y) ↔ ∀ j, i ≤ j → Sat w j x := by
  unfold inG
  split
  · rename_i h
    simp only [List.mem_singleton, forall_eq]
    constructor
    · intro hs j hj; exact (sat_G w j h).mpr fun k hk => hs k (by omega)
    · intro hs j hj; exact (sat_G w j h).mp (hs j hj) j (Nat.le_refl _)
  · rename_i e
    split
    · rename_i he
      simp only [List.mem_singleton, forall_eq]
      constructor
      · intro hs j hj; exact hs (j + 1) (by omega)
      · intro hs j hj; exact isEv_sound e he w j (j + 1) (by omega) (hs j hj)
    · simp
  · rename_i g
    simp only
    split
    · simp
    · simp only [List.mem_cons, forall_eq_or_imp, sat_mkF]
      have hev : ∀ y ∈ (andLeaves g).filter isEv, isEv y = true := fun y hy => filter_mem hy
      have key := gf_and_ev (P := fun k => Sat w k (conj ((andLeaves g).filter fun y => !isEv y)))
        (E := fun k => Sat w k (conj ((andLeaves g).filter isEv)))
        (fun j k hjk h => conj_ev hev w j k hjk h) i
      have hR : (∀ j, i ≤ j → Sat w j (.U .tt g)) ↔ ∀ j, i ≤ j → ∃ k, j ≤ k ∧
          Sat w k (conj ((andLeaves g).filter fun y => !isEv y)) ∧
            Sat w k (conj ((andLeaves g).filter isEv)) := by
        simp only [sat_F]
        exact forall_congr' fun j => imp_congr_right fun _ =>
          exists_congr fun k => and_congr_right fun _ => sat_split_conj w k isEv g
      rw [hR, key]
      refine and_congr Iff.rfl ?_
      simp only [sat_conj]
      constructor
      · intro h j hj e he
        exact (g_stripX w e (hev e he) i).mp (h _ (List.mem_map.mpr ⟨e, he, rfl⟩)) j hj
      · intro h y hy
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
        exact (g_stripX w e (hev e he) i).mpr fun j hj => h j hj e he
  · simp

theorem fg_next (w : IWord) (a : Nnf) (i : Nat) :
    (∃ j, i ≤ j ∧ ∀ k, j ≤ k → Sat w k a) ↔ ∃ j, i ≤ j ∧ ∀ k, j ≤ k → Sat w k (.next a) := by
  constructor
  · rintro ⟨j, hj, h⟩; exact ⟨j, hj, fun k hk => h (k + 1) (by omega)⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j + 1, by omega, fun k hk => by
      have : Sat w (k - 1 + 1) a := h (k - 1) (by omega)
      rwa [show k - 1 + 1 = k by omega] at this⟩

theorem fg_G (w : IWord) (a : Nnf) (i : Nat) :
    (∃ j, i ≤ j ∧ ∀ k, j ≤ k → Sat w k a) ↔ ∃ j, i ≤ j ∧ ∀ k, j ≤ k → Sat w k (.R .ff a) := by
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨j, hj, fun k hk => (sat_G w k a).mpr fun m hm => h m (by omega)⟩
  · rintro ⟨j, hj, h⟩; exact ⟨j, hj, fun k hk => (sat_G w k a).mp (h k hk) k (Nat.le_refl _)⟩

theorem gf_next (w : IWord) (a : Nnf) (i : Nat) :
    (∀ j, i ≤ j → ∃ k, j ≤ k ∧ Sat w k a) ↔ ∀ j, i ≤ j → ∃ k, j ≤ k ∧ Sat w k (.next a) := by
  constructor
  · intro h j hj
    obtain ⟨k, hk, hs⟩ := h (j + 1) (by omega)
    exact ⟨k - 1, by omega, by show Sat w (k - 1 + 1) a; rwa [show k - 1 + 1 = k by omega]⟩
  · intro h j hj
    obtain ⟨k, hk, hs⟩ := h j hj
    exact ⟨k + 1, by omega, hs⟩

theorem gf_F (w : IWord) (a : Nnf) (i : Nat) :
    (∀ j, i ≤ j → ∃ k, j ≤ k ∧ Sat w k a) ↔ ∀ j, i ≤ j → ∃ k, j ≤ k ∧ Sat w k (.U .tt a) := by
  constructor
  · intro h j hj
    obtain ⟨k, hk, hs⟩ := h j hj
    exact ⟨k, hk, (sat_F w k a).mpr ⟨k, Nat.le_refl _, hs⟩⟩
  · intro h j hj
    obtain ⟨k, hk, hs⟩ := h j hj
    obtain ⟨m, hm, hs⟩ := (sat_F w k a).mp hs
    exact ⟨m, by omega, hs⟩

theorem fg_stripXG (w : IWord) (x : Nnf) : ∀ i : Nat,
    (∃ j, i ≤ j ∧ ∀ k, j ≤ k → Sat w k (stripXG x)) ↔ ∃ j, i ≤ j ∧ ∀ k, j ≤ k → Sat w k x := by
  induction x
  case next a ih => intro i; exact (ih i).trans (fg_next w a i)
  case R a b _ ihb =>
    intro i
    by_cases ha : a = .ff
    · subst ha; simp only [stripXG, ite_true]; exact (ihb i).trans (fg_G w b i)
    · simp only [stripXG, ha, ite_false]
  all_goals intro i; exact Iff.rfl

theorem gf_stripXF (w : IWord) (x : Nnf) : ∀ i : Nat,
    (∀ j, i ≤ j → ∃ k, j ≤ k ∧ Sat w k (stripXF x)) ↔ ∀ j, i ≤ j → ∃ k, j ≤ k ∧ Sat w k x := by
  induction x
  case next a ih => intro i; exact (ih i).trans (gf_next w a i)
  case U a b _ ihb =>
    intro i
    by_cases ha : a = .tt
    · subst ha; simp only [stripXF, ite_true]; exact (ihb i).trans (gf_F w b i)
    · simp only [stripXF, ha, ite_false]
  all_goals intro i; exact Iff.rfl

theorem sat_sF (w : IWord) (i : Nat) (c : Nnf) : Sat w i (sF c) ↔ Sat w i (.U .tt c) := by
  unfold sF
  split
  · rw [sat_mkF, sat_F]
    simp only [sat_disj, List.mem_flatMap]
    constructor
    · rintro ⟨j, hj, y, ⟨x, hx, hy⟩, hs⟩
      obtain ⟨m, hm, hs⟩ := (inF_sat w i x).mp ⟨y, hy, j, hj, hs⟩
      exact ⟨m, hm, (sat_orLeaves w m _).mp ⟨x, hx, hs⟩⟩
    · rintro ⟨j, hj, hs⟩
      obtain ⟨x, hx, hs⟩ := (sat_orLeaves w j _).mpr hs
      obtain ⟨y, hy, m, hm, hs⟩ := (inF_sat w i x).mpr ⟨j, hj, hs⟩
      exact ⟨m, hm, y, ⟨x, hx, hy⟩, hs⟩
  · rename_i g
    simp only
    have hall : (∀ y ∈ (andLeaves g).map stripXG, ∃ j, i ≤ j ∧ ∀ k, j ≤ k → Sat w k y) ↔
        Sat w i (.U .tt (.R .ff g)) := by
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        fg_stripXG, sat_F, sat_G]
      rw [← fg_all]
      exact exists_congr fun j => and_congr_right fun _ =>
        forall_congr' fun k => imp_congr_right fun _ => sat_andLeaves w k g
    have hfg : ∀ l : List Nnf, (∃ j, i ≤ j ∧ Sat w j (mkRelease .ff (conj l))) ↔
        ∀ y ∈ l, ∃ j, i ≤ j ∧ ∀ k, j ≤ k → Sat w k y := by
      intro l; simp only [sat_mkG, sat_conj]; exact fg_all i l
    split
    · rw [sat_mkF, ← hall, hfg]
    · have hev : (∀ j, i ≤ j → Sat w j (conj (((andLeaves g).map stripXG).filter isEv))) ↔
          ∀ y ∈ ((andLeaves g).map stripXG).filter isEv,
            ∃ j, i ≤ j ∧ ∀ k, j ≤ k → Sat w k y := by
        simp only [sat_conj]
        constructor
        · intro h y hy
          exact (fg_ev (fun j k hjk hk => isEv_sound y (filter_mem hy) w j k hjk hk) i).mpr
            fun j hj => h j hj y hy
        · intro h j hj y hy
          exact (fg_ev (fun j k hjk hk => isEv_sound y (filter_mem hy) w j k hjk hk) i).mp
            (h y hy) j hj
      rw [sat_mkAnd, sat_mkF, sat_mkG, ← hall, all_filter_split _ isEv, hfg, hev]
      exact and_comm
  · rw [sat_mkUntil]

theorem sat_sG (w : IWord) (i : Nat) (c : Nnf) : Sat w i (sG c) ↔ Sat w i (.R .ff c) := by
  unfold sG
  split
  · rw [sat_mkG, sat_G]
    simp only [sat_conj, List.mem_flatMap]
    constructor
    · intro h j hj
      refine (sat_andLeaves w j _).mp fun x hx => ?_
      exact (inG_sat w i x).mp (fun y hy m hm => h m hm y ⟨x, hx, hy⟩) j hj
    · rintro h j hj y ⟨x, hx, hy⟩
      exact (inG_sat w i x).mpr (fun m hm => (sat_andLeaves w m _).mpr (h m hm) x hx) y hy j hj
  · rename_i g
    split
    · rename_i a b
      have hmap : (∃ y ∈ (orLeaves (.or a b)).map stripXF, ∀ j, i ≤ j → ∃ k, j ≤ k ∧ Sat w k y) ↔
          ∃ x ∈ orLeaves (.or a b), ∀ j, i ≤ j → ∃ k, j ≤ k ∧ Sat w k x := by
        constructor
        · rintro ⟨y, hy, h⟩
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact ⟨x, hx, (gf_stripXF w x i).mp h⟩
        · rintro ⟨x, hx, h⟩
          exact ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, (gf_stripXF w x i).mpr h⟩
      rw [sat_mkG, sat_G]
      simp only [sat_mkF, sat_sOr]
      rw [gf_any, hmap, ← gf_any]
      exact forall_congr' fun j => imp_congr_right fun _ => ((sat_F w j _).trans
        (exists_congr fun k => and_congr_right fun _ => (sat_orLeaves w k _).symm)).symm
    · simp only
      split
      · rw [sat_mkG, sat_G]
        have hev : ∀ y ∈ (andLeaves g).filter isEv, isEv y = true := fun y hy => filter_mem hy
        simp only [sat_mkAnd, sat_mkF]
        have hR : (∀ j, i ≤ j → Sat w j (.U .tt g)) ↔ ∀ j, i ≤ j → ∃ k, j ≤ k ∧
            Sat w k (conj ((andLeaves g).filter fun y => !isEv y)) ∧
              Sat w k (conj ((andLeaves g).filter isEv)) :=
          forall_congr' fun j => imp_congr_right fun _ => (sat_F w j _).trans
            (exists_congr fun k => and_congr_right fun _ => sat_split_conj w k isEv g)
        rw [hR, gf_and_ev (fun j k hjk h => conj_ev hev w j k hjk h) i]
        constructor
        · intro h; exact ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩
        · rintro ⟨h1, h2⟩ j hj; exact ⟨h1 j hj, h2 j hj⟩
      split
      · rw [sat_mkRelease]
      · have hun : ∀ y ∈ (andLeaves g).filter isUn, isUn y = true := fun y hy => filter_mem hy
        rw [sat_mkAnd, sat_mkG, sat_G, sat_mkF]
        simp only [sat_mkF]
        rw [← gf_and_un (fun j k hjk h => conj_un hun w j k hjk h) i]
        exact forall_congr' fun j => imp_congr_right fun _ => ((sat_F w j _).trans
          (exists_congr fun k => and_congr_right fun _ => sat_split_conj w k isUn g)).symm
  · rw [sat_mkRelease]

/-! ## The until and release rules -/

section
variable {A B C D : Nat → Prop}

theorem untilP_now (hB : B i) : UntilP A B i :=
  ⟨i, Nat.le_refl _, hB, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

/-- `a U b = b` when `a ⇒ b`. -/
theorem untilP_of_imp (h : ∀ k, A k → B k) (i : Nat) : UntilP A B i ↔ B i := by
  constructor
  · rintro ⟨j, hj, hb, ha⟩
    by_cases hij : i < j
    · exact h i (ha i (Nat.le_refl _) hij)
    · have : j = i := by omega
      subst this; exact hb
  · exact untilP_now

/-- `a U b = F b` when `¬a ⇒ b`. -/
theorem untilP_of_not_imp (h : ∀ k, ¬ A k → B k) (i : Nat) :
    UntilP A B i ↔ ∃ j, i ≤ j ∧ B j := by
  constructor
  · rintro ⟨j, hj, hb, _⟩; exact ⟨j, hj, hb⟩
  · rintro ⟨j, hj, hb⟩
    obtain ⟨m, ⟨him, hbm⟩, hleast⟩ := exists_least (fun m => i ≤ m ∧ B m) j ⟨hj, hb⟩
    refine ⟨m, him, hbm, fun k hk1 hk2 => Classical.byContradiction fun hna => ?_⟩
    exact hleast k hk2 ⟨hk1, h k hna⟩

/-- `a U b = F b` when `a` is eventual and `b ⇒ a`. -/
theorem untilP_of_ev (hA : ∀ j k, j ≤ k → A k → A j) (h : ∀ k, B k → A k) (i : Nat) :
    UntilP A B i ↔ ∃ j, i ≤ j ∧ B j := by
  constructor
  · rintro ⟨j, hj, hb, _⟩; exact ⟨j, hj, hb⟩
  · rintro ⟨j, hj, hb⟩
    exact ⟨j, hj, hb, fun k _ hk2 => hA k j (by omega) (h j hb)⟩

/-- `a U (c U d) = c U d` when `a ⇒ c`. -/
theorem untilP_until_right_of_imp (h : ∀ k, A k → C k) (i : Nat) :
    UntilP A (UntilP C D) i ↔ UntilP C D i := by
  constructor
  · rintro ⟨j, hj, ⟨m, hm, hd, hc⟩, ha⟩
    refine ⟨m, by omega, hd, fun k hk1 hk2 => ?_⟩
    by_cases hkj : k < j
    · exact h k (ha k hk1 hkj)
    · exact hc k (by omega) hk2
  · exact untilP_now

/-- `a U (c U d) = a U d` when `c ⇒ a`. -/
theorem untilP_until_right_of_imp' (h : ∀ k, C k → A k) (i : Nat) :
    UntilP A (UntilP C D) i ↔ UntilP A D i := by
  constructor
  · rintro ⟨j, hj, ⟨m, hm, hd, hc⟩, ha⟩
    refine ⟨m, by omega, hd, fun k hk1 hk2 => ?_⟩
    by_cases hkj : k < j
    · exact ha k hk1 hkj
    · exact h k (hc k (by omega) hk2)
  · rintro ⟨j, hj, hd, ha⟩
    exact ⟨j, hj, untilP_now hd, ha⟩

/-- `(c U d) U b = d U b` when `c ⇒ b`. -/
theorem untilP_until_left_of_imp (h : ∀ k, C k → B k) (i : Nat) :
    UntilP (UntilP C D) B i ↔ UntilP D B i := by
  constructor
  · rintro ⟨j, hj, hb, ha⟩
    obtain ⟨m, ⟨him, hbm⟩, hleast⟩ := exists_least (fun m => i ≤ m ∧ B m) j ⟨hj, hb⟩
    have hmj : m ≤ j := Classical.byContradiction fun hn => hleast j (by omega) ⟨hj, hb⟩
    refine ⟨m, him, hbm, fun k hk1 hk2 => ?_⟩
    obtain ⟨n, hn, hd, hc⟩ := ha k hk1 (by omega)
    by_cases hkn : k < n
    · exact absurd ⟨hk1, h k (hc k (Nat.le_refl _) hkn)⟩ (hleast k hk2)
    · have : n = k := by omega
      subst this; exact hd
  · rintro ⟨j, hj, hb, hd⟩
    exact ⟨j, hj, hb, fun k hk1 hk2 => untilP_now (hd k hk1 hk2)⟩

/-- `(c U d) U b = (c U d) | b` when `d ⇒ b`. -/
theorem untilP_until_left_of_imp' (h : ∀ k, D k → B k) (i : Nat) :
    UntilP (UntilP C D) B i ↔ UntilP C D i ∨ B i := by
  constructor
  · rintro ⟨j, hj, hb, ha⟩
    by_cases hij : i < j
    · exact Or.inl (ha i (Nat.le_refl _) hij)
    · have : j = i := by omega
      subst this; exact Or.inr hb
  · rintro (⟨m, hm, hd, hc⟩ | hb)
    · exact ⟨m, hm, h m hd, fun k hk1 hk2 =>
        ⟨m, by omega, hd, fun n hn1 hn2 => hc n (by omega) hn2⟩⟩
    · exact untilP_now hb

/-- `(c U d) U b = (c | d) U b` when `b ⇒ d`. -/
theorem untilP_until_left_of_imp'' (h : ∀ k, B k → D k) (i : Nat) :
    UntilP (UntilP C D) B i ↔ UntilP (fun k => C k ∨ D k) B i := by
  constructor
  · rintro ⟨j, hj, hb, ha⟩
    refine ⟨j, hj, hb, fun k hk1 hk2 => ?_⟩
    obtain ⟨n, hn, hd, hc⟩ := ha k hk1 hk2
    by_cases hkn : k < n
    · exact Or.inl (hc k (Nat.le_refl _) hkn)
    · have : n = k := by omega
      subst this; exact Or.inr hd
  · rintro ⟨j, hj, hb, hcd⟩
    refine ⟨j, hj, hb, fun k hk1 hk2 => ?_⟩
    obtain ⟨m, ⟨hkm, hdm⟩, hleast⟩ := exists_least (fun m => k ≤ m ∧ D m) j ⟨by omega, h j hb⟩
    have hmj : m ≤ j := Classical.byContradiction fun hn => hleast j (by omega) ⟨by omega, h j hb⟩
    refine ⟨m, hkm, hdm, fun n hn1 hn2 => ?_⟩
    rcases hcd n (by omega) (by omega) with hc | hd
    · exact hc
    · exact absurd ⟨hn1, hd⟩ (hleast n hn2)

/-- Release as the negation of an until of negations. -/
theorem releaseP_dual {A' B' : Nat → Prop} (hA : ∀ k, A' k ↔ ¬ A k) (hB : ∀ k, B' k ↔ ¬ B k)
    (i : Nat) : ReleaseP A B i ↔ ¬ UntilP A' B' i := by
  rw [releaseP_iff_not_untilP]
  exact not_congr (untilP_congr (fun k => (hA k).symm) (fun k => (hB k).symm) i)

/-- `a R b = b` when `b ⇒ a`. -/
theorem releaseP_of_imp (h : ∀ k, B k → A k) (i : Nat) : ReleaseP A B i ↔ B i := by
  rw [releaseP_dual (A' := fun k => ¬ A k) (B' := fun k => ¬ B k) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl), untilP_of_imp (fun k hna hb => hna (h k hb))]
  exact Classical.not_not

/-- `a R b = G b` when `b ⇒ ¬a`. -/
theorem releaseP_of_imp_not (h : ∀ k, B k → ¬ A k) (i : Nat) :
    ReleaseP A B i ↔ ∀ j, i ≤ j → B j := by
  rw [releaseP_dual (A' := fun k => ¬ A k) (B' := fun k => ¬ B k) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl), untilP_of_not_imp (fun k hnn hb => hnn (h k hb))]
  constructor
  · intro hn j hj; exact Classical.byContradiction fun hb => hn ⟨j, hj, hb⟩
  · rintro h ⟨j, hj, hb⟩; exact hb (h j hj)

/-- `a R b = G b` when `a` is universal and `a ⇒ b`. -/
theorem releaseP_of_un (hA : ∀ j k, j ≤ k → A j → A k) (h : ∀ k, A k → B k) (i : Nat) :
    ReleaseP A B i ↔ ∀ j, i ≤ j → B j := by
  rw [releaseP_dual (A' := fun k => ¬ A k) (B' := fun k => ¬ B k) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl), untilP_of_ev (fun j k hjk hnk haj => hnk (hA j k hjk haj))
      (fun k hnb ha => hnb (h k ha))]
  constructor
  · intro hn j hj; exact Classical.byContradiction fun hb => hn ⟨j, hj, hb⟩
  · rintro h ⟨j, hj, hb⟩; exact hb (h j hj)

/-- `a R (c R d) = c R d` when `c ⇒ a`. -/
theorem releaseP_release_right_of_imp (h : ∀ k, C k → A k) (i : Nat) :
    ReleaseP A (fun k => ReleaseP C D k) i ↔ ReleaseP C D i := by
  rw [releaseP_dual (A' := fun k => ¬ A k) (B' := fun k => UntilP (fun k => ¬ C k)
    (fun k => ¬ D k) k) (fun _ => Iff.rfl) (fun k => (not_releaseP C D k).symm),
    untilP_until_right_of_imp (fun k hna hc => hna (h k hc)), releaseP_iff_not_untilP]

/-- `a R (c R d) = a R d` when `a ⇒ c`. -/
theorem releaseP_release_right_of_imp' (h : ∀ k, A k → C k) (i : Nat) :
    ReleaseP A (fun k => ReleaseP C D k) i ↔ ReleaseP A D i := by
  rw [releaseP_dual (A' := fun k => ¬ A k) (B' := fun k => UntilP (fun k => ¬ C k)
    (fun k => ¬ D k) k) (fun _ => Iff.rfl) (fun k => (not_releaseP C D k).symm),
    untilP_until_right_of_imp' (fun k hnc ha => hnc (h k ha)), releaseP_iff_not_untilP]

/-- `(c R d) R b = d R b` when `b ⇒ c`. -/
theorem releaseP_release_left_of_imp (h : ∀ k, B k → C k) (i : Nat) :
    ReleaseP (fun k => ReleaseP C D k) B i ↔ ReleaseP D B i := by
  rw [releaseP_dual (A' := fun k => UntilP (fun k => ¬ C k) (fun k => ¬ D k) k)
    (B' := fun k => ¬ B k) (fun k => (not_releaseP C D k).symm) (fun _ => Iff.rfl),
    untilP_until_left_of_imp (fun k hnc hb => hnc (h k hb)), releaseP_iff_not_untilP]

/-- `(c R d) R b = (c & d) R b` when `d ⇒ b`. -/
theorem releaseP_release_left_of_imp' (h : ∀ k, D k → B k) (i : Nat) :
    ReleaseP (fun k => ReleaseP C D k) B i ↔ ReleaseP (fun k => C k ∧ D k) B i := by
  rw [releaseP_dual (A' := fun k => UntilP (fun k => ¬ C k) (fun k => ¬ D k) k)
    (B' := fun k => ¬ B k) (fun k => (not_releaseP C D k).symm) (fun _ => Iff.rfl),
    untilP_until_left_of_imp'' (fun k hnb hd => hnb (h k hd)),
    releaseP_dual (A' := fun k => ¬ C k ∨ ¬ D k) (B' := fun k => ¬ B k)
      (fun k => (Classical.not_and_iff_not_or_not).symm) (fun _ => Iff.rfl)]

end

theorem sat_sUntil (w : IWord) (i : Nat) (a b : Nnf) :
    Sat w i (sUntil a b) ↔ Sat w i (.U a b) := by
  unfold sUntil
  split
  · rename_i h; subst h; exact sat_sF w i b
  split
  · rename_i h
    exact (untilP_of_imp (fun k => impl_sound h w k) i).symm
  split
  · rename_i h
    rw [sat_mkF, sat_until]
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · exact (untilP_of_not_imp (fun k hk => impl_sound h w k ((sat_neg a w k).mpr hk)) i).symm
    · simp only [Bool.and_eq_true] at h
      exact (untilP_of_ev (fun j k hjk => isEv_sound a h.1 w j k hjk)
        (fun k => impl_sound h.2 w k) i).symm
  split
  · rename_i c d
    split
    · rename_i h
      exact (untilP_until_right_of_imp (fun k => impl_sound h w k) i).symm
    split
    · rename_i h
      rw [sat_mkUntil]
      exact (untilP_until_right_of_imp' (fun k => impl_sound h w k) i).symm
    · exact sat_mkUntil w i _ _
  · rename_i c d _
    split
    · rename_i h
      rw [sat_mkUntil]
      exact (untilP_until_left_of_imp (fun k => impl_sound h w k) i).symm
    split
    · rename_i h
      rw [sat_mkOr]
      exact (untilP_until_left_of_imp' (fun k => impl_sound h w k) i).symm
    · exact sat_mkUntil w i _ _
  · exact sat_mkUntil w i _ _

theorem sat_sRelease (w : IWord) (i : Nat) (a b : Nnf) :
    Sat w i (sRelease a b) ↔ Sat w i (.R a b) := by
  unfold sRelease
  split
  · rename_i h; subst h; exact sat_sG w i b
  split
  · rename_i h
    exact (releaseP_of_imp (fun k => impl_sound h w k) i).symm
  split
  · rename_i h
    rw [sat_mkG, sat_release]
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · exact (releaseP_of_imp_not (fun k hk => (sat_neg a w k).mp (impl_sound h w k hk)) i).symm
    · simp only [Bool.and_eq_true] at h
      exact (releaseP_of_un (fun j k hjk => isUn_sound a h.1 w j k hjk)
        (fun k => impl_sound h.2 w k) i).symm
  split
  · rename_i c d
    split
    · rename_i h
      exact (releaseP_release_right_of_imp (fun k => impl_sound h w k) i).symm
    split
    · rename_i h
      rw [sat_mkRelease]
      exact (releaseP_release_right_of_imp' (fun k => impl_sound h w k) i).symm
    · exact sat_mkRelease w i _ _
  · rename_i c d _
    split
    · rename_i h
      rw [sat_mkRelease]
      exact (releaseP_release_left_of_imp (fun k => impl_sound h w k) i).symm
    split
    · rename_i h
      rw [sat_mkRelease, sat_release]
      refine (releaseP_congr (fun k => sat_mkAnd w k _ _) (fun _ => Iff.rfl) i).trans ?_
      exact (releaseP_release_left_of_imp' (fun k => impl_sound h w k) i).symm
    · exact sat_mkRelease w i _ _
  · exact sat_mkRelease w i _ _

/-! ## The rewriter -/

theorem sat_simpRec : ∀ (n : Nat) (f : Nnf) (w : IWord) (i : Nat),
    Sat w i (simpRec n f) ↔ Sat w i f := by
  intro n
  induction n with
  | zero => intro f w i; exact Iff.rfl
  | succ n ih =>
    intro f w i
    cases f with
    | and a b =>
        simp only [simpRec]
        rw [sat_sAnd, ← sat_andLeaves w i (.and a b)]
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ih]
    | or a b =>
        simp only [simpRec]
        rw [sat_sOr, ← sat_orLeaves w i (.or a b)]
        simp only [List.mem_map]
        constructor
        · rintro ⟨y, ⟨x, hx, rfl⟩, h⟩; exact ⟨x, hx, (ih x w i).mp h⟩
        · rintro ⟨x, hx, h⟩; exact ⟨_, ⟨x, hx, rfl⟩, (ih x w i).mpr h⟩
    | next a => simp only [simpRec]; rw [sat_mkNext, ih]; exact Iff.rfl
    | U a b =>
        simp only [simpRec]; rw [sat_sUntil, sat_until, sat_until]
        exact untilP_congr (fun k => ih a w k) (fun k => ih b w k) i
    | R a b =>
        simp only [simpRec]; rw [sat_sRelease, sat_release, sat_release]
        exact releaseP_congr (fun k => ih a w k) (fun k => ih b w k) i
    | econcat m r f => simp only [simpRec, Sat, ih]
    | uconcat r f => simp only [simpRec, Sat, ih]
    | tt | ff | lit _ _ | closure _ | nclosure _ _ => simp only [simpRec]

theorem sat_simpIter : ∀ (n : Nat) (f : Nnf) (w : IWord) (i : Nat),
    Sat w i (simpIter n f) ↔ Sat w i f
  | 0, _, _, _ => Iff.rfl
  | n + 1, f, w, i => by
      simp only [simpIter]
      split
      · exact Iff.rfl
      · exact (sat_simpIter n _ w i).trans (sat_simpRec _ f w i)

end Nnf

/-- The simplifier keeps the meaning. -/
theorem simplify_sat (f : Nnf) (w : IWord) (i : Nat) :
    Nnf.Sat w i (simplify f) ↔ Nnf.Sat w i f := by
  unfold simplify
  simp only
  split
  · exact Iff.rfl
  · exact Nnf.sat_simpIter _ f w i

end Ltl2tgba
