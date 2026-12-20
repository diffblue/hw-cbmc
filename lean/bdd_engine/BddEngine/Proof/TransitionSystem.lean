/-
Module: Proofs — transition systems

Lemmas about the notions of `Spec.TransitionSystem`, and the constructions of
infinite paths that the correctness proofs use.
-/

import BddEngine.Spec.TransitionSystem
import BddEngine.Basic.Lemmas

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type}

/-! ### Pre-images -/

/-- The universal pre-image is the dual of the existential one. -/
theorem preAll_eq (R : S → S → Prop) (p : StateSet S) :
    preAll R p = (pre R p.compl).compl := by
  apply StateSet.ext
  intro s
  constructor
  · intro h hex
    obtain ⟨s', hR, hnp⟩ := hex
    exact hnp (h s' hR)
  · intro h s' hR
    exact Classical.byContradiction fun hnp => h ⟨s', hR, hnp⟩

theorem pre_mono (R : S → S → Prop) {p q : StateSet S} (h : p ⊆ q) :
    pre R p ⊆ pre R q := by
  intro s ⟨s', hR, hp⟩
  exact ⟨s', hR, h s' hp⟩

theorem preAll_mono (R : S → S → Prop) {p q : StateSet S} (h : p ⊆ q) :
    preAll R p ⊆ preAll R q :=
  fun _ hs s' hR => h s' (hs s' hR)

theorem pre_union (R : S → S → Prop) (p q : StateSet S) :
    pre R (p ∪ q) = pre R p ∪ pre R q := by
  apply StateSet.ext
  intro s
  constructor
  · intro ⟨s', hR, hpq⟩
    exact hpq.elim (fun hp => Or.inl ⟨s', hR, hp⟩) (fun hq => Or.inr ⟨s', hR, hq⟩)
  · intro h
    exact h.elim
      (fun ⟨s', hR, hp⟩ => ⟨s', hR, Or.inl hp⟩)
      (fun ⟨s', hR, hq⟩ => ⟨s', hR, Or.inr hq⟩)

/-! ### Paths -/

/-- Shift a path by `k`. -/
def shift (π : Nat → S) (k : Nat) : Nat → S := fun n => π (n + k)

theorem isPath_shift {R : S → S → Prop} {π : Nat → S} (h : IsPath R π) (k : Nat) :
    IsPath R (shift π k) := by
  intro n
  have := h (n + k)
  simp only [shift]
  have e : n + 1 + k = n + k + 1 := by omega
  rw [e]
  exact this

@[simp] theorem shift_apply (π : Nat → S) (k n : Nat) : shift π k n = π (n + k) := rfl

/-- Prepend a state to a path. -/
def consPath (s : S) (π : Nat → S) : Nat → S
  | 0 => s
  | n + 1 => π n

@[simp] theorem consPath_zero (s : S) (π : Nat → S) : consPath s π 0 = s := rfl
@[simp] theorem consPath_succ (s : S) (π : Nat → S) (n : Nat) :
    consPath s π (n + 1) = π n := rfl

theorem isPath_consPath {R : S → S → Prop} {s : S} {π : Nat → S}
    (hR : R s (π 0)) (h : IsPath R π) : IsPath R (consPath s π) := by
  intro n
  cases n with
  | zero => exact hR
  | succ m => exact h m

/-- A successor inside `p`, where one exists. -/
noncomputable def nextIn (R : S → S → Prop) (p : StateSet S) (t : S) : S :=
  if h : ∃ t', R t t' ∧ p t' then Classical.choose h else t

theorem nextIn_spec (R : S → S → Prop) (p : StateSet S) {t : S}
    (h : ∃ t', R t t' ∧ p t') : R t (nextIn R p t) ∧ p (nextIn R p t) := by
  rw [nextIn, dite_pos h]
  exact Classical.choose_spec h

/-- Repeated application, used to build infinite paths. -/
def walk (f : S → S) (s : S) : Nat → S
  | 0 => s
  | n + 1 => f (walk f s n)

/-- Any set closed under "has a successor inside the set" carries an infinite
path.  This is the one construction that needs the axiom of choice, and it is
what turns the `EG` fixed point into a path. -/
theorem exists_path_in (R : S → S → Prop) (p : StateSet S) (hclosed : p ⊆ pre R p)
    (s : S) (hs : p s) :
    ∃ π, IsPath R π ∧ π 0 = s ∧ ∀ n, p (π n) := by
  have hmem : ∀ n, p (walk (nextIn R p) s n) := by
    intro n
    induction n with
    | zero => exact hs
    | succ m ih => exact (nextIn_spec R p (hclosed _ ih)).2
  refine ⟨walk (nextIn R p) s, ?_, rfl, hmem⟩
  intro n
  exact (nextIn_spec R p (hclosed _ (hmem n))).1

/-! ### Paths inside a forward-closed set -/

theorem forwardClosed_univ (R : S → S → Prop) : ForwardClosed R StateSet.univ :=
  fun _ _ _ _ => trivial

theorem leftTotalOn_univ {R : S → S → Prop} (hR : LeftTotal R) :
    LeftTotalOn R StateSet.univ :=
  fun s _ => hR s

/-- A path that starts in a forward-closed set stays in it. -/
theorem path_stays {R : S → S → Prop} {Z : StateSet S} (hZ : ForwardClosed R Z)
    {π : Nat → S} (hπ : IsPath R π) (h0 : Z (π 0)) : ∀ n, Z (π n) := by
  intro n
  induction n with
  | zero => exact h0
  | succ m ih => exact hZ _ _ ih (hπ m)

/-- On a forward-closed set on which `R` is left-total, every state starts an
infinite path. -/
theorem exists_path_from_on (R : S → S → Prop) {Z : StateSet S}
    (hZ : ForwardClosed R Z) (hT : LeftTotalOn R Z) {s : S} (hs : Z s) :
    ∃ π, IsPath R π ∧ π 0 = s := by
  have h : Z ⊆ pre R Z := by
    intro t ht
    obtain ⟨t', hRt⟩ := hT t ht
    exact ⟨t', hRt, hZ t t' ht hRt⟩
  obtain ⟨π, hp, h0, _⟩ := exists_path_in R Z h s hs
  exact ⟨π, hp, h0⟩

/-- A successor inside `p` if there is one, some successor if there is one,
and `t` itself otherwise.  Unlike `nextPref` this needs no left-totality;
the last case never arises inside a set on which `R` is left-total. -/
noncomputable def nextPrefOn (R : S → S → Prop) (p : StateSet S) (t : S) : S :=
  if h : ∃ t', R t t' ∧ p t' then Classical.choose h
  else if h' : ∃ t', R t t' then Classical.choose h' else t

theorem R_nextPrefOn (R : S → S → Prop) (p : StateSet S) {t : S}
    (h : ∃ t', R t t') : R t (nextPrefOn R p t) := by
  by_cases hp : ∃ t', R t t' ∧ p t'
  · rw [nextPrefOn, dite_pos hp]
    exact (Classical.choose_spec hp).1
  · rw [nextPrefOn, dite_neg hp, dite_pos h]
    exact Classical.choose_spec h

theorem nextPrefOn_mem (R : S → S → Prop) (p : StateSet S) {t : S}
    (h : ∃ t', R t t' ∧ p t') : p (nextPrefOn R p t) := by
  rw [nextPrefOn, dite_pos h]
  exact (Classical.choose_spec h).2

theorem forwardClosed_reachable (R : S → S → Prop) (I : StateSet S) :
    ForwardClosed R (Reachable R I) :=
  fun _ _ hs hR => Reachable.step hs hR

/-! ### Reachability -/

theorem reachWithin_mono (R : S → S → Prop) (p : StateSet S) (n : Nat) :
    reachWithin R p n ⊆ reachWithin R p (n + 1) := by
  induction n with
  | zero => intro s hs; exact Or.inl hs
  | succ m ih =>
    intro s hs
    rcases hs with hp | hpre
    · exact Or.inl hp
    · exact Or.inr (pre_mono R ih s hpre)

theorem subset_reachWithin (R : S → S → Prop) (T : StateSet S) :
    ∀ n, T ⊆ reachWithin R T n := by
  intro n
  cases n with
  | zero => exact StateSet.subset_refl T
  | succ m => intro s hs; exact Or.inl hs

theorem reachWithin_subset_reach (R : S → S → Prop) (p : StateSet S) (n : Nat) :
    reachWithin R p n ⊆ Reach R p := by
  induction n with
  | zero => intro s hs; exact Reach.base hs
  | succ m ih =>
    intro s hs
    rcases hs with hp | ⟨s', hR, hs'⟩
    · exact Reach.base hp
    · exact Reach.step hR (ih s' hs')

theorem reach_iff_exists_reachWithin (R : S → S → Prop) (p : StateSet S) (s : S) :
    Reach R p s ↔ ∃ n, reachWithin R p n s := by
  constructor
  · intro h
    induction h with
    | base hp => exact ⟨0, hp⟩
    | step hR _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Or.inr ⟨_, hR, hn⟩⟩
  · intro ⟨n, hn⟩
    exact reachWithin_subset_reach R p n s hn

/-- `Reach` and `Reachable` are the two directions of the same relation: some
state of `I` can reach `T` iff some state reachable from `I` is in `T`. -/
theorem exists_init_reach_of_reachable (R : S → S → Prop) (I T : StateSet S) :
    ∀ {z : S}, Reachable R I z → Reach R T z → ∃ i, I i ∧ Reach R T i := by
  intro z hz
  induction hz with
  | init hi => exact fun hT => ⟨_, hi, hT⟩
  | step _ hR ih => exact fun hT => ih (Reach.step hR hT)

theorem exists_reachable_of_init_reach (R : S → S → Prop) (I T : StateSet S)
    {i : S} (hi : Reachable R I i) (h : Reach R T i) :
    ∃ z, Reachable R I z ∧ T z := by
  induction h with
  | base hT => exact ⟨_, hi, hT⟩
  | step hR _ ih => exact ih (Reachable.step hi hR)

/-! ### Images and paths of a given length -/

/-- The reversed relation. -/
def flipR (R : S → S → Prop) : S → S → Prop := fun a b => R b a

/-- The pre-image is the image under the reversed relation. -/
theorem pre_eq_post_flipR (R : S → S → Prop) (p : StateSet S) :
    pre R p = post (flipR R) p :=
  StateSet.ext fun _ => ⟨fun ⟨s', hR, hp⟩ => ⟨s', hp, hR⟩, fun ⟨s', hp, hR⟩ => ⟨s', hR, hp⟩⟩

theorem post_mono (R : S → S → Prop) {p q : StateSet S} (h : p ⊆ q) :
    post R p ⊆ post R q := by
  intro s ⟨s', hp, hR⟩
  exact ⟨s', h s' hp, hR⟩

theorem PathN.zero_eq {R : S → S → Prop} {s t : S} (h : PathN R 0 s t) : s = t := by
  cases h
  rfl

theorem PathN.snoc {R : S → S → Prop} :
    ∀ {n : Nat} {s u t : S}, PathN R n s u → R u t → PathN R (n + 1) s t := by
  intro n s u t h hR
  induction h with
  | refl s => exact PathN.step hR (PathN.refl t)
  | step hR' _ ih => exact PathN.step hR' (ih hR)

theorem PathN.unsnoc {R : S → S → Prop} :
    ∀ {n : Nat} {s t : S}, PathN R (n + 1) s t → ∃ u, PathN R n s u ∧ R u t := by
  intro n
  induction n with
  | zero =>
    intro s t h
    cases h with
    | step hR h' => exact ⟨s, PathN.refl s, by rw [h'.zero_eq] at hR; exact hR⟩
  | succ m ih =>
    intro s t h
    cases h with
    | step hR h' =>
      obtain ⟨u, hu, hut⟩ := ih h'
      exact ⟨u, PathN.step hR hu, hut⟩

theorem PathN.append {R : S → S → Prop} :
    ∀ {m n : Nat} {s u t : S}, PathN R m s u → PathN R n u t → PathN R (m + n) s t := by
  intro m n s u t h₁ h₂
  induction h₁ with
  | refl s => rw [Nat.zero_add]; exact h₂
  | @step k a b c hR _ ih =>
    rw [Nat.add_right_comm]
    exact PathN.step hR (ih h₂)

theorem PathN.split {R : S → S → Prop} :
    ∀ {n : Nat} {s t : S} (m : Nat), m ≤ n → PathN R n s t →
      ∃ u, PathN R m s u ∧ PathN R (n - m) u t := by
  intro n s t m hm h
  induction m generalizing n s with
  | zero => exact ⟨s, PathN.refl s, by rw [Nat.sub_zero]; exact h⟩
  | succ k ih =>
    cases h with
    | refl => exact absurd hm (Nat.not_succ_le_zero k)
    | @step n' _ s' _ hR h' =>
      obtain ⟨u, hu, hut⟩ := ih (Nat.le_of_succ_le_succ hm) h'
      refine ⟨u, PathN.step hR hu, ?_⟩
      rw [Nat.succ_sub_succ]
      exact hut

theorem PathN.flip {R : S → S → Prop} :
    ∀ {n : Nat} {s t : S}, PathN R n s t → PathN (flipR R) n t s := by
  intro n s t h
  induction h with
  | refl s => exact PathN.refl s
  | step hR _ ih => exact PathN.snoc ih hR

theorem PathN.of_flip {R : S → S → Prop} {n : Nat} {s t : S}
    (h : PathN (flipR R) n t s) : PathN R n s t :=
  h.flip

theorem reach_iff_pathN (R : S → S → Prop) (T : StateSet S) (s : S) :
    Reach R T s ↔ ∃ n t, T t ∧ PathN R n s t := by
  constructor
  · intro h
    induction h with
    | base hT => exact ⟨0, _, hT, PathN.refl _⟩
    | step hR _ ih =>
      obtain ⟨n, t, hT, hp⟩ := ih
      exact ⟨n + 1, t, hT, PathN.step hR hp⟩
  · intro ⟨n, t, hT, hp⟩
    induction hp with
    | refl => exact Reach.base hT
    | step hR _ ih => exact Reach.step hR (ih hT)

/-- Some initial state reaches `T` iff there is a path of some length. -/
theorem exists_reach_iff_pathOfLength (R : S → S → Prop) (I T : StateSet S) :
    (∃ s, I s ∧ Reach R T s) ↔ ∃ n, PathOfLength R I T n := by
  constructor
  · intro ⟨s, hI, hr⟩
    obtain ⟨n, t, hT, hp⟩ := (reach_iff_pathN R T s).1 hr
    exact ⟨n, s, t, hI, hT, hp⟩
  · intro ⟨n, s, t, hI, hT, hp⟩
    exact ⟨s, hI, (reach_iff_pathN R T s).2 ⟨n, t, hT, hp⟩⟩

end BddEngine
