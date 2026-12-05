/-
Module: Transition systems, pre-images and paths

`R` is the transition relation that the BDD engine effectively uses; see
`Netlist.lean` for how `R` arises from the netlist's transition conjuncts,
in-state constraints and input variables.
-/

import BddEngine.Fixedpoint

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type}

/-! ### Pre-images -/

/-- Existential pre-image.  This is what `bdd_model_checkert::EX` computes;
see `Netlist.EX_eq_pre`. -/
def pre (R : S → S → Prop) (p : StateSet S) : StateSet S :=
  fun s => ∃ s', R s s' ∧ p s'

/-- Universal pre-image, i.e. `AX`. -/
def preAll (R : S → S → Prop) (p : StateSet S) : StateSet S :=
  fun s => ∀ s', R s s' → p s'

/-- `bdd_model_checkert::AX` is `!EX(!f)`, which is the universal pre-image. -/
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

/-- `R` is left-total, i.e. serial: every state has at least one successor,
so `R` has no dead ends.  The model-checking literature calls such a relation
"total"; nothing here needs `R` to be connex (`∀ s s', R s s' ∨ R s' s`),
right-total or deterministic, hence the more specific name.

Standard CTL semantics assumes seriality; the engine's in-state constraints
(`transition_relation.constraint_conjuncts`, which hold the supported
`always` assumptions) can violate it.  See `Deadends.lean`. -/
def LeftTotal (R : S → S → Prop) : Prop := ∀ s, ∃ s', R s s'

/-- An infinite path. -/
def IsPath (R : S → S → Prop) (π : Nat → S) : Prop := ∀ n, R (π n) (π (n + 1))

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

/-- A successor inside `p` if there is one, an arbitrary successor otherwise.
Needs `R` to be left-total for the fallback. -/
noncomputable def nextPref (R : S → S → Prop) (hR : LeftTotal R) (p : StateSet S)
    (t : S) : S :=
  if h : ∃ t', R t t' ∧ p t' then Classical.choose h else Classical.choose (hR t)

theorem R_nextPref (R : S → S → Prop) (hR : LeftTotal R) (p : StateSet S) (t : S) :
    R t (nextPref R hR p t) := by
  by_cases h : ∃ t', R t t' ∧ p t'
  · rw [nextPref, dite_pos h]
    exact (Classical.choose_spec h).1
  · rw [nextPref, dite_neg h]
    exact Classical.choose_spec (hR t)

theorem nextPref_mem (R : S → S → Prop) (hR : LeftTotal R) (p : StateSet S) {t : S}
    (h : ∃ t', R t t' ∧ p t') : p (nextPref R hR p t) := by
  rw [nextPref, dite_pos h]
  exact (Classical.choose_spec h).2

/-- On a left-total relation every state starts an infinite path. -/
theorem exists_path_from (R : S → S → Prop) (hR : LeftTotal R) (s : S) :
    ∃ π, IsPath R π ∧ π 0 = s := by
  have h : (StateSet.univ : StateSet S) ⊆ pre R StateSet.univ := by
    intro t _
    obtain ⟨t', hRt⟩ := hR t
    exact ⟨t', hRt, trivial⟩
  obtain ⟨π, hp, h0, _⟩ := exists_path_in R StateSet.univ h s trivial
  exact ⟨π, hp, h0⟩

/-! ### Reachability -/

/-- States that can reach `p`, as a least fixed point.  Models what
`bdd_enginet::check_AGp` accumulates in its `states` variable. -/
inductive Reach (R : S → S → Prop) (p : StateSet S) : S → Prop
  | base {s : S} : p s → Reach R p s
  | step {s s' : S} : R s s' → Reach R p s' → Reach R p s

/-- States that can reach `p` in at most `n` steps; `n` is the iteration
counter of `check_AGp`. -/
def reachWithin (R : S → S → Prop) (p : StateSet S) : Nat → StateSet S
  | 0 => p
  | n + 1 => p ∪ pre R (reachWithin R p n)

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

end BddEngine
