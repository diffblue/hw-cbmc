/-
Module: State sets

Sets of states, used to model the BDDs that the BDD engine manipulates.
-/

namespace BddEngine

/-- A set of states, represented by its characteristic predicate.

This models a `hw_bddt` as used by `bdd_enginet`/`bdd_model_checkert`: the
engine manipulates reduced, ordered BDDs, and we reason about the sets of
valuations they denote.  Modelling assumption (M1 in README.md): the BDD
package `hw_bdd` is canonical, hence two BDDs have the same edge
(`image.e == x.e`) exactly when they denote the same set, and `is_false()`
holds exactly for the empty set.  This is why plain equality of `StateSet` is
the right model of the engine's equality test. -/
abbrev StateSet (S : Type) := S → Prop

namespace StateSet

variable {S : Type}

instance : HasSubset (StateSet S) := ⟨fun p q => ∀ s, p s → q s⟩
instance : Union (StateSet S) := ⟨fun p q s => p s ∨ q s⟩
instance : Inter (StateSet S) := ⟨fun p q s => p s ∧ q s⟩

/-- Complement; models `!bdd`. -/
def compl (p : StateSet S) : StateSet S := fun s => ¬ p s

/-- Symmetric difference; models `a ^ b`, the BDD operator `ID_xor`'s fold
uses. A state is in the result iff it is in exactly one of `p`, `q`. -/
def xor (p q : StateSet S) : StateSet S := fun s => ¬ (p s ↔ q s)

/-- The full set; models `mgr.True()`. -/
def univ : StateSet S := fun _ => True

/-- The empty set; models `mgr.False()`. -/
def empty : StateSet S := fun _ => False

@[simp] theorem subset_iff {p q : StateSet S} : p ⊆ q ↔ ∀ s, p s → q s := Iff.rfl
@[simp] theorem union_apply {p q : StateSet S} {s : S} : (p ∪ q) s ↔ p s ∨ q s := Iff.rfl
@[simp] theorem inter_apply {p q : StateSet S} {s : S} : (p ∩ q) s ↔ p s ∧ q s := Iff.rfl
@[simp] theorem compl_apply {p : StateSet S} {s : S} : p.compl s ↔ ¬ p s := Iff.rfl
@[simp] theorem xor_apply {p q : StateSet S} {s : S} : (p.xor q) s ↔ ¬ (p s ↔ q s) := Iff.rfl
@[simp] theorem univ_apply {s : S} : (univ : StateSet S) s ↔ True := Iff.rfl
@[simp] theorem empty_apply {s : S} : (empty : StateSet S) s ↔ False := Iff.rfl

/-- Extensionality: sets that have the same members are equal.  This uses
`funext` and `propext`; it is what lets us use Lean's `=` for the engine's
BDD equality test. -/
theorem ext {p q : StateSet S} (h : ∀ s, p s ↔ q s) : p = q :=
  funext fun s => propext (h s)

theorem subset_refl (p : StateSet S) : p ⊆ p := fun _ h => h

theorem subset_trans {p q r : StateSet S} (h₁ : p ⊆ q) (h₂ : q ⊆ r) : p ⊆ r :=
  fun s h => h₂ s (h₁ s h)

theorem subset_antisymm {p q : StateSet S} (h₁ : p ⊆ q) (h₂ : q ⊆ p) : p = q :=
  ext fun s => ⟨h₁ s, h₂ s⟩

/-- `.is_false()` on a canonical BDD decides emptiness. -/
theorem eq_empty_iff {p : StateSet S} : p = empty ↔ ∀ s, ¬ p s := by
  constructor
  · intro h s hs
    rw [h] at hs
    exact hs
  · intro h
    exact ext fun s => ⟨fun hs => absurd hs (h s), fun hs => hs.elim⟩

theorem ne_empty_iff {p : StateSet S} : p ≠ empty ↔ ∃ s, p s := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    exact h (eq_empty_iff.2 fun s hs => hne ⟨s, hs⟩)
  · intro ⟨s, hs⟩ h
    exact (eq_empty_iff.1 h) s hs

/-- If `p ⊆ q` but the two sets differ, some state witnesses the difference. -/
theorem exists_mem_diff {p q : StateSet S} (hsub : p ⊆ q) (hne : q ≠ p) :
    ∃ s, q s ∧ ¬ p s := by
  apply Classical.byContradiction
  intro h
  apply hne
  exact ext fun s =>
    ⟨fun hq => Classical.byContradiction fun hnp => h ⟨s, hq, hnp⟩, fun hp => hsub s hp⟩

theorem compl_subset_compl {p q : StateSet S} (h : p ⊆ q) : q.compl ⊆ p.compl :=
  fun s hq hp => hq (h s hp)

theorem compl_compl (p : StateSet S) : p.compl.compl = p :=
  ext fun _ => ⟨fun h => Classical.byContradiction h, fun h hn => hn h⟩

/-- All sets of a list hold.  This is the meaning of a list of conjuncts
(`initial_BDDs`, `transition_relation.constraint_conjuncts`); the engine's
fold over such a list is `Impl.Engine.conjunction`. -/
def allOf (l : List (StateSet S)) : StateSet S := fun s => ∀ p ∈ l, p s

end StateSet

end BddEngine
