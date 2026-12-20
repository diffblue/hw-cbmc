/-
Module: Cardinality of state sets

Finiteness of the state space, and the strictly decreasing measure that is
used to show that the engine's fixed-point loops terminate.
-/

import BddEngine.Basic.StateSets

namespace BddEngine

-- Membership in a state set is an arbitrary proposition, so the counting
-- function below is noncomputable.  It is only ever used as a termination
-- measure inside proofs, never run.
attribute [local instance] Classical.propDecidable

/-- A finite state space: a list that contains every state.  The netlist has
finitely many latches and inputs, so the space of BDD valuations is finite.
Duplicates in `elems` are harmless. -/
class Enumerated (S : Type) where
  elems : List S
  complete : ∀ s : S, s ∈ elems

variable {S : Type}

private theorem ite_pos {c : Prop} [Decidable c] (h : c) :
    (if c then 1 else 0) = 1 := by simp [h]

private theorem ite_neg {c : Prop} [Decidable c] (h : ¬ c) :
    (if c then 1 else 0) = 0 := by simp [h]

/-- Number of list positions whose state is in `p`. -/
noncomputable def countOn (p : StateSet S) : List S → Nat
  | [] => 0
  | s :: rest => (if p s then 1 else 0) + countOn p rest

@[simp] theorem countOn_nil (p : StateSet S) : countOn p [] = 0 := by
  simp [countOn]

theorem countOn_cons (p : StateSet S) (s : S) (rest : List S) :
    countOn p (s :: rest) = (if p s then 1 else 0) + countOn p rest := by
  simp [countOn]

private theorem head_le {p q : StateSet S} (h : p ⊆ q) (s : S) :
    (if p s then 1 else 0) ≤ (if q s then 1 else 0) := by
  by_cases hp : p s
  · rw [ite_pos hp, ite_pos (h s hp)]
    exact Nat.le_refl 1
  · rw [ite_neg hp]
    exact Nat.zero_le _

theorem countOn_mono {p q : StateSet S} (h : p ⊆ q) :
    ∀ l : List S, countOn p l ≤ countOn q l := by
  intro l
  induction l with
  | nil => simp
  | cons s rest ih =>
    rw [countOn_cons, countOn_cons]
    exact Nat.add_le_add (head_le h s) ih

theorem countOn_lt {p q : StateSet S} (h : p ⊆ q) {s₀ : S}
    (hq : q s₀) (hp : ¬ p s₀) :
    ∀ {l : List S}, s₀ ∈ l → countOn p l < countOn q l := by
  intro l hmem
  induction l with
  | nil => exact absurd hmem (by simp)
  | cons s rest ih =>
    rw [countOn_cons, countOn_cons]
    rcases List.mem_cons.1 hmem with heq | hrest
    · subst heq
      rw [ite_pos hq, ite_neg hp]
      have := countOn_mono h rest
      omega
    · have hlt := ih hrest
      have := head_le h s
      omega

/-- Cardinality of a state set. -/
noncomputable def card [Enumerated S] (p : StateSet S) : Nat :=
  countOn p Enumerated.elems

theorem card_mono [Enumerated S] {p q : StateSet S} (h : p ⊆ q) :
    card p ≤ card q :=
  countOn_mono h _

/-- The measure used for termination: a strictly larger set has strictly
larger cardinality. -/
theorem card_lt_card [Enumerated S] {p q : StateSet S} (h : p ⊆ q) {s₀ : S}
    (hq : q s₀) (hp : ¬ p s₀) : card p < card q :=
  countOn_lt h hq hp (Enumerated.complete s₀)

/-- Adding a set `N` to `x` does not increase the size of the complement. -/
theorem card_compl_union_le [Enumerated S] (x N : StateSet S) :
    card (x ∪ N).compl ≤ card x.compl :=
  card_mono fun _ h hx => h (Or.inl hx)

/-- Adding a set `N` that has a state outside `x` strictly decreases the size
of the complement.  This is the termination measure of the frontier loops. -/
theorem card_compl_union_lt [Enumerated S] {x N : StateSet S} {s₀ : S}
    (hN : N s₀) (hx : ¬ x s₀) : card (x ∪ N).compl < card x.compl :=
  card_lt_card (fun _ h hx' => h (Or.inl hx')) hx (fun h => h (Or.inr hN))

end BddEngine
