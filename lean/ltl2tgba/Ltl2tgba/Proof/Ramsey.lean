/-
Module: Proofs — Ramsey's theorem for pairs

`ramsey`: when every pair `i < j` of positions gets a colour from a finite
list, there is a strictly increasing sequence of positions, all beyond a
given bound, whose pairs all have the same colour.  This is what cuts an
accepting run into pieces with the same arc in `Proof/RamseyCert.lean`.

The proof is the textbook one.  A sequence of infinite sets is built:
from an infinite set the next element `x` is taken, and the rest of the
set is narrowed to the positions `y > x` whose colour `c x y` is one fixed
colour (pigeonhole on the finite list).  Every later element then has the
same colour with `x`; pigeonhole again on these colours gives the
sequence.
-/

import Ltl2tgba.Spec.Basic

namespace Ltl2tgba
namespace Ramsey

/-- A set of positions is infinite. -/
def Inf (X : Nat → Prop) : Prop := ∀ n, ∃ m, n ≤ m ∧ X m

theorem inf_mono {X Y : Nat → Prop} (h : ∀ m, X m → Y m) (hX : Inf X) : Inf Y := fun n =>
  let ⟨m, hm, hx⟩ := hX n
  ⟨m, hm, h m hx⟩

/-- A set that is not infinite is bounded. -/
theorem bounded_of_not_inf {X : Nat → Prop} (h : ¬ Inf X) : ∃ N, ∀ m, N ≤ m → ¬ X m := by
  apply Classical.byContradiction
  intro h'
  apply h
  intro n
  apply Classical.byContradiction
  intro h''
  exact h' ⟨n, fun m hm hx => h'' ⟨m, hm, hx⟩⟩

/-- Pigeonhole: an infinite set coloured from a list has an infinite colour
class. -/
theorem pigeon {α : Type} (g : Nat → α) : ∀ (L : List α) (X : Nat → Prop), Inf X →
    (∀ m, X m → g m ∈ L) → ∃ a, a ∈ L ∧ Inf (fun m => X m ∧ g m = a)
  | [], X, hX, hg => by
      obtain ⟨m, -, hm⟩ := hX 0
      exact absurd (hg m hm) List.not_mem_nil
  | a :: L, X, hX, hg => by
      by_cases h : Inf (fun m => X m ∧ g m = a)
      · exact ⟨a, List.mem_cons_self, h⟩
      · obtain ⟨N, hN⟩ := bounded_of_not_inf h
        have hX' : Inf (fun m => X m ∧ N ≤ m) := fun n => by
          obtain ⟨m, hm, hx⟩ := hX (max n N)
          exact ⟨m, by omega, hx, by omega⟩
        obtain ⟨b, hb, hinf⟩ := pigeon g L _ hX' (fun m hm => by
          rcases List.mem_cons.mp (hg m hm.1) with h1 | h1
          · exact absurd ⟨hm.1, h1⟩ (hN m hm.2)
          · exact h1)
        exact ⟨b, List.mem_cons_of_mem _ hb, inf_mono (fun m h => ⟨h.1.1, h.2⟩) hinf⟩

/-- A stage of the construction: an element, the infinite set of later
candidates and the colour they all have with the element. -/
structure St (α : Type) where
  x : Nat
  X : Nat → Prop
  a : α

variable {α : Type} (L : List α) (c : Nat → Nat → α)

/-- The invariant of a stage. -/
def Good (s : St α) : Prop :=
  Inf s.X ∧ s.a ∈ L ∧ ∀ y, s.X y → s.x < y ∧ c s.x y = s.a

theorem next_ex (hc : ∀ i j, i < j → c i j ∈ L) (X : Nat → Prop) (hX : Inf X) :
    ∃ s : St α, Good L c s ∧ X s.x ∧ ∀ y, s.X y → X y := by
  obtain ⟨x, -, hx⟩ := hX 0
  have hY : Inf (fun y => X y ∧ x < y) := fun n => by
    obtain ⟨m, hm, hm'⟩ := hX (max n (x + 1))
    exact ⟨m, by omega, hm', by omega⟩
  obtain ⟨a, ha, hinf⟩ := pigeon (c x) L _ hY (fun y hy => hc x y hy.2)
  exact ⟨⟨x, fun y => (X y ∧ x < y) ∧ c x y = a, a⟩,
    ⟨hinf, ha, fun y hy => ⟨hy.1.2, hy.2⟩⟩, hx, fun y hy => hy.1.1⟩

/-- The next stage. -/
noncomputable def nextSt (hc : ∀ i j, i < j → c i j ∈ L) (s : St α) : St α :=
  open Classical in
  if h : Inf s.X then Classical.choose (next_ex L c hc s.X h) else s

theorem nextSt_spec (hc : ∀ i j, i < j → c i j ∈ L) (s : St α) (h : Inf s.X) :
    Good L c (nextSt L c hc s) ∧ s.X (nextSt L c hc s).x ∧
      ∀ y, (nextSt L c hc s).X y → s.X y := by
  have e : nextSt L c hc s = Classical.choose (next_ex L c hc s.X h) := by
    unfold nextSt
    exact dite_eq_left h
  rw [e]
  exact Classical.choose_spec (next_ex L c hc s.X h)

/-- The stages. -/
noncomputable def seq (hc : ∀ i j, i < j → c i j ∈ L) (s0 : St α) : Nat → St α
  | 0 => nextSt L c hc s0
  | k + 1 => nextSt L c hc (seq hc s0 k)

theorem seq_spec (hc : ∀ i j, i < j → c i j ∈ L) (s0 : St α) (h0 : Inf s0.X) :
    ∀ k, Good L c (seq L c hc s0 k) ∧
      (match k with
        | 0 => s0.X (seq L c hc s0 0).x ∧ ∀ y, (seq L c hc s0 0).X y → s0.X y
        | k + 1 => (seq L c hc s0 k).X (seq L c hc s0 (k + 1)).x ∧
            ∀ y, (seq L c hc s0 (k + 1)).X y → (seq L c hc s0 k).X y)
  | 0 => by
      obtain ⟨g, hx, hs⟩ := nextSt_spec L c hc s0 h0
      exact ⟨g, hx, hs⟩
  | k + 1 => by
      have ih := (seq_spec hc s0 h0 k).1
      obtain ⟨g, hx, hs⟩ := nextSt_spec L c hc (seq L c hc s0 k) ih.1
      exact ⟨g, hx, hs⟩

theorem seq_good (hc : ∀ i j, i < j → c i j ∈ L) (s0 : St α) (h0 : Inf s0.X) (k : Nat) :
    Good L c (seq L c hc s0 k) := (seq_spec L c hc s0 h0 k).1

theorem seq_sub (hc : ∀ i j, i < j → c i j ∈ L) (s0 : St α) (h0 : Inf s0.X) (k : Nat) :
    ∀ l, k ≤ l → ∀ y, (seq L c hc s0 l).X y → (seq L c hc s0 k).X y
  | 0, hl, y, hy => by
      have : k = 0 := by omega
      subst this; exact hy
  | l + 1, hl, y, hy => by
      by_cases hk : k = l + 1
      · subst hk; exact hy
      · exact seq_sub hc s0 h0 k l (by omega) y ((seq_spec L c hc s0 h0 (l + 1)).2.2 y hy)

theorem seq_base (hc : ∀ i j, i < j → c i j ∈ L) (s0 : St α) (h0 : Inf s0.X) :
    ∀ k, s0.X (seq L c hc s0 k).x
  | 0 => (seq_spec L c hc s0 h0 0).2.1
  | k + 1 => by
      have h1 := (seq_spec L c hc s0 h0 (k + 1)).2.1
      have h2 := seq_sub L c hc s0 h0 0 k (by omega) _ h1
      exact (seq_spec L c hc s0 h0 0).2.2 _ h2

theorem seq_pair (hc : ∀ i j, i < j → c i j ∈ L) (s0 : St α) (h0 : Inf s0.X) (k l : Nat)
    (hkl : k < l) :
    (seq L c hc s0 k).x < (seq L c hc s0 l).x ∧
      c (seq L c hc s0 k).x (seq L c hc s0 l).x = (seq L c hc s0 k).a := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  have h1 := (seq_spec L c hc s0 h0 (l' + 1)).2.1
  have h2 := seq_sub L c hc s0 h0 k l' (by omega) _ h1
  exact (seq_good L c hc s0 h0 k).2.2 _ h2

/-- The elements of an infinite set, in increasing order. -/
noncomputable def enum (K : Nat → Prop) (hK : Inf K) : Nat → Nat
  | 0 => Classical.choose (hK 0)
  | j + 1 => Classical.choose (hK (enum K hK j + 1))

theorem enum_mem (K : Nat → Prop) (hK : Inf K) : ∀ j, K (enum K hK j)
  | 0 => (Classical.choose_spec (hK 0)).2
  | j + 1 => (Classical.choose_spec (hK (enum K hK j + 1))).2

theorem enum_succ (K : Nat → Prop) (hK : Inf K) (j : Nat) : enum K hK j < enum K hK (j + 1) :=
  (Classical.choose_spec (hK (enum K hK j + 1))).1

theorem lt_of_strict {f : Nat → Nat} (h : ∀ j, f j < f (j + 1)) : ∀ j l, j < l → f j < f l
  | j, 0, hl => absurd hl (Nat.not_lt_zero _)
  | j, l + 1, hl => by
      by_cases e : j = l
      · subst e; exact h j
      · exact Nat.lt_trans (lt_of_strict h j l (by omega)) (h l)

theorem le_of_strict {f : Nat → Nat} (h : ∀ j, f j < f (j + 1)) : ∀ j, f 0 + j ≤ f j
  | 0 => Nat.le_refl _
  | j + 1 => by have := le_of_strict h j; have := h j; omega

end Ramsey

open Ramsey in
/-- Ramsey's theorem for pairs, with the colours in a list: some strictly
increasing sequence beyond `n0` has all its pairs of one colour. -/
theorem ramsey {α : Type} (L : List α) (c : Nat → Nat → α) (hc : ∀ i j, i < j → c i j ∈ L)
    (n0 : Nat) :
    ∃ (a : α) (f : Nat → Nat), (∀ j, f j < f (j + 1)) ∧ n0 ≤ f 0 ∧
      ∀ j l, j < l → c (f j) (f l) = a := by
  let s0 : St α := ⟨0, fun y => n0 ≤ y, (c 0 1)⟩
  have h0 : Inf s0.X := fun n => ⟨max n n0, by omega, by simp [s0]; omega⟩
  let S := seq L c hc s0
  obtain ⟨a, -, hK⟩ := pigeon (fun k => (S k).a) L (fun _ => True) (fun n => ⟨n, Nat.le_refl _, trivial⟩)
    (fun k _ => (seq_good L c hc s0 h0 k).2.1)
  let K := fun k => True ∧ (S k).a = a
  let e := enum K hK
  have emono : ∀ j l, j < l → e j < e l := lt_of_strict (enum_succ K hK)
  refine ⟨a, fun j => (S (e j)).x, fun j => (seq_pair L c hc s0 h0 _ _ (enum_succ K hK j)).1,
    seq_base L c hc s0 h0 _, fun j l hjl => ?_⟩
  rw [(seq_pair L c hc s0 h0 _ _ (emono j l hjl)).2]
  exact (enum_mem K hK j).2

end Ltl2tgba
