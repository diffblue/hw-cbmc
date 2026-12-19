/-
Module: Proofs — suffixes of words

`shift w p` is the suffix of `w` that starts at position `p`.  A formula
holds at position `i` of the suffix exactly when it holds at position
`p + i` of the word (`sat_shift`), and likewise for SERE matches
(`nsSat_shift`).  The constructions that run an automaton from a later
position (`Proof/Split.lean`) rely on these.
-/

import Ltl2tgba.Proof.Semantics

namespace Ltl2tgba

/-- The suffix of `w` from position `p`. -/
def shift (w : IWord) (p : Nat) : IWord := fun i => w (p + i)

theorem shift_zero (w : IWord) : shift w 0 = w := by
  funext i; simp [shift]

/-- Every position at least `p` is `p + k`. -/
theorem exists_add_of_le {p m : Nat} (h : p ≤ m) : ∃ k, m = p + k := ⟨m - p, by omega⟩

theorem nIter_shift {P Q : Nat → Nat → Prop} (p : Nat) (hP : ∀ a b, P a b ↔ Q (p + a) (p + b)) :
    ∀ n i j, NIter P n i j ↔ NIter Q n (p + i) (p + j) := by
  intro n
  induction n with
  | zero => intro i j; simp only [NIter]; omega
  | succ n ih =>
      intro i j
      simp only [NIter]
      constructor
      · rintro ⟨k, h1, h2, h3, h4⟩
        exact ⟨p + k, by omega, by omega, (hP i k).mp h3, (ih k j).mp h4⟩
      · rintro ⟨k', h1, h2, h3, h4⟩
        obtain ⟨k, rfl⟩ := exists_add_of_le (show p ≤ k' by omega)
        exact ⟨k, by omega, by omega, (hP i k).mpr h3, (ih k j).mpr h4⟩

theorem nFIter_shift {P Q : Nat → Nat → Prop} (p : Nat) (hP : ∀ a b, P a b ↔ Q (p + a) (p + b)) :
    ∀ n i j, NFIter P n i j ↔ NFIter Q n (p + i) (p + j) := by
  intro n
  induction n with
  | zero => intro i j; simp only [NFIter]; omega
  | succ n ih =>
      intro i j
      simp only [NFIter]
      constructor
      · rintro ⟨k, h1, h2, h3, h4⟩
        exact ⟨p + k, by omega, by omega, (hP i (k + 1)).mp h3, (ih k j).mp h4⟩
      · rintro ⟨k', h1, h2, h3, h4⟩
        obtain ⟨k, rfl⟩ := exists_add_of_le (show p ≤ k' by omega)
        exact ⟨k, by omega, by omega, (hP i (k + 1)).mpr h3, (ih k j).mpr h4⟩

theorem nsSat_shift (w : IWord) (p : Nat) :
    ∀ (r : NSere) (i j : Nat), NSSat (shift w p) i j r ↔ NSSat w (p + i) (p + j) r := by
  intro r
  induction r with
  | atom b => intro i j; simp only [NSSat, shift]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  | eps => intro i j; simp only [NSSat]; omega
  | or r s ihr ihs => intro i j; simp only [NSSat, ihr, ihs]
  | andLM r s ihr ihs => intro i j; simp only [NSSat, ihr, ihs]
  | andNLM r s ihr ihs =>
      intro i j
      simp only [NSSat, ihr, ihs]
      constructor
      · rintro ⟨k, h1, h2, h3⟩; exact ⟨p + k, by omega, by omega, h3⟩
      · rintro ⟨k', h1, h2, h3⟩
        obtain ⟨k, rfl⟩ := exists_add_of_le (show p ≤ k' by omega)
        exact ⟨k, by omega, by omega, h3⟩
  | concat r s ihr ihs =>
      intro i j
      simp only [NSSat, ihr, ihs]
      constructor
      · rintro ⟨k, h1, h2, h3⟩; exact ⟨p + k, by omega, by omega, h3⟩
      · rintro ⟨k', h1, h2, h3⟩
        obtain ⟨k, rfl⟩ := exists_add_of_le (show p ≤ k' by omega)
        exact ⟨k, by omega, by omega, h3⟩
  | fusion r s ihr ihs =>
      intro i j
      simp only [NSSat, ihr, ihs]
      constructor
      · rintro ⟨k, h1, h2, h3⟩; exact ⟨p + k, by omega, by omega, h3⟩
      · rintro ⟨k', h1, h2, h3⟩
        obtain ⟨k, rfl⟩ := exists_add_of_le (show p ≤ k' by omega)
        exact ⟨k, by omega, by omega, h3⟩
  | star r lo hi ih =>
      intro i j
      simp only [NSSat]
      constructor
      · rintro ⟨n, hn, h⟩; exact ⟨n, hn, (nIter_shift p (fun a b => ih a b) n i j).mp h⟩
      · rintro ⟨n, hn, h⟩; exact ⟨n, hn, (nIter_shift p (fun a b => ih a b) n i j).mpr h⟩
  | fm r ih =>
      intro i j
      simp only [NSSat, ih]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun k' hk1 hk2 => ?_⟩
        obtain ⟨k, rfl⟩ := exists_add_of_le (show p ≤ k' by omega)
        exact h2 k (by omega) (by omega)
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun k hk1 hk2 => h2 (p + k) (by omega) (by omega)⟩
  | fplus r ih =>
      intro i j
      simp only [NSSat]
      constructor
      · rintro ⟨n, h⟩; exact ⟨n, (nFIter_shift p (fun a b => ih a b) (n + 1) i j).mp h⟩
      · rintro ⟨n, h⟩; exact ⟨n, (nFIter_shift p (fun a b => ih a b) (n + 1) i j).mpr h⟩

/-- The word that agrees with `w` before `p` and continues with `w'`. -/
def splice (w w' : IWord) (p : Nat) : IWord := fun m => if p ≤ m then w' (m - p) else w m

theorem shift_splice (w w' : IWord) (p : Nat) : shift (splice w w' p) p = w' := by
  funext m; simp [shift, splice]

theorem closureSat_shift (w : IWord) (p i : Nat) (r : NSere) :
    NClosureSat (shift w p) i r ↔ NClosureSat w (p + i) r := by
  unfold NClosureSat
  apply or_congr
  · constructor
    · rintro ⟨k, h1, h2⟩; exact ⟨p + k, by omega, (nsSat_shift w p r i (k + 1)).mp h2⟩
    · rintro ⟨k', h1, h2⟩
      obtain ⟨k, rfl⟩ := exists_add_of_le (show p ≤ k' by omega)
      exact ⟨k, by omega, (nsSat_shift w p r i (k + 1)).mpr h2⟩
  · constructor
    · intro h k' hk'
      obtain ⟨k, rfl⟩ := exists_add_of_le (show p ≤ k' by omega)
      obtain ⟨w', j, hag, hkj, hs⟩ := h k (by omega)
      refine ⟨splice w w' p, p + j, ?_, by omega, ?_⟩
      · intro m hm1 hm2
        have := hag (m - p) (by omega) (by omega)
        have hp : p ≤ m := by omega
        simp only [splice, shift, hp, ite_true] at this ⊢
        rw [this, show p + (m - p) = m by omega]
      · rw [← nsSat_shift, shift_splice]; exact hs
    · intro h k hk
      obtain ⟨w'', j', hag, hkj, hs⟩ := h (p + k) (by omega)
      obtain ⟨j, rfl⟩ := exists_add_of_le (show p ≤ j' by omega)
      refine ⟨shift w'' p, j, ?_, by omega, (nsSat_shift w'' p r i j).mpr hs⟩
      intro m hm1 hm2
      exact hag (p + m) (by omega) (by omega)

theorem sat_shift (w : IWord) (p : Nat) :
    ∀ (f : Nnf) (i : Nat), Nnf.Sat (shift w p) i f ↔ Nnf.Sat w (p + i) f := by
  intro f
  induction f with
  | tt => intro i; exact Iff.rfl
  | ff => intro i; exact Iff.rfl
  | lit q b => intro i; exact Iff.rfl
  | and a b iha ihb => intro i; simp only [Nnf.Sat, iha, ihb]
  | or a b iha ihb => intro i; simp only [Nnf.Sat, iha, ihb]
  | next a ih => intro i; simp only [Nnf.Sat, ih]; exact Iff.rfl
  | U a b iha ihb =>
      intro i
      simp only [Nnf.Sat, iha, ihb]
      constructor
      · rintro ⟨j, h1, h2, h3⟩
        refine ⟨p + j, by omega, h2, fun k' hk1 hk2 => ?_⟩
        obtain ⟨k, rfl⟩ := exists_add_of_le (show p ≤ k' by omega)
        exact h3 k (by omega) (by omega)
      · rintro ⟨j', h1, h2, h3⟩
        obtain ⟨j, rfl⟩ := exists_add_of_le (show p ≤ j' by omega)
        exact ⟨j, by omega, h2, fun k hk1 hk2 => h3 (p + k) (by omega) (by omega)⟩
  | R a b iha ihb =>
      intro i
      simp only [Nnf.Sat, iha, ihb]
      constructor
      · intro h j' hj
        obtain ⟨j, rfl⟩ := exists_add_of_le (show p ≤ j' by omega)
        rcases h j (by omega) with h | ⟨k, hk1, hk2, hk⟩
        · exact Or.inl h
        · exact Or.inr ⟨p + k, by omega, by omega, hk⟩
      · intro h j hj
        rcases h (p + j) (by omega) with h | ⟨k', hk1, hk2, hk⟩
        · exact Or.inl h
        · obtain ⟨k, rfl⟩ := exists_add_of_le (show p ≤ k' by omega)
          exact Or.inr ⟨k, by omega, by omega, hk⟩
  | econcat m r f ih =>
      intro i
      simp only [Nnf.Sat, ih, nsSat_shift]
      constructor
      · rintro ⟨k, h1, h2, h3⟩; exact ⟨p + k, by omega, h2, h3⟩
      · rintro ⟨k', h1, h2, h3⟩
        obtain ⟨k, rfl⟩ := exists_add_of_le (show p ≤ k' by omega)
        exact ⟨k, by omega, h2, h3⟩
  | uconcat r f ih =>
      intro i
      simp only [Nnf.Sat, ih, nsSat_shift]
      constructor
      · intro h k' hk h2
        obtain ⟨k, rfl⟩ := exists_add_of_le (show p ≤ k' by omega)
        exact h k (by omega) h2
      · intro h k hk h2
        exact h (p + k) (by omega) h2
  | closure r => intro i; exact closureSat_shift w p i r
  | nclosure m r => intro i; exact not_congr (closureSat_shift w p i r)

end Ltl2tgba
