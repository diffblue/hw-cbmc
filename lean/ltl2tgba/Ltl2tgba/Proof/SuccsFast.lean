/-
Module: Proofs — the successors of a tableau state with a label
representation chosen by label size

Both label representations of `Impl/SuccsFast.lean` are faithful
(`LabelOk`):

* trees with a size limit: a label stands for itself while the state is
  positive, and the state only decreases, to 0 when a label grows too
  large.  A run whose final state is positive therefore computed exactly
  the tree labels of `succs`;
* hash-consed labels: by `Proof/Arena.lean`, every arena operation
  computes the identifier of the `Bdd` operation's result in a consistent
  arena, so every run computes the labels of `succs`.

So `succsFast = succs` (`succsFast_eq`), whichever representation is
used, and the translator's proofs about `succs` apply unchanged.
-/

import Ltl2tgba.Impl.SuccsFast
import Ltl2tgba.Proof.SuccsG
import Ltl2tgba.Proof.Arena

namespace Ltl2tgba

/-- Trees with a size limit are faithful while the state is positive. -/
instance : LabelOk Fuel Bdd where
  Inv _ := True
  Good s := 0 < s.n
  Step s s' := s'.n ≤ s.n
  W _ _ := True
  R s l t := 0 < s.n → l = t
  step_refl _ := Nat.le_refl _
  step_trans h1 h2 := Nat.le_trans h2 h1
  W_mono _ _ := trivial
  R_mono hs hr hp := hr (Nat.lt_of_lt_of_le hp hs)
  good_back hs hg := Nat.lt_of_lt_of_le hg hs
  R_W _ := trivial
  tt_W _ := trivial
  tt_R _ _ := rfl
  ff_W _ := trivial
  ff_R _ _ := rfl
  and_W := by
    intro s x y _ _ _
    show True ∧ _ ∧ True
    refine ⟨trivial, ?_, trivial⟩
    show (if s.n = 0 then ((Bdd.ff, s) : Bdd × Fuel) else (x.and y, s)).2.n ≤ s.n
    split <;> exact Nat.le_refl _
  and_R := by
    intro s x y tx ty _ hx hy
    show 0 < (if s.n = 0 then ((Bdd.ff, s) : Bdd × Fuel) else (x.and y, s)).2.n →
      (if s.n = 0 then ((Bdd.ff, s) : Bdd × Fuel) else (x.and y, s)).1 = tx.and ty
    split
    · intro h; simp_all
    · intro h; simp only at h ⊢; rw [hx h, hy h]
  or_W := by
    intro s x y _ _ _
    show True ∧ _ ∧ True
    refine ⟨trivial, ?_, trivial⟩
    show (if s.n = 0 then ((Bdd.ff, s) : Bdd × Fuel) else (x.or y, s)).2.n ≤ s.n
    split <;> exact Nat.le_refl _
  or_R := by
    intro s x y tx ty _ hx hy
    show 0 < (if s.n = 0 then ((Bdd.ff, s) : Bdd × Fuel) else (x.or y, s)).2.n →
      (if s.n = 0 then ((Bdd.ff, s) : Bdd × Fuel) else (x.or y, s)).1 = tx.or ty
    split
    · intro h; simp_all
    · intro h; simp only at h ⊢; rw [hx h, hy h]
  andNot_W := by
    intro s x y _ _ _
    show True ∧ _ ∧ True
    refine ⟨trivial, ?_, trivial⟩
    show (if s.n = 0 then ((Bdd.ff, s) : Bdd × Fuel) else (x.andNot y, s)).2.n ≤ s.n
    split <;> exact Nat.le_refl _
  andNot_R := by
    intro s x y tx ty _ hx hy
    show 0 < (if s.n = 0 then ((Bdd.ff, s) : Bdd × Fuel) else (x.andNot y, s)).2.n →
      (if s.n = 0 then ((Bdd.ff, s) : Bdd × Fuel) else (x.andNot y, s)).1 = tx.andNot ty
    split
    · intro h; simp_all
    · intro h; simp only at h ⊢; rw [hx h, hy h]
  ofBdd_W _ := ⟨trivial, Nat.le_refl _, trivial⟩
  ofBdd_R _ _ := rfl
  check_W := by
    intro s l _
    refine ⟨trivial, ?_⟩
    show (if Bdd.within treeLimit l then s else (⟨0⟩ : Fuel)).n ≤ s.n
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  isFF_R := by
    intro s l t _ hg hr
    have := hr hg
    subst this
    cases l <;> simp [LabelAlg.isFF]
  toBdd_R _ hg hr := hr hg

/-- Hash-consed labels are faithful in consistent arenas. -/
instance : LabelOk Arena Nat where
  Inv := Arena.Ok
  Good _ := True
  Step := Arena.Ext
  W a l := l < a.size
  R a l t := l < a.size ∧ a.toBdd l = t
  step_refl := Arena.Ext.refl
  step_trans := Arena.Ext.trans
  W_mono hs hl := Arena.lt_of_ext hs hl
  R_mono hs hr := ⟨Arena.lt_of_ext hs hr.1, by rw [hs.toBdd_eq _ hr.1]; exact hr.2⟩
  good_back _ _ := trivial
  R_W hr := hr.1
  tt_W {a} _ := show 1 < a.size by have := Arena.two_le_size a; omega
  tt_R {a} _ := ⟨show 1 < a.size by have := Arena.two_le_size a; omega, Arena.toBdd_one a⟩
  ff_W {a} _ := show 0 < a.size by have := Arena.two_le_size a; omega
  ff_R {a} _ := ⟨show 0 < a.size by have := Arena.two_le_size a; omega, Arena.toBdd_zero a⟩
  and_W hI hx hy := by
    obtain ⟨h1, h2, h3, _⟩ := Arena.and_spec' hI hx hy
    exact ⟨h1, h2, h3⟩
  and_R hI hx hy := by
    obtain ⟨_, _, h3, h4⟩ := Arena.and_spec' hI hx.1 hy.1
    exact ⟨h3, h4.trans (by rw [hx.2, hy.2])⟩
  or_W hI hx hy := by
    obtain ⟨h1, h2, h3, _⟩ := Arena.or_spec' hI hx hy
    exact ⟨h1, h2, h3⟩
  or_R hI hx hy := by
    obtain ⟨_, _, h3, h4⟩ := Arena.or_spec' hI hx.1 hy.1
    exact ⟨h3, h4.trans (by rw [hx.2, hy.2])⟩
  andNot_W hI hx hy := by
    obtain ⟨h1, h2, h3, _⟩ := Arena.andNot_spec' hI hx hy
    exact ⟨h1, h2, h3⟩
  andNot_R hI hx hy := by
    obtain ⟨_, _, h3, h4⟩ := Arena.andNot_spec' hI hx.1 hy.1
    exact ⟨h3, h4.trans (by rw [hx.2, hy.2])⟩
  ofBdd_W {_ b} hI := by
    obtain ⟨h1, h2, h3, _⟩ := Arena.ofBdd_spec hI b
    exact ⟨h1, h2, h3⟩
  ofBdd_R {_ b} hI := by
    obtain ⟨_, _, h3, h4⟩ := Arena.ofBdd_spec hI b
    exact ⟨h3, h4⟩
  check_W {a} _ hI := ⟨hI, Arena.Ext.refl a⟩
  isFF_R hI _ hr := by
    show (_ == 0) = true ↔ _
    rw [← hr.2, Arena.toBdd_eq_ff hI hr.1]
    simp
  toBdd_R _ _ hr := hr.2

theorem succsRawFast_eq (live : NSere → Bool) (Y : List Nnf) :
    succsRawFast live Y = succsRaw live Y := by
  unfold succsRawFast
  split
  · rename_i r f he
    split
    · rename_i hf
      have := hsuccsRaw_eq (S := Fuel) ⟨1⟩ live Y trivial (by rw [he]; exact hf)
      rw [he] at this; exact this
    · exact hsuccsRaw_eq (S := Arena) Arena.empty live Y Arena.empty_ok trivial

/-- `succsFast` computes `succs`. -/
theorem succsFast_eq : @succsFast = @succs := by
  funext live Y
  rw [succs_eq, succsFast, succsRawFast_eq, List.map_map]
  rfl

end Ltl2tgba
