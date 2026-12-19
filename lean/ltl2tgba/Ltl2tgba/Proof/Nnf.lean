/-
Module: Proofs — negation normal form

`toNnf_correct`: the NNF of a formula has the formula's meaning, over the
index word of any proposition list that contains the formula's
propositions.
-/

import Ltl2tgba.Impl.Nnf
import Ltl2tgba.Proof.Sere

namespace Ltl2tgba

attribute [local instance] Classical.propDecidable

/-! ## Until and release on predicates -/

/-- `A U B` at `i`, for predicates on positions. -/
def UntilP (A B : Nat → Prop) (i : Nat) : Prop :=
  ∃ j, i ≤ j ∧ B j ∧ ∀ k, i ≤ k → k < j → A k

/-- `A R B` at `i`, for predicates on positions. -/
def ReleaseP (A B : Nat → Prop) (i : Nat) : Prop :=
  ∀ j, i ≤ j → B j ∨ ∃ k, i ≤ k ∧ k < j ∧ A k

theorem not_untilP (A B : Nat → Prop) (i : Nat) :
    ¬ UntilP A B i ↔ ReleaseP (fun k => ¬ A k) (fun k => ¬ B k) i := by
  unfold UntilP ReleaseP
  constructor
  · intro h j hj
    by_cases hb : B j
    · right
      have : ¬ ∀ k, i ≤ k → k < j → A k := fun hall => h ⟨j, hj, hb, hall⟩
      obtain ⟨k, hk⟩ := Classical.not_forall.mp this
      refine ⟨k, ?_⟩
      by_cases h1 : i ≤ k
      · by_cases h2 : k < j
        · exact ⟨h1, h2, fun ha => hk fun _ _ => ha⟩
        · exact absurd (fun _ h => absurd h h2) hk
      · exact absurd (fun h => absurd h h1) hk
    · exact Or.inl hb
  · rintro h ⟨j, hj, hb, hall⟩
    rcases h j hj with hnb | ⟨k, hk1, hk2, hna⟩
    · exact hnb hb
    · exact hna (hall k hk1 hk2)

theorem not_releaseP (A B : Nat → Prop) (i : Nat) :
    ¬ ReleaseP A B i ↔ UntilP (fun k => ¬ A k) (fun k => ¬ B k) i := by
  unfold UntilP ReleaseP
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Classical.not_forall.mp h
    have hij : i ≤ j := Classical.byContradiction fun hn => hj fun h' => absurd h' hn
    have hj' : ¬ (B j ∨ ∃ k, i ≤ k ∧ k < j ∧ A k) := fun h' => hj fun _ => h'
    refine ⟨j, hij, fun hb => hj' (Or.inl hb), fun k hk1 hk2 ha => hj' (Or.inr ⟨k, hk1, hk2, ha⟩)⟩
  · rintro ⟨j, hj, hnb, hall⟩ h
    rcases h j hj with hb | ⟨k, hk1, hk2, ha⟩
    · exact hnb hb
    · exact hall k hk1 hk2 ha

/-- `a W b = b R (a | b)`. -/
theorem weakUntil_iff_releaseP (A B : Nat → Prop) (i : Nat) :
    ((∃ j, i ≤ j ∧ B j ∧ ∀ k, i ≤ k → k < j → A k) ∨ ∀ j, i ≤ j → A j) ↔
      ReleaseP B (fun k => A k ∨ B k) i := by
  unfold ReleaseP
  constructor
  · rintro (⟨j0, hj0, hb, hall⟩ | hall) j hj
    · by_cases h1 : j < j0
      · exact Or.inl (Or.inl (hall j hj h1))
      · by_cases h2 : j = j0
        · subst h2; exact Or.inl (Or.inr hb)
        · exact Or.inr ⟨j0, hj0, by omega, hb⟩
    · exact Or.inl (Or.inl (hall j hj))
  · intro h
    by_cases hex : ∃ j, i ≤ j ∧ B j
    · obtain ⟨j, hj⟩ := hex
      obtain ⟨j0, ⟨hij0, hb0⟩, hleast⟩ := exists_least (fun j => i ≤ j ∧ B j) j hj
      refine Or.inl ⟨j0, hij0, hb0, fun k hk1 hk2 => ?_⟩
      rcases h k hk1 with (ha | hb) | ⟨k', hk'1, hk'2, hb'⟩
      · exact ha
      · exact absurd ⟨hk1, hb⟩ (hleast k hk2)
      · exact absurd ⟨hk'1, hb'⟩ (hleast k' (by omega))
    · refine Or.inr fun j hj => ?_
      rcases h j hj with (ha | hb) | ⟨k, hk1, _, hb⟩
      · exact ha
      · exact absurd ⟨j, hj, hb⟩ hex
      · exact absurd ⟨k, hk1, hb⟩ hex

/-- `F a = 1 U a`. -/
theorem eventually_iff_untilP (A : Nat → Prop) (i : Nat) :
    (∃ j, i ≤ j ∧ A j) ↔ UntilP (fun _ => True) A i := by
  unfold UntilP
  constructor
  · rintro ⟨j, hj, ha⟩; exact ⟨j, hj, ha, fun _ _ _ => trivial⟩
  · rintro ⟨j, hj, ha, _⟩; exact ⟨j, hj, ha⟩

/-- `G a = 0 R a`. -/
theorem always_iff_releaseP (A : Nat → Prop) (i : Nat) :
    (∀ j, i ≤ j → A j) ↔ ReleaseP (fun _ => False) A i := by
  unfold ReleaseP
  constructor
  · intro h j hj; exact Or.inl (h j hj)
  · intro h j hj
    rcases h j hj with ha | ⟨_, _, _, hf⟩
    · exact ha
    · exact hf.elim

namespace Nnf

theorem sat_until (w : IWord) (i : Nat) (a b : Nnf) :
    Sat w i (.U a b) ↔ UntilP (fun k => Sat w k a) (fun k => Sat w k b) i := Iff.rfl

theorem sat_release (w : IWord) (i : Nat) (a b : Nnf) :
    Sat w i (.R a b) ↔ ReleaseP (fun k => Sat w k a) (fun k => Sat w k b) i := Iff.rfl

/-! ## Smart constructors -/

theorem sat_mkAnd (w : IWord) (i : Nat) (a b : Nnf) :
    Sat w i (mkAnd a b) ↔ Sat w i a ∧ Sat w i b := by
  cases a <;> cases b <;> simp only [mkAnd] <;> (try split) <;> simp_all [Sat]

theorem sat_mkOr (w : IWord) (i : Nat) (a b : Nnf) :
    Sat w i (mkOr a b) ↔ Sat w i a ∨ Sat w i b := by
  cases a <;> cases b <;> simp only [mkOr] <;> (try split) <;> simp_all [Sat]

theorem sat_mkNext (w : IWord) (i : Nat) (a : Nnf) :
    Sat w i (mkNext a) ↔ Sat w (i + 1) a := by
  cases a <;> simp [mkNext, Sat]

theorem untilP_tt_right (A : Nat → Prop) (i : Nat) : UntilP A (fun _ => True) i :=
  ⟨i, Nat.le_refl _, trivial, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

theorem untilP_ff_left (B : Nat → Prop) (i : Nat) : UntilP (fun _ => False) B i ↔ B i := by
  unfold UntilP
  constructor
  · rintro ⟨j, hj, hb, hall⟩
    by_cases h : i < j
    · exact (hall i (Nat.le_refl _) h).elim
    · have : j = i := by omega
      subst this; exact hb
  · intro hb; exact ⟨i, Nat.le_refl _, hb, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

theorem sat_mkUntil (w : IWord) (i : Nat) (a b : Nnf) :
    Sat w i (mkUntil a b) ↔ Sat w i (.U a b) := by
  unfold mkUntil
  split
  · simp only [Sat, true_iff]
    exact ⟨i, Nat.le_refl _, trivial, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
  · simp only [Sat, false_iff]; rintro ⟨_, _, h, _⟩; exact h
  · exact (untilP_ff_left (fun k => Sat w k _) i).symm
  · simp only [Sat, implies_true, and_true]
    constructor
    · intro h; exact ⟨i, Nat.le_refl _, h⟩
    · rintro ⟨j, hj, k, hk, hb⟩; exact ⟨k, by omega, hb⟩
  · rfl

theorem sat_mkRelease (w : IWord) (i : Nat) (a b : Nnf) :
    Sat w i (mkRelease a b) ↔ Sat w i (.R a b) := by
  unfold mkRelease
  split
  · simp only [Sat, true_iff]; intro j _; exact Or.inl trivial
  · simp only [Sat, false_iff]
    intro h
    rcases h i (Nat.le_refl _) with h | ⟨k, hk1, hk2, _⟩
    · exact h
    · omega
  · simp only [Sat, and_true]
    constructor
    · intro hb j hj
      by_cases h : j = i
      · subst h; exact Or.inl hb
      · exact Or.inr ⟨i, Nat.le_refl _, by omega⟩
    · intro h
      rcases h i (Nat.le_refl _) with hb | ⟨k, hk1, hk2⟩
      · exact hb
      · omega
  · simp only [Sat, exists_false, and_false, or_false]
    constructor
    · intro h j hj k hk; exact h k (by omega)
    · intro h j hj; exact h i (Nat.le_refl _) j hj
  · rfl

end Nnf

/-! ## Proposition numbering -/

theorem getElem?_indexOf (l : List String) (s : String) (h : s ∈ l) :
    l[indexOf l s]? = some s := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
      unfold indexOf
      by_cases hx : x = s
      · simp [hx]
      · simp only [hx, ite_false, List.getElem?_cons_succ]
        exact ih (by cases h with
          | head => exact absurd rfl hx
          | tail _ h => exact h)

/-- The propositions occurring in a Boolean formula. -/
def BoolF.Occurs (p : String) : BoolF → Prop
  | .tt | .ff => False
  | .ap q => q = p
  | .not a => BoolF.Occurs p a
  | .and a b | .or a b | .xor a b | .implies a b | .equiv a b =>
      BoolF.Occurs p a ∨ BoolF.Occurs p b

/-- The propositions occurring in a SERE. -/
def Sere.Occurs (p : String) : Sere → Prop
  | .bool b => BoolF.Occurs p b
  | .or r s | .andLM r s | .andNLM r s | .concat r s | .fusion r s =>
      Sere.Occurs p r ∨ Sere.Occurs p s
  | .star r _ _ | .firstMatch r | .fplus r => Sere.Occurs p r

/-- The propositions occurring in a formula. -/
def LTL.Occurs (p : String) : LTL → Prop
  | .tt | .ff => False
  | .ap q => q = p
  | .not a | .next a | .strongNext a | .eventually a | .always a => LTL.Occurs p a
  | .and a b | .or a b | .xor a b | .implies a b | .equiv a b
  | .U a b | .R a b | .W a b | .M a b =>
      LTL.Occurs p a ∨ LTL.Occurs p b
  | .closure r => Sere.Occurs p r
  | .econcat r f | .uconcat r f => Sere.Occurs p r ∨ LTL.Occurs p f

theorem collectApsB_mono (acc : List String) (b : BoolF) (p : String) (h : p ∈ acc) :
    p ∈ collectApsB acc b := by
  induction b generalizing acc with
  | tt | ff => exact h
  | ap q =>
      unfold collectApsB
      split
      · exact h
      · exact List.mem_append_left _ h
  | not a ih => exact ih acc h
  | and a b iha ihb | or a b iha ihb | xor a b iha ihb | implies a b iha ihb
  | equiv a b iha ihb => exact ihb _ (iha acc h)

theorem collectApsB_complete (acc : List String) (b : BoolF) (p : String)
    (h : BoolF.Occurs p b) : p ∈ collectApsB acc b := by
  induction b generalizing acc with
  | tt | ff => exact h.elim
  | ap q =>
      simp only [BoolF.Occurs] at h
      subst h
      unfold collectApsB
      split
      · assumption
      · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  | not a ih => exact ih acc h
  | and a b iha ihb | or a b iha ihb | xor a b iha ihb | implies a b iha ihb
  | equiv a b iha ihb =>
      rcases h with h | h
      · exact collectApsB_mono _ b p (iha acc h)
      · exact ihb _ h

theorem collectApsS_mono (acc : List String) (r : Sere) (p : String) (h : p ∈ acc) :
    p ∈ collectApsS acc r := by
  induction r generalizing acc with
  | bool b => exact collectApsB_mono acc b p h
  | or r s ihr ihs | andLM r s ihr ihs | andNLM r s ihr ihs | concat r s ihr ihs
  | fusion r s ihr ihs => exact ihs _ (ihr acc h)
  | star r _ _ ih | firstMatch r ih | fplus r ih => exact ih acc h

theorem collectApsS_complete (acc : List String) (r : Sere) (p : String)
    (h : Sere.Occurs p r) : p ∈ collectApsS acc r := by
  induction r generalizing acc with
  | bool b => exact collectApsB_complete acc b p h
  | or r s ihr ihs | andLM r s ihr ihs | andNLM r s ihr ihs | concat r s ihr ihs
  | fusion r s ihr ihs =>
      rcases h with h | h
      · exact collectApsS_mono _ s p (ihr acc h)
      · exact ihs _ h
  | star r _ _ ih | firstMatch r ih | fplus r ih => exact ih acc h

theorem collectAps_mono (acc : List String) (φ : LTL) (p : String) (h : p ∈ acc) :
    p ∈ collectAps acc φ := by
  induction φ generalizing acc with
  | tt | ff => exact h
  | ap q =>
      unfold collectAps
      split
      · exact h
      · exact List.mem_append_left _ h
  | not a ih | next a ih | strongNext a ih | eventually a ih | always a ih =>
      exact ih acc h
  | and a b iha ihb | or a b iha ihb | xor a b iha ihb | implies a b iha ihb
  | equiv a b iha ihb | U a b iha ihb | R a b iha ihb
  | W a b iha ihb | M a b iha ihb =>
      exact ihb _ (iha acc h)
  | closure r => exact collectApsS_mono acc r p h
  | econcat r f ih | uconcat r f ih => exact ih _ (collectApsS_mono acc r p h)

theorem collectAps_complete (acc : List String) (φ : LTL) (p : String)
    (h : LTL.Occurs p φ) : p ∈ collectAps acc φ := by
  induction φ generalizing acc with
  | tt | ff => exact h.elim
  | ap q =>
      simp only [LTL.Occurs] at h
      subst h
      unfold collectAps
      split
      · assumption
      · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  | not a ih | next a ih | strongNext a ih | eventually a ih | always a ih =>
      exact ih acc h
  | and a b iha ihb | or a b iha ihb | xor a b iha ihb | implies a b iha ihb
  | equiv a b iha ihb | U a b iha ihb | R a b iha ihb
  | W a b iha ihb | M a b iha ihb =>
      rcases h with h | h
      · exact collectAps_mono _ b p (iha acc h)
      · exact ihb _ h
  | closure r => exact collectApsS_complete acc r p h
  | econcat r f ih | uconcat r f ih =>
      rcases h with h | h
      · exact collectAps_mono _ f p (collectApsS_complete acc r p h)
      · exact ih _ h

/-! ## SEREs over numbered propositions -/

theorem toBdd_eval (aps : List String) (v : Nat → Bool) :
    ∀ b : BoolF, (toBdd aps b).eval v = b.eval (fun s => v (indexOf aps s))
  | .tt => rfl
  | .ff => rfl
  | .ap p => by simp [toBdd, BoolF.eval, Bdd.eval_lit]
  | .not a => by simp [toBdd, BoolF.eval, Bdd.eval_not, toBdd_eval aps v a]
  | .and a b => by simp [toBdd, BoolF.eval, Bdd.eval_and, toBdd_eval aps v a, toBdd_eval aps v b]
  | .or a b => by simp [toBdd, BoolF.eval, Bdd.eval_or, toBdd_eval aps v a, toBdd_eval aps v b]
  | .xor a b => by
      simp only [toBdd, BoolF.eval, Bdd.eval_or, Bdd.eval_and, Bdd.eval_not,
        toBdd_eval aps v a, toBdd_eval aps v b]
      cases BoolF.eval (fun s => v (indexOf aps s)) a <;>
        cases BoolF.eval (fun s => v (indexOf aps s)) b <;> rfl
  | .implies a b => by
      simp only [toBdd, BoolF.eval, Bdd.eval_or, Bdd.eval_not, toBdd_eval aps v a,
        toBdd_eval aps v b]
  | .equiv a b => by
      simp only [toBdd, BoolF.eval, Bdd.eval_or, Bdd.eval_and, Bdd.eval_not,
        toBdd_eval aps v a, toBdd_eval aps v b]
      cases BoolF.eval (fun s => v (indexOf aps s)) a <;>
        cases BoolF.eval (fun s => v (indexOf aps s)) b <;> rfl

theorem iter_congr {P : Nat → Nat → Prop} {Q : Nat → Nat → Prop}
    (h : ∀ a b, P a b ↔ Q a b) : ∀ n i j, NIter P n i j ↔ Iter Q n i j
  | 0, i, j => Iff.rfl
  | n + 1, i, j => by
      simp only [NIter, Iter, h, iter_congr h n]

theorem fiter_congr {P : Nat → Nat → Prop} {Q : Nat → Nat → Prop}
    (h : ∀ a b, P a b ↔ Q a b) : ∀ n i j, NFIter P n i j ↔ FIter Q n i j
  | 0, i, j => Iff.rfl
  | n + 1, i, j => by
      simp only [NFIter, FIter, h, fiter_congr h n]

/-- A SERE over numbered propositions means the source SERE over the word
that reads proposition `s` as number `indexOf aps s`. -/
theorem toNSere_iff (aps : List String) (w : IWord) :
    ∀ (r : Sere) (i j : Nat),
      NSSat w i j (toNSere aps r) ↔ SSat (fun m s => w m (indexOf aps s)) i j r
  | .bool b, i, j => by simp [toNSere, NSSat, SSat, toBdd_eval]
  | .or r s, i, j => by simp [toNSere, NSSat, SSat, toNSere_iff aps w r, toNSere_iff aps w s]
  | .andLM r s, i, j => by
      simp [toNSere, NSSat, SSat, toNSere_iff aps w r, toNSere_iff aps w s]
  | .andNLM r s, i, j => by
      simp only [toNSere, NSSat, SSat, toNSere_iff aps w r, toNSere_iff aps w s]
  | .concat r s, i, j => by
      simp only [toNSere, NSSat, SSat, toNSere_iff aps w r, toNSere_iff aps w s]
  | .fusion r s, i, j => by
      simp only [toNSere, NSSat, SSat, toNSere_iff aps w r, toNSere_iff aps w s]
  | .star r lo hi, i, j => by
      simp only [toNSere, NSSat, SSat, NInRange, InRange]
      constructor
      · rintro ⟨n, hn, h⟩
        exact ⟨n, hn, (iter_congr (fun a b => toNSere_iff aps w r a b) n i j).mp h⟩
      · rintro ⟨n, hn, h⟩
        exact ⟨n, hn, (iter_congr (fun a b => toNSere_iff aps w r a b) n i j).mpr h⟩
  | .firstMatch r, i, j => by
      simp only [toNSere, NSSat, SSat, toNSere_iff aps w r]
  | .fplus r, i, j => by
      simp only [toNSere, NSSat, SSat,
        fiter_congr (fun a b => toNSere_iff aps w r a b)]

theorem BoolF.eval_congr (v v' : Valuation) :
    ∀ b : BoolF, (∀ s, BoolF.Occurs s b → v' s = v s) → b.eval v' = b.eval v
  | .tt, _ | .ff, _ => rfl
  | .ap p, h => h p rfl
  | .not a, h => by simp [BoolF.eval, BoolF.eval_congr v v' a h]
  | .and a b, h | .or a b, h | .xor a b, h | .implies a b, h | .equiv a b, h => by
      simp only [BoolF.eval, BoolF.eval_congr v v' a (fun s hs => h s (Or.inl hs)),
        BoolF.eval_congr v v' b (fun s hs => h s (Or.inr hs))]

theorem Iter_congr {P Q : Nat → Nat → Prop} (lo hi : Nat)
    (h : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → (P a b ↔ Q a b)) :
    ∀ n i j, lo ≤ i → j ≤ hi → (Iter P n i j ↔ Iter Q n i j)
  | 0, i, j, _, _ => Iff.rfl
  | n + 1, i, j, hi', hj => by
      simp only [Iter]
      constructor
      · rintro ⟨k, h1, h2, hp, hr⟩
        exact ⟨k, h1, h2, (h i k hi' h1 (by omega)).mp hp,
          (Iter_congr lo hi h n k j (by omega) hj).mp hr⟩
      · rintro ⟨k, h1, h2, hp, hr⟩
        exact ⟨k, h1, h2, (h i k hi' h1 (by omega)).mpr hp,
          (Iter_congr lo hi h n k j (by omega) hj).mpr hr⟩

theorem FIter_congr {P Q : Nat → Nat → Prop} (lo hi : Nat)
    (h : ∀ a b, lo ≤ a → a < b → b ≤ hi → (P a b ↔ Q a b)) :
    ∀ n i j, lo ≤ i → j ≤ hi → (FIter P n i j ↔ FIter Q n i j)
  | 0, i, j, _, _ => Iff.rfl
  | n + 1, i, j, hi', hj => by
      simp only [FIter]
      constructor
      · rintro ⟨k, h1, h2, hp, hr⟩
        exact ⟨k, h1, h2, (h i (k + 1) hi' (by omega) (by omega)).mp hp,
          (FIter_congr lo hi h n k j (by omega) hj).mp hr⟩
      · rintro ⟨k, h1, h2, hp, hr⟩
        exact ⟨k, h1, h2, (h i (k + 1) hi' (by omega) (by omega)).mpr hp,
          (FIter_congr lo hi h n k j (by omega) hj).mpr hr⟩

/-- A SERE match depends only on the propositions of the SERE at the
positions of the segment. -/
theorem SSat_congr (w w' : Word) :
    ∀ (r : Sere) (i j : Nat), (∀ m s, i ≤ m → m < j → Sere.Occurs s r → w' m s = w m s) →
      (SSat w' i j r ↔ SSat w i j r)
  | .bool b, i, j, h => by
      simp only [SSat]
      constructor
      · rintro ⟨rfl, hb⟩
        exact ⟨rfl, by rw [← hb]; exact (BoolF.eval_congr _ _ b (fun s hs =>
          h i s (Nat.le_refl _) (by omega) hs)).symm⟩
      · rintro ⟨rfl, hb⟩
        exact ⟨rfl, by rw [← hb]; exact BoolF.eval_congr _ _ b (fun s hs =>
          h i s (Nat.le_refl _) (by omega) hs)⟩
  | .or r s, i, j, h => by
      simp only [SSat, SSat_congr w w' r i j (fun m s hm1 hm2 hs => h m s hm1 hm2 (Or.inl hs)),
        SSat_congr w w' s i j (fun m s hm1 hm2 hs => h m s hm1 hm2 (Or.inr hs))]
  | .andLM r s, i, j, h => by
      simp only [SSat, SSat_congr w w' r i j (fun m s hm1 hm2 hs => h m s hm1 hm2 (Or.inl hs)),
        SSat_congr w w' s i j (fun m s hm1 hm2 hs => h m s hm1 hm2 (Or.inr hs))]
  | .andNLM r s, i, j, h => by
      simp only [SSat]
      constructor
      · rintro ⟨k, h1, h2, hh⟩
        refine ⟨k, h1, h2, ?_⟩
        rwa [SSat_congr w w' r i j (fun m s hm1 hm2 hs => h m s hm1 hm2 (Or.inl hs)),
          SSat_congr w w' s i j (fun m s hm1 hm2 hs => h m s hm1 hm2 (Or.inr hs)),
          SSat_congr w w' r i k (fun m s hm1 hm2 hs => h m s hm1 (by omega) (Or.inl hs)),
          SSat_congr w w' s i k (fun m s hm1 hm2 hs => h m s hm1 (by omega) (Or.inr hs))] at hh
      · rintro ⟨k, h1, h2, hh⟩
        refine ⟨k, h1, h2, ?_⟩
        rwa [SSat_congr w w' r i j (fun m s hm1 hm2 hs => h m s hm1 hm2 (Or.inl hs)),
          SSat_congr w w' s i j (fun m s hm1 hm2 hs => h m s hm1 hm2 (Or.inr hs)),
          SSat_congr w w' r i k (fun m s hm1 hm2 hs => h m s hm1 (by omega) (Or.inl hs)),
          SSat_congr w w' s i k (fun m s hm1 hm2 hs => h m s hm1 (by omega) (Or.inr hs))]
  | .concat r s, i, j, h => by
      simp only [SSat]
      constructor
      · rintro ⟨k, h1, h2, a, b⟩
        exact ⟨k, h1, h2,
          (SSat_congr w w' r i k (fun m s hm1 hm2 hs => h m s hm1 (by omega) (Or.inl hs))).mp a,
          (SSat_congr w w' s k j (fun m s hm1 hm2 hs => h m s (by omega) hm2 (Or.inr hs))).mp b⟩
      · rintro ⟨k, h1, h2, a, b⟩
        exact ⟨k, h1, h2,
          (SSat_congr w w' r i k (fun m s hm1 hm2 hs => h m s hm1 (by omega) (Or.inl hs))).mpr a,
          (SSat_congr w w' s k j (fun m s hm1 hm2 hs => h m s (by omega) hm2 (Or.inr hs))).mpr b⟩
  | .fusion r s, i, j, h => by
      simp only [SSat]
      constructor
      · rintro ⟨k, h1, h2, a, b⟩
        exact ⟨k, h1, h2,
          (SSat_congr w w' r i (k + 1) (fun m s hm1 hm2 hs =>
            h m s hm1 (by omega) (Or.inl hs))).mp a,
          (SSat_congr w w' s k j (fun m s hm1 hm2 hs => h m s (by omega) hm2 (Or.inr hs))).mp b⟩
      · rintro ⟨k, h1, h2, a, b⟩
        exact ⟨k, h1, h2,
          (SSat_congr w w' r i (k + 1) (fun m s hm1 hm2 hs =>
            h m s hm1 (by omega) (Or.inl hs))).mpr a,
          (SSat_congr w w' s k j (fun m s hm1 hm2 hs => h m s (by omega) hm2 (Or.inr hs))).mpr b⟩
  | .star r lo hi, i, j, h => by
      simp only [SSat]
      have hc := Iter_congr (P := fun a b => SSat w' a b r) (Q := fun a b => SSat w a b r) i j
        (fun a b ha hab hb => SSat_congr w w' r a b (fun m s hm1 hm2 hs =>
          h m s (by omega) (by omega) hs))
      constructor
      · rintro ⟨n, hn, hh⟩; exact ⟨n, hn, (hc n i j (Nat.le_refl _) (Nat.le_refl _)).mp hh⟩
      · rintro ⟨n, hn, hh⟩; exact ⟨n, hn, (hc n i j (Nat.le_refl _) (Nat.le_refl _)).mpr hh⟩
  | .firstMatch r, i, j, h => by
      simp only [SSat]
      constructor
      · rintro ⟨a, b⟩
        refine ⟨(SSat_congr w w' r i j h).mp a, fun k hk1 hk2 hk => b k hk1 hk2 ?_⟩
        exact (SSat_congr w w' r i k (fun m s hm1 hm2 hs => h m s hm1 (by omega) hs)).mpr hk
      · rintro ⟨a, b⟩
        refine ⟨(SSat_congr w w' r i j h).mpr a, fun k hk1 hk2 hk => b k hk1 hk2 ?_⟩
        exact (SSat_congr w w' r i k (fun m s hm1 hm2 hs => h m s hm1 (by omega) hs)).mp hk
  | .fplus r, i, j, h => by
      simp only [SSat]
      have hc := FIter_congr (P := fun a b => SSat w' a b r) (Q := fun a b => SSat w a b r) i j
        (fun a b ha hab hb => SSat_congr w w' r a b (fun m s hm1 hm2 hs =>
          h m s (by omega) (by omega) hs))
      constructor
      · rintro ⟨n, hh⟩; exact ⟨n, (hc _ i j (Nat.le_refl _) (Nat.le_refl _)).mp hh⟩
      · rintro ⟨n, hh⟩; exact ⟨n, (hc _ i j (Nat.le_refl _) (Nat.le_refl _)).mpr hh⟩

/-- Over the index word of a proposition list containing the SERE's
propositions, the numbered SERE means the source SERE. -/
theorem toNSere_index (aps : List String) (w : Word) (r : Sere)
    (haps : ∀ p, Sere.Occurs p r → p ∈ aps) (i j : Nat) :
    NSSat (indexWord aps w) i j (toNSere aps r) ↔ SSat w i j r := by
  rw [toNSere_iff]
  apply SSat_congr
  intro m s _ _ hs
  simp [indexWord, getElem?_indexOf aps s (haps s hs)]

theorem closure_index (aps : List String) (w : Word) (r : Sere)
    (haps : ∀ p, Sere.Occurs p r → p ∈ aps) (i : Nat) :
    NClosureSat (indexWord aps w) i (toNSere aps r) ↔ ClosureSat w i r := by
  unfold NClosureSat ClosureSat
  simp only [toNSere_index aps w r haps]
  apply or_congr Iff.rfl
  constructor
  · intro h k hk
    obtain ⟨w'', j, hag, hkj, hm⟩ := h k hk
    let w' : Word := fun m s => if m ≤ k then w m s else w'' m (indexOf aps s)
    refine ⟨w', j, fun m hm1 hm2 => by simp [w', hm2], hkj, ?_⟩
    rw [toNSere_iff] at hm
    refine (SSat_congr _ _ r i j (fun m s hm1 _ hs => ?_)).mp hm
    simp only [w']
    split
    · rename_i hmk
      rw [hag m hm1 hmk]
      simp [indexWord, getElem?_indexOf aps s (haps s hs)]
    · rfl
  · intro h k hk
    obtain ⟨w', j, hag, hkj, hm⟩ := h k hk
    refine ⟨indexWord aps w', j, fun m hm1 hm2 => ?_, hkj, (toNSere_index aps w' r haps i j).mpr hm⟩
    funext p
    simp only [indexWord, hag m hm1 hm2]

/-! ## The translation to NNF -/

/-- The meaning of `φ` with polarity `pos`. -/
def polSat (w : Word) (i : Nat) (φ : LTL) (pos : Bool) : Prop :=
  if pos then Sat w i φ else ¬ Sat w i φ

open Nnf in
/-- `toNnf` keeps the meaning, for propositions listed in `aps`. -/
theorem toNnf_correct (aps : List String) (w : Word) (φ : LTL)
    (haps : ∀ p, LTL.Occurs p φ → p ∈ aps) :
    ∀ (pos : Bool) (i : Nat),
      Nnf.Sat (indexWord aps w) i (toNnf aps pos φ) ↔ polSat w i φ pos := by
  induction φ with
  | tt => intro pos i; cases pos <;> simp [toNnf, polSat, Nnf.Sat, Ltl2tgba.Sat]
  | ff => intro pos i; cases pos <;> simp [toNnf, polSat, Nnf.Sat, Ltl2tgba.Sat]
  | ap p =>
      intro pos i
      have h := getElem?_indexOf aps p (haps p rfl)
      cases pos <;> simp [toNnf, polSat, Nnf.Sat, Ltl2tgba.Sat, indexWord, h]
  | not a ih =>
      intro pos i
      rw [toNnf, ih haps]
      cases pos <;> simp [polSat, Ltl2tgba.Sat]
  | and a b iha ihb =>
      have ha := iha fun p h => haps p (Or.inl h)
      have hb := ihb fun p h => haps p (Or.inr h)
      intro pos i
      cases pos <;> simp only [toNnf, sat_mkAnd, sat_mkOr, ha, hb, polSat, Ltl2tgba.Sat,
        ite_true, Bool.false_eq_true, ite_false]
      exact Classical.not_and_iff_not_or_not.symm
  | or a b iha ihb =>
      have ha := iha fun p h => haps p (Or.inl h)
      have hb := ihb fun p h => haps p (Or.inr h)
      intro pos i
      cases pos <;> simp only [toNnf, sat_mkAnd, sat_mkOr, ha, hb, polSat, Ltl2tgba.Sat,
        ite_true, Bool.false_eq_true, ite_false]
      exact not_or.symm
  | xor a b iha ihb =>
      have ha := iha fun p h => haps p (Or.inl h)
      have hb := ihb fun p h => haps p (Or.inr h)
      intro pos i
      cases pos <;> simp only [toNnf, sat_mkAnd, sat_mkOr, ha, hb, polSat, Ltl2tgba.Sat,
        ite_true, Bool.false_eq_true, ite_false]
      · by_cases h1 : Ltl2tgba.Sat w i a <;> by_cases h2 : Ltl2tgba.Sat w i b <;> simp [h1, h2]
      · by_cases h1 : Ltl2tgba.Sat w i a <;> by_cases h2 : Ltl2tgba.Sat w i b <;> simp [h1, h2]
  | implies a b iha ihb =>
      have ha := iha fun p h => haps p (Or.inl h)
      have hb := ihb fun p h => haps p (Or.inr h)
      intro pos i
      cases pos <;> simp only [toNnf, sat_mkAnd, sat_mkOr, ha, hb, polSat, Ltl2tgba.Sat,
        ite_true, Bool.false_eq_true, ite_false]
      · by_cases h1 : Ltl2tgba.Sat w i a <;> by_cases h2 : Ltl2tgba.Sat w i b <;> simp [h1, h2]
      · by_cases h1 : Ltl2tgba.Sat w i a <;> by_cases h2 : Ltl2tgba.Sat w i b <;> simp [h1, h2]
  | equiv a b iha ihb =>
      have ha := iha fun p h => haps p (Or.inl h)
      have hb := ihb fun p h => haps p (Or.inr h)
      intro pos i
      cases pos <;> simp only [toNnf, sat_mkAnd, sat_mkOr, ha, hb, polSat, Ltl2tgba.Sat,
        ite_true, Bool.false_eq_true, ite_false]
      · by_cases h1 : Ltl2tgba.Sat w i a <;> by_cases h2 : Ltl2tgba.Sat w i b <;> simp [h1, h2]
      · by_cases h1 : Ltl2tgba.Sat w i a <;> by_cases h2 : Ltl2tgba.Sat w i b <;> simp [h1, h2]
  | next a ih =>
      intro pos i
      rw [toNnf, sat_mkNext, ih haps]
      cases pos <;> rfl
  | strongNext a ih =>
      intro pos i
      rw [toNnf, sat_mkNext, ih haps]
      cases pos <;> rfl
  | eventually a ih =>
      intro pos i
      have ha := ih haps
      cases pos
      · simp only [toNnf, Bool.false_eq_true, ite_false, sat_mkRelease, sat_release, polSat,
          Ltl2tgba.Sat]
        simp only [ha, polSat, Bool.false_eq_true, ite_false]
        rw [eventually_iff_untilP, not_untilP]
        simp [Nnf.Sat]
      · simp only [toNnf, ite_true, sat_mkUntil, sat_until, polSat, Ltl2tgba.Sat]
        simp only [ha, polSat, ite_true]
        rw [eventually_iff_untilP]
        rfl
  | always a ih =>
      intro pos i
      have ha := ih haps
      cases pos
      · simp only [toNnf, Bool.false_eq_true, ite_false, sat_mkUntil, sat_until, polSat,
          Ltl2tgba.Sat]
        simp only [ha, polSat, Bool.false_eq_true, ite_false]
        rw [always_iff_releaseP, not_releaseP]
        simp [Nnf.Sat]
      · simp only [toNnf, ite_true, sat_mkRelease, sat_release, polSat, Ltl2tgba.Sat]
        simp only [ha, polSat, ite_true]
        rw [always_iff_releaseP]
        rfl
  | U a b iha ihb =>
      have ha := iha fun p h => haps p (Or.inl h)
      have hb := ihb fun p h => haps p (Or.inr h)
      intro pos i
      cases pos
      · simp only [toNnf, Bool.false_eq_true, ite_false, sat_mkRelease, sat_release, polSat]
        simp only [ha, hb, polSat, Bool.false_eq_true, ite_false]
        exact (not_untilP _ _ i).symm
      · simp only [toNnf, ite_true, sat_mkUntil, sat_until, polSat]
        simp only [ha, hb, polSat, ite_true]
        rfl
  | R a b iha ihb =>
      have ha := iha fun p h => haps p (Or.inl h)
      have hb := ihb fun p h => haps p (Or.inr h)
      intro pos i
      cases pos
      · simp only [toNnf, Bool.false_eq_true, ite_false, sat_mkUntil, sat_until, polSat]
        simp only [ha, hb, polSat, Bool.false_eq_true, ite_false]
        exact (not_releaseP _ _ i).symm
      · simp only [toNnf, ite_true, sat_mkRelease, sat_release, polSat]
        simp only [ha, hb, polSat, ite_true]
        rfl
  | W a b iha ihb =>
      have ha := iha fun p h => haps p (Or.inl h)
      have hb := ihb fun p h => haps p (Or.inr h)
      intro pos i
      cases pos
      · simp only [toNnf, Bool.false_eq_true, ite_false, sat_mkUntil, sat_until]
        have : UntilP (fun k => Nnf.Sat (indexWord aps w) k (toNnf aps false b))
            (fun k => Nnf.Sat (indexWord aps w) k
              (mkAnd (toNnf aps false a) (toNnf aps false b))) i ↔
            UntilP (fun k => ¬ (fun k => Ltl2tgba.Sat w k b) k)
              (fun k => ¬ (fun k => Ltl2tgba.Sat w k a ∨ Ltl2tgba.Sat w k b) k) i := by
          simp only [sat_mkAnd, ha, hb, polSat, Bool.false_eq_true, ite_false, not_or]
        rw [this, ← not_releaseP, ← weakUntil_iff_releaseP]
        rfl
      · simp only [toNnf, ite_true, sat_mkRelease, sat_release, sat_mkOr]
        simp only [ha, hb, polSat, ite_true]
        rw [← weakUntil_iff_releaseP]
        rfl
  | M a b iha ihb =>
      have ha := iha fun p h => haps p (Or.inl h)
      have hb := ihb fun p h => haps p (Or.inr h)
      intro pos i
      cases pos
      · simp only [toNnf, Bool.false_eq_true, ite_false, sat_mkRelease, sat_release]
        have : ReleaseP (fun k => Nnf.Sat (indexWord aps w) k (toNnf aps false b))
            (fun k => Nnf.Sat (indexWord aps w) k
              (mkOr (toNnf aps false a) (toNnf aps false b))) i ↔
            ReleaseP (fun k => ¬ (fun k => Ltl2tgba.Sat w k b) k)
              (fun k => ¬ (fun k => Ltl2tgba.Sat w k a ∧ Ltl2tgba.Sat w k b) k) i := by
          simp only [sat_mkOr, ha, hb, polSat, Bool.false_eq_true, ite_false,
            Classical.not_and_iff_not_or_not]
        rw [this, ← not_untilP]
        simp only [polSat, Bool.false_eq_true, ite_false, Ltl2tgba.Sat, UntilP]
        constructor
        · rintro h ⟨j, hj, h1, h2, h3⟩; exact h ⟨j, hj, ⟨h1, h2⟩, h3⟩
        · rintro h ⟨j, hj, ⟨h1, h2⟩, h3⟩; exact h ⟨j, hj, h1, h2, h3⟩
      · simp only [toNnf, ite_true, sat_mkUntil, sat_until]
        simp only [sat_mkAnd, ha, hb, polSat, ite_true, Ltl2tgba.Sat, UntilP]
        constructor
        · rintro ⟨j, hj, ⟨h1, h2⟩, h3⟩; exact ⟨j, hj, h1, h2, h3⟩
        · rintro ⟨j, hj, h1, h2, h3⟩; exact ⟨j, hj, ⟨h1, h2⟩, h3⟩
  | closure r =>
      intro pos i
      have hr := closure_index aps w r (fun p h => haps p h) i
      cases pos
      · simp only [toNnf, Bool.false_eq_true, ite_false, Nnf.Sat, polSat, Ltl2tgba.Sat, hr]
      · simp only [toNnf, ite_true, Nnf.Sat, polSat, Ltl2tgba.Sat, hr]
  | econcat r f ih =>
      have hr := toNSere_index aps w r (fun p h => haps p (Or.inl h))
      have hf := ih (fun p h => haps p (Or.inr h))
      intro pos i
      cases pos
      · simp only [toNnf, Bool.false_eq_true, ite_false, Nnf.Sat, polSat, Ltl2tgba.Sat, hr, hf]
        constructor
        · rintro h ⟨k, hk, hm, hs⟩; exact h k hk hm hs
        · intro h k hk hm hs; exact h ⟨k, hk, hm, hs⟩
      · simp only [toNnf, ite_true, Nnf.Sat, polSat, Ltl2tgba.Sat, hr, hf]
  | uconcat r f ih =>
      have hr := toNSere_index aps w r (fun p h => haps p (Or.inl h))
      have hf := ih (fun p h => haps p (Or.inr h))
      intro pos i
      cases pos
      · simp only [toNnf, Bool.false_eq_true, ite_false, Nnf.Sat, polSat, Ltl2tgba.Sat, hr, hf]
        constructor
        · rintro ⟨k, hk, hm, hs⟩ h; exact hs (h k hk hm)
        · intro h
          refine Classical.byContradiction fun hn => h fun k hk hm => ?_
          exact Classical.byContradiction fun hs => hn ⟨k, hk, hm, hs⟩
      · simp only [toNnf, ite_true, Nnf.Sat, polSat, Ltl2tgba.Sat, hr, hf]

end Ltl2tgba
