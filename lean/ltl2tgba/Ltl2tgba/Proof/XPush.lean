/-
Module: Proofs — moving `X` outwards

`xpush_sat`: the rewriter of `Impl/XPush.lean` keeps the meaning of a
formula at every position of every word.

`isEv` and `isUn` are sound for the semantic classes `EvP` (holding at a
position implies holding at every earlier one) and `UnP` (holding at a
position implies holding at every later one).  The `X`-pulling rules
follow from shifting an until or release by one position
(`untilP_shift`, `releaseP_shift`); the rules for suspendable formulas
use that such a formula holds at all positions or at none.  The rules
`F (a U b) = F b`, `G (a R b) = G b`, `e M b = e & b` and `u W b = u | b`
are proved directly (`sat_F_until` … `sat_release_unOr`).
-/

import Ltl2tgba.Impl.XPush
import Ltl2tgba.Proof.Nnf

namespace Ltl2tgba
namespace Nnf

/-- `f` is eventual: it holds at every position before one where it
holds. -/
def EvP (f : Nnf) : Prop := ∀ w i j, i ≤ j → Sat w j f → Sat w i f

/-- `f` is universal: it holds at every position after one where it
holds. -/
def UnP (f : Nnf) : Prop := ∀ w i j, i ≤ j → Sat w i f → Sat w j f

theorem isEv_sound : ∀ f : Nnf, isEv f = true → EvP f
  | .tt, _ => fun _ _ _ _ _ => trivial
  | .ff, _ => fun _ _ _ _ h => h
  | .and a b, h => by
      simp only [isEv, Bool.and_eq_true] at h
      intro w i j hij hj
      exact ⟨isEv_sound a h.1 w i j hij hj.1, isEv_sound b h.2 w i j hij hj.2⟩
  | .or a b, h => by
      simp only [isEv, Bool.and_eq_true] at h
      intro w i j hij hj
      rcases hj with hj | hj
      · exact Or.inl (isEv_sound a h.1 w i j hij hj)
      · exact Or.inr (isEv_sound b h.2 w i j hij hj)
  | .next a, h => by
      simp only [isEv] at h
      intro w i j hij hj
      exact isEv_sound a h w (i + 1) (j + 1) (by omega) hj
  | .R a b, h => by
      simp only [isEv, Bool.and_eq_true] at h
      intro w i j hij hj m hm
      by_cases hmj : m ≤ j
      · have hbj : Sat w j b := by
          rcases hj j (Nat.le_refl _) with hb | ⟨k, hk1, hk2, _⟩
          · exact hb
          · omega
        exact Or.inl (isEv_sound b h.2 w m j hmj hbj)
      · rcases hj m (by omega) with hb | ⟨k, hk1, hk2, hk⟩
        · exact Or.inl hb
        · exact Or.inr ⟨k, by omega, hk2, hk⟩
  | .U a b, h => by
      simp only [isEv, Bool.or_eq_true, beq_iff_eq] at h
      intro w i j hij hj
      rcases h with rfl | h
      · obtain ⟨m, hm, hb, _⟩ := hj
        exact ⟨m, by omega, hb, fun _ _ _ => trivial⟩
      · obtain ⟨m, hm, hb, _⟩ := hj
        exact ⟨i, Nat.le_refl _, isEv_sound b h w i m (by omega) hb,
          fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
  | .lit _ _, h | .econcat _ _ _, h | .uconcat _ _, h | .closure _, h
  | .nclosure _ _, h => by simp [isEv] at h

theorem isUn_sound : ∀ f : Nnf, isUn f = true → UnP f
  | .tt, _ => fun _ _ _ _ _ => trivial
  | .ff, _ => fun _ _ _ _ h => h
  | .and a b, h => by
      simp only [isUn, Bool.and_eq_true] at h
      intro w i j hij hi
      exact ⟨isUn_sound a h.1 w i j hij hi.1, isUn_sound b h.2 w i j hij hi.2⟩
  | .or a b, h => by
      simp only [isUn, Bool.and_eq_true] at h
      intro w i j hij hi
      rcases hi with hi | hi
      · exact Or.inl (isUn_sound a h.1 w i j hij hi)
      · exact Or.inr (isUn_sound b h.2 w i j hij hi)
  | .next a, h => by
      simp only [isUn] at h
      intro w i j hij hi
      exact isUn_sound a h w (i + 1) (j + 1) (by omega) hi
  | .U a b, h => by
      simp only [isUn, Bool.and_eq_true] at h
      intro w i j hij hi
      obtain ⟨m, hm, hb, ha⟩ := hi
      by_cases hjm : j ≤ m
      · exact ⟨m, hjm, hb, fun k hk1 hk2 => ha k (by omega) hk2⟩
      · exact ⟨j, Nat.le_refl _, isUn_sound b h.2 w m j (by omega) hb,
          fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
  | .R a b, h => by
      simp only [isUn, Bool.or_eq_true, beq_iff_eq] at h
      intro w i j hij hi
      rcases h with rfl | h
      · intro m hm
        rcases hi m (by omega) with hb | ⟨_, _, _, hk⟩
        · exact Or.inl hb
        · exact hk.elim
      · have hbi : Sat w i b := by
          rcases hi i (Nat.le_refl _) with hb | ⟨k, hk1, hk2, _⟩
          · exact hb
          · omega
        intro m hm
        exact Or.inl (isUn_sound b h w i m (by omega) hbi)
  | .lit _ _, h | .econcat _ _ _, h | .uconcat _ _, h | .closure _, h
  | .nclosure _ _, h => by simp [isUn] at h

/-- A suspendable formula holds at all positions of a word or at none. -/
theorem isSusp_sat {f : Nnf} (h : isSusp f = true) (w : IWord) (i j : Nat) :
    Sat w i f ↔ Sat w j f := by
  simp only [isSusp, Bool.and_eq_true] at h
  have he := isEv_sound f h.1
  have hu := isUn_sound f h.2
  by_cases hij : i ≤ j
  · exact ⟨hu w i j hij, he w i j hij⟩
  · exact ⟨he w j i (by omega), hu w j i (by omega)⟩

theorem unX_sat {f g : Nnf} (h : unX f = some g) (w : IWord) (k : Nat) :
    Sat w k f ↔ Sat w (k + 1) g := by
  cases f <;> simp only [unX, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    exact Iff.rfl

/-! ## Shifting until and release -/

theorem untilP_shift {A B A' B' : Nat → Prop} (hA : ∀ k, A k ↔ A' (k + 1))
    (hB : ∀ k, B k ↔ B' (k + 1)) (i : Nat) : UntilP A B i ↔ UntilP A' B' (i + 1) := by
  unfold UntilP
  constructor
  · rintro ⟨j, hj, hb, ha⟩
    refine ⟨j + 1, by omega, (hB j).mp hb, fun k hk1 hk2 => ?_⟩
    have := (hA (k - 1)).mp (ha (k - 1) (by omega) (by omega))
    rwa [show k - 1 + 1 = k by omega] at this
  · rintro ⟨j, hj, hb, ha⟩
    refine ⟨j - 1, by omega, (hB (j - 1)).mpr (by rwa [show j - 1 + 1 = j by omega]),
      fun k hk1 hk2 => (hA k).mpr (ha (k + 1) (by omega) (by omega))⟩

theorem releaseP_shift {A B A' B' : Nat → Prop} (hA : ∀ k, A k ↔ A' (k + 1))
    (hB : ∀ k, B k ↔ B' (k + 1)) (i : Nat) :
    ReleaseP A B i ↔ ReleaseP A' B' (i + 1) := by
  unfold ReleaseP
  constructor
  · intro h j hj
    rcases h (j - 1) (by omega) with hb | ⟨k, hk1, hk2, ha⟩
    · exact Or.inl (by have := (hB (j - 1)).mp hb; rwa [show j - 1 + 1 = j by omega] at this)
    · exact Or.inr ⟨k + 1, by omega, by omega, (hA k).mp ha⟩
  · intro h j hj
    rcases h (j + 1) (by omega) with hb | ⟨k, hk1, hk2, ha⟩
    · exact Or.inl ((hB j).mpr hb)
    · refine Or.inr ⟨k - 1, by omega, by omega, (hA (k - 1)).mpr ?_⟩
      rwa [show k - 1 + 1 = k by omega]

/-! ## The rules -/

theorem sat_xAnd (w : IWord) (i : Nat) (a b : Nnf) :
    Sat w i (xAnd a b) ↔ Sat w i a ∧ Sat w i b := by
  unfold xAnd
  split
  · rw [sat_mkNext, sat_mkAnd]; exact Iff.rfl
  · exact sat_mkAnd w i a b

theorem sat_xOr (w : IWord) (i : Nat) (a b : Nnf) :
    Sat w i (xOr a b) ↔ Sat w i a ∨ Sat w i b := by
  unfold xOr
  split
  · rw [sat_mkNext, sat_mkOr]; exact Iff.rfl
  · exact sat_mkOr w i a b

theorem sat_xNext (w : IWord) (i : Nat) (a : Nnf) :
    Sat w i (xNext a) ↔ Sat w (i + 1) a := by
  unfold xNext
  split
  · rename_i h; exact isSusp_sat h w i (i + 1)
  · exact sat_mkNext w i a

theorem sat_untilX (w : IWord) (i : Nat) (a b : Nnf) :
    Sat w i (untilX a b) ↔ Sat w i (.U a b) := by
  unfold untilX
  split
  · split
    · rename_i a' b' ha hb
      rw [sat_mkNext, sat_mkUntil, sat_until, sat_until]
      exact (untilP_shift (unX_sat ha w) (unX_sat hb w) i).symm
    · split
      · split
        · rename_i b' hq
          rw [sat_mkNext, sat_mkUntil, sat_until, sat_until]
          exact (untilP_shift (fun k => isSusp_sat hq w k (k + 1)) (fun _ => Iff.rfl) i).symm
        · exact sat_mkUntil _ _ _ _
      · exact sat_mkUntil _ _ _ _
  · exact sat_mkUntil _ _ _ _

theorem sat_releaseX (w : IWord) (i : Nat) (a b : Nnf) :
    Sat w i (releaseX a b) ↔ Sat w i (.R a b) := by
  unfold releaseX
  split
  · split
    · rename_i a' b' ha hb
      rw [sat_mkNext, sat_mkRelease, sat_release, sat_release]
      exact (releaseP_shift (unX_sat ha w) (unX_sat hb w) i).symm
    · split
      · split
        · rename_i b' hq
          rw [sat_mkNext, sat_mkRelease, sat_release, sat_release]
          exact (releaseP_shift (fun k => isSusp_sat hq w k (k + 1))
            (fun _ => Iff.rfl) i).symm
        · exact sat_mkRelease _ _ _ _
      · exact sat_mkRelease _ _ _ _
  · exact sat_mkRelease _ _ _ _

/-- `F (a U b) = F b`. -/
theorem sat_F_until (w : IWord) (i : Nat) (a b : Nnf) :
    Sat w i (.U .tt b) ↔ Sat w i (.U .tt (.U a b)) := by
  constructor
  · rintro ⟨j, hj, hb, _⟩
    exact ⟨j, hj, ⟨j, Nat.le_refl _, hb, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩,
      fun _ _ _ => trivial⟩
  · rintro ⟨j, hj, ⟨m, hm, hb, _⟩, _⟩
    exact ⟨m, by omega, hb, fun _ _ _ => trivial⟩

/-- `G (a R b) = G b`. -/
theorem sat_G_release (w : IWord) (i : Nat) (a b : Nnf) :
    Sat w i (.R .ff b) ↔ Sat w i (.R .ff (.R a b)) := by
  constructor
  · intro h j hj
    refine Or.inl fun m hm => ?_
    rcases h m (by omega) with hb | ⟨_, _, _, hk⟩
    · exact Or.inl hb
    · exact hk.elim
  · intro h j hj
    rcases h j hj with hr | ⟨_, _, _, hk⟩
    · rcases hr j (Nat.le_refl _) with hb | ⟨k, hk1, hk2, _⟩
      · exact Or.inl hb
      · omega
    · exact hk.elim

/-- `e M b = e & b` for an eventual `e`, in NNF: `b U (e & b)`. -/
theorem sat_until_evAnd (w : IWord) (i : Nat) {e : Nnf} (he : isEv e = true) (b : Nnf) :
    Sat w i (.U b (.and e b)) ↔ Sat w i e ∧ Sat w i b := by
  constructor
  · rintro ⟨j, hj, ⟨hej, hbj⟩, hb⟩
    refine ⟨isEv_sound e he w i j hj hej, ?_⟩
    by_cases hij : i < j
    · exact hb i (Nat.le_refl _) hij
    · have : j = i := by omega
      subst this; exact hbj
  · intro h
    exact ⟨i, Nat.le_refl _, h, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

/-- `u W b = u | b` for a universal `u`, in NNF: `b R (u | b)`. -/
theorem sat_release_unOr (w : IWord) (i : Nat) {u : Nnf} (hu : isUn u = true) (b : Nnf) :
    Sat w i (.R b (.or u b)) ↔ Sat w i u ∨ Sat w i b := by
  constructor
  · intro h
    rcases h i (Nat.le_refl _) with h | ⟨k, hk1, hk2, _⟩
    · exact h
    · omega
  · rintro (h | h) j hj
    · exact Or.inl (Or.inl (isUn_sound u hu w i j hj h))
    · by_cases hij : i < j
      · exact Or.inr ⟨i, Nat.le_refl _, hij, h⟩
      · have : j = i := by omega
        subst this; exact Or.inl (Or.inr h)

theorem sat_xUntil (w : IWord) (i : Nat) (a b : Nnf) :
    Sat w i (xUntil a b) ↔ Sat w i (.U a b) := by
  unfold xUntil
  split
  · rename_i hb
    constructor
    · intro h; exact ⟨i, Nat.le_refl _, h, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
    · rintro ⟨j, hj, h, _⟩; exact isEv_sound b hb w i j hj h
  · split
    · rw [sat_mkUntil]; exact sat_F_until _ _ _ _
    · split
      · rename_i h
        obtain ⟨rfl, he⟩ := h
        rw [sat_mkAnd]; exact (sat_until_evAnd w i he _).symm
      · exact sat_untilX _ _ _ _
    · exact sat_untilX _ _ _ _

theorem sat_xRelease (w : IWord) (i : Nat) (a b : Nnf) :
    Sat w i (xRelease a b) ↔ Sat w i (.R a b) := by
  unfold xRelease
  split
  · rename_i hb
    constructor
    · intro h j hj; exact Or.inl (isUn_sound b hb w i j hj h)
    · intro h
      rcases h i (Nat.le_refl _) with h | ⟨k, hk1, hk2, _⟩
      · exact h
      · omega
  · split
    · rw [sat_mkRelease]; exact sat_G_release _ _ _ _
    · split
      · rename_i h
        obtain ⟨rfl, hu⟩ := h
        rw [sat_mkOr]; exact (sat_release_unOr w i hu _).symm
      · exact sat_releaseX _ _ _ _
    · exact sat_releaseX _ _ _ _

/-! ## Passes -/

theorem sat_pass : ∀ (f : Nnf) (w : IWord) (i : Nat), Sat w i (pass f) ↔ Sat w i f := by
  intro f
  induction f with
  | tt | ff | lit _ _ | closure _ | nclosure _ _ => intro w i; exact Iff.rfl
  | and a b iha ihb => intro w i; rw [pass, sat_xAnd, iha, ihb]; exact Iff.rfl
  | or a b iha ihb => intro w i; rw [pass, sat_xOr, iha, ihb]; exact Iff.rfl
  | next a ih => intro w i; rw [pass, sat_xNext, ih]; exact Iff.rfl
  | U a b iha ihb => intro w i; rw [pass, sat_xUntil]; simp only [Sat, iha, ihb]
  | R a b iha ihb => intro w i; rw [pass, sat_xRelease]; simp only [Sat, iha, ihb]
  | econcat m r f ih => intro w i; simp only [pass, Sat, ih]
  | uconcat r f ih => intro w i; simp only [pass, Sat, ih]

theorem sat_passIter : ∀ (n : Nat) (f : Nnf) (w : IWord) (i : Nat),
    Sat w i (passIter n f) ↔ Sat w i f
  | 0, _, _, _ => Iff.rfl
  | n + 1, f, w, i => by
      simp only [passIter]
      split
      · exact Iff.rfl
      · exact (sat_passIter n (pass f) w i).trans (sat_pass f w i)

end Nnf

/-- The rewriter keeps the meaning. -/
theorem xpush_sat (f : Nnf) (w : IWord) (i : Nat) : Nnf.Sat w i (xpush f) ↔ Nnf.Sat w i f :=
  Nnf.sat_passIter xpushFuel f w i

end Ltl2tgba
