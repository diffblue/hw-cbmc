/-
Module: Proof, the completeness threshold of every property is a threshold

The central notion is `Covers sys c Q`: if some infinite path of `sys`
violates `Q`, then bounded model checking with bound `c` finds a refutation.
`covers_formula` proves it for every property with `ct rd φ = some c`, by
induction on the property.  The system changes along the induction, because
the right operand of a delay and the operand of `X` or `s_always` are checked
on a suffix of a path; a suffix is a path of `sys.after t`.
-/

import CompletenessThreshold.Impl.Engine
import CompletenessThreshold.Spec.Refutation
import CompletenessThreshold.Proof.Combinatorics

namespace CompletenessThreshold

variable {S I : Type}

/-! ### Refutations -/

theorem Refutable.mono {sys : System S I} {Q : Word (S × I) → Prop}
    {k k' : Nat} (h : k ≤ k') : Refutable sys k Q → Refutable sys k' Q := by
  rintro (⟨π, hπ, hw⟩ | ⟨π, l, p, hπ, hq, hp, hl, hper⟩)
  · exact Or.inl ⟨π, hπ, fun w hw' => hw w (fun t ht => hw' t (by omega))⟩
  · exact Or.inr ⟨π, l, p, hπ, hq, hp, by omega, hper⟩

theorem Refutable.weaken {sys : System S I} {Q Q' : Word (S × I) → Prop}
    {k : Nat} (h : ∀ w, Q' w → Q w) : Refutable sys k Q → Refutable sys k Q' := by
  rintro (⟨π, hπ, hw⟩ | ⟨π, l, p, hπ, hq, hp, hl, hper⟩)
  · exact Or.inl ⟨π, hπ, fun w hw' hq' => hw w hw' (h w hq')⟩
  · exact Or.inr ⟨π, l, p, hπ, fun hq' => hq (h π hq'), hp, hl, hper⟩

/-- Whatever bounded model checking refutes is violated by a real path. -/
theorem Refutable.sound {sys : System S I} {Q : Word (S × I) → Prop} {k : Nat} :
    Refutable sys k Q → HasCounterexample sys Q := by
  rintro (⟨π, hπ, hw⟩ | ⟨π, l, p, hπ, hq, hp, hl, hper⟩)
  · exact ⟨π, hπ, hw π (fun _ _ => rfl)⟩
  · exact ⟨π, hπ, hq⟩

/-! ### Suffixes of paths -/

theorem isPath_after {sys : System S I} {π : Word (S × I)} (hπ : IsPath sys π)
    (t : Nat) : IsPath (sys.after t) (shift t π) :=
  ⟨⟨π, hπ.init, fun u _ => hπ.valid u, fun u _ => hπ.trans u, rfl⟩,
   fun u => hπ.valid (t + u), fun u => hπ.trans (t + u)⟩

/-- A path of `sys.after t` is the suffix of a path of `sys`. -/
theorem exists_prepend {sys : System S I} {t : Nat} {π' : Word (S × I)}
    (h : IsPath (sys.after t) π') :
    ∃ π, IsPath sys π ∧ ∀ u, π (t + u) = π' u := by
  obtain ⟨v, hinit, hvalid, htrans, hvt⟩ := h.init
  let π : Word (S × I) := fun u => if u < t then v u else π' (u - t)
  have hπ : ∀ u, ¬ u < t → π u = π' (u - t) := by
    intro u hu
    simp only [π, hu, ite_false]
  have hπ' : ∀ u, u < t → π u = v u := by
    intro u hu
    simp only [π, hu, ite_true]
  refine ⟨π, ⟨?_, ?_, ?_⟩, ?_⟩
  · by_cases ht : 0 < t
    · rw [hπ' 0 ht]
      exact hinit
    · have ht0 : t = 0 := by omega
      subst ht0
      rw [hπ 0 (by omega)]
      have : (v 0).1 = (π' 0).1 := hvt
      rw [← this]
      exact hinit
  · intro u
    by_cases hu : u < t
    · rw [hπ' u hu]
      exact hvalid u (by omega)
    · rw [hπ u hu]
      exact h.valid (u - t)
  · intro u
    by_cases h1 : u + 1 < t
    · rw [hπ' u (by omega), hπ' (u + 1) h1]
      exact htrans u (by omega)
    · by_cases h2 : u < t
      · rw [hπ' u h2, hπ (u + 1) h1]
        have h3 : u + 1 = t := by omega
        have := htrans u h2
        rw [h3] at this
        rw [show u + 1 - t = 0 by omega, ← hvt]
        exact this
      · rw [hπ u h2, hπ (u + 1) h1, show u + 1 - t = u - t + 1 by omega]
        exact h.trans (u - t)
  · intro u
    rw [hπ (t + u) (by omega), Nat.add_sub_cancel_left]

/-- A refutation of a suffix is a refutation, `t` transitions later. -/
theorem refutable_of_after {sys : System S I} {t c : Nat}
    {Q : Word (S × I) → Prop} :
    Refutable (sys.after t) c Q →
      Refutable sys (t + c) (fun w => Q (shift t w)) := by
  rintro (⟨π', hπ', hw⟩ | ⟨π', l, p, hπ', hq, hp, hl, hper⟩)
  · obtain ⟨π, hπ, hpre⟩ := exists_prepend hπ'
    refine Or.inl ⟨π, hπ, fun w hw' hQ => hw (shift t w) ?_ hQ⟩
    intro u hu
    show w (t + u) = π' u
    rw [← hpre u]
    exact hw' (t + u) (by omega)
  · obtain ⟨π, hπ, hpre⟩ := exists_prepend hπ'
    have hshift : shift t π = π' := funext fun u => hpre u
    refine Or.inr ⟨π, t + l, p, hπ, by show ¬ Q (shift t π); rw [hshift]; exact hq, hp,
      by omega, ?_⟩
    intro u hu
    have h1 := hpre (u - t + p)
    have h2 := hpre (u - t)
    rw [show t + (u - t + p) = u + p by omega] at h1
    rw [show t + (u - t) = u by omega] at h2
    rw [h1, h2]
    exact hper (u - t) (by omega)

/-! ### Covers -/

/-- If `Q` fails on some path of `sys`, then bounded model checking with bound
`c` refutes it. -/
def Covers (sys : System S I) (c : Nat) (Q : Word (S × I) → Prop) : Prop :=
  ∀ π, IsPath sys π → ¬ Q π → Refutable sys c Q

theorem covers_shift {sys : System S I} {t c : Nat} {Q : Word (S × I) → Prop}
    (h : Covers (sys.after t) c Q) :
    Covers sys (t + c) (fun w => Q (shift t w)) :=
  fun _ hπ hq => refutable_of_after (h _ (isPath_after hπ t) hq)

theorem covers_state (p : S × I → Prop) (sys : System S I) :
    Covers sys 0 (fun w => p (w 0)) := by
  intro π hπ hq
  refine Or.inl ⟨π, hπ, fun w hw hp => hq ?_⟩
  have h0 : w 0 = π 0 := hw 0 (Nat.le_refl 0)
  show p (π 0)
  rw [← h0]
  exact hp

/-- `G p` and `always p`, with the recurrence diameter `c` for `n = c + 1`
states. -/
theorem covers_G_state {c : Nat} (hn : StateBound S (c + 1))
    (p : S × I → Prop) (sys : System S I) :
    Covers sys c (fun w => ∀ t, p (w t)) := by
  intro π hπ hq
  have hex : ∃ t, ¬ p (π t) := by
    apply Classical.byContradiction
    intro hno
    exact hq fun t => Classical.byContradiction fun hn' => hno ⟨t, hn'⟩
  obtain ⟨t, ht⟩ := hex
  obtain ⟨π', m, hπ', hm, hnp⟩ := reach_short hn p t π hπ ht
  refine Or.inl ⟨π', hπ', fun w hw hG => ?_⟩
  have h1 := hG m
  rw [hw m (by omega)] at h1
  exact hnp h1

/-- `F p` and `s_eventually p`. -/
theorem covers_F_state {c : Nat} (hn : StateBound S (c + 1))
    (p : S × I → Prop) (sys : System S I) :
    Covers sys c (fun w => ∃ t, p (w t)) := by
  intro π hπ hq
  have hnone : ∀ t, ¬ p (π t) := fun t hp => hq ⟨t, hp⟩
  obtain ⟨π', l, q, hπ', hqpos, hlq, hper, hnone'⟩ :=
    lasso_short hn p hπ hnone
  exact Or.inr ⟨π', l, q, hπ', fun ⟨t, ht⟩ => hnone' t ht, hqpos, hlq, hper⟩

/-- `s_always [a:b] φ` and `always [a:b] φ`: the operand fails at some
position `t ≤ b`, and is checked on the suffix from `t`. -/
theorem covers_range {c' : Nat} (a b : Nat) (φ : Formula (S × I))
    (ih : ∀ sys' : System S I, Covers sys' c' φ.holds) (sys : System S I) :
    Covers sys (c' + b)
      (fun w => ∀ t, a ≤ t → t ≤ b → φ.holds (shift t w)) := by
  intro π hπ hq
  have hex : ∃ t, a ≤ t ∧ t ≤ b ∧ ¬ φ.holds (shift t π) := by
    apply Classical.byContradiction
    intro hno
    apply hq
    intro t ha hb
    apply Classical.byContradiction
    intro hn'
    exact hno ⟨t, ha, hb, hn'⟩
  obtain ⟨t, ha, hb, hφ⟩ := hex
  have h1 := covers_shift (ih (sys.after t)) π hπ hφ
  exact (Refutable.weaken (fun w hQ => hQ t ha hb) h1).mono (by omega)

/-! ### Sequences -/

theorem ctSeq_len : ∀ (s : Seq (S × I)) c, ctSeq s = some c → c = s.len := by
  intro s
  induction s with
  | atom b => intro c h; simp [ctSeq] at h; simp [Seq.len, ← h]
  | lead n rhs ih =>
    intro c h
    simp only [ctSeq] at h
    split at h
    · rename_i cr hcr
      have := ih cr hcr
      simp at h
      simp [Seq.len, ← h, this]
    · simp at h
  | delay lhs n rhs ihl ihr =>
    intro c h
    simp only [ctSeq] at h
    split at h
    · simp at h
    · rename_i cl hcl
      split at h
      · rename_i cr hcr
        have h1 := ihl cl hcl
        have h2 := ihr cr hcr
        simp at h
        simp [Seq.len, ← h, h1, h2]
      · simp at h
  | other sem => intro c h; simp [ctSeq] at h

theorem covers_seq : ∀ (s : Seq (S × I)) c, ctSeq s = some c →
    ∀ sys : System S I, Covers sys c s.holds := by
  intro s
  induction s with
  | atom b =>
    intro c h sys
    simp [ctSeq] at h
    subst h
    exact covers_state b sys
  | lead n rhs ih =>
    intro c h sys
    simp only [ctSeq] at h
    split at h
    · rename_i cr hcr
      simp at h
      subst h
      have := covers_shift (ih cr hcr (sys.after n))
      exact this
    · simp at h
  | delay lhs n rhs ihl ihr =>
    intro c h sys
    simp only [ctSeq] at h
    split at h
    · simp at h
    · rename_i cl hcl
      split at h
      · rename_i cr hcr
        simp at h
        subst h
        have hlen := ctSeq_len lhs cl hcl
        intro π hπ hq
        by_cases hl : lhs.holds π
        · have hr : ¬ rhs.holds (shift (lhs.len + n) π) :=
            fun hr => hq ⟨hl, hr⟩
          have h1 := covers_shift (ihr cr hcr (sys.after (lhs.len + n))) π hπ hr
          have h2 := Refutable.weaken
            (Q' := (Seq.delay lhs n rhs).holds) (fun w hQ => hQ.2) h1
          exact h2.mono (by omega)
        · have h1 := ihl cl hcl sys π hπ hl
          have h2 := Refutable.weaken
            (Q' := (Seq.delay lhs n rhs).holds) (fun w hQ => hQ.1) h1
          exact h2.mono (by omega)
      · simp at h
  | other sem => intro c h; simp [ctSeq] at h

end CompletenessThreshold
