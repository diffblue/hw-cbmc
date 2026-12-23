/-
Module: Proofs — the frontier fixed point `backward_lfp`

`backwardLfp` terminates (by its definition in `Impl.Frontier`) and returns
exactly the least fixed point `EUsym` that the old `fixedpoint` loop
computed, for every setting of `options.frontier` and
`options.frontier_restrict` and for every `restrict_care`
(`backwardLfp_eq_EUsym`).  Hence `EF` and `EU` compute what they did before
(`EFcode_eq_EFsym`, `EUcode_eq_EUsym`), and `EFsym_eq_reach`,
`EUsym_eq_euntil` and everything that depends on them hold for the new code.

The loop invariant (`LfpInv`): the frontier is inside `x`, `x` lies between
`init` and the least fixed point, and a `guard` state with a successor in
`x` is in `x` or has a successor in the frontier.  The last part is where
`EX` distributing over union enters: the image of `x` is the image of the
states already handled, which are in `x`, plus the image of the frontier.
-/

import BddEngine.Impl.Frontier
import BddEngine.Proof.ModelChecker

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type}

/-- **`restrict_care` keeps the frontier and stays inside the reached
states**: if `frontier ⊆ reached`, then `frontier ⊆ from ⊆ reached`. -/
theorem fromSet_between (restrict : Bool) (rc : RestrictCare S)
    {frontier reached : StateSet S} (h : frontier ⊆ reached) :
    frontier ⊆ fromSet restrict rc frontier reached ∧
      fromSet restrict rc frontier reached ⊆ reached := by
  unfold fromSet
  by_cases hr : restrict = true
  · rw [ite_yes hr]
    constructor
    · intro s hs
      exact (rc.agree frontier _ s (Or.inl hs)).2 hs
    · intro s hs
      apply Classical.byContradiction
      intro hn
      have := (rc.agree frontier _ s (Or.inr hn)).1 hs
      exact hn (h s this)
  · rw [ite_no hr]
    exact ⟨StateSet.subset_refl _, h⟩

section Loop

variable [Enumerated S] (R : S → S → Prop) (restrict : Bool) (rc : RestrictCare S)
  (guard : StateSet S)

theorem frontierLoop_empty {x frontier : StateSet S} (h : frontier = StateSet.empty) :
    frontierLoop R restrict rc guard x frontier = x := by
  rw [frontierLoop.eq_def, dite_pos h]

theorem frontierLoop_step {x frontier : StateSet S} (h : ¬ frontier = StateSet.empty) :
    frontierLoop R restrict rc guard x frontier =
      frontierLoop R restrict rc guard (x ∪ lfpFrontier R restrict rc guard x frontier)
        (lfpFrontier R restrict rc guard x frontier) := by
  rw [frontierLoop.eq_def, dite_neg h]

/-- The loop invariant of `backward_lfp`, for the target `E = E[guard U init]`. -/
structure LfpInv (init x frontier : StateSet S) : Prop where
  frontier_sub : frontier ⊆ x
  init_sub : init ⊆ x
  sub_lfp : x ⊆ EUntil R guard init
  closed : ∀ s, guard s → pre R x s → x s ∨ pre R frontier s

omit [Enumerated S] in
theorem lfpInv_start (init : StateSet S) : LfpInv R guard init init init where
  frontier_sub := StateSet.subset_refl _
  init_sub := StateSet.subset_refl _
  sub_lfp := fun _ h => EUntil.base h
  closed := fun _ _ h => Or.inr h

omit [Enumerated S] in
theorem lfpInv_step {init x frontier : StateSet S} (hinv : LfpInv R guard init x frontier) :
    LfpInv R guard init (x ∪ lfpFrontier R restrict rc guard x frontier)
      (lfpFrontier R restrict rc guard x frontier) := by
  obtain ⟨hfx, hix, hxE, hcl⟩ := hinv
  obtain ⟨hff, hfx'⟩ := fromSet_between restrict rc hfx
  refine ⟨fun s h => Or.inr h, fun s h => Or.inl (hix s h), ?_, ?_⟩
  · intro s hs
    rcases hs with hs | ⟨⟨hg, s', hR, hs'⟩, _⟩
    · exact hxE s hs
    · exact EUntil.step hg hR (hxE s' (hfx' s' hs'))
  · intro s hg ⟨t, hR, ht⟩
    rcases ht with ht | ht
    · rcases hcl s hg ⟨t, hR, ht⟩ with hs | ⟨u, hRu, hu⟩
      · exact Or.inl (Or.inl hs)
      · by_cases hs : x s
        · exact Or.inl (Or.inl hs)
        · exact Or.inl (Or.inr ⟨⟨hg, u, hRu, hff u hu⟩, hs⟩)
    · exact Or.inr ⟨t, hR, ht⟩

omit [Enumerated S] in
/-- At the exit of the loop, `x` is the least fixed point. -/
theorem lfpInv_exit {init x : StateSet S} (hinv : LfpInv R guard init x StateSet.empty) :
    x = EUntil R guard init := by
  apply StateSet.subset_antisymm hinv.sub_lfp
  intro s hs
  induction hs with
  | base h => exact hinv.init_sub _ h
  | step hg hR _ ih =>
    rcases hinv.closed _ hg ⟨_, hR, ih⟩ with h | ⟨_, _, h⟩
    · exact h
    · exact h.elim

theorem frontierLoop_eq (init : StateSet S) :
    ∀ n (x frontier : StateSet S),
      card x.compl + (if frontier = StateSet.empty then 0 else 1) < n →
      LfpInv R guard init x frontier →
      frontierLoop R restrict rc guard x frontier = EUntil R guard init := by
  intro n
  induction n with
  | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x frontier hlt hinv
    by_cases h : frontier = StateSet.empty
    · rw [frontierLoop_empty R restrict rc guard h]
      subst h
      exact lfpInv_exit R guard hinv
    · rw [frontierLoop_step R restrict rc guard h]
      apply ih _ _ _ (lfpInv_step R restrict rc guard hinv)
      rw [ite_no h] at hlt
      by_cases hn : lfpFrontier R restrict rc guard x frontier = StateSet.empty
      · rw [ite_yes hn]
        have := card_compl_union_le x (lfpFrontier R restrict rc guard x frontier)
        omega
      · rw [ite_no hn]
        obtain ⟨s, hs⟩ := StateSet.ne_empty_iff.1 hn
        have := card_compl_union_lt (x := x) hs hs.2
        omega

end Loop

section Operators

variable [Enumerated S] (R : S → S → Prop)

/-- **`backward_lfp` returns the old least fixed point**, for every setting of
the options and every `restrict_care`. -/
theorem backwardLfp_eq_EUsym (frontier restrict : Bool) (rc : RestrictCare S)
    (init guard : StateSet S) :
    backwardLfp R frontier restrict rc init guard = EUsym R guard init := by
  unfold backwardLfp
  by_cases hf : frontier = true
  · rw [ite_yes hf, EUsym_eq_euntil]
    exact frontierLoop_eq R restrict rc guard init _ init init (Nat.lt_succ_self _)
      (lfpInv_start R guard init)
  · rw [ite_no hf]
    rfl

omit [Enumerated S] in
theorem euntil_univ_eq_reach (f : StateSet S) : EUntil R StateSet.univ f = Reach R f := by
  apply StateSet.ext
  intro s
  constructor
  · intro h
    induction h with
    | base h => exact Reach.base h
    | step _ hR _ ih => exact Reach.step hR ih
  · intro h
    induction h with
    | base h => exact EUntil.base h
    | step hR _ ih => exact EUntil.step trivial hR ih

/-- **`EF` computes what it did before**: `backward_lfp(f, mgr.True())` is
`EFsym`, for every setting of the options and every `restrict_care`. -/
theorem EFcode_eq_EFsym (frontier restrict : Bool) (rc : RestrictCare S) :
    EFcode R frontier restrict rc = EFsym R := by
  funext f
  rw [EFcode, backwardLfp_eq_EUsym, EUsym_eq_euntil, euntil_univ_eq_reach,
    EFsym_eq_reach]

/-- **`EU` computes what it did before**: `backward_lfp(f2, f1)` is
`EUsym`. -/
theorem EUcode_eq_EUsym (frontier restrict : Bool) (rc : RestrictCare S) :
    EUcode R frontier restrict rc = EUsym R := by
  funext f1 f2
  exact backwardLfp_eq_EUsym R frontier restrict rc f2 f1

end Operators

end BddEngine
