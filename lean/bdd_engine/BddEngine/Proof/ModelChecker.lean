/-
Module: Proofs — the symbolic CTL operators

The fixed points of `Impl.ModelChecker` compute inductively characterised
sets (`Reach`, `EUntil`, `AUntil`, and `satEG` directly), and those sets are
the path semantics of `Spec.CTL` on every forward-closed set without dead
ends.
-/

import BddEngine.Impl.ModelChecker
import BddEngine.Proof.Fixedpoint
import BddEngine.Proof.TransitionSystem
import BddEngine.Spec.CTL

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type}

/-! ### `AX` -/

theorem AXsym_eq_preAll (R : S → S → Prop) (p : StateSet S) :
    AXsym R p = preAll R p := (preAll_eq R p).symm

theorem AXsym_iff (R : S → S → Prop) (p : StateSet S) (s : S) :
    AXsym R p s ↔ preAll R p s := by
  rw [AXsym_eq_preAll]

/-! ### Monotonicity of the step functions -/

theorem tauEF_mono (R : S → S → Prop) : Monotone (tauEF R) := by
  intro p q hpq s hs
  rcases hs with h | h
  · exact Or.inl (hpq s h)
  · exact Or.inr (pre_mono R hpq s h)

theorem tauEG_mono (R : S → S → Prop) : Monotone (tauEG R) := by
  intro p q hpq s hs
  exact ⟨hpq s hs.1, pre_mono R hpq s hs.2⟩

theorem tauEU_mono (R : S → S → Prop) (f1 f2 : StateSet S) :
    Monotone (tauEU R f1 f2) := by
  intro p q hpq s hs
  rcases hs with (h | h) | ⟨h1, h2⟩
  · exact Or.inl (Or.inl (hpq s h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨h1, pre_mono R hpq s h2⟩

theorem tauAU_mono (R : S → S → Prop) (f1 f2 : StateSet S) :
    Monotone (tauAU R f1 f2) := by
  intro p q hpq s hs
  rcases hs with (h | h) | ⟨h1, h2⟩
  · exact Or.inl (Or.inl (hpq s h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨h1, (AXsym_iff R _ _).2
      (preAll_mono R hpq s ((AXsym_iff R _ _).1 h2))⟩

/-! ### Inductive characterisations of the two until operators -/

/-- `E[p U q]`, as a least fixed point. -/
inductive EUntil (R : S → S → Prop) (p q : StateSet S) : S → Prop
  | base {s : S} : q s → EUntil R p q s
  | step {s s' : S} : p s → R s s' → EUntil R p q s' → EUntil R p q s

/-- `A[p U q]`, as a least fixed point.  Note that at a dead-end state the
`step` case holds vacuously; this is where the dead-end unsoundness of
`Proof/Deadends.lean` enters. -/
inductive AUntil (R : S → S → Prop) (p q : StateSet S) : S → Prop
  | base {s : S} : q s → AUntil R p q s
  | step {s : S} : p s → (∀ s', R s s' → AUntil R p q s') → AUntil R p q s

/-! ### The fixed points compute the inductive sets -/

section Fixpoints

variable [Enumerated S] (R : S → S → Prop)

theorem EFsym_eq_reach (f : StateSet S) : EFsym R f = Reach R f := by
  apply StateSet.subset_antisymm
  · -- the loop returns the least fixed point, and `Reach` is one
    refine lfpFrom_least (tauEF R) (tauEF_infl R) (tauEF_mono R) (Reach R f) ?_ f ?_
    · apply StateSet.ext
      intro s
      constructor
      · intro hs
        rcases hs with h | ⟨s', hR, h'⟩
        · exact h
        · exact Reach.step hR h'
      · intro hs
        exact Or.inl hs
    · intro s hs
      exact Reach.base hs
  · -- conversely, the result contains `f` and is closed under `pre`
    have hfix : tauEF R (EFsym R f) = EFsym R f := lfpFrom_isFixed _ _ _
    have hclosed : pre R (EFsym R f) ⊆ EFsym R f := by
      intro s hs
      have h : tauEF R (EFsym R f) s := Or.inr hs
      rw [hfix] at h
      exact h
    intro s hs
    induction hs with
    | base hp => exact subset_lfpFrom (tauEF R) (tauEF_infl R) f _ hp
    | step hR _ ih => exact hclosed _ ⟨_, hR, ih⟩

theorem EUsym_eq_euntil (f1 f2 : StateSet S) :
    EUsym R f1 f2 = EUntil R f1 f2 := by
  apply StateSet.subset_antisymm
  · refine lfpFrom_least (tauEU R f1 f2) (tauEU_infl R f1 f2) (tauEU_mono R f1 f2)
      (EUntil R f1 f2) ?_ f2 ?_
    · apply StateSet.ext
      intro s
      constructor
      · intro hs
        rcases hs with (h | h) | ⟨h1, s', hR, h'⟩
        · exact h
        · exact EUntil.base h
        · exact EUntil.step h1 hR h'
      · intro hs
        exact Or.inl (Or.inl hs)
    · intro s hs
      exact EUntil.base hs
  · have hfix : tauEU R f1 f2 (EUsym R f1 f2) = EUsym R f1 f2 :=
      lfpFrom_isFixed _ _ _
    have hclosed : ∀ s s', f1 s → R s s' → EUsym R f1 f2 s' → EUsym R f1 f2 s := by
      intro s s' h1 hR hs'
      have h : tauEU R f1 f2 (EUsym R f1 f2) s := Or.inr ⟨h1, s', hR, hs'⟩
      rw [hfix] at h
      exact h
    intro s hs
    induction hs with
    | base hq => exact subset_lfpFrom (tauEU R f1 f2) (tauEU_infl R f1 f2) f2 _ hq
    | step h1 hR _ ih => exact hclosed _ _ h1 hR ih

theorem AUsym_eq_auntil (f1 f2 : StateSet S) :
    AUsym R f1 f2 = AUntil R f1 f2 := by
  apply StateSet.subset_antisymm
  · refine lfpFrom_least (tauAU R f1 f2) (tauAU_infl R f1 f2) (tauAU_mono R f1 f2)
      (AUntil R f1 f2) ?_ f2 ?_
    · apply StateSet.ext
      intro s
      constructor
      · intro hs
        rcases hs with (h | h) | ⟨h1, hall⟩
        · exact h
        · exact AUntil.base h
        · exact AUntil.step h1 ((AXsym_iff R _ _).1 hall)
      · intro hs
        exact Or.inl (Or.inl hs)
    · intro s hs
      exact AUntil.base hs
  · have hfix : tauAU R f1 f2 (AUsym R f1 f2) = AUsym R f1 f2 :=
      lfpFrom_isFixed _ _ _
    have hclosed : ∀ s, f1 s → (∀ s', R s s' → AUsym R f1 f2 s') → AUsym R f1 f2 s := by
      intro s h1 hall
      have h : tauAU R f1 f2 (AUsym R f1 f2) s :=
        Or.inr ⟨h1, (AXsym_iff R _ _).2 hall⟩
      rw [hfix] at h
      exact h
    intro s hs
    induction hs with
    | base hq => exact subset_lfpFrom (tauAU R f1 f2) (tauAU_infl R f1 f2) f2 _ hq
    | step h1 _ ih => exact hclosed _ h1 ih

/-- `EG` needs no fixed-point detour through an inductive set: the result is
exactly the set of states with an infinite path inside `f`.  Note that no
assumption on `R` is needed here. -/
theorem EGsym_eq_satEG (f : StateSet S) : EGsym R f = satEG R f := by
  apply StateSet.subset_antisymm
  · -- the result is contained in `f` and in its own pre-image
    have hsub : EGsym R f ⊆ f := gfpFrom_subset _ _ _
    have hfix : tauEG R (EGsym R f) = EGsym R f := gfpFrom_isFixed _ _ _
    have hclosed : EGsym R f ⊆ pre R (EGsym R f) := by
      intro s hs
      have h : tauEG R (EGsym R f) s := by rw [hfix]; exact hs
      exact h.2
    intro s hs
    obtain ⟨π, hpath, h0, hmem⟩ := exists_path_in R (EGsym R f) hclosed s hs
    exact ⟨π, hpath, h0, fun n => hsub _ (hmem n)⟩
  · -- the semantic set is a post-fixed point below `f`
    refine gfpFrom_greatest (tauEG R) (tauEG_defl R) (tauEG_mono R) (satEG R f)
      ?_ f ?_
    · intro s hs
      obtain ⟨π, hpath, h0, hall⟩ := hs
      refine ⟨⟨π, hpath, h0, hall⟩, π 1, ?_, ?_⟩
      · rw [← h0]
        exact hpath 0
      · exact ⟨shift π 1, isPath_shift hpath 1, rfl, fun n => hall (n + 1)⟩
    · intro s hs
      obtain ⟨π, _, h0, hall⟩ := hs
      have := hall 0
      rw [h0] at this
      exact this

end Fixpoints

/-! ### The inductive sets are the path semantics

These are the only places where left-totality is used, and only on the part
`Z` of the state space that paths starting at the state in question can
visit: `Z` is forward closed and contains no dead end.  The global versions
(`reach_eq_satEF` etc.) are the special case `Z = StateSet.univ`. -/

section PathSemantics

variable (R : S → S → Prop)

/-- A path that reaches `p` at position `n` witnesses `Reach`. -/
theorem reach_of_path : ∀ n (π : Nat → S) (p : StateSet S), IsPath R π →
    p (π n) → Reach R p (π 0) := by
  intro n
  induction n with
  | zero => intro π _ _ hp; exact Reach.base hp
  | succ m ih =>
    intro π p hpath hp
    have h1 : Reach R p (shift π 1 0) := ih (shift π 1) p (isPath_shift hpath 1) hp
    exact Reach.step (hpath 0) h1

theorem reach_iff_satEF_on {Z : StateSet S} (hZ : ForwardClosed R Z)
    (hT : LeftTotalOn R Z) (p : StateSet S) {s : S} (hs : Z s) :
    Reach R p s ↔ satEF R p s := by
  constructor
  · intro h
    induction h with
    | @base s hp =>
      obtain ⟨π, hpath, h0⟩ := exists_path_from_on R hZ hT hs
      refine ⟨π, hpath, h0, 0, ?_⟩
      rw [h0]
      exact hp
    | @step s s' hR' _ ih =>
      obtain ⟨π, hpath, h0, n, hpn⟩ := ih (hZ s s' hs hR')
      refine ⟨consPath s π, isPath_consPath ?_ hpath, rfl, n + 1, hpn⟩
      rw [h0]
      exact hR'
  · intro ⟨π, hpath, h0, n, hpn⟩
    have := reach_of_path R n π p hpath hpn
    rw [h0] at this
    exact this

theorem reach_eq_satEF (hR : LeftTotal R) (p : StateSet S) :
    Reach R p = satEF R p :=
  StateSet.ext fun _ =>
    reach_iff_satEF_on R (forwardClosed_univ R) (leftTotalOn_univ hR) p trivial

theorem euntil_of_path : ∀ n (π : Nat → S) (p q : StateSet S), IsPath R π →
    q (π n) → (∀ i, i < n → p (π i)) → EUntil R p q (π 0) := by
  intro n
  induction n with
  | zero => intro π _ _ _ hq _; exact EUntil.base hq
  | succ m ih =>
    intro π p q hpath hq hbefore
    have h1 : EUntil R p q (shift π 1 0) :=
      ih (shift π 1) p q (isPath_shift hpath 1) hq
        (fun i hi => hbefore (i + 1) (by omega))
    exact EUntil.step (hbefore 0 (by omega)) (hpath 0) h1

theorem euntil_iff_satEU_on {Z : StateSet S} (hZ : ForwardClosed R Z)
    (hT : LeftTotalOn R Z) (p q : StateSet S) {s : S} (hs : Z s) :
    EUntil R p q s ↔ satEU R p q s := by
  constructor
  · intro h
    induction h with
    | @base s hq =>
      obtain ⟨π, hpath, h0⟩ := exists_path_from_on R hZ hT hs
      refine ⟨π, hpath, h0, 0, ?_, ?_⟩
      · rw [h0]; exact hq
      · intro i hi; exact absurd hi (Nat.not_lt_zero i)
    | @step s s' h1 hR' _ ih =>
      obtain ⟨π, hpath, h0, n, hqn, hbefore⟩ := ih (hZ s s' hs hR')
      refine ⟨consPath s π, isPath_consPath (by rw [h0]; exact hR') hpath, rfl,
        n + 1, hqn, ?_⟩
      intro i hi
      cases i with
      | zero => exact h1
      | succ j =>
        show p (π j)
        exact hbefore j (by omega)
  · intro ⟨π, hpath, h0, n, hqn, hbefore⟩
    have := euntil_of_path R n π p q hpath hqn hbefore
    rw [h0] at this
    exact this

theorem euntil_eq_satEU (hR : LeftTotal R) (p q : StateSet S) :
    EUntil R p q = satEU R p q :=
  StateSet.ext fun _ =>
    euntil_iff_satEU_on R (forwardClosed_univ R) (leftTotalOn_univ hR) p q trivial

/-- `AUntil` implies the path semantics, with no assumption on `R`. -/
theorem satAU_of_auntil (p q : StateSet S) {s : S} (h : AUntil R p q s) :
    satAU R p q s := by
  induction h with
  | @base s hq =>
    intro π _ h0
    refine ⟨0, ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    rw [h0]
    exact hq
  | @step s h1 _ ih =>
    intro π hpath h0
    have hR' : R s (π 1) := by rw [← h0]; exact hpath 0
    obtain ⟨n, hqn, hbefore⟩ :=
      ih (π 1) hR' (shift π 1) (isPath_shift hpath 1) rfl
    refine ⟨n + 1, hqn, ?_⟩
    intro i hi
    cases i with
    | zero => rw [h0]; exact h1
    | succ j => exact hbefore j (by omega)

theorem auntil_iff_satAU_on {Z : StateSet S} (hZ : ForwardClosed R Z)
    (hT : LeftTotalOn R Z) (p q : StateSet S) {s : S} (hs : Z s) :
    AUntil R p q s ↔ satAU R p q s := by
  refine ⟨satAU_of_auntil R p q, ?_⟩
  -- contrapositive: from `¬AUntil` build a path inside `Z` that violates `AU`
  intro hAU
  apply Classical.byContradiction
  intro hnot
  have hNq : ∀ t, ¬ AUntil R p q t → ¬ q t := fun t hN hq => hN (AUntil.base hq)
  have hNstep : ∀ t, ¬ AUntil R p q t → p t →
      ∃ t', R t t' ∧ ¬ AUntil R p q t' := by
    intro t hN hp
    apply Classical.byContradiction
    intro hno
    refine hN (AUntil.step hp ?_)
    intro t' hR'
    exact Classical.byContradiction fun hN' => hno ⟨t', hR', hN'⟩
  let N : StateSet S := fun t => ¬ AUntil R p q t
  let π := walk (nextPrefOn R N) s
  have hZπ : ∀ n, Z (π n) := by
    intro n
    induction n with
    | zero => exact hs
    | succ m ih => exact hZ _ _ ih (R_nextPrefOn R N (hT _ ih))
  have hpath : IsPath R π := fun n => R_nextPrefOn R N (hT _ (hZπ n))
  -- the walk stays in `N` as long as `p` holds
  have hstay : ∀ n, (∀ i, i < n → p (π i)) → N (π n) := by
    intro n
    induction n with
    | zero => intro _; exact hnot
    | succ m ih =>
      intro hbefore
      have hm : N (π m) := ih (fun i hi => hbefore i (by omega))
      have hpm : p (π m) := hbefore m (by omega)
      exact nextPrefOn_mem R N (hNstep (π m) hm hpm)
  obtain ⟨n, hqn, hbefore⟩ := hAU π hpath rfl
  exact hNq (π n) (hstay n hbefore) hqn

theorem auntil_eq_satAU (hR : LeftTotal R) (p q : StateSet S) :
    AUntil R p q = satAU R p q :=
  StateSet.ext fun _ =>
    auntil_iff_satAU_on R (forwardClosed_univ R) (leftTotalOn_univ hR) p q trivial

end PathSemantics

/-! ### Locality

On a forward-closed set `Z`, the operators only look at their operands
inside `Z`.  This is what lets the induction in `Proof.Engine.eval_iff_sat_on`
work with operands that agree with the semantics on `Z` only. -/

section Locality

variable (R : S → S → Prop) {Z : StateSet S} (hZ : ForwardClosed R Z)

/-- Two sets that agree on `Z`. -/
def AgreeOn (Z p q : StateSet S) : Prop := ∀ t, Z t → (p t ↔ q t)

include hZ

theorem reach_congr_on {p q : StateSet S} (h : AgreeOn Z p q) {s : S} (hs : Z s)
    (hr : Reach R p s) : Reach R q s := by
  induction hr with
  | base hp => exact Reach.base ((h _ hs).1 hp)
  | @step s s' hR' _ ih => exact Reach.step hR' (ih (hZ s s' hs hR'))

theorem euntil_congr_on {p q p' q' : StateSet S} (hp : AgreeOn Z p p')
    (hq : AgreeOn Z q q') {s : S} (hs : Z s) (h : EUntil R p q s) :
    EUntil R p' q' s := by
  induction h with
  | base h => exact EUntil.base ((hq _ hs).1 h)
  | @step s s' h1 hR' _ ih =>
    exact EUntil.step ((hp _ hs).1 h1) hR' (ih (hZ s s' hs hR'))

theorem auntil_congr_on {p q p' q' : StateSet S} (hp : AgreeOn Z p p')
    (hq : AgreeOn Z q q') {s : S} (hs : Z s) (h : AUntil R p q s) :
    AUntil R p' q' s := by
  induction h with
  | base h => exact AUntil.base ((hq _ hs).1 h)
  | @step s h1 _ ih =>
    exact AUntil.step ((hp _ hs).1 h1) fun s' hR' => ih s' hR' (hZ s s' hs hR')

theorem satEG_congr_on {p q : StateSet S} (h : AgreeOn Z p q) {s : S} (hs : Z s)
    (he : satEG R p s) : satEG R q s := by
  obtain ⟨π, hpath, h0, hall⟩ := he
  have hZπ := path_stays hZ hpath (by rw [h0]; exact hs)
  exact ⟨π, hpath, h0, fun n => (h _ (hZπ n)).1 (hall n)⟩

theorem pre_congr_on {p q : StateSet S} (h : AgreeOn Z p q) {s : S} (hs : Z s)
    (he : pre R p s) : pre R q s := by
  obtain ⟨s', hR', hp⟩ := he
  exact ⟨s', hR', (h _ (hZ s s' hs hR')).1 hp⟩

theorem preAll_congr_on {p q : StateSet S} (h : AgreeOn Z p q) {s : S} (hs : Z s)
    (he : preAll R p s) : preAll R q s :=
  fun s' hR' => (h _ (hZ s s' hs hR')).1 (he s' hR')

end Locality

theorem AgreeOn.symm {Z p q : StateSet S} (h : AgreeOn Z p q) : AgreeOn Z q p :=
  fun t ht => (h t ht).symm

theorem AgreeOn.compl {Z p q : StateSet S} (h : AgreeOn Z p q) :
    AgreeOn Z p.compl q.compl :=
  fun t ht => ⟨fun hn hq => hn ((h t ht).2 hq), fun hn hp => hn ((h t ht).1 hp)⟩

end BddEngine
