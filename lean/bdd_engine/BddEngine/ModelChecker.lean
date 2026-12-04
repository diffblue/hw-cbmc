/-
Module: The symbolic CTL operators

Models `bdd_model_checkert` (src/ebmc/bdd_model_checker.cpp and .h):

    mini_bddt EF(mini_bddt f)
    { return fixedpoint([this](mini_bddt x) { return x | EX(x); }, f); }

    mini_bddt EG(mini_bddt f)
    { return fixedpoint([this](mini_bddt x) { return x & EX(x); }, f); }

    mini_bddt EU(mini_bddt f1, mini_bddt f2)
    { return fixedpoint(
        [this, f1, f2](mini_bddt x) { return x | f2 | (f1 & EX(x)); }, f2); }

    mini_bddt AU(mini_bddt f1, mini_bddt f2)
    { return fixedpoint(
        [this, f1, f2](mini_bddt x) { return x | f2 | (f1 & AX(x)); }, f2); }

    mini_bddt AX(mini_bddt f) { return !EX(!f); }
    mini_bddt AF(mini_bddt f) { return !EG(!f); }
    mini_bddt AG(mini_bddt f) { return !EF(!f); }
    mini_bddt ER(mini_bddt f1, mini_bddt f2) { return !AU(!f1, !f2); }
    mini_bddt AR(mini_bddt f1, mini_bddt f2) { return !EU(!f1, !f2); }

Each operator is a total Lean function (so termination holds by
construction, see `Fixedpoint.lean`) and is proved equal to the path
semantics of `CTL.lean`.
-/

import BddEngine.CTL

namespace BddEngine

variable {S : Type}

/-! ### `AX` -/

/-- `AX` as the engine computes it, `!EX(!f)`. -/
def AXsym (R : S → S → Prop) (p : StateSet S) : StateSet S :=
  (pre R p.compl).compl

theorem AXsym_eq_preAll (R : S → S → Prop) (p : StateSet S) :
    AXsym R p = preAll R p := (preAll_eq R p).symm

/-! ### The step functions passed to `fixedpoint` -/

/-- `x | EX(x)` -/
def tauEF (R : S → S → Prop) : StateSet S → StateSet S := fun x => x ∪ pre R x

/-- `x & EX(x)` -/
def tauEG (R : S → S → Prop) : StateSet S → StateSet S := fun x => x ∩ pre R x

/-- `x | f2 | (f1 & EX(x))` -/
def tauEU (R : S → S → Prop) (f1 f2 : StateSet S) :
    StateSet S → StateSet S := fun x => (x ∪ f2) ∪ (f1 ∩ pre R x)

/-- `x | f2 | (f1 & AX(x))` -/
def tauAU (R : S → S → Prop) (f1 f2 : StateSet S) :
    StateSet S → StateSet S := fun x => (x ∪ f2) ∪ (f1 ∩ preAll R x)

/-- The `AX` in the `AU` step function is the engine's `!EX(!x)`. -/
theorem tauAU_eq (R : S → S → Prop) (f1 f2 : StateSet S) :
    (fun x => (x ∪ f2) ∪ (f1 ∩ AXsym R x)) = tauAU R f1 f2 := by
  funext x
  rw [AXsym_eq_preAll]
  rfl

theorem tauEF_infl (R : S → S → Prop) : Inflationary (tauEF R) :=
  fun _ _ hs => Or.inl hs

theorem tauEF_mono (R : S → S → Prop) : Monotone (tauEF R) := by
  intro p q hpq s hs
  rcases hs with h | h
  · exact Or.inl (hpq s h)
  · exact Or.inr (pre_mono R hpq s h)

theorem tauEG_defl (R : S → S → Prop) : Deflationary (tauEG R) :=
  fun _ _ hs => hs.1

theorem tauEG_mono (R : S → S → Prop) : Monotone (tauEG R) := by
  intro p q hpq s hs
  exact ⟨hpq s hs.1, pre_mono R hpq s hs.2⟩

theorem tauEU_infl (R : S → S → Prop) (f1 f2 : StateSet S) :
    Inflationary (tauEU R f1 f2) := fun _ _ hs => Or.inl (Or.inl hs)

theorem tauEU_mono (R : S → S → Prop) (f1 f2 : StateSet S) :
    Monotone (tauEU R f1 f2) := by
  intro p q hpq s hs
  rcases hs with (h | h) | ⟨h1, h2⟩
  · exact Or.inl (Or.inl (hpq s h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨h1, pre_mono R hpq s h2⟩

theorem tauAU_infl (R : S → S → Prop) (f1 f2 : StateSet S) :
    Inflationary (tauAU R f1 f2) := fun _ _ hs => Or.inl (Or.inl hs)

theorem tauAU_mono (R : S → S → Prop) (f1 f2 : StateSet S) :
    Monotone (tauAU R f1 f2) := by
  intro p q hpq s hs
  rcases hs with (h | h) | ⟨h1, h2⟩
  · exact Or.inl (Or.inl (hpq s h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨h1, preAll_mono R hpq s h2⟩

/-! ### The operators -/

section Operators

variable [Enumerated S] (R : S → S → Prop)

noncomputable def EFsym (f : StateSet S) : StateSet S :=
  lfpFrom (tauEF R) (tauEF_infl R) f

noncomputable def EGsym (f : StateSet S) : StateSet S :=
  gfpFrom (tauEG R) (tauEG_defl R) f

noncomputable def EUsym (f1 f2 : StateSet S) : StateSet S :=
  lfpFrom (tauEU R f1 f2) (tauEU_infl R f1 f2) f2

noncomputable def AUsym (f1 f2 : StateSet S) : StateSet S :=
  lfpFrom (tauAU R f1 f2) (tauAU_infl R f1 f2) f2

noncomputable def AFsym (f : StateSet S) : StateSet S := (EGsym R f.compl).compl
noncomputable def AGsym (f : StateSet S) : StateSet S := (EFsym R f.compl).compl

noncomputable def ERsym (f1 f2 : StateSet S) : StateSet S :=
  (AUsym R f1.compl f2.compl).compl

noncomputable def ARsym (f1 f2 : StateSet S) : StateSet S :=
  (EUsym R f1.compl f2.compl).compl

end Operators

/-! ### Inductive characterisations of the two until operators -/

/-- `E[p U q]`, as a least fixed point. -/
inductive EUntil (R : S → S → Prop) (p q : StateSet S) : S → Prop
  | base {s : S} : q s → EUntil R p q s
  | step {s s' : S} : p s → R s s' → EUntil R p q s' → EUntil R p q s

/-- `A[p U q]`, as a least fixed point.  Note that at a dead-end state the
`step` case holds vacuously; this is where the dead-end unsoundness of
`Deadends.lean` enters. -/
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
        · exact AUntil.step h1 hall
      · intro hs
        exact Or.inl (Or.inl hs)
    · intro s hs
      exact AUntil.base hs
  · have hfix : tauAU R f1 f2 (AUsym R f1 f2) = AUsym R f1 f2 :=
      lfpFrom_isFixed _ _ _
    have hclosed : ∀ s, f1 s → (∀ s', R s s' → AUsym R f1 f2 s') → AUsym R f1 f2 s := by
      intro s h1 hall
      have h : tauAU R f1 f2 (AUsym R f1 f2) s := Or.inr ⟨h1, hall⟩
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

These are the only places where left-totality of `R` (absence of dead ends)
is used. -/

section PathSemantics

variable (R : S → S → Prop)

theorem reach_eq_satEF (hR : LeftTotal R) (p : StateSet S) :
    Reach R p = satEF R p := by
  apply StateSet.subset_antisymm
  · intro s hs
    induction hs with
    | @base s hp =>
      obtain ⟨π, hpath, h0⟩ := exists_path_from R hR s
      refine ⟨π, hpath, h0, 0, ?_⟩
      rw [h0]
      exact hp
    | @step s s' hR' _ ih =>
      obtain ⟨π, hpath, h0, n, hpn⟩ := ih
      refine ⟨consPath s π, isPath_consPath ?_ hpath, rfl, n + 1, hpn⟩
      rw [h0]
      exact hR'
  · -- a finite prefix of the path witnesses reachability
    have key : ∀ n (π : Nat → S), IsPath R π → p (π n) → Reach R p (π 0) := by
      intro n
      induction n with
      | zero => intro π _ hp; exact Reach.base hp
      | succ m ih =>
        intro π hpath hp
        have h1 : Reach R p (shift π 1 0) := ih (shift π 1) (isPath_shift hpath 1) hp
        exact Reach.step (hpath 0) h1
    intro s hs
    obtain ⟨π, hpath, h0, n, hpn⟩ := hs
    have := key n π hpath hpn
    rw [h0] at this
    exact this

theorem euntil_eq_satEU (hR : LeftTotal R) (p q : StateSet S) :
    EUntil R p q = satEU R p q := by
  apply StateSet.subset_antisymm
  · intro s hs
    induction hs with
    | @base s hq =>
      obtain ⟨π, hpath, h0⟩ := exists_path_from R hR s
      refine ⟨π, hpath, h0, 0, ?_, ?_⟩
      · rw [h0]; exact hq
      · intro i hi; exact absurd hi (Nat.not_lt_zero i)
    | @step s s' h1 hR' _ ih =>
      obtain ⟨π, hpath, h0, n, hqn, hbefore⟩ := ih
      refine ⟨consPath s π, isPath_consPath (by rw [h0]; exact hR') hpath, rfl,
        n + 1, hqn, ?_⟩
      intro i hi
      cases i with
      | zero => exact h1
      | succ j =>
        show p (π j)
        exact hbefore j (by omega)
  · have key : ∀ n (π : Nat → S), IsPath R π → q (π n) → (∀ i, i < n → p (π i)) →
        EUntil R p q (π 0) := by
      intro n
      induction n with
      | zero => intro π _ hq _; exact EUntil.base hq
      | succ m ih =>
        intro π hpath hq hbefore
        have h1 : EUntil R p q (shift π 1 0) :=
          ih (shift π 1) (isPath_shift hpath 1) hq
            (fun i hi => hbefore (i + 1) (by omega))
        exact EUntil.step (hbefore 0 (by omega)) (hpath 0) h1
    intro s hs
    obtain ⟨π, hpath, h0, n, hqn, hbefore⟩ := hs
    have := key n π hpath hqn hbefore
    rw [h0] at this
    exact this

theorem auntil_eq_satAU (hR : LeftTotal R) (p q : StateSet S) :
    AUntil R p q = satAU R p q := by
  apply StateSet.subset_antisymm
  · intro s hs
    induction hs with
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
  · -- contrapositive: from `¬AUntil` build a path that violates the `AU`
    intro s hs
    apply Classical.byContradiction
    intro hnot
    -- the complement of `AUntil`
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
    let π := walk (nextPref R hR N) s
    have hpath : IsPath R π := fun n => R_nextPref R hR N _
    -- the walk stays in `N` as long as `p` holds
    have hstay : ∀ n, (∀ i, i < n → p (π i)) → N (π n) := by
      intro n
      induction n with
      | zero => intro _; exact hnot
      | succ m ih =>
        intro hbefore
        have hm : N (π m) := ih (fun i hi => hbefore i (by omega))
        have hpm : p (π m) := hbefore m (by omega)
        exact nextPref_mem R hR N (hNstep (π m) hm hpm)
    obtain ⟨n, hqn, hbefore⟩ := hs π hpath rfl
    exact hNq (π n) (hstay n hbefore) hqn

end PathSemantics

end BddEngine
