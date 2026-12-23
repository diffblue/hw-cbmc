/-
Module: Proofs — `EG_fair`, `check_fair_cycle_free` and `FGp`

The three modes of `EG_fair`, each with the interleaved reachability of
`reach_step` (`egHyps_state`, `egHyps_trans`), put together
(`EGfairCode_withInputs`, `EGfairCode_exists_iff`), and the verdicts of
`check_fair_cycle_free` (`checkFairCycleFree_proved_iff`,
`checkFairCycleFree_refuted_iff`) and of `FGp` (`FGcode_holds_iff`,
`FGcode_eq_satAFG`) with respect to `designR`.
-/

import BddEngine.Proof.Liveness
import BddEngine.Proof.EX

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type}


/-! ### The modes of `EG_fair` -/

section Modes

variable [Enumerated S] (N : NetlistSystem S) (o : LivenessOptions S)
  (f : StateSet S) (fair : List (StateSet S)) (care : Option (StateSet S))
  (reach : Option (StateSet S × StateSet S)) (ch : EGChoices)

/-- Which loop `EG_fair` runs, and why. -/
theorem EGfairCode_mode :
    (EGfairCode N o f fair care reach ch =
        egStart (fun f' z => tauELstate (designR N) o f' fair z) care (netlistR N)
          o.restrict o.rc ch f reach ∧
        (dependsOnInputs N f = true ∨
          (fair.any (dependsOnInputs N) = true ∧ o.onTransitions = false))) ∨
      (EGfairCode N o f fair care reach ch =
        egStart (fun f' z => tauELtrans N o f' fair z) care (netlistR N)
          o.restrict o.rc ch f reach ∧
        dependsOnInputs N f = false ∧ fair.any (dependsOnInputs N) = true ∧
          o.onTransitions = true) ∨
      (EGfairCode N o f fair care reach ch =
        egStart (fun f' z => tauELstate (netlistR N) o f' fair z) care (netlistR N)
          o.restrict o.rc ch f reach ∧
        dependsOnInputs N f = false ∧ fair.any (dependsOnInputs N) = false) := by
  unfold EGfairCode
  cases ha : dependsOnInputs N f <;> cases hb : fair.any (dependsOnInputs N) <;>
    cases hc : o.onTransitions <;> simp

variable (I : StateSet S)

/-- The state-set modes satisfy the hypotheses of the loop, for the
relation `Rm` of `ex` and the fair `EG` of `Rm` as semantics; no
assumption. -/
theorem egHyps_state (Rm : S → S → Prop) (b : Bool) :
    EGHyps (fun f' z => tauELstate Rm o f' fair z) (netlistR N) I f
      (fun g => satEGfair Rm g fair) (fun _ => True) b where
  mono := fun f₁ _ _ _ hf hz => tauELstate_mono2 Rm o f₁ fair hf hz
  sub := fun f₁ z => tauELstate_subset Rm o f₁ fair z
  sem := fun g _ => satEGfair_subset_tauELstate Rm o g fair
  semSub := fun g _ => satEGfair_subset Rm g fair
  semMono := fun _ => satEGfair_mono_f Rm (fun _ h => h.1) fair
  fix := fun g _ Z _ hZ => tauELstate_fix_subset Rm o g fair Z hZ
  inv := fun _ _ _ _ => trivial
  invD := fun _ _ _ => trivial

/-- The transition mode satisfies the hypotheses of the loop, with
`semTrans` as semantics and closure under changing the inputs as the
invariant, given M11 and closed initial states. -/
theorem egHyps_trans (hE : InputEquiv N) (hN : NextInputFree N) (hf : IClosed N f)
    (hI : IClosed N I) (b : Bool) :
    EGHyps (fun f' z => tauELtrans N o f' fair z) (netlistR N) I f
      (fun g => semTrans N g fair) (IClosed N) b := by
  have hg : ∀ g, EGGood (netlistR N) I f b g → IClosed N g := by
    rintro g (rfl | ⟨_, rfl⟩)
    · exact hf
    · exact iClosed_inter hf (iClosed_reachable hN hI)
  exact {
    mono := fun _ _ _ _ hf' hz => tauELtrans_mono2 o fair hf' hz
    sub := fun f₁ z => tauELtrans_subset o fair f₁ z
    sem := fun g _ => semTrans_subset_tauELtrans o fair g
    semSub := fun _ _ _ hs => hs.1
    semMono := fun _ => semTrans_mono fair (fun _ h => h.1)
    fix := fun g hgood Z hZ hfix => tauELtrans_fix_subset o fair hN (hg g hgood) Z hZ hfix
    inv := fun g _ hgood hz => iClosed_tauELtrans o fair hE (hg g hgood) hz
    invD := fun _ _ hz => iClosed_inter hz (iClosed_reachable hN hI) }

variable {I}

omit [Enumerated S] in
/-- On the reachable states, the restricted domain gives the same fair
`EG` as `f`. -/
theorem egGood_agree {b : Bool} {g : StateSet S} (hg : EGGood (netlistR N) I f b g)
    (Rm : S → S → Prop) (hD : ForwardClosed Rm (Reachable (netlistR N) I)) {s : S}
    (hs : b = false ∨ Reachable (netlistR N) I s) :
    satEGfair Rm g fair s ↔ satEGfair Rm f fair s := by
  rcases hg with rfl | ⟨hb, rfl⟩
  · exact Iff.rfl
  · rcases hs with hs | hs
    · rw [hb] at hs; cases hs
    · exact satEGfair_inter_domain Rm hD f fair hs

/-- **`EG_fair` keeping the inputs is exact for `designR`**: when `f`
depends on the inputs, or a fairness set does and fairness on transitions is
off, the result agrees with the set of states with a fair `designR` path
inside `f` on every state of the care set that is reachable (every state of
the care set, without `reach_step`).  For every interleaving with
`reach_step` and every pattern of abandoned attempts; no assumption on the
netlist. -/
theorem EGfairCode_withInputs
    (h : dependsOnInputs N f = true ∨
      (fair.any (dependsOnInputs N) = true ∧ o.onTransitions = false))
    (hreach : ∀ r fr, reach = some (r, fr) → ReachInv (netlistR N) I r fr) :
    ∀ s, (∀ c, care = some c → c s) → (reach = none ∨ Reachable (netlistR N) I s) →
      (EGfairCode N o f fair care reach ch s ↔ satEGfair (designR N) f fair s) := by
  have hgo := egStart_agree (fun f' z => tauELstate (designR N) o f' fair z) care (netlistR N)
    o.restrict o.rc ch I f _ _ reach.isSome (egHyps_state N o f fair I (designR N) _) trivial
    reach rfl hreach
  obtain ⟨g, hg, hag⟩ := hgo
  intro s hcare hs
  have hs' : reach.isSome = false ∨ Reachable (netlistR N) I s := by
    rcases hs with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr h
  rcases EGfairCode_mode N o f fair care reach ch with ⟨he, _⟩ | ⟨_, ha, hb, hc⟩ | ⟨_, ha, hb⟩
  · rw [he, hag s hcare]
    exact egGood_agree N f fair hg (designR N) (reachable_netlistR_closed N I).2.2 hs'
  · rcases h with h | ⟨_, h⟩
    · rw [ha] at h; cases h
    · rw [hc] at h; cases h
  · rcases h with h | ⟨h, _⟩
    · rw [ha] at h; cases h
    · rw [hb] at h; cases h

variable {N} (hE : InputEquiv N) (hN : NextInputFree N)

include hE hN

/-- **`EG_fair` decides fair `designR` paths from `I`**, in every mode and
for every interleaving with `reach_step` and every pattern of abandoned
attempts (A12): some state of `I` is in the result iff some state of `I`
has a fair `designR` path inside `f`.  The care set is absent or `I`, `I`
is closed under changing the inputs (`IClosed`), and the state of
`reach_step` is that of the reachability from `I`. -/
theorem EGfairCode_exists_iff (hcare : care = none ∨ care = some I) (hI : IClosed N I)
    (hreach : ∀ r fr, reach = some (r, fr) → ReachInv (netlistR N) I r fr) :
    (∃ s, I s ∧ EGfairCode N o f fair care reach ch s) ↔
      ∃ s, I s ∧ satEGfair (designR N) f fair s := by
  have hc : ∀ s, I s → ∀ c, care = some c → c s := by
    intro s hs c h
    rcases hcare with h' | h'
    · rw [h'] at h; cases h
    · rw [h'] at h; cases h; exact hs
  have hR : ∀ s, I s → reach.isSome = false ∨ Reachable (netlistR N) I s :=
    fun s hs => Or.inr (Reachable.init hs)
  obtain ⟨_, hRn, hRd⟩ := reachable_netlistR_closed N I
  -- the projected forms: some input-variant has a fair path
  have hproj : ∀ (P : StateSet S), (∀ s, I s → (P s ↔ projInputs N (satEGfair (designR N) f fair) s)) →
      ((∃ s, I s ∧ P s) ↔ ∃ s, I s ∧ satEGfair (designR N) f fair s) := by
    intro P hP
    constructor
    · rintro ⟨s, hs, hX⟩
      obtain ⟨s₀, he, hsem⟩ := (hP s hs).1 hX
      exact ⟨s₀, hI s s₀ hs he (satEGfair_constraint hsem), hsem⟩
    · rintro ⟨s, hs, hsem⟩
      exact ⟨s, hs, (hP s hs).2 ⟨s, N.inputEq_refl s, hsem⟩⟩
  rcases EGfairCode_mode N o f fair care reach ch with ⟨he, _⟩ | ⟨he, ha, _⟩ | ⟨he, ha, hb⟩
  · obtain ⟨g, hg, hag⟩ := egStart_agree (fun f' z => tauELstate (designR N) o f' fair z) care
      (netlistR N) o.restrict o.rc ch I f _ _ reach.isSome
      (egHyps_state N o f fair I (designR N) _) trivial reach rfl hreach
    rw [he]
    constructor
    · rintro ⟨s, hs, hX⟩
      exact ⟨s, hs, (egGood_agree N f fair hg _ hRd (hR s hs)).1 ((hag s (hc s hs)).1 hX)⟩
    · rintro ⟨s, hs, hsem⟩
      exact ⟨s, hs, (hag s (hc s hs)).2 ((egGood_agree N f fair hg _ hRd (hR s hs)).2 hsem)⟩
  · have hf := (dependsOnInputs_eq_false_iff N f).1 ha
    obtain ⟨g, hg, hag⟩ := egStart_agree (fun f' z => tauELtrans N o f' fair z) care
      (netlistR N) o.restrict o.rc ch I f _ _ reach.isSome
      (egHyps_trans N o f fair I hE hN (iClosed_of_inputInv hf) hI _)
      (iClosed_of_inputInv hf) reach rfl hreach
    have hgf : g ⊆ f := by
      rcases hg with rfl | ⟨_, rfl⟩
      · exact StateSet.subset_refl _
      · exact fun _ h => h.1
    rw [he]
    constructor
    · rintro ⟨s, hs, hX⟩
      obtain ⟨_, s₀, he', hsem⟩ := (hag s (hc s hs)).1 hX
      have hsem' := satEGfair_mono_f (designR N) hgf fair s₀ hsem
      exact ⟨s₀, hI s s₀ hs he' (satEGfair_constraint hsem'), hsem'⟩
    · rintro ⟨s, hs, hsem⟩
      have hg' := (egGood_agree N f fair hg _ hRd (hR s hs)).2 hsem
      exact ⟨s, hs, (hag s (hc s hs)).2
        ⟨satEGfair_subset _ g fair s hg', s, N.inputEq_refl s, hg'⟩⟩
  · have hf := (dependsOnInputs_eq_false_iff N f).1 ha
    have hfair : ∀ F ∈ fair, InputInv N F := fun F hF =>
      (dependsOnInputs_eq_false_iff N F).1
        (Bool.eq_false_iff.2 (List.any_eq_false.1 hb F hF))
    obtain ⟨g, hg, hag⟩ := egStart_agree (fun f' z => tauELstate (netlistR N) o f' fair z) care
      (netlistR N) o.restrict o.rc ch I f _ _ reach.isSome
      (egHyps_state N o f fair I (netlistR N) _) trivial reach rfl hreach
    rw [he]
    apply hproj
    intro s hs
    rw [hag s (hc s hs), egGood_agree N f fair hg _ hRn (hR s hs),
      satEGfair_netlistR_eq hN f fair hf hfair]

end Modes

/-! ### `check_fair_cycle_free` -/

theorem conjunction_comm_append (l m : List (StateSet S)) :
    conjunction (l ++ m) = StateSet.allOf (m ++ l) := by
  rw [conjunction_eq_allOf]
  apply StateSet.ext
  intro s
  constructor
  · intro h p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h p (List.mem_append.2 (Or.inr hp))
    · exact h p (List.mem_append.2 (Or.inl hp))
  · intro h p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h p (List.mem_append.2 (Or.inr hp))
    · exact h p (List.mem_append.2 (Or.inl hp))

section FairCycleFree

variable [Enumerated S] {N : NetlistSystem S} (o : LivenessOptions S)
  (earlyExit : Bool) (initial constraints : List (StateSet S))
  (fair : List (StateSet S)) (reach : Option (StateSet S × StateSet S)) (ch : EGChoices)
  (hE : InputEquiv N) (hN : NextInputFree N)
  (hI : IClosed N (StateSet.allOf (initial ++ constraints)))
  (hreach : ∀ r fr, reach = some (r, fr) →
    ReachInv (netlistR N) (StateSet.allOf (initial ++ constraints)) r fr)

include hE hN hI hreach

/-- **`check_fair_cycle_free` is correct**, `proved`: the property
`!(G F p1 & ... & G F pn)` is reported to hold iff no constrained initial
state starts an infinite `designR` path on which each `p_i` holds infinitely
often (the AIGER justice semantics).  For every interleaving of `EG_fair`
with `reach_step` and every pattern of abandoned attempts, with or without
`reach_restrict` and `early_exit`, for every setting of the options and
every `restrict_care`; the state of `reach_step` may be left over from
earlier properties. -/
theorem checkFairCycleFree_proved_iff :
    checkFairCycleFree N o earlyExit initial constraints fair reach ch = Verdict.proved ↔
      FairCycleFree N (StateSet.allOf (initial ++ constraints)) fair := by
  have hconj := conjunction_comm_append constraints initial
  have hcare : (if earlyExit then some (StateSet.allOf (initial ++ constraints)) else none) =
      none ∨ (if earlyExit then some (StateSet.allOf (initial ++ constraints)) else none) =
      some (StateSet.allOf (initial ++ constraints)) := by
    cases earlyExit
    · exact Or.inl rfl
    · exact Or.inr rfl
  unfold checkFairCycleFree
  rw [hconj, checkStates_proved_iff]
  have hex := EGfairCode_exists_iff o StateSet.univ fair _ reach ch hE hN hcare hI hreach
  constructor
  · intro h s hs hsem
    obtain ⟨t, ht, hX⟩ := hex.2 ⟨s, hs, hsem⟩
    exact h t ht hX
  · intro h s hs hX
    obtain ⟨t, ht, hsem⟩ := hex.1 ⟨s, hs, hX⟩
    exact h t ht hsem

/-- **`check_fair_cycle_free` is correct**, `refuted`: some constrained
initial state starts a `designR` path on which each `p_i` holds infinitely
often. -/
theorem checkFairCycleFree_refuted_iff :
    checkFairCycleFree N o earlyExit initial constraints fair reach ch = Verdict.refuted ↔
      ¬ FairCycleFree N (StateSet.allOf (initial ++ constraints)) fair := by
  have h := checkFairCycleFree_proved_iff o earlyExit initial constraints fair reach ch
    hE hN hI hreach
  unfold checkFairCycleFree at h ⊢
  rw [checkStates_refuted_iff]
  exact not_congr h

end FairCycleFree

/-! ### `FGp` -/

theorem satAFG_eq_compl [Enumerated S] (R : S → S → Prop) (p : StateSet S) :
    satAFG R p = (satEGfair R StateSet.univ [p.compl]).compl := by
  rw [← FGsym_eq_satAFG, FGsym, EGfairsym_eq_satEGfair]

section FG

variable [Enumerated S] {N : NetlistSystem S} (o : LivenessOptions S) (p : StateSet S)
  (ch : EGChoices)

/-- **`FGp` with the inputs kept is exactly `A F G p` over `designR`**: when
`p` depends on the inputs and fairness on transitions is off (`EG_fair`
keeps the inputs), without `reach_step` (as for `--show-bdds`).  No
assumption on the netlist. -/
theorem FGcode_eq_satAFG (h : dependsOnInputs N p.compl = true) (hc : o.onTransitions = false) :
    FGcode N o p none ch = satAFG (designR N) p := by
  have hag := EGfairCode_withInputs N o StateSet.univ [p.compl] none none ch
    (I := StateSet.empty) (Or.inr ⟨by simp [h], hc⟩) (fun _ _ h => by cases h)
  rw [satAFG_eq_compl]
  apply StateSet.ext
  intro s
  exact not_congr (hag s (fun c h => by cases h) (Or.inl rfl))

/-- **For an input-free `p` and without `reach_step`, `FGp` is the old
`FGsym` over `netlistR`**: `EG_fair` runs the input-free mode, which is the
old Emerson-Lei loop.  So `engineFG` with `R = netlistR N`
(`Proof.FGEngine`) models `FGp_conjunction` for such `p` without
`FGp_within_reachable`. -/
theorem FGcode_eq_FGsym (hp : InputInv N p) :
    FGcode N o p none ch = FGsym (netlistR N) p := by
  have hpc : dependsOnInputs N p.compl = false :=
    (dependsOnInputs_eq_false_iff N _).2 fun s t h => not_congr (hp s t h)
  have hu : dependsOnInputs N StateSet.univ = false :=
    (dependsOnInputs_eq_false_iff N _).2 (inputInv_univ N)
  have hany : [p.compl].any (dependsOnInputs N) = false := by simp [hpc]
  unfold FGcode FGsym
  rw [EGfairsym_eq_satEGfair]
  rcases EGfairCode_mode N o StateSet.univ [p.compl] none none ch with
    ⟨_, h | ⟨h, _⟩⟩ | ⟨_, _, h, _⟩ | ⟨he, _, _⟩
  · rw [hu] at h; cases h
  · rw [hany] at h; cases h
  · rw [hany] at h; cases h
  · rw [he]
    obtain ⟨g, hg, hag⟩ := egStart_agree (fun f' z => tauELstate (netlistR N) o f' [p.compl] z)
      none (netlistR N) o.restrict o.rc ch StateSet.empty StateSet.univ _ _ false
      (egHyps_state N o StateSet.univ [p.compl] StateSet.empty (netlistR N) _) trivial none rfl
      (fun _ _ h => by cases h)
    have hgu : g = StateSet.univ := by
      rcases hg with h | ⟨h, _⟩
      · exact h
      · cases h
    subst hgu
    apply StateSet.ext
    intro s
    exact not_congr (hag s (fun c h => by cases h))

variable (reach : Option (StateSet S × StateSet S)) (hE : InputEquiv N) (hN : NextInputFree N)

include hE hN

/-- **`FGp` decides `A F G p` over `designR`**, in every mode of `EG_fair`,
for `p` that may depend on the inputs, with or without `reach_step` (as
`check_FGp_conjunction` passes it when `FGp_within_reachable` is set): `F G
p` holds in every state of `I` according to `FGp` iff every infinite
`designR` path from a state of `I` satisfies `F G p`.  `I` is closed under
changing the inputs, and the state of `reach_step` is that of the
reachability from `I`. -/
theorem FGcode_holds_iff (I : StateSet S) (hI : IClosed N I)
    (hreach : ∀ r fr, reach = some (r, fr) → ReachInv (netlistR N) I r fr) :
    (∀ s, I s → FGcode N o p reach ch s) ↔ ∀ s, I s → satAFG (designR N) p s := by
  have hex := EGfairCode_exists_iff o StateSet.univ [p.compl] none reach ch hE hN
    (Or.inl rfl) hI hreach
  rw [satAFG_eq_compl]
  constructor
  · intro h s hs hsem
    obtain ⟨t, ht, hX⟩ := hex.2 ⟨s, hs, hsem⟩
    exact h t ht hX
  · intro h s hs hX
    obtain ⟨t, ht, hsem⟩ := hex.1 ⟨s, hs, hX⟩
    exact h t ht hsem

end FG

/-- `check_states` of a conjunction, as `FGp_conjunction` computes it,
holds iff every conjunct holds in every constrained initial state; so each
conjunct can be decided by its own theorem (`FGcode_holds_iff` for the
`F G p` conjuncts). -/
theorem checkStates_conjunction_proved_iff (initial constraints Fs : List (StateSet S)) :
    checkStates initial constraints (conjunction Fs) = Verdict.proved ↔
      ∀ F ∈ Fs, ∀ s, StateSet.allOf (initial ++ constraints) s → F s := by
  rw [checkStates_proved_iff, conjunction_eq_allOf]
  exact ⟨fun h F hF s hs => h s hs F hF, fun h s hs F hF => h F hF s hs⟩

/-! ### The hypotheses for the netlist of a transition relation -/

namespace BddEX

open EarlyQuant

/-- A BDD that does not depend on the variables in `vs`. -/
def FreeOf (vs : List Nat) (c : StateSet Valuation) : Prop :=
  ∀ σ τ, (∀ w, w ∉ vs → σ w = τ w) → (c σ ↔ c τ)

/-- `inputEq` of `toNetlist` is an equivalence. -/
theorem toNetlist_inputEquiv (tr : TransitionRelation) (initial : List (StateSet Valuation)) :
    InputEquiv (toNetlist tr initial) where
  symm := fun _ _ h w hw => (h w hw).symm
  trans := fun _ _ _ h₁ h₂ w hw => (h₁ w hw).trans (h₂ w hw)

/-- **M11 for the netlist of a transition relation**: it holds when no
transition conjunct depends on the next-state variable of an input.  The
conjuncts that `bdd_enginet` builds for the latches, `aig2bdd(next) ==
next_bdd`, are over current-state variables and latch next-state variables;
for the `TRANS` conjuncts this is the condition that `TRANS` does not refer
to the next value of an input. -/
theorem toNetlist_nextInputFree (tr : TransitionRelation) (initial : List (StateSet Valuation))
    (hwf : WF tr.variables)
    (hT : ∀ c ∈ tr.transitionConjuncts, FreeOf (inputNxts tr.variables) c) :
    NextInputFree (toNetlist tr initial) := by
  intro s s' s'' ht he c hc
  have hagree : ∀ w, w ∉ inputNxts tr.variables →
      combine tr.variables s s' w = combine tr.variables s s'' w := by
    intro w hw
    by_cases hn : w ∈ tr.variables.map VarPair.nxt
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hn
      rw [combine_nxt _ hwf _ _ v hv, combine_nxt _ hwf _ _ v hv]
      apply he
      intro hi
      obtain ⟨u, hu, hcu⟩ := List.mem_map.1 hi
      have hu' := List.mem_filter.1 hu
      exact hw (List.mem_map.2 ⟨u, hu, hwf.cur_nxt u hu'.1 v hv hcu⟩)
    · rw [combine_other _ _ _ w hn, combine_other _ _ _ w hn]
  exact (hT c hc _ _ hagree).1 (ht c hc)

/-- The constrained initial states of the netlist of a transition relation
are closed under changing the inputs when no initial-state conjunct
depends on the current-state variable of an input. -/
theorem toNetlist_iClosed (tr : TransitionRelation) (initial : List (StateSet Valuation))
    (hinit : ∀ c ∈ initial, FreeOf (inputCurs tr.variables) c) :
    IClosed (toNetlist tr initial) (StateSet.allOf (initial ++ tr.constraintConjuncts)) := by
  intro s t hs he hc p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact (hinit p hp s t he).1 (hs p (List.mem_append.2 (Or.inl hp)))
  · exact hc p hp

end BddEX

end BddEngine
