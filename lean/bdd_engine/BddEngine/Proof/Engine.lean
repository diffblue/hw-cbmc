/-
Module: Proofs — the engine

Correctness of the functions of `Impl.Engine`:

* `eval_iff_sat_on`: `eval` agrees with `sat` on every forward-closed set
  without dead ends; `eval_eq_sat` is the special case of a left-total `R`,
  and `eval_eq_sat_of_needsRec` drops the assumption for formulas without
  `EF`, `AG`, `EU`, `AU`, `ER`, `AR`.
* `checkCTL_proved_iff_of_agree`, `checkAGp_proved_iff`,
  `checkAGp_cover_proved_iff`, and the `agpLoop` lemmas.
* `deadEndReachableCode_iff`: the test in `reject_dead_ends` decides whether
  a state of the set `dead` that `dead_ends` returns is reachable;
  `deadEndReachable_iff_of`: that is a reachable dead end if `dead` is
  sound and complete (`DeadSound`, `DeadComplete`), as `deadEndsCode` is.
* `engine_proved_iff`, `engine_refuted_iff`, `engine_failure_iff`,
  `engine_AGp_proved_iff`, `engine_AGp_cover_proved_iff`: the verdicts of the
  whole engine, with no assumption on the transition relation; the
  verdicts other than `failure` need `DeadComplete` of `dead`.
-/

import BddEngine.Impl.Engine
import BddEngine.Proof.ModelChecker
import BddEngine.Proof.CTL

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type} {A : Type}

/-! ### n-ary conjunction and disjunction -/

private theorem foldl_inter (s : S) :
    ∀ (l : List (StateSet S)) (acc : StateSet S),
      (l.foldl (fun a b => a ∩ b) acc) s ↔ (acc s ∧ ∀ p ∈ l, p s) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons q rest ih =>
    intro acc
    rw [List.foldl_cons, ih (acc ∩ q)]
    constructor
    · intro ⟨⟨hacc, hq⟩, hrest⟩
      refine ⟨hacc, ?_⟩
      intro p hp
      rcases List.mem_cons.1 hp with heq | hmem
      · rw [heq]; exact hq
      · exact hrest p hmem
    · intro ⟨hacc, hall⟩
      exact ⟨⟨hacc, hall q (List.mem_cons.2 (Or.inl rfl))⟩,
        fun p hp => hall p (List.mem_cons.2 (Or.inr hp))⟩

private theorem foldl_union (s : S) :
    ∀ (l : List (StateSet S)) (acc : StateSet S),
      (l.foldl (fun a b => a ∪ b) acc) s ↔ (acc s ∨ ∃ p ∈ l, p s) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons q rest ih =>
    intro acc
    rw [List.foldl_cons, ih (acc ∪ q)]
    constructor
    · intro h
      rcases h with (hacc | hq) | ⟨p, hp, hps⟩
      · exact Or.inl hacc
      · exact Or.inr ⟨q, List.mem_cons.2 (Or.inl rfl), hq⟩
      · exact Or.inr ⟨p, List.mem_cons.2 (Or.inr hp), hps⟩
    · intro h
      rcases h with hacc | ⟨p, hp, hps⟩
      · exact Or.inl (Or.inl hacc)
      · rcases List.mem_cons.1 hp with heq | hmem
        · exact Or.inl (Or.inr (by rw [heq] at hps; exact hps))
        · exact Or.inr ⟨p, hmem, hps⟩

theorem conjunction_spec (l : List (StateSet S)) (s : S) :
    conjunction l s ↔ ∀ p ∈ l, p s := by
  rw [conjunction, foldl_inter s l StateSet.univ]
  exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

theorem disjunction_spec (l : List (StateSet S)) (s : S) :
    disjunction l s ↔ ∃ p ∈ l, p s := by
  rw [disjunction, foldl_union s l StateSet.empty]
  exact ⟨fun h => h.elim (fun hf => hf.elim) id, fun h => Or.inr h⟩

theorem conjunction_eq_allOf (l : List (StateSet S)) :
    conjunction l = StateSet.allOf l :=
  StateSet.ext (conjunction_spec l)

theorem conjunction_cons_iff (x : StateSet S) (l : List (StateSet S)) (s : S) :
    conjunction (x :: l) s ↔ x s ∧ StateSet.allOf l s := by
  rw [conjunction_spec]
  constructor
  · intro h
    exact ⟨h x (List.mem_cons.2 (Or.inl rfl)),
      fun p hp => h p (List.mem_cons.2 (Or.inr hp))⟩
  · intro ⟨hx, hl⟩ p hp
    rcases List.mem_cons.1 hp with heq | hmem
    · rw [heq]; exact hx
    · exact hl p hmem

/-! ### `bdd_enginet::CTL` -/

section Eval

variable [Enumerated S] (R : S → S → Prop) (L : A → StateSet S)

theorem eval_foldl_and (fs : List (Formula A)) :
    ∀ acc : Formula A, eval R L (fs.foldl Formula.and acc) =
      (fs.map (eval R L)).foldl (fun a b => a ∩ b) (eval R L acc) := by
  induction fs with
  | nil => intro acc; rfl
  | cons f fs ih => intro acc; exact ih (Formula.and acc f)

theorem eval_foldl_or (fs : List (Formula A)) :
    ∀ acc : Formula A, eval R L (fs.foldl Formula.or acc) =
      (fs.map (eval R L)).foldl (fun a b => a ∪ b) (eval R L acc) := by
  induction fs with
  | nil => intro acc; rfl
  | cons f fs ih => intro acc; exact ih (Formula.or acc f)

/-- `bdd_enginet::CTL` on an `ID_and` with any number of operands. -/
theorem eval_andN (fs : List (Formula A)) :
    eval R L (andN fs) = conjunction (fs.map (eval R L)) :=
  eval_foldl_and R L fs Formula.tru

/-- `bdd_enginet::CTL` on an `ID_or` with any number of operands. -/
theorem eval_orN (fs : List (Formula A)) :
    eval R L (orN fs) = disjunction (fs.map (eval R L)) :=
  eval_foldl_or R L fs Formula.fls

/-- `bdd_enginet::CTL` on an `ID_notequal` with Boolean operands. -/
theorem eval_neqF (f g : Formula A) :
    eval R L (neqF f g) = (eval R L f).xor (eval R L g) :=
  rfl

theorem eval_foldl_xor (fs : List (Formula A)) :
    ∀ acc : Formula A,
      eval R L (fs.foldl (fun a b => Formula.not (Formula.iff a b)) acc) =
        (fs.map (eval R L)).foldl (fun a b => a.xor b) (eval R L acc) := by
  induction fs with
  | nil => intro acc; rfl
  | cons f fs ih => intro acc; exact ih (Formula.not (Formula.iff acc f))

/-- `bdd_enginet::CTL` on an `ID_xor` with any number of operands. -/
theorem eval_xorN (fs : List (Formula A)) :
    eval R L (xorN fs) =
      (fs.map (eval R L)).foldl (fun a b => a.xor b) StateSet.empty :=
  eval_foldl_xor R L fs Formula.fls

/-- `bdd_enginet::CTL` on an `ID_xnor` with any number of operands. -/
theorem eval_xnorN (fs : List (Formula A)) :
    eval R L (xnorN fs) =
      ((fs.map (eval R L)).foldl (fun a b => a.xor b) StateSet.empty).compl := by
  rw [xnorN, eval, eval_xorN]

/-- `bdd_enginet::CTL` on an `ID_nand` with any number of operands. -/
theorem eval_nandN (fs : List (Formula A)) :
    eval R L (nandN fs) = (conjunction (fs.map (eval R L))).compl := by
  rw [nandN, eval, eval_andN]

/-- `bdd_enginet::CTL` on an `ID_nor` with any number of operands. -/
theorem eval_norN (fs : List (Formula A)) :
    eval R L (norN fs) = (disjunction (fs.map (eval R L))).compl := by
  rw [norN, eval, eval_orN]

/-- `bdd_enginet::CTL` on an `ID_if`: the usual if-then-else semantics. -/
theorem eval_iteF (c t e : Formula A) :
    eval R L (iteF c t e) =
      fun s => if eval R L c s then eval R L t s else eval R L e s := by
  funext s
  simp only [iteF, eval, StateSet.union_apply, StateSet.inter_apply,
    StateSet.compl_apply]
  by_cases hc : eval R L c s <;> simp [hc]

/-- `bdd_enginet::CTL` on an `ID_cond`: the chain of condition/value pairs,
read from the first to the last, falling through to `default` if none of
the conditions holds. -/
theorem eval_condN (pairs : List (Formula A × Formula A)) (default : Formula A) :
    eval R L (condN pairs default) =
      pairs.foldr
        (fun p acc s => if eval R L p.1 s then eval R L p.2 s else acc s)
        (eval R L default) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    show eval R L (iteF p.1 p.2 (condN ps default)) = _
    rw [eval_iteF, List.foldr_cons]
    funext s
    by_cases hc : eval R L p.1 s
    · simp [hc]
    · simp only [hc, ite_false]
      exact congrFun ih s

/-- **Correctness of `bdd_enginet::CTL`**, relative to a part `Z` of the
state space: on a forward-closed set without dead ends, the BDD the engine
computes agrees with the CTL semantics.  For the engine, `Z` is the set of
states reachable from the constrained initial states. -/
theorem eval_iff_sat_on {Z : StateSet S} (hZ : ForwardClosed R Z)
    (hT : LeftTotalOn R Z) (φ : Formula A) :
    AgreeOn Z (eval R L φ) (sat R L φ) := by
  induction φ with
  | tru => exact fun _ _ => Iff.rfl
  | fls => exact fun _ _ => Iff.rfl
  | atom a => exact fun _ _ => Iff.rfl
  | not f ih =>
    rw [eval, sat]
    exact ih.compl
  | and f g ihf ihg =>
    rw [eval, sat]
    intro t ht
    rw [StateSet.inter_apply, StateSet.inter_apply]
    exact and_congr (ihf t ht) (ihg t ht)
  | or f g ihf ihg =>
    rw [eval, sat]
    intro t ht
    rw [StateSet.union_apply, StateSet.union_apply]
    exact or_congr (ihf t ht) (ihg t ht)
  | implies f g ihf ihg =>
    rw [eval, sat]
    intro t ht
    rw [StateSet.union_apply, StateSet.union_apply]
    exact or_congr (ihf.compl t ht) (ihg t ht)
  | iff f g ihf ihg =>
    rw [eval, sat]
    intro t ht
    exact iff_congr (ihf t ht) (ihg t ht)
  | EX f ih =>
    rw [eval, sat]
    intro t ht
    exact ⟨pre_congr_on R hZ ih ht, pre_congr_on R hZ ih.symm ht⟩
  | AX f ih =>
    rw [eval, sat, AXsym_eq_preAll]
    intro t ht
    exact ⟨preAll_congr_on R hZ ih ht, preAll_congr_on R hZ ih.symm ht⟩
  | EF f ih =>
    rw [eval, sat, EFsym_eq_reach]
    intro t ht
    exact (Iff.intro (reach_congr_on R hZ ih ht) (reach_congr_on R hZ ih.symm ht)).trans
      (reach_iff_satEF_on R hZ hT _ ht)
  | EG f ih =>
    rw [eval, sat, EGsym_eq_satEG]
    intro t ht
    exact ⟨satEG_congr_on R hZ ih ht, satEG_congr_on R hZ ih.symm ht⟩
  | AF f ih =>
    rw [eval, sat, AFsym, EGsym_eq_satEG, satAF_eq]
    intro t ht
    rw [StateSet.compl_apply, StateSet.compl_apply]
    exact not_congr
      ⟨satEG_congr_on R hZ ih.compl ht, satEG_congr_on R hZ ih.compl.symm ht⟩
  | AG f ih =>
    rw [eval, sat, AGsym, EFsym_eq_reach, satAG_eq]
    intro t ht
    rw [StateSet.compl_apply, StateSet.compl_apply]
    exact not_congr ((Iff.intro (reach_congr_on R hZ ih.compl ht)
      (reach_congr_on R hZ ih.compl.symm ht)).trans (reach_iff_satEF_on R hZ hT _ ht))
  | EU f g ihf ihg =>
    rw [eval, sat, EUsym_eq_euntil]
    intro t ht
    exact (Iff.intro (euntil_congr_on R hZ ihf ihg ht)
      (euntil_congr_on R hZ ihf.symm ihg.symm ht)).trans
      (euntil_iff_satEU_on R hZ hT _ _ ht)
  | AU f g ihf ihg =>
    rw [eval, sat, AUsym_eq_auntil]
    intro t ht
    exact (Iff.intro (auntil_congr_on R hZ ihf ihg ht)
      (auntil_congr_on R hZ ihf.symm ihg.symm ht)).trans
      (auntil_iff_satAU_on R hZ hT _ _ ht)
  | ER f g ihf ihg =>
    rw [eval, sat, ERsym, AUsym_eq_auntil, satER_eq]
    intro t ht
    rw [StateSet.compl_apply, StateSet.compl_apply]
    exact not_congr ((Iff.intro (auntil_congr_on R hZ ihf.compl ihg.compl ht)
      (auntil_congr_on R hZ ihf.compl.symm ihg.compl.symm ht)).trans
      (auntil_iff_satAU_on R hZ hT _ _ ht))
  | AR f g ihf ihg =>
    rw [eval, sat, ARsym, EUsym_eq_euntil, satAR_eq]
    intro t ht
    rw [StateSet.compl_apply, StateSet.compl_apply]
    exact not_congr ((Iff.intro (euntil_congr_on R hZ ihf.compl ihg.compl ht)
      (euntil_congr_on R hZ ihf.compl.symm ihg.compl.symm ht)).trans
      (euntil_iff_satEU_on R hZ hT _ _ ht))

/-- **Correctness of `bdd_enginet::CTL`** for a left-total `R`. -/
theorem eval_eq_sat (hR : LeftTotal R) (φ : Formula A) : eval R L φ = sat R L φ :=
  StateSet.ext fun t =>
    eval_iff_sat_on R L (forwardClosed_univ R) (leftTotalOn_univ hR) φ t trivial

/-- **Correctness of `bdd_enginet::CTL` with dead ends**, for the formulas
that `needs_left_total` lets through: without `EF`, `AG`, `EU`, `AU`, `ER`,
`AR`, the engine computes `sat` exactly, whatever `R` is. -/
theorem eval_eq_sat_of_needsRec (φ : Formula A) (h : needsRec φ = false) :
    eval R L φ = sat R L φ := by
  induction φ with
  | tru => rfl
  | fls => rfl
  | atom a => rfl
  | not f ih =>
    simp only [needsRec] at h
    rw [eval, sat, ih h]
  | and f g ihf ihg =>
    simp only [needsRec, Bool.or_eq_false_iff] at h
    rw [eval, sat, ihf h.1, ihg h.2]
  | or f g ihf ihg =>
    simp only [needsRec, Bool.or_eq_false_iff] at h
    rw [eval, sat, ihf h.1, ihg h.2]
  | implies f g ihf ihg =>
    simp only [needsRec, Bool.or_eq_false_iff] at h
    rw [eval, sat, ihf h.1, ihg h.2]
  | iff f g ihf ihg =>
    simp only [needsRec, Bool.or_eq_false_iff] at h
    rw [eval, sat, ihf h.1, ihg h.2]
  | EX f ih =>
    simp only [needsRec] at h
    rw [eval, sat, ih h]
  | AX f ih =>
    simp only [needsRec] at h
    rw [eval, sat, ih h, AXsym_eq_preAll]
  | EG f ih =>
    simp only [needsRec] at h
    rw [eval, sat, ih h, EGsym_eq_satEG]
  | AF f ih =>
    simp only [needsRec] at h
    rw [eval, sat, ih h, AFsym, EGsym_eq_satEG, satAF_eq]
  | EF f _ => simp [needsRec] at h
  | AG f _ => simp [needsRec] at h
  | EU f g _ _ => simp [needsRec] at h
  | AU f g _ _ => simp [needsRec] at h
  | ER f g _ _ => simp [needsRec] at h
  | AR f g _ _ => simp [needsRec] at h

end Eval

theorem needsRec_of_temporalFree (p : Formula A) (h : temporalFree p = true) :
    needsRec p = false := by
  induction p with
  | tru => rfl
  | fls => rfl
  | atom _ => rfl
  | not f ih =>
    simp only [temporalFree] at h
    simp only [needsRec]
    exact ih h
  | and f g ihf ihg | or f g ihf ihg | implies f g ihf ihg | iff f g ihf ihg =>
    simp only [temporalFree, Bool.and_eq_true] at h
    simp only [needsRec, Bool.or_eq_false_iff]
    exact ⟨ihf h.1, ihg h.2⟩
  | _ => simp [temporalFree] at h

theorem temporalFree_of_isAGp {φ p : Formula A} (h : isAGp φ = some p) :
    temporalFree p = true := by
  unfold isAGp at h
  split at h
  · split at h
    · cases h
      assumption
    · cases h
  · cases h

theorem needsLeftTotal_of_isAGp_some {φ p : Formula A} (h : isAGp φ = some p) :
    needsLeftTotal φ = false := by
  unfold needsLeftTotal
  rw [h]

theorem needsLeftTotal_of_isAGp_none {φ : Formula A} (h : isAGp φ = none) :
    needsLeftTotal φ = needsRec φ := by
  unfold needsLeftTotal
  rw [h]

/-! ### `bdd_enginet::check_CTL` -/

section CheckCTL

variable [Enumerated S] (R : S → S → Prop) (L : A → StateSet S)
  (initial constraints : List (StateSet S))

/-- **Correctness of `check_CTL`**, given that `eval` agrees with `sat` on
the constrained initial states: it reports `proved` exactly when the property
holds there. -/
theorem checkCTL_proved_iff_of_agree (φ : Formula A)
    (h : ∀ s, StateSet.allOf (initial ++ constraints) s →
      (eval R L φ s ↔ sat R L φ s)) :
    checkCTL R L initial constraints φ = Verdict.proved ↔
      Holds R L (StateSet.allOf (initial ++ constraints)) φ := by
  rw [checkCTL]
  by_cases hempty :
      conjunction ((eval R L φ).compl :: (initial ++ constraints)) = StateSet.empty
  · rw [ite_yes hempty]
    refine ⟨fun _ s hI => ?_, fun _ => rfl⟩
    apply Classical.byContradiction
    intro hn
    exact StateSet.eq_empty_iff.1 hempty s
      ((conjunction_cons_iff _ _ s).2 ⟨fun he => hn ((h s hI).1 he), hI⟩)
  · rw [ite_no hempty]
    constructor
    · intro h'
      cases h'
    · intro hall
      exfalso
      refine hempty (StateSet.eq_empty_iff.2 ?_)
      intro s hs
      obtain ⟨hne, hI⟩ := (conjunction_cons_iff _ _ s).1 hs
      exact hne ((h s hI).2 (hall s hI))

/-- `check_CTL` reports `proved` or `refuted`, never `failure`. -/
theorem checkCTL_refuted_iff (φ : Formula A) :
    checkCTL R L initial constraints φ = Verdict.refuted ↔
      checkCTL R L initial constraints φ ≠ Verdict.proved := by
  rw [checkCTL]
  by_cases hempty :
      conjunction ((eval R L φ).compl :: (initial ++ constraints)) = StateSet.empty
  · rw [ite_yes hempty]
    exact ⟨fun h => (by cases h), fun h => absurd rfl h⟩
  · rw [ite_no hempty]
    exact ⟨fun _ h => (by cases h), fun _ => rfl⟩

theorem checkCTL_ne_failure (φ : Formula A) :
    checkCTL R L initial constraints φ ≠ Verdict.failure := by
  rw [checkCTL]
  by_cases hempty :
      conjunction ((eval R L φ).compl :: (initial ++ constraints)) = StateSet.empty
  · rw [ite_yes hempty]; intro h; cases h
  · rw [ite_no hempty]; intro h; cases h

/-- **Correctness of `check_CTL`** for a left-total `R`. -/
theorem checkCTL_proved_iff (hR : LeftTotal R) (φ : Formula A) :
    checkCTL R L initial constraints φ = Verdict.proved ↔
      Holds R L (StateSet.allOf (initial ++ constraints)) φ :=
  checkCTL_proved_iff_of_agree R L initial constraints φ
    (fun s _ => by rw [eval_eq_sat R L hR])

end CheckCTL

/-! ### `bdd_enginet::check_AGp` -/

section AGp

variable [Enumerated S] (R : S → S → Prop) (init : StateSet S)

theorem agpLoop_refuted {iteration : Nat} {states : StateSet S}
    (h : ¬ (states ∩ init) = StateSet.empty) :
    agpLoop R init iteration states = AGpResult.refutedAt (iteration + 1) := by
  rw [agpLoop.eq_def, dite_neg h]

theorem agpLoop_saturated {iteration : Nat} {states : StateSet S}
    (hreach : (states ∩ init) = StateSet.empty) (hfix : tauEF R states = states) :
    agpLoop R init iteration states = AGpResult.saturated := by
  rw [agpLoop.eq_def, dite_pos hreach, dite_pos hfix]

theorem agpLoop_next {iteration : Nat} {states : StateSet S}
    (hreach : (states ∩ init) = StateSet.empty)
    (hfix : ¬ tauEF R states = states) :
    agpLoop R init iteration states =
      agpLoop R init (iteration + 1) (tauEF R states) := by
  rw [agpLoop.eq_def, dite_pos hreach, dite_neg hfix]

omit [Enumerated S] in
theorem reach_mono {p q : StateSet S} (h : p ⊆ q) : Reach R p ⊆ Reach R q := by
  intro s hs
  induction hs with
  | base hp => exact Reach.base (h _ hp)
  | step hR _ ih => exact Reach.step hR ih

omit [Enumerated S] in
/-- `reachWithin` of the next iterate is `reachWithin` one step further. -/
theorem reachWithin_tauEF (T : StateSet S) :
    ∀ m, reachWithin R (tauEF R T) m = reachWithin R T (m + 1) := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
    show (tauEF R T) ∪ pre R (reachWithin R (tauEF R T) k) = _
    rw [ih]
    show T ∪ pre R T ∪ pre R (reachWithin R T (k + 1)) = T ∪ pre R (reachWithin R T (k + 1))
    apply StateSet.ext
    intro s
    constructor
    · intro h
      rcases h with (hT | hpre) | hpre2
      · exact Or.inl hT
      · exact Or.inr (pre_mono R (subset_reachWithin R T (k + 1)) s hpre)
      · exact Or.inr hpre2
    · intro h
      rcases h with hT | hpre
      · exact Or.inl (Or.inl hT)
      · exact Or.inr hpre

/-- **Soundness of `Property proved`**: if the loop saturates, no initial
state can reach the target set.  No assumption on `R` is needed. -/
theorem agpLoop_saturated_sound :
    ∀ (iteration : Nat) (states : StateSet S),
      agpLoop R init iteration states = AGpResult.saturated →
        ∀ s, init s → ¬ Reach R states s := by
  refine agpLoop.induct R init
    (motive := fun iteration states =>
      agpLoop R init iteration states = AGpResult.saturated →
        ∀ s, init s → ¬ Reach R states s) ?_ ?_ ?_
  · -- saturation: `states` is closed under `pre`, and misses `init`
    intro iteration states hreach hfix _ s hinit hr
    have hclosed : ∀ t, Reach R states t → states t := by
      intro t ht
      induction ht with
      | base hp => exact hp
      | @step t t' hR _ ih =>
        have : tauEF R states t := Or.inr ⟨t', hR, ih⟩
        rw [hfix] at this
        exact this
    have := StateSet.eq_empty_iff.1 hreach s
    exact this ⟨hclosed s hr, hinit⟩
  · -- the recursive step
    intro iteration states hreach hfix ih heq s hinit hr
    rw [agpLoop_next R init hreach hfix] at heq
    exact ih heq s hinit (reach_mono R (tauEF_infl R states) s hr)
  · -- the refuting exit cannot produce `saturated`
    intro iteration states hreach heq
    rw [agpLoop_refuted R init hreach] at heq
    exact absurd heq (by simp)

/-- **Soundness of `Property refuted`**, with the counterexample length: if
the loop refutes at iteration `k`, some initial state reaches the target set
in at most `k - 1` steps, so a counterexample with `k` timeframes exists.
This is the justification for `compute_counterexample(property, iteration)`. -/
theorem agpLoop_refuted_sound :
    ∀ (iteration : Nat) (states : StateSet S) (k : Nat),
      agpLoop R init iteration states = AGpResult.refutedAt k →
        iteration + 1 ≤ k ∧
          ∃ s, init s ∧ reachWithin R states (k - iteration - 1) s := by
  refine agpLoop.induct R init
    (motive := fun iteration states =>
      ∀ k, agpLoop R init iteration states = AGpResult.refutedAt k →
        iteration + 1 ≤ k ∧
          ∃ s, init s ∧ reachWithin R states (k - iteration - 1) s) ?_ ?_ ?_
  · intro iteration states hreach hfix k heq
    rw [agpLoop_saturated R init hreach hfix] at heq
    exact absurd heq (by simp)
  · intro iteration states hreach hfix ih k heq
    rw [agpLoop_next R init hreach hfix] at heq
    obtain ⟨hle, s, hinit, hw⟩ := ih k heq
    refine ⟨by omega, s, hinit, ?_⟩
    rw [reachWithin_tauEF] at hw
    have e : k - (iteration + 1) - 1 + 1 = k - iteration - 1 := by omega
    rw [e] at hw
    exact hw
  · intro iteration states hreach k heq
    rw [agpLoop_refuted R init hreach] at heq
    have hk : k = iteration + 1 := by
      cases heq
      rfl
    subst hk
    refine ⟨Nat.le_refl _, ?_⟩
    obtain ⟨s, hs⟩ := StateSet.ne_empty_iff.1 hreach
    have e : iteration + 1 - iteration - 1 = 0 := by omega
    rw [e]
    exact ⟨s, hs.2, hs.1⟩

/-- **The loop decides reachability.** -/
theorem agpLoop_saturated_iff (T : StateSet S) :
    agpLoop R init 0 T = AGpResult.saturated ↔ ∀ s, init s → ¬ Reach R T s := by
  constructor
  · exact agpLoop_saturated_sound R init 0 T
  · intro hno
    -- the only other outcome produces a reachable witness
    match h : agpLoop R init 0 T with
    | AGpResult.saturated => rfl
    | AGpResult.refutedAt k =>
      obtain ⟨_, s, hinit, hw⟩ := agpLoop_refuted_sound R init 0 T k h
      exact absurd (reachWithin_subset_reach R T _ s hw) (hno s hinit)

end AGp

/-! ### Putting `check_AGp` together -/

theorem agpVerdict_ne_failure (b : Bool) (r : AGpResult) :
    agpVerdict b r ≠ Verdict.failure := by
  cases r <;> cases b <;> simp [agpVerdict]

section CheckAGp

variable [Enumerated S] (R : S → S → Prop) (L : A → StateSet S)
  (initial constraints : List (StateSet S))

theorem checkAGp_eq (p : Formula A) (hp : temporalFree p = true) :
    checkAGp R L initial constraints p =
      agpLoop R (StateSet.allOf initial) 0
        (StateSet.allOf ((sat R L p).compl :: constraints)) := by
  rw [checkAGp, conjunction_eq_allOf, conjunction_eq_allOf,
    eval_eq_sat_of_needsRec R L p (needsRec_of_temporalFree p hp)]

/-- **Correctness of `check_AGp` for an `AG p` property.**  It reports
`proved` exactly when no initial state can reach a state that satisfies the
constraints and violates `p`.  No assumption on `R` is needed: this is
reachability along finite paths. -/
theorem checkAGp_proved_iff (p : Formula A) (hp : temporalFree p = true) :
    agpVerdict false (checkAGp R L initial constraints p) = Verdict.proved ↔
      ∀ s, StateSet.allOf initial s →
        ¬ Reach R (StateSet.allOf ((sat R L p).compl :: constraints)) s := by
  rw [checkAGp_eq R L initial constraints p hp]
  constructor
  · intro h
    have hsat : agpLoop R (StateSet.allOf initial) 0
        (StateSet.allOf ((sat R L p).compl :: constraints)) = AGpResult.saturated := by
      match heq : agpLoop R (StateSet.allOf initial) 0
          (StateSet.allOf ((sat R L p).compl :: constraints)) with
      | AGpResult.saturated => rfl
      | AGpResult.refutedAt k =>
        rw [heq] at h
        exact absurd h (by simp [agpVerdict])
    exact (agpLoop_saturated_iff R (StateSet.allOf initial) _).1 hsat
  · intro hno
    rw [(agpLoop_saturated_iff R (StateSet.allOf initial) _).2 hno]
    rfl

/-- **Correctness of `check_AGp` for a `cover` property.**  `cover q` is
normalized to `always !q`, so `p` is `!q` and the engine reports `proved`
exactly when some initial state reaches a `q` state. -/
theorem checkAGp_cover_proved_iff (p : Formula A) (hp : temporalFree p = true) :
    agpVerdict true (checkAGp R L initial constraints p) = Verdict.proved ↔
      ∃ s, StateSet.allOf initial s ∧
        Reach R (StateSet.allOf ((sat R L p).compl :: constraints)) s := by
  rw [checkAGp_eq R L initial constraints p hp]
  have hiff := agpLoop_saturated_iff R (StateSet.allOf initial)
    (StateSet.allOf ((sat R L p).compl :: constraints))
  constructor
  · intro h
    have hnotsat : ¬ agpLoop R (StateSet.allOf initial) 0
        (StateSet.allOf ((sat R L p).compl :: constraints)) = AGpResult.saturated := by
      intro heq
      rw [heq] at h
      exact absurd h (by simp [agpVerdict])
    apply Classical.byContradiction
    intro hno
    exact hnotsat (hiff.2 fun s hinit hr => hno ⟨s, hinit, hr⟩)
  · intro ⟨s, hinit, hr⟩
    have hnotsat : ¬ agpLoop R (StateSet.allOf initial) 0
        (StateSet.allOf ((sat R L p).compl :: constraints)) = AGpResult.saturated :=
      fun heq => hiff.1 heq s hinit hr
    match heq : agpLoop R (StateSet.allOf initial) 0
        (StateSet.allOf ((sat R L p).compl :: constraints)) with
    | AGpResult.saturated => exact absurd heq hnotsat
    | AGpResult.refutedAt k => rfl

end CheckAGp

/-! ### `bdd_enginet::reject_dead_ends` -/

theorem deadEndsCode_eq (R : S → S → Prop) (valid : StateSet S) :
    deadEndsCode R valid = DeadEnd R valid := by
  apply StateSet.ext
  intro s
  constructor
  · intro ⟨hv, hn⟩
    exact ⟨hv, fun ⟨s', hR⟩ => hn ⟨s', hR, trivial⟩⟩
  · intro ⟨hv, hn⟩
    exact ⟨hv, fun ⟨s', hR, _⟩ => hn ⟨s', hR⟩⟩

/-- A set `dead` that contains every reachable state without a successor:
what the engine needs of the result of `dead_ends`. -/
def DeadComplete (R : S → S → Prop) (I dead : StateSet S) : Prop :=
  ∀ z, Reachable R I z → (¬ ∃ s', R z s') → dead z

/-- Every state of `dead` that is reachable is a dead end in `valid`: what
makes `failure` mean that a dead end is reachable. -/
def DeadSound (R : S → S → Prop) (valid I dead : StateSet S) : Prop :=
  ∀ z, Reachable R I z → dead z → DeadEnd R valid z

/-- **The test in `reject_dead_ends` decides reachability of `dead`**: it
fires iff a state of `dead` is reachable from a constrained initial state. -/
theorem deadEndReachableCode_iff [Enumerated S] (R : S → S → Prop)
    (dead : StateSet S) (initial constraints : List (StateSet S)) :
    deadEndReachableCode R dead initial constraints ↔
      ∃ z, Reachable R (StateSet.allOf (initial ++ constraints)) z ∧ dead z := by
  rw [deadEndReachableCode, EFsym_eq_reach]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := StateSet.ne_empty_iff.1 h
    obtain ⟨hr, hI⟩ := (conjunction_cons_iff _ _ s).1 hs
    exact exists_reachable_of_init_reach R _ _ (Reachable.init hI) hr
  · intro ⟨z, hz, hd⟩
    obtain ⟨i, hI, hr⟩ := exists_init_reach_of_reachable R _ _ hz (Reach.base hd)
    exact StateSet.ne_empty_iff.2 ⟨i, (conjunction_cons_iff _ _ i).2 ⟨hr, hI⟩⟩

/-- With a sound and complete `dead`, the test fires iff a dead end is
reachable. -/
theorem deadEndReachable_iff_of (R : S → S → Prop) (valid I dead : StateSet S)
    (hc : DeadComplete R I dead) (hs : DeadSound R valid I dead) :
    (∃ z, Reachable R I z ∧ dead z) ↔ DeadEndReachable R valid I := by
  constructor
  · intro ⟨z, hz, hd⟩
    exact ⟨z, hz, hs z hz hd⟩
  · intro ⟨z, hz, _, hno⟩
    refine ⟨z, hz, hc z hz hno⟩

/-- `deadEndsCode` is complete for a `valid` that contains the initial
states and all successors. -/
theorem deadComplete_deadEndsCode (R : S → S → Prop) (valid I : StateSet S)
    (hI : ∀ s, I s → valid s) (hsucc : ∀ s s', R s s' → valid s') :
    DeadComplete R I (deadEndsCode R valid) := by
  intro z hz hno
  rw [deadEndsCode_eq]
  refine ⟨?_, hno⟩
  cases hz with
  | init hi => exact hI _ hi
  | step _ hR => exact hsucc _ _ hR

theorem deadSound_deadEndsCode (R : S → S → Prop) (valid I : StateSet S) :
    DeadSound R valid I (deadEndsCode R valid) := by
  intro z _ hd
  rw [deadEndsCode_eq] at hd
  exact hd

/-- If no state of a complete `dead` is reachable, the reachable states form
a forward-closed set without dead ends. -/
theorem leftTotalOn_reachable (R : S → S → Prop) (I dead : StateSet S)
    (hc : DeadComplete R I dead)
    (h : ¬ ∃ z, Reachable R I z ∧ dead z) : LeftTotalOn R (Reachable R I) := by
  intro z hz
  apply Classical.byContradiction
  intro hno
  exact h ⟨z, hz, hc z hz hno⟩

/-! ### The whole engine

No assumption on `R` here: where the engine would need left-totality and a
state of `dead` is reachable, it reports `failure`, and otherwise its
verdict is correct, provided `dead` contains every reachable state without
a successor (`DeadComplete`). -/

section Engine

variable [Enumerated S] (R : S → S → Prop) (L : A → StateSet S)
  (initial constraints : List (StateSet S)) (dead : StateSet S)

/-- **The engine fails exactly when the formula needs left-totality and a
state of `dead` is reachable from a constrained initial state.**  With
`dead = deadEndsCode R valid` this is a reachable dead end
(`deadEndReachable_iff_of`). -/
theorem engine_failure_iff (b : Bool) (φ : Formula A) :
    engine R L initial constraints dead b φ = Verdict.failure ↔
      needsLeftTotal φ = true ∧
        ∃ z, Reachable R (StateSet.allOf (initial ++ constraints)) z ∧ dead z := by
  rw [← deadEndReachableCode_iff, engine]
  by_cases hc : needsLeftTotal φ = true ∧ deadEndReachableCode R dead initial constraints
  · rw [ite_yes hc]
    exact ⟨fun _ => hc, fun _ => rfl⟩
  · rw [ite_no hc]
    refine ⟨fun h => ?_, fun h => absurd h hc⟩
    exfalso
    split at h
    · exact agpVerdict_ne_failure _ _ h
    · exact checkCTL_ne_failure R L initial constraints φ h

/-- Unless the engine fails, `eval` agrees with `sat` on the constrained
initial states. -/
theorem engine_agree
    (hdead : DeadComplete R (StateSet.allOf (initial ++ constraints)) dead)
    (b : Bool) (φ : Formula A)
    (hφ : isAGp φ = none)
    (hv : engine R L initial constraints dead b φ ≠ Verdict.failure) :
    ∀ s, StateSet.allOf (initial ++ constraints) s →
      (eval R L φ s ↔ sat R L φ s) := by
  intro s hI
  cases hn : needsRec φ with
  | false => rw [eval_eq_sat_of_needsRec R L φ hn]
  | true =>
    have hno : ¬ ∃ z, Reachable R (StateSet.allOf (initial ++ constraints)) z ∧ dead z :=
      fun hd => hv ((engine_failure_iff R L initial constraints dead b φ).2
        ⟨by rw [needsLeftTotal_of_isAGp_none hφ]; exact hn, hd⟩)
    exact eval_iff_sat_on R L (forwardClosed_reachable R _)
      (leftTotalOn_reachable R _ dead hdead hno) φ s (Reachable.init hI)

theorem engine_eq_checkCTL (b : Bool) (φ : Formula A) (hφ : isAGp φ = none)
    (hv : engine R L initial constraints dead b φ ≠ Verdict.failure) :
    engine R L initial constraints dead b φ = checkCTL R L initial constraints φ := by
  have hc : ¬ (needsLeftTotal φ = true ∧ deadEndReachableCode R dead initial constraints) :=
    fun hc => hv (by rw [engine, ite_yes hc])
  rw [engine, ite_no hc, hφ]

/-- **Soundness and completeness of `proved`** for a CTL property that is
not a top-level `AG p`: if the engine does not fail, it reports `proved`
exactly when the property holds in every constrained initial state. -/
theorem engine_proved_iff
    (hdead : DeadComplete R (StateSet.allOf (initial ++ constraints)) dead)
    (b : Bool) (φ : Formula A)
    (hφ : isAGp φ = none)
    (hv : engine R L initial constraints dead b φ ≠ Verdict.failure) :
    engine R L initial constraints dead b φ = Verdict.proved ↔
      Holds R L (StateSet.allOf (initial ++ constraints)) φ := by
  rw [engine_eq_checkCTL R L initial constraints dead b φ hφ hv]
  exact checkCTL_proved_iff_of_agree R L initial constraints φ
    (engine_agree R L initial constraints dead hdead b φ hφ hv)

/-- **Soundness and completeness of `refuted`**, likewise. -/
theorem engine_refuted_iff
    (hdead : DeadComplete R (StateSet.allOf (initial ++ constraints)) dead)
    (b : Bool) (φ : Formula A)
    (hφ : isAGp φ = none)
    (hv : engine R L initial constraints dead b φ ≠ Verdict.failure) :
    engine R L initial constraints dead b φ = Verdict.refuted ↔
      ¬ Holds R L (StateSet.allOf (initial ++ constraints)) φ := by
  rw [← engine_proved_iff R L initial constraints dead hdead b φ hφ hv,
    engine_eq_checkCTL R L initial constraints dead b φ hφ hv]
  exact checkCTL_refuted_iff R L initial constraints φ

/-- A top-level `AG p` never fails, and is decided by finite reachability. -/
theorem engine_AGp_proved_iff (φ p : Formula A) (hφ : isAGp φ = some p) :
    engine R L initial constraints dead false φ = Verdict.proved ↔
      ∀ s, StateSet.allOf initial s →
        ¬ Reach R (StateSet.allOf ((sat R L p).compl :: constraints)) s := by
  have hc : ¬ (needsLeftTotal φ = true ∧ deadEndReachableCode R dead initial constraints) := by
    rw [needsLeftTotal_of_isAGp_some hφ]
    intro h
    cases h.1
  rw [engine, ite_no hc, hφ]
  exact checkAGp_proved_iff R L initial constraints p (temporalFree_of_isAGp hφ)

/-- The same for a `cover` property (`property.is_exists_path()`). -/
theorem engine_AGp_cover_proved_iff (φ p : Formula A) (hφ : isAGp φ = some p) :
    engine R L initial constraints dead true φ = Verdict.proved ↔
      ∃ s, StateSet.allOf initial s ∧
        Reach R (StateSet.allOf ((sat R L p).compl :: constraints)) s := by
  have hc : ¬ (needsLeftTotal φ = true ∧ deadEndReachableCode R dead initial constraints) := by
    rw [needsLeftTotal_of_isAGp_some hφ]
    intro h
    cases h.1
  rw [engine, ite_no hc, hφ]
  exact checkAGp_cover_proved_iff R L initial constraints p (temporalFree_of_isAGp hφ)

end Engine

end BddEngine
