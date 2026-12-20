/-
Module: Proofs — the engine

Correctness of the functions of `Impl.Engine`:

* `eval_iff_sat_on`: `eval` agrees with `sat` on every forward-closed set
  without dead ends; `eval_eq_sat` is the special case of a left-total `R`,
  and `eval_eq_sat_of_needsRec` drops the assumption for formulas without
  `EF`, `AG`, `EU`, `AU`, `ER`, `AR`.
* `checkCTL_proved_iff_of_agree`, `checkAGp_proved_iff`,
  `checkAGp_cover_proved_iff`, `checkAGp_saturated_iff` and the
  counterexample length `checkAGp_found_shortest`, for every direction
  oracle and every `restrict_care` (the loop is in `Proof.Bidirectional`).
* `deadEndReachableCode_iff`: the test in `reject_dead_ends` decides whether
  a dead end is reachable.
* `engine_proved_iff`, `engine_refuted_iff`, `engine_failure_iff`,
  `engine_AGp_proved_iff`, `engine_AGp_cover_proved_iff`: the verdicts of the
  whole engine, with no assumption on the transition relation.
-/

import BddEngine.Impl.Engine
import BddEngine.Proof.ModelChecker
import BddEngine.Proof.Bidirectional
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

/-! ### `bdd_enginet::check_AGp`

The loop itself is proved correct in `Proof.Bidirectional`, for every
direction oracle and every `restrict_care`. -/

theorem agpVerdict_ne_failure (b : Bool) (r : AGpResult) :
    agpVerdict b r ≠ Verdict.failure := by
  cases r <;> cases b <;> simp [agpVerdict]

section CheckAGp

variable [Enumerated S] (R : S → S → Prop) (L : A → StateSet S)
  (initial constraints : List (StateSet S)) (ch : AGpChoices S)

/-- `check_AGp` is `agpStart` from the initial states to the bad states. -/
theorem checkAGp_eq (p : Formula A) (hp : temporalFree p = true) :
    checkAGp R L initial constraints ch p =
      agpStart R ch (StateSet.allOf initial)
        (StateSet.allOf ((sat R L p).compl :: constraints)) := by
  have hbad : (eval R L p).compl ∩ conjunction constraints =
      StateSet.allOf ((sat R L p).compl :: constraints) := by
    apply StateSet.ext
    intro s
    rw [← conjunction_eq_allOf, conjunction_cons_iff, conjunction_eq_allOf,
      eval_eq_sat_of_needsRec R L p (needsRec_of_temporalFree p hp)]
    exact Iff.rfl
  rw [checkAGp, hbad, conjunction_eq_allOf]
  rfl

/-- **`check_AGp` saturates iff no initial state reaches a bad state.** -/
theorem checkAGp_saturated_iff (p : Formula A) (hp : temporalFree p = true) :
    checkAGp R L initial constraints ch p = AGpResult.saturated ↔
      ∀ s, StateSet.allOf initial s →
        ¬ Reach R (StateSet.allOf ((sat R L p).compl :: constraints)) s := by
  rw [checkAGp_eq R L initial constraints ch p hp]
  exact agpStart_saturated_iff R _ _ ch

/-- **The counterexample length of `check_AGp`.**  If it reports
`found(k)`, then the shortest path from an initial state to a bad state has
exactly `k - 1` steps, so `compute_counterexample(property, p, k)` asks for a
counterexample with the minimal number of states.  This strengthens the
earlier `agpLoop_refuted_sound` (a path of at most `k - 1` steps). -/
theorem checkAGp_found_shortest (p : Formula A) (hp : temporalFree p = true) {k : Nat}
    (h : checkAGp R L initial constraints ch p = AGpResult.found k) :
    1 ≤ k ∧ ShortestPath R (StateSet.allOf initial)
      (StateSet.allOf ((sat R L p).compl :: constraints)) (k - 1) := by
  rw [checkAGp_eq R L initial constraints ch p hp] at h
  exact agpStart_found R _ _ ch h

/-- **Correctness of `check_AGp` for an `AG p` property.**  It reports
`proved` exactly when no initial state can reach a state that satisfies the
constraints and violates `p`, for every direction oracle and every
`restrict_care`.  No assumption on `R` is needed: this is reachability along
finite paths. -/
theorem checkAGp_proved_iff (p : Formula A) (hp : temporalFree p = true) :
    agpVerdict false (checkAGp R L initial constraints ch p) = Verdict.proved ↔
      ∀ s, StateSet.allOf initial s →
        ¬ Reach R (StateSet.allOf ((sat R L p).compl :: constraints)) s := by
  rw [← checkAGp_saturated_iff R L initial constraints ch p hp]
  cases checkAGp R L initial constraints ch p <;> simp [agpVerdict]

/-- **Correctness of `check_AGp` for a `cover` property.**  `cover q` is
normalized to `always !q`, so `p` is `!q` and the engine reports `proved`
exactly when some initial state reaches a `q` state. -/
theorem checkAGp_cover_proved_iff (p : Formula A) (hp : temporalFree p = true) :
    agpVerdict true (checkAGp R L initial constraints ch p) = Verdict.proved ↔
      ∃ s, StateSet.allOf initial s ∧
        Reach R (StateSet.allOf ((sat R L p).compl :: constraints)) s := by
  have h := checkAGp_saturated_iff R L initial constraints ch p hp
  constructor
  · intro hv
    apply Classical.byContradiction
    intro hno
    have hsat := h.2 fun s hs hr => hno ⟨s, hs, hr⟩
    rw [hsat] at hv
    exact absurd hv (by simp [agpVerdict])
  · intro ⟨s, hs, hr⟩
    match heq : checkAGp R L initial constraints ch p with
    | AGpResult.saturated => exact absurd hr (h.1 heq s hs)
    | AGpResult.found k => rfl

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

/-- **The test in `reject_dead_ends` is exact**: it fires iff a dead end is
reachable from a constrained initial state. -/
theorem deadEndReachableCode_iff [Enumerated S] (R : S → S → Prop)
    (valid : StateSet S) (initial constraints : List (StateSet S)) :
    deadEndReachableCode R valid initial constraints ↔
      DeadEndReachable R valid (StateSet.allOf (initial ++ constraints)) := by
  rw [deadEndReachableCode, EFsym_eq_reach, deadEndsCode_eq]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := StateSet.ne_empty_iff.1 h
    obtain ⟨hr, hI⟩ := (conjunction_cons_iff _ _ s).1 hs
    exact exists_reachable_of_init_reach R _ _ (Reachable.init hI) hr
  · intro ⟨z, hz, hd⟩
    obtain ⟨i, hI, hr⟩ := exists_init_reach_of_reachable R _ _ hz (Reach.base hd)
    exact StateSet.ne_empty_iff.2 ⟨i, (conjunction_cons_iff _ _ i).2 ⟨hr, hI⟩⟩

/-- If no dead end is reachable, the reachable states form a forward-closed
set without dead ends — provided `valid` contains the initial states and all
successors, which holds for a netlist (`Proof.Netlist`). -/
theorem leftTotalOn_reachable (R : S → S → Prop) (valid I : StateSet S)
    (hI : ∀ s, I s → valid s) (hsucc : ∀ s s', R s s' → valid s')
    (h : ¬ DeadEndReachable R valid I) : LeftTotalOn R (Reachable R I) := by
  intro z hz
  apply Classical.byContradiction
  intro hno
  have hv : valid z := by
    cases hz with
    | init hi => exact hI _ hi
    | step _ hR => exact hsucc _ _ hR
  exact h ⟨z, hz, hv, hno⟩

/-! ### The whole engine

No assumption on `R` here: where the engine would need left-totality and a
dead end is reachable, it reports `failure`, and otherwise its verdict is
correct. -/

section Engine

variable [Enumerated S] (R : S → S → Prop) (L : A → StateSet S)
  (initial constraints : List (StateSet S)) (valid : StateSet S) (ch : AGpChoices S)

/-- **The engine fails exactly when it has to**: the formula needs
left-totality and a dead end is reachable from a constrained initial
state. -/
theorem engine_failure_iff (b : Bool) (φ : Formula A) :
    engine R L initial constraints valid ch b φ = Verdict.failure ↔
      needsLeftTotal φ = true ∧
        DeadEndReachable R valid (StateSet.allOf (initial ++ constraints)) := by
  rw [← deadEndReachableCode_iff, engine]
  by_cases hc : needsLeftTotal φ = true ∧ deadEndReachableCode R valid initial constraints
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
theorem engine_agree (hvalid : ∀ s, StateSet.allOf (initial ++ constraints) s → valid s)
    (hsucc : ∀ s s', R s s' → valid s') (b : Bool) (φ : Formula A)
    (hφ : isAGp φ = none)
    (hv : engine R L initial constraints valid ch b φ ≠ Verdict.failure) :
    ∀ s, StateSet.allOf (initial ++ constraints) s →
      (eval R L φ s ↔ sat R L φ s) := by
  intro s hI
  cases hn : needsRec φ with
  | false => rw [eval_eq_sat_of_needsRec R L φ hn]
  | true =>
    have hno : ¬ DeadEndReachable R valid (StateSet.allOf (initial ++ constraints)) :=
      fun hd => hv ((engine_failure_iff R L initial constraints valid ch b φ).2
        ⟨by rw [needsLeftTotal_of_isAGp_none hφ]; exact hn, hd⟩)
    exact eval_iff_sat_on R L (forwardClosed_reachable R _)
      (leftTotalOn_reachable R valid _ hvalid hsucc hno) φ s (Reachable.init hI)

theorem engine_eq_checkCTL (b : Bool) (φ : Formula A) (hφ : isAGp φ = none)
    (hv : engine R L initial constraints valid ch b φ ≠ Verdict.failure) :
    engine R L initial constraints valid ch b φ = checkCTL R L initial constraints φ := by
  have hc : ¬ (needsLeftTotal φ = true ∧ deadEndReachableCode R valid initial constraints) :=
    fun hc => hv (by rw [engine, ite_yes hc])
  rw [engine, ite_no hc, hφ]

/-- **Soundness and completeness of `proved`** for a CTL property that is
not a top-level `AG p`: if the engine does not fail, it reports `proved`
exactly when the property holds in every constrained initial state. -/
theorem engine_proved_iff
    (hvalid : ∀ s, StateSet.allOf (initial ++ constraints) s → valid s)
    (hsucc : ∀ s s', R s s' → valid s') (b : Bool) (φ : Formula A)
    (hφ : isAGp φ = none)
    (hv : engine R L initial constraints valid ch b φ ≠ Verdict.failure) :
    engine R L initial constraints valid ch b φ = Verdict.proved ↔
      Holds R L (StateSet.allOf (initial ++ constraints)) φ := by
  rw [engine_eq_checkCTL R L initial constraints valid ch b φ hφ hv]
  exact checkCTL_proved_iff_of_agree R L initial constraints φ
    (engine_agree R L initial constraints valid ch hvalid hsucc b φ hφ hv)

/-- **Soundness and completeness of `refuted`**, likewise. -/
theorem engine_refuted_iff
    (hvalid : ∀ s, StateSet.allOf (initial ++ constraints) s → valid s)
    (hsucc : ∀ s s', R s s' → valid s') (b : Bool) (φ : Formula A)
    (hφ : isAGp φ = none)
    (hv : engine R L initial constraints valid ch b φ ≠ Verdict.failure) :
    engine R L initial constraints valid ch b φ = Verdict.refuted ↔
      ¬ Holds R L (StateSet.allOf (initial ++ constraints)) φ := by
  rw [← engine_proved_iff R L initial constraints valid ch hvalid hsucc b φ hφ hv,
    engine_eq_checkCTL R L initial constraints valid ch b φ hφ hv]
  exact checkCTL_refuted_iff R L initial constraints φ

/-- A top-level `AG p` never fails, and is decided by finite reachability. -/
theorem engine_AGp_proved_iff (φ p : Formula A) (hφ : isAGp φ = some p) :
    engine R L initial constraints valid ch false φ = Verdict.proved ↔
      ∀ s, StateSet.allOf initial s →
        ¬ Reach R (StateSet.allOf ((sat R L p).compl :: constraints)) s := by
  have hc : ¬ (needsLeftTotal φ = true ∧ deadEndReachableCode R valid initial constraints) := by
    rw [needsLeftTotal_of_isAGp_some hφ]
    intro h
    cases h.1
  rw [engine, ite_no hc, hφ]
  exact checkAGp_proved_iff R L initial constraints ch p (temporalFree_of_isAGp hφ)

/-- The same for a `cover` property (`property.is_exists_path()`). -/
theorem engine_AGp_cover_proved_iff (φ p : Formula A) (hφ : isAGp φ = some p) :
    engine R L initial constraints valid ch true φ = Verdict.proved ↔
      ∃ s, StateSet.allOf initial s ∧
        Reach R (StateSet.allOf ((sat R L p).compl :: constraints)) s := by
  have hc : ¬ (needsLeftTotal φ = true ∧ deadEndReachableCode R valid initial constraints) := by
    rw [needsLeftTotal_of_isAGp_some hφ]
    intro h
    cases h.1
  rw [engine, ite_no hc, hφ]
  exact checkAGp_cover_proved_iff R L initial constraints ch p (temporalFree_of_isAGp hφ)

end Engine

end BddEngine
