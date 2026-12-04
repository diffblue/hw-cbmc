/-
Module: The engine

Models the three functions of `bdd_enginet` (src/ebmc/bdd_engine.cpp) that
decide properties:

  * `bdd_enginet::CTL`          -> `eval`
  * `bdd_enginet::check_CTL`    -> `checkCTL`
  * `bdd_enginet::check_AGp`    -> `agpLoop` / `checkAGp`

`eval` is proved equal to the CTL path semantics `sat`, and the two verdict
functions are proved to report exactly what they claim.
-/

import BddEngine.ModelChecker

namespace BddEngine

attribute [local instance] Classical.propDecidable

set_option linter.unusedVariables false

variable {S : Type} {A : Type}

/-! ### n-ary conjunction and disjunction

`bdd_enginet::CTL` folds `ID_and` starting from `mgr.True()` and `ID_or`
starting from `mgr.False()`; `check_AGp` and `check_CTL` fold the lists
`initial_BDDs` and `transition_relation.constraint_conjuncts` the same way. -/

def conjunction (l : List (StateSet S)) : StateSet S :=
  l.foldl (fun a b => a ∩ b) StateSet.univ

def disjunction (l : List (StateSet S)) : StateSet S :=
  l.foldl (fun a b => a ∪ b) StateSet.empty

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

/-! ### `bdd_enginet::CTL` -/

/-- The engine's recursive descent over a CTL formula.  Lean checks that this
recursion terminates (it is structural on the formula), which is the
termination argument for `bdd_enginet::CTL` itself.

`iff` models the engine's `!(CTL(lhs)) ^ CTL(rhs)`, i.e. XNOR. -/
noncomputable def eval [Enumerated S] (R : S → S → Prop) (L : A → StateSet S) :
    Formula A → StateSet S
  | .tru => StateSet.univ
  | .fls => StateSet.empty
  | .atom a => L a
  | .not f => (eval R L f).compl
  | .and f g => eval R L f ∩ eval R L g
  | .or f g => eval R L f ∪ eval R L g
  | .implies f g => (eval R L f).compl ∪ eval R L g
  | .iff f g => fun s => (eval R L f s ↔ eval R L g s)
  | .EX f => pre R (eval R L f)
  | .EF f => EFsym R (eval R L f)
  | .EG f => EGsym R (eval R L f)
  | .AX f => AXsym R (eval R L f)
  | .AF f => AFsym R (eval R L f)
  | .AG f => AGsym R (eval R L f)
  | .EU f g => EUsym R (eval R L f) (eval R L g)
  | .AU f g => AUsym R (eval R L f) (eval R L g)
  | .ER f g => ERsym R (eval R L f) (eval R L g)
  | .AR f g => ARsym R (eval R L f) (eval R L g)

/-- **Correctness of `bdd_enginet::CTL`**: the BDD it returns denotes exactly
the set of states satisfying the formula, for every CTL formula.

The only assumption is that `R` has no dead ends (`LeftTotal R`); see
`Deadends.lean` for why it cannot be dropped. -/
theorem eval_eq_sat [Enumerated S] (R : S → S → Prop) (hR : LeftTotal R)
    (L : A → StateSet S) (φ : Formula A) : eval R L φ = sat R L φ := by
  induction φ with
  | tru => rfl
  | fls => rfl
  | atom a => rfl
  | not f ih => rw [eval, sat, ih]
  | and f g ihf ihg => rw [eval, sat, ihf, ihg]
  | or f g ihf ihg => rw [eval, sat, ihf, ihg]
  | implies f g ihf ihg => rw [eval, sat, ihf, ihg]
  | iff f g ihf ihg => rw [eval, sat, ihf, ihg]
  | EX f ih => rw [eval, sat, ih]
  | EF f ih =>
    rw [eval, sat, ih, EFsym_eq_reach, reach_eq_satEF R hR]
  | EG f ih => rw [eval, sat, ih, EGsym_eq_satEG]
  | AX f ih => rw [eval, sat, ih, AXsym_eq_preAll]
  | AF f ih =>
    rw [eval, sat, ih, AFsym, EGsym_eq_satEG, satAF_eq]
  | AG f ih =>
    rw [eval, sat, ih, AGsym, EFsym_eq_reach, reach_eq_satEF R hR, satAG_eq]
  | EU f g ihf ihg =>
    rw [eval, sat, ihf, ihg, EUsym_eq_euntil, euntil_eq_satEU R hR]
  | AU f g ihf ihg =>
    rw [eval, sat, ihf, ihg, AUsym_eq_auntil, auntil_eq_satAU R hR]
  | ER f g ihf ihg =>
    rw [eval, sat, ihf, ihg, ERsym, AUsym_eq_auntil, auntil_eq_satAU R hR,
      satER_eq]
  | AR f g ihf ihg =>
    rw [eval, sat, ihf, ihg, ARsym, EUsym_eq_euntil, euntil_eq_satEU R hR,
      satAR_eq]

/-! ### `bdd_enginet::check_CTL` -/

inductive Verdict where
  | proved
  | refuted
deriving DecidableEq, Repr

/-- Models

    BDD not_f = !CTL(property.normalized_expr, model_checker);
    BDD intersection = not_f;
    for(const auto &i : initial_BDDs) intersection = intersection & i;
    for(const auto &c : constraint_conjuncts) intersection = intersection & c;
    if(intersection.is_false()) proved else refuted -/
noncomputable def checkCTL [Enumerated S] (R : S → S → Prop)
    (L : A → StateSet S) (initial constraints : List (StateSet S))
    (φ : Formula A) : Verdict :=
  if conjunction ((eval R L φ).compl :: (initial ++ constraints)) = StateSet.empty
  then Verdict.proved
  else Verdict.refuted

/-- **Correctness of `check_CTL`**: it reports `proved` exactly when every
initial state that satisfies the in-state constraints satisfies the
formula. -/
theorem checkCTL_proved_iff [Enumerated S] (R : S → S → Prop) (hR : LeftTotal R)
    (L : A → StateSet S) (initial constraints : List (StateSet S))
    (φ : Formula A) :
    checkCTL R L initial constraints φ = Verdict.proved ↔
      ∀ s, (∀ i ∈ initial, i s) → (∀ c ∈ constraints, c s) → sat R L φ s := by
  have hmem : ∀ s, conjunction ((eval R L φ).compl :: (initial ++ constraints)) s ↔
      (¬ sat R L φ s ∧ (∀ i ∈ initial, i s) ∧ (∀ c ∈ constraints, c s)) := by
    intro s
    rw [conjunction_spec]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have := h _ (List.mem_cons.2 (Or.inl rfl))
        rw [eval_eq_sat R hR] at this
        exact this
      · intro i hi
        exact h i (List.mem_cons.2 (Or.inr (List.mem_append.2 (Or.inl hi))))
      · intro c hc
        exact h c (List.mem_cons.2 (Or.inr (List.mem_append.2 (Or.inr hc))))
    · intro ⟨hnf, hinit, hconstr⟩ p hp
      rcases List.mem_cons.1 hp with heq | hmem'
      · rw [heq, eval_eq_sat R hR]
        exact hnf
      · rcases List.mem_append.1 hmem' with hi | hc
        · exact hinit p hi
        · exact hconstr p hc
  rw [checkCTL]
  by_cases hempty :
      conjunction ((eval R L φ).compl :: (initial ++ constraints)) = StateSet.empty
  · rw [ite_yes hempty]
    refine ⟨fun _ s hinit hconstr => ?_, fun _ => rfl⟩
    have hno := StateSet.eq_empty_iff.1 hempty s
    exact Classical.byContradiction fun hnf =>
      hno ((hmem s).2 ⟨hnf, hinit, hconstr⟩)
  · rw [ite_no hempty]
    constructor
    · intro h; exact absurd h (by simp)
    · intro hall
      exfalso
      refine hempty (StateSet.eq_empty_iff.2 ?_)
      intro s hs
      obtain ⟨hnf, hinit, hconstr⟩ := (hmem s).1 hs
      exact hnf (hall s hinit hconstr)

/-! ### `bdd_enginet::check_AGp` -/

/-- The outcome of the backward-reachability loop.  `refutedAt k` records the
value of the loop's `iteration` counter, which `check_AGp` passes to
`compute_counterexample` as the number of timeframes. -/
inductive AGpResult where
  | refutedAt (iteration : Nat)
  | saturated
deriving DecidableEq, Repr

/-- Models the `while(true)` loop of `check_AGp`:

    while(true)
    {
      iteration++;
      BDD intersection = states;
      for(const auto &i : initial_BDDs) intersection = intersection & i;
      if(!intersection.is_false()) { ...; compute_counterexample(p, iteration); break; }
      BDD pre_image = model_checker.EX(states);
      BDD set_union = states | pre_image;
      if((set_union == states).is_true()) { ...; break; }
      states = set_union;
    }

Lean discharges termination with the same measure as `lfpFrom`: `states`
grows strictly in every iteration that does not break. -/
noncomputable def agpLoop [Enumerated S] (R : S → S → Prop) (init : StateSet S)
    (iteration : Nat) (states : StateSet S) : AGpResult :=
  if hreach : (states ∩ init) = StateSet.empty then
    if hfix : tauEF R states = states then
      AGpResult.saturated
    else
      agpLoop R init (iteration + 1) (tauEF R states)
  else
    AGpResult.refutedAt (iteration + 1)
termination_by card states.compl
decreasing_by
  have hsub : (tauEF R states).compl ⊆ states.compl :=
    StateSet.compl_subset_compl (tauEF_infl R states)
  obtain ⟨s, hs, hns⟩ := StateSet.exists_mem_diff (tauEF_infl R states) hfix
  exact card_lt_card hsub hns (fun hc => hc hs)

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

/-- `check_AGp` with the lists of `initial_BDDs` and `constraint_conjuncts`
spelled out, and with `p` a state predicate (`is_AGp` guarantees that the
operand of `AG` carries no temporal operator). -/
noncomputable def checkAGp [Enumerated S] (R : S → S → Prop)
    (L : A → StateSet S) (initial constraints : List (StateSet S))
    (p : Formula A) : AGpResult :=
  agpLoop R (conjunction initial) 0
    (conjunction ((eval R L p).compl :: constraints))

/-- How `check_AGp` maps the loop outcome to a verdict: the mapping is
inverted for `property.is_exists_path()`, i.e. for SVA `cover` properties,
which `normalize_property` turns into `always !q`. -/
def agpVerdict (existsPath : Bool) : AGpResult → Verdict
  | .refutedAt _ => if existsPath then Verdict.proved else Verdict.refuted
  | .saturated => if existsPath then Verdict.refuted else Verdict.proved

/-- **Correctness of `check_AGp` for an `AG p` property.**  It reports
`proved` exactly when no initial state satisfying the constraints can reach a
state that violates `p`. -/
theorem checkAGp_proved_iff [Enumerated S] (R : S → S → Prop) (hR : LeftTotal R)
    (L : A → StateSet S) (initial constraints : List (StateSet S))
    (p : Formula A) :
    agpVerdict false (checkAGp R L initial constraints p) = Verdict.proved ↔
      ∀ s, (∀ i ∈ initial, i s) →
        ¬ Reach R (conjunction ((sat R L p).compl :: constraints)) s := by
  have hT : conjunction ((eval R L p).compl :: constraints)
      = conjunction ((sat R L p).compl :: constraints) := by
    rw [eval_eq_sat R hR]
  rw [checkAGp, hT]
  constructor
  · intro h
    have hsat : agpLoop R (conjunction initial) 0
        (conjunction ((sat R L p).compl :: constraints)) = AGpResult.saturated := by
      match heq : agpLoop R (conjunction initial) 0
          (conjunction ((sat R L p).compl :: constraints)) with
      | AGpResult.saturated => rfl
      | AGpResult.refutedAt k =>
        rw [heq] at h
        exact absurd h (by simp [agpVerdict])
    intro s hinit
    exact (agpLoop_saturated_iff R (conjunction initial) _).1 hsat s
      ((conjunction_spec initial s).2 hinit)
  · intro hno
    have hsat := (agpLoop_saturated_iff R (conjunction initial)
      (conjunction ((sat R L p).compl :: constraints))).2
      (fun s hinit => hno s ((conjunction_spec initial s).1 hinit))
    rw [hsat]
    rfl

/-- **Correctness of `check_AGp` for a `cover` property.**  `cover q` is
normalized to `always !q`, so `p` is `!q` and the engine reports `proved`
exactly when some initial state reaches a `q` state. -/
theorem checkAGp_cover_proved_iff [Enumerated S] (R : S → S → Prop)
    (hR : LeftTotal R) (L : A → StateSet S) (initial constraints : List (StateSet S))
    (p : Formula A) :
    agpVerdict true (checkAGp R L initial constraints p) = Verdict.proved ↔
      ∃ s, (∀ i ∈ initial, i s) ∧
        Reach R (conjunction ((sat R L p).compl :: constraints)) s := by
  have hT : conjunction ((eval R L p).compl :: constraints)
      = conjunction ((sat R L p).compl :: constraints) := by
    rw [eval_eq_sat R hR]
  rw [checkAGp, hT]
  constructor
  · intro h
    -- the verdict `proved` for a cover property means the loop refuted
    have hnotsat : ¬ agpLoop R (conjunction initial) 0
        (conjunction ((sat R L p).compl :: constraints)) = AGpResult.saturated := by
      intro heq
      rw [heq] at h
      exact absurd h (by simp [agpVerdict])
    have := (agpLoop_saturated_iff R (conjunction initial)
      (conjunction ((sat R L p).compl :: constraints)))
    apply Classical.byContradiction
    intro hno
    refine hnotsat (this.2 ?_)
    intro s hinit hr
    exact hno ⟨s, (conjunction_spec initial s).1 hinit, hr⟩
  · intro ⟨s, hinit, hr⟩
    have hnotsat : ¬ agpLoop R (conjunction initial) 0
        (conjunction ((sat R L p).compl :: constraints)) = AGpResult.saturated := by
      intro heq
      exact (agpLoop_saturated_iff R (conjunction initial) _).1 heq s
        ((conjunction_spec initial s).2 hinit) hr
    match heq : agpLoop R (conjunction initial) 0
        (conjunction ((sat R L p).compl :: constraints)) with
    | AGpResult.saturated => exact absurd heq hnotsat
    | AGpResult.refutedAt k => rfl

end BddEngine
