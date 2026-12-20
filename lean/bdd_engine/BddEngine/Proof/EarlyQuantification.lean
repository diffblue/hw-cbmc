/-
Module: Proofs — early quantification

Interleaving conjunction and quantification along a schedule with
`ScheduleOK` computes the monolithic `∃ vars. (c₀ ∧ … ∧ cₙ)` (`run_eq`);
`make_schedule` produces such a schedule, given M3 (`scheduleOK_lastUse`);
so `apply_schedule` with the schedule of `make_schedule`, and hence
`conjoin_and_quantify`, `EX` and `post`, compute the monolithic result
(`applySchedule_eq`, `conjoinAndQuantify_eq`), for every permutation of the
conjuncts, every clustering, and every setting of the options.
-/

import BddEngine.Impl.EarlyQuantification
import BddEngine.Basic.Lemmas

namespace BddEngine

namespace EarlyQuant

attribute [local instance] Classical.propDecidable

theorem existsVars_append (vs ws : List Nat) (p : StateSet Valuation) :
    existsVars (vs ++ ws) p = existsVars ws (existsVars vs p) := by
  induction vs generalizing p with
  | nil => rfl
  | cons v rest ih => exact ih (existsVar v p)

/-! ### Quantification over a list of variables -/

theorem update_apply (σ : Valuation) (v : Nat) (b : Bool) (w : Nat) :
    update σ v b w = if w = v then b else σ w := rfl

/-- `∃ l. p` holds at `σ` iff `p` holds at some valuation that agrees with
`σ` outside `l`. -/
theorem existsVars_iff (l : List Nat) :
    ∀ (p : StateSet Valuation) (σ : Valuation),
      existsVars l p σ ↔ ∃ τ, (∀ w, w ∉ l → τ w = σ w) ∧ p τ := by
  induction l with
  | nil =>
    intro p σ
    constructor
    · intro h
      exact ⟨σ, fun _ _ => rfl, h⟩
    · intro ⟨τ, hτ, hp⟩
      have : τ = σ := funext fun w => hτ w (List.not_mem_nil)
      rw [← this]
      exact hp
  | cons v vs ih =>
    intro p σ
    show existsVars vs (existsVar v p) σ ↔ _
    rw [ih]
    constructor
    · intro ⟨τ₁, h₁, b, hp⟩
      refine ⟨update τ₁ v b, fun w hw => ?_, hp⟩
      have hv : w ≠ v := fun h => hw (h ▸ List.mem_cons_self)
      have hvs : w ∉ vs := fun h => hw (List.mem_cons_of_mem v h)
      rw [update_apply, ite_no hv]
      exact h₁ w hvs
    · intro ⟨τ, hτ, hp⟩
      refine ⟨update τ v (σ v), fun w hw => ?_, τ v, ?_⟩
      · rw [update_apply]
        by_cases hv : w = v
        · rw [ite_yes hv, hv]
        · rw [ite_no hv]
          exact hτ w (fun h => by
            rcases List.mem_cons.1 h with h | h
            · exact hv h
            · exact hw h)
      · have : update (update τ v (σ v)) v (τ v) = τ := by
          funext w
          rw [update_apply, update_apply]
          by_cases hv : w = v
          · rw [ite_yes hv, hv]
          · rw [ite_no hv, ite_no hv]
        rw [this]
        exact hp

/-- Valuations that differ only in variables `p` does not depend on. -/
theorem indep_list (p : StateSet Valuation) (m : List Nat) :
    ∀ (τ τ' : Valuation), (∀ v ∈ m, Indep v p) →
      (∀ w, w ∉ m → τ w = τ' w) → (p τ ↔ p τ') := by
  induction m with
  | nil =>
    intro τ τ' _ h
    have : τ = τ' := funext fun w => h w (List.not_mem_nil)
    rw [this]
  | cons v vs ih =>
    intro τ τ' hind h
    have h₁ : p τ ↔ p (update τ v (τ' v)) := hind v List.mem_cons_self τ (τ' v)
    rw [h₁]
    apply ih _ _ (fun u hu => hind u (List.mem_cons_of_mem v hu))
    intro w hw
    rw [update_apply]
    by_cases hv : w = v
    · rw [ite_yes hv, hv]
    · rw [ite_no hv]
      exact h w (fun hm => by
        rcases List.mem_cons.1 hm with hm | hm
        · exact hv hm
        · exact hw hm)

/-- Quantifying more variables changes nothing if `p` depends on none of
them; the order does not matter either. -/
theorem existsVars_eq_of_subset (l Q : List Nat) (p : StateSet Valuation)
    (hsub : ∀ v ∈ l, v ∈ Q) (hind : ∀ v ∈ Q, v ∉ l → Indep v p) :
    existsVars l p = existsVars Q p := by
  apply StateSet.ext
  intro σ
  rw [existsVars_iff, existsVars_iff]
  constructor
  · intro ⟨τ, hτ, hp⟩
    exact ⟨τ, fun w hw => hτ w (fun h => hw (hsub w h)), hp⟩
  · intro ⟨τ, hτ, hp⟩
    refine ⟨fun w => if w ∈ l then τ w else σ w, fun w hw => ?_, ?_⟩
    · show (if w ∈ l then τ w else σ w) = σ w
      rw [ite_no hw]
    · refine (indep_list p (Q.filter (fun w => decide (w ∉ l))) τ _ ?_ ?_).1 hp
      · intro v hv
        have ⟨hQ, hl⟩ := List.mem_filter.1 hv
        exact hind v hQ (of_decide_eq_true hl)
      · intro w hw
        show τ w = if w ∈ l then τ w else σ w
        by_cases hl : w ∈ l
        · rw [ite_yes hl]
        · rw [ite_no hl]
          by_cases hQ : w ∈ Q
          · exact absurd (List.mem_filter.2 ⟨hQ, decide_eq_true hl⟩) hw
          · exact hτ w hQ

/-- **The exchange law.**  A conjunct that does not mention `v` can be moved
out of `∃ v`. -/
theorem existsVar_inter (v : Nat) (p q : StateSet Valuation) (h : Indep v q) :
    existsVar v (p ∩ q) = existsVar v p ∩ q := by
  apply StateSet.ext
  intro σ
  constructor
  · intro ⟨b, hp, hq⟩
    exact ⟨⟨b, hp⟩, (h σ b).2 hq⟩
  · intro ⟨⟨b, hp⟩, hq⟩
    exact ⟨b, hp, (h σ b).1 hq⟩

theorem existsVars_inter (vs : List Nat) (p q : StateSet Valuation)
    (h : ∀ v ∈ vs, Indep v q) :
    existsVars vs (p ∩ q) = existsVars vs p ∩ q := by
  induction vs generalizing p with
  | nil => rfl
  | cons v rest ih =>
    show existsVars rest (existsVar v (p ∩ q)) = _
    rw [existsVar_inter v p q (h v (List.mem_cons.2 (Or.inl rfl)))]
    exact ih (existsVar v p) (fun w hw => h w (List.mem_cons.2 (Or.inr hw)))

theorem indep_allOf (v : Nat) (l : List (StateSet Valuation))
    (h : ∀ c ∈ l, Indep v c) : Indep v (StateSet.allOf l) := by
  intro σ b
  constructor
  · intro hall c hc
    exact (h c hc σ b).1 (hall c hc)
  · intro hall c hc
    exact (h c hc σ b).2 (hall c hc)

theorem inter_univ (p : StateSet Valuation) : p ∩ StateSet.univ = p := by
  apply StateSet.ext
  intro _
  exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

theorem inter_assoc (p q r : StateSet Valuation) : (p ∩ q) ∩ r = p ∩ (q ∩ r) := by
  apply StateSet.ext
  intro _
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem allOf_cons (c : StateSet Valuation) (l : List (StateSet Valuation)) :
    StateSet.allOf (c :: l) = c ∩ StateSet.allOf l := by
  apply StateSet.ext
  intro σ
  constructor
  · intro hall
    exact ⟨hall c (List.mem_cons.2 (Or.inl rfl)),
      fun q hq => hall q (List.mem_cons.2 (Or.inr hq))⟩
  · intro ⟨hc, hrest⟩ q hq
    rcases List.mem_cons.1 hq with heq | hmem
    · rw [heq]; exact hc
    · exact hrest q hmem

/-- **Early quantification is sound.**  Interleaving the quantifications with
the conjunctions, following a schedule in which every quantified variable is
absent from all later conjuncts, computes the same set as conjoining
everything and quantifying at the end. -/
theorem run_eq (l : List Entry) :
    ∀ (acc : StateSet Valuation), ScheduleOK l →
      run acc l =
        existsVars (allVars l) (acc ∩ StateSet.allOf (l.map Prod.fst)) := by
  induction l with
  | nil =>
    intro acc _
    show acc = existsVars [] (acc ∩ StateSet.allOf [])
    have : StateSet.allOf ([] : List (StateSet Valuation)) = StateSet.univ :=
      StateSet.ext fun _ => ⟨fun _ => trivial, fun _ _ h => by simp at h⟩
    rw [this, inter_univ]
    rfl
  | cons e rest ih =>
    intro acc hok
    obtain ⟨c, vs⟩ := e
    obtain ⟨hindep, hrest⟩ := hok
    show run (existsVars vs (acc ∩ c)) rest = _
    rw [ih (existsVars vs (acc ∩ c)) hrest]
    show _ = existsVars (vs ++ allVars rest)
      (acc ∩ StateSet.allOf (c :: rest.map Prod.fst))
    rw [existsVars_append, allOf_cons, ← inter_assoc]
    exact congrArg (existsVars (allVars rest))
      (existsVars_inter vs (acc ∩ c) (StateSet.allOf (rest.map Prod.fst))
        (fun v hv => indep_allOf v _ (fun q hq => hindep v hv q hq))).symm

/-! ### `make_schedule` and `apply_schedule` -/

theorem existsVars_empty (vs : List Nat) :
    existsVars vs StateSet.empty = StateSet.empty := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    show existsVars rest (existsVar v StateSet.empty) = _
    have : existsVar v StateSet.empty = StateSet.empty :=
      StateSet.ext fun _ => ⟨fun ⟨_, h⟩ => h, fun h => h.elim⟩
    rw [this, ih]

theorem empty_inter (p : StateSet Valuation) : StateSet.empty ∩ p = StateSet.empty :=
  StateSet.ext fun _ => ⟨fun h => h.1, fun h => h.elim⟩

theorem run_empty (l : List Entry) : run StateSet.empty l = StateSet.empty := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨c, vs⟩ := e
    show run (existsVars vs (StateSet.empty ∩ c)) rest = _
    rw [empty_inter, existsVars_empty, ih]

/-- The early exit of `apply_schedule` on `result.is_false()` and the choice
between `and_exists` and `exists` of `&` do not change the result. -/
theorem applyLoop_eq_run (fused : Bool) (l : List Entry) :
    ∀ acc, applyLoop fused acc l = run acc l := by
  induction l with
  | nil => intro acc; rfl
  | cons e rest ih =>
    intro acc
    obtain ⟨c, vs⟩ := e
    have hr : (if fused then andExists acc c vs else existsVars vs (acc ∩ c)) =
        existsVars vs (acc ∩ c) := by
      cases fused <;> rfl
    show (if (if fused then andExists acc c vs else existsVars vs (acc ∩ c)) =
        StateSet.empty then _ else _) = run (existsVars vs (acc ∩ c)) rest
    simp only [hr]
    by_cases he : existsVars vs (acc ∩ c) = StateSet.empty
    · rw [ite_yes he, he, run_empty]
    · rw [ite_no he, ih]

theorem allOf_nil : StateSet.allOf ([] : List (StateSet Valuation)) = StateSet.univ :=
  StateSet.ext fun _ => ⟨fun _ => trivial, fun _ _ h => by simp at h⟩

theorem allOf_append (l l' : List (StateSet Valuation)) :
    StateSet.allOf (l ++ l') = StateSet.allOf l ∩ StateSet.allOf l' := by
  apply StateSet.ext
  intro σ
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append.2 (Or.inl hc)),
      fun c hc => h c (List.mem_append.2 (Or.inr hc))⟩
  · intro ⟨h₁, h₂⟩ c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact h₁ c hc
    · exact h₂ c hc

theorem allOf_perm {l l' : List (StateSet Valuation)} (h : l.Perm l') :
    StateSet.allOf l = StateSet.allOf l' :=
  StateSet.ext fun _ =>
    ⟨fun hall c hc => hall c (h.mem_iff.2 hc), fun hall c hc => hall c (h.mem_iff.1 hc)⟩

theorem allOf_clusterLoop (small : Nat → StateSet Valuation → StateSet Valuation → Bool)
    (cs : List (StateSet Valuation)) :
    ∀ i current, StateSet.allOf (clusterLoop small i current cs) =
      current ∩ StateSet.allOf cs := by
  induction cs with
  | nil => intro i current; rw [clusterLoop, allOf_cons, allOf_nil]
  | cons c cs ih =>
    intro i current
    rw [clusterLoop]
    by_cases hs : small i current c = true
    · rw [ite_yes hs, ih, allOf_cons, inter_assoc]
    · rw [ite_no hs, allOf_cons, ih, allOf_cons]

/-- **Clustering does not change the conjunction.** -/
theorem allOf_cluster (on : Bool) (small : Nat → StateSet Valuation → StateSet Valuation → Bool)
    (cs : List (StateSet Valuation)) :
    StateSet.allOf (cluster on small cs) = StateSet.allOf cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    rw [cluster]
    by_cases ho : on = true
    · rw [ite_yes ho, allOf_clusterLoop, allOf_cons]
    · rw [ite_no ho]

/-- `last_use`, as a recursion from the right: the index of the last
conjunct whose support contains `v`, if `v ∈ Q`. -/
def lastUseR (support : StateSet Valuation → List Nat) (Q : List Nat) :
    Nat → List (StateSet Valuation) → Nat → Option Nat
  | _, [], _ => none
  | i, c :: cs, v =>
    (lastUseR support Q (i + 1) cs v).or (if v ∈ support c ∧ v ∈ Q then some i else none)

theorem lastUseLoop_eq (support : StateSet Valuation → List Nat) (Q : List Nat)
    (cl : List (StateSet Valuation)) :
    ∀ i lu v, lastUseLoop support Q i cl lu v = (lastUseR support Q i cl v).or (lu v) := by
  induction cl with
  | nil => intro i lu v; rfl
  | cons c cs ih =>
    intro i lu v
    rw [lastUseLoop, ih, lastUseR]
    cases lastUseR support Q (i + 1) cs v with
    | some j => rfl
    | none =>
      by_cases h : v ∈ support c ∧ v ∈ Q
      · simp [h]
      · simp [h]

theorem lastUseR_some (support : StateSet Valuation → List Nat) (Q : List Nat)
    (cl : List (StateSet Valuation)) :
    ∀ i v j, lastUseR support Q i cl v = some j → i ≤ j ∧ j < i + cl.length := by
  induction cl with
  | nil => intro i v j h; cases h
  | cons c cs ih =>
    intro i v j h
    rw [lastUseR] at h
    cases hr : lastUseR support Q (i + 1) cs v with
    | some j' =>
      rw [hr] at h
      cases h
      have := ih (i + 1) v _ hr
      simp only [List.length_cons]
      omega
    | none =>
      rw [hr] at h
      by_cases hc : v ∈ support c ∧ v ∈ Q
      · simp [hc] at h
        subst h
        simp only [List.length_cons]
        omega
      · simp [hc] at h

theorem lastUseR_none (support : StateSet Valuation → List Nat) (Q : List Nat)
    (cl : List (StateSet Valuation)) :
    ∀ i v, lastUseR support Q i cl v = none → ∀ c ∈ cl, ¬ (v ∈ support c ∧ v ∈ Q) := by
  induction cl with
  | nil => intro i v _ c hc; simp at hc
  | cons c cs ih =>
    intro i v h c' hc'
    rw [lastUseR] at h
    cases hr : lastUseR support Q (i + 1) cs v with
    | some j' => rw [hr] at h; cases h
    | none =>
      rw [hr] at h
      rcases List.mem_cons.1 hc' with he | hm
      · subst he
        intro hc
        simp [hc] at h
      · exact ih (i + 1) v hr c' hm

/-- The cubes `quantify_after` for the conjuncts `cl`, numbered from `i`. -/
def cubesFor (lu : Nat → Option Nat) (Q : List Nat) (i : Nat)
    (cl : List (StateSet Valuation)) : List (List Nat) :=
  (List.range' i cl.length).map fun j => Q.filter fun v => lu v = some j

theorem length_cubesFor (lu : Nat → Option Nat) (Q : List Nat) (i : Nat)
    (cl : List (StateSet Valuation)) : (cubesFor lu Q i cl).length = cl.length := by
  simp [cubesFor]

theorem allVars_eq (l : List Entry) : allVars l = (l.map Prod.snd).flatten := by
  induction l with
  | nil => rfl
  | cons e rest ih => obtain ⟨c, vs⟩ := e; simp [allVars, ih]

/-- **`last_use` yields a schedule with `ScheduleOK`**, given M3: a variable
quantified after conjunct `i` is not in the support of any later conjunct,
so no later conjunct depends on it. -/
theorem scheduleOK_lastUse (support : StateSet Valuation → List Nat)
    (hsupp : SupportOK support) (Q : List Nat) (cl : List (StateSet Valuation)) :
    ∀ i, ScheduleOK (cl.zip (cubesFor (lastUseR support Q i cl) Q i cl)) := by
  induction cl with
  | nil => intro i; trivial
  | cons c cs ih =>
    intro i
    show ScheduleOK ((c, Q.filter fun v => lastUseR support Q i (c :: cs) v = some i) ::
      cs.zip ((List.range' (i + 1) cs.length).map
        fun j => Q.filter fun v => lastUseR support Q i (c :: cs) v = some j))
    have htail : (List.range' (i + 1) cs.length).map
        (fun j => Q.filter fun v => lastUseR support Q i (c :: cs) v = some j) =
        cubesFor (lastUseR support Q (i + 1) cs) Q (i + 1) cs := by
      apply List.map_congr_left
      intro j hj
      have hji : i + 1 ≤ j := (List.mem_range'_1.1 hj).1
      apply List.filter_congr
      intro v _
      rw [lastUseR]
      cases lastUseR support Q (i + 1) cs v with
      | some j' => rfl
      | none =>
        by_cases hc : v ∈ support c ∧ v ∈ Q
        · simp only [hc, Option.none_or]
          simp
          omega
        · simp [hc]
    rw [htail]
    refine ⟨?_, ih (i + 1)⟩
    intro v hv c' hc'
    have ⟨hvQ, hlu⟩ := List.mem_filter.1 hv
    have hlu' : lastUseR support Q i (c :: cs) v = some i := of_decide_eq_true hlu
    rw [List.map_fst_zip (by rw [length_cubesFor]; exact Nat.le_refl _)] at hc'
    rw [lastUseR] at hlu'
    cases hr : lastUseR support Q (i + 1) cs v with
    | some j' =>
      rw [hr] at hlu'
      cases hlu'
      have := lastUseR_some support Q cs (i + 1) v i hr
      omega
    | none =>
      exact hsupp c' v fun hm => lastUseR_none support Q cs (i + 1) v hr c' hc' ⟨hm, hvQ⟩

theorem run_lastOnly (Q : List Nat) (cl : List (StateSet Valuation)) (hne : cl ≠ []) :
    ∀ acc, run acc (cl.zip (lastOnly Q cl)) = existsVars Q (acc ∩ StateSet.allOf cl) := by
  induction cl with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    intro acc
    cases cs with
    | nil =>
      show existsVars Q (acc ∩ c) = _
      rw [allOf_cons, allOf_nil, inter_univ]
    | cons c' cs' =>
      show run (existsVars [] (acc ∩ c)) ((c' :: cs').zip (lastOnly Q (c' :: cs'))) = _
      rw [ih (List.cons_ne_nil _ _), allOf_cons (l := c' :: cs'), ← inter_assoc]
      rfl

/-- `apply_schedule` with the schedule that `make_schedule` builds from the
clustered conjuncts `cl`. -/
theorem applySchedule_scheduleOf (P : ImageParams) (hsupp : SupportOK P.support)
    (Q : List Nat) (first : StateSet Valuation) (cl : List (StateSet Valuation)) :
    applySchedule P first (scheduleOf P Q cl) =
      existsVars Q (first ∩ StateSet.allOf cl) := by
  unfold applySchedule scheduleOf
  by_cases he : P.earlyQuantification = true
  · rw [ite_yes he]
    dsimp only
    rw [applyLoop_eq_run]
    have hlu : ∀ v, lastUseLoop P.support Q 0 cl (fun _ => none) v =
        lastUseR P.support Q 0 cl v := by
      intro v
      rw [lastUseLoop_eq]
      cases lastUseR P.support Q 0 cl v <;> rfl
    simp only [hlu]
    rw [show (List.range cl.length).map
        (fun i => Q.filter fun v => lastUseR P.support Q 0 cl v = some i) =
        cubesFor (lastUseR P.support Q 0 cl) Q 0 cl by
      rw [cubesFor, List.range_eq_range']]
    rw [run_eq _ _ (scheduleOK_lastUse P.support hsupp Q cl 0),
      List.map_fst_zip (by rw [length_cubesFor]; exact Nat.le_refl _)]
    have hindep : ∀ v ∈ Q.filter (fun v => lastUseR P.support Q 0 cl v = none),
        Indep v (StateSet.allOf cl) := by
      intro v hv
      have ⟨hvQ, hnone⟩ := List.mem_filter.1 hv
      exact indep_allOf v cl fun c hc =>
        hsupp c v fun hm => lastUseR_none P.support Q cl 0 v (of_decide_eq_true hnone) c hc
          ⟨hm, hvQ⟩
    rw [← existsVars_inter _ _ _ hindep, ← existsVars_append]
    apply existsVars_eq_of_subset
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact (List.mem_filter.1 hv).1
      · rw [allVars_eq, List.map_snd_zip (by rw [length_cubesFor]; exact Nat.le_refl _)] at hv
        obtain ⟨l, hl, hvl⟩ := List.mem_flatten.1 hv
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hl
        exact (List.mem_filter.1 hvl).1
    · intro v hvQ hvn
      exfalso
      apply hvn
      cases hr : lastUseR P.support Q 0 cl v with
      | none => exact List.mem_append.2 (Or.inl (List.mem_filter.2 ⟨hvQ, by simp [hr]⟩))
      | some j =>
        have hj := lastUseR_some P.support Q cl 0 v j hr
        refine List.mem_append.2 (Or.inr ?_)
        rw [allVars_eq, List.map_snd_zip (by rw [length_cubesFor]; exact Nat.le_refl _)]
        refine List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨j, List.mem_range'_1.2 ⟨hj.1, hj.2⟩,
          rfl⟩, List.mem_filter.2 ⟨hvQ, by simp [hr]⟩⟩
  · rw [ite_no he]
    dsimp only
    rw [applyLoop_eq_run]
    cases cl with
    | nil =>
      rw [ite_yes (show ([] : List (StateSet Valuation)).isEmpty = true from rfl), allOf_nil,
        inter_univ]
      rfl
    | cons c cs' =>
      rw [ite_no (show ¬ (c :: cs').isEmpty = true by simp)]
      exact run_lastOnly Q (c :: cs') (List.cons_ne_nil _ _) first

/-- **`apply_schedule` with the schedule of `make_schedule` is the monolithic
`∃ Q. (first ∧ conjuncts)`**, for every permutation that `order_conjuncts`
may choose, every clustering, with or without early quantification, with
or without `and_exists`, given M3.  This removes the unproved step of the
earlier version (`LastUseOK`). -/
theorem applySchedule_eq (P : ImageParams) (hsupp : SupportOK P.support)
    {ordered cs : List (StateSet Valuation)} (hperm : ordered.Perm cs) (Q : List Nat)
    (first : StateSet Valuation) :
    applySchedule P first (makeSchedule P ordered Q) =
      existsVars Q (first ∩ StateSet.allOf cs) := by
  have hcl : StateSet.allOf (cluster P.cluster P.small ordered) = StateSet.allOf cs := by
    rw [allOf_cluster, allOf_perm hperm]
  rw [← hcl, makeSchedule]
  exact applySchedule_scheduleOf P hsupp Q first _

/-- **`conjoin_and_quantify` is the monolithic `∃ Q. (c₀ ∧ … ∧ cₙ)`**, given
M3, for every permutation that `order_conjuncts` may choose. -/
theorem conjoinAndQuantify_eq (P : ImageParams) (hsupp : SupportOK P.support)
    (first : StateSet Valuation) {ordered rest : List (StateSet Valuation)}
    (hperm : ordered.Perm rest) (Q : List Nat) :
    conjoinAndQuantify P first ordered Q = existsVars Q (StateSet.allOf (first :: rest)) := by
  rw [conjoinAndQuantify, applySchedule_eq P hsupp hperm, allOf_cons]

end EarlyQuant

end BddEngine
