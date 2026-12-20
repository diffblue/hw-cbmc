/-
Module: Proofs — `EX` over BDD variables

The models of `bdd_model_checkert::EX_monolithic` and `EX` in `Impl.EX`
compute `Impl.Netlist.EXcode`, and hence the pre-image of `netlistR`
(`EX_eq_pre`, `EXmonolithic_eq_pre`), and the model of `post` computes
`Impl.Netlist.postCode`, and hence the image of `netlistR`
(`postImg_eq_post`), for the netlist `toNetlist` that the transition
relation denotes.

Hypotheses:

* `WF`: the BDD variable pairs are consistent — a current-state variable is
  never a next-state variable, and no variable is paired with two different
  partners.  `allocate_vars` allocates two fresh variables per pair.
* `CurOnly`: `f` and the constraint conjuncts depend on the current-state
  variables only.  Both are BDDs over current-state variables in the engine.
* For `post` only, `PairOnly`: the transition conjuncts depend on the
  current- and next-state variables of the pairs only (every BDD variable
  is allocated as part of a pair).
* For `EX` and `post`, M3 (`SupportOK`), and that `ordered` is a permutation
  of the conjuncts and `Q` lists the quantified variables.  The schedule
  that `make_schedule` builds is then correct
  (`EarlyQuant.applySchedule_eq`); no assumption on `last_use` is needed.
-/

import BddEngine.Impl.EX
import BddEngine.Proof.EarlyQuantification
import BddEngine.Proof.Netlist

namespace BddEngine

namespace BddEX

open EarlyQuant

attribute [local instance] Classical.propDecidable

/-! ### The loops of `bdd_model_checker.cpp` -/

theorem conjoinAll_iff (l : List (StateSet Valuation)) :
    ∀ (x : StateSet Valuation) (σ : Valuation),
      conjoinAll x l σ ↔ x σ ∧ StateSet.allOf l σ := by
  induction l with
  | nil =>
    intro x σ
    exact ⟨fun h => ⟨h, fun _ hc => absurd hc List.not_mem_nil⟩, fun h => h.1⟩
  | cons c cs ih =>
    intro x σ
    show conjoinAll (x ∩ c) cs σ ↔ _
    rw [ih]
    constructor
    · intro ⟨⟨hx, hc⟩, hcs⟩
      refine ⟨hx, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with hq | hq
      · rw [hq]; exact hc
      · exact hcs q hq
    · intro ⟨hx, hall⟩
      exact ⟨⟨hx, hall c List.mem_cons_self⟩,
        fun q hq => hall q (List.mem_cons_of_mem c hq)⟩

theorem projectNext_eq (vars : List VarPair) (b : StateSet Valuation) :
    projectNext vars b = existsVars (vars.map VarPair.nxt) b := rfl

theorem projectInputs_eq (vars : List VarPair) (b : StateSet Valuation) :
    projectInputs vars b = existsVars (inputCurs vars) b := rfl

/-- The valuation that `current_to_next` reads its argument at: every
current-state variable holds the value of its next-state partner. -/
def shift : List VarPair → Valuation → Valuation
  | [], τ => τ
  | v :: vs, τ => update (shift vs τ) v.cur (shift vs τ v.nxt)

/-- The BDD variable pairs are consistent. -/
structure WF (vars : List VarPair) : Prop where
  cur_nxt : ∀ v ∈ vars, ∀ v' ∈ vars, v.cur = v'.cur → v.nxt = v'.nxt
  nxt_cur : ∀ v ∈ vars, ∀ v' ∈ vars, v.nxt = v'.nxt → v.cur = v'.cur
  disjoint : ∀ v ∈ vars, ∀ v' ∈ vars, v.nxt ≠ v'.cur

theorem WF.tail {v : VarPair} {vs : List VarPair} (h : WF (v :: vs)) : WF vs where
  cur_nxt := fun a ha b hb => h.cur_nxt a (List.mem_cons_of_mem v ha) b
    (List.mem_cons_of_mem v hb)
  nxt_cur := fun a ha b hb => h.nxt_cur a (List.mem_cons_of_mem v ha) b
    (List.mem_cons_of_mem v hb)
  disjoint := fun a ha b hb => h.disjoint a (List.mem_cons_of_mem v ha) b
    (List.mem_cons_of_mem v hb)

theorem shift_other (vars : List VarPair) (τ : Valuation) :
    ∀ w, w ∉ vars.map VarPair.cur → shift vars τ w = τ w := by
  induction vars with
  | nil => intro w _; rfl
  | cons v vs ih =>
    intro w hw
    have hv : w ≠ v.cur := fun h => hw (h ▸ List.mem_cons_self)
    show update (shift vs τ) v.cur (shift vs τ v.nxt) w = τ w
    rw [update_apply, ite_no hv]
    exact ih w (fun h => hw (List.mem_cons_of_mem _ h))

theorem shift_cur (vars : List VarPair) (hwf : WF vars) (τ : Valuation) :
    ∀ v ∈ vars, shift vars τ v.cur = τ v.nxt := by
  induction vars with
  | nil => intro v hv; exact absurd hv List.not_mem_nil
  | cons u us ih =>
    intro v hv
    show update (shift us τ) u.cur (shift us τ u.nxt) v.cur = τ v.nxt
    rw [update_apply]
    by_cases hc : v.cur = u.cur
    · rw [ite_yes hc]
      have hn : u.nxt ∉ us.map VarPair.cur := by
        intro hm
        obtain ⟨u', hu', he⟩ := List.mem_map.1 hm
        exact hwf.disjoint u List.mem_cons_self u' (List.mem_cons_of_mem u hu') he.symm
      rw [shift_other us τ u.nxt hn,
        hwf.cur_nxt v hv u List.mem_cons_self hc]
    · rw [ite_no hc]
      have hvus : v ∈ us := by
        rcases List.mem_cons.1 hv with h | h
        · exact absurd (h ▸ rfl) hc
        · exact h
      exact ih hwf.tail v hvus

theorem combine_other (vars : List VarPair) (σ σ' : Valuation) :
    ∀ w, w ∉ vars.map VarPair.nxt → combine vars σ σ' w = σ w := by
  induction vars with
  | nil => intro w _; rfl
  | cons v vs ih =>
    intro w hw
    have hv : w ≠ v.nxt := fun h => hw (h ▸ List.mem_cons_self)
    show update (combine vs σ σ') v.nxt (σ' v.cur) w = σ w
    rw [update_apply, ite_no hv]
    exact ih w (fun h => hw (List.mem_cons_of_mem _ h))

theorem combine_nxt (vars : List VarPair) (hwf : WF vars) (σ σ' : Valuation) :
    ∀ v ∈ vars, combine vars σ σ' v.nxt = σ' v.cur := by
  induction vars with
  | nil => intro v hv; exact absurd hv List.not_mem_nil
  | cons u us ih =>
    intro v hv
    show update (combine us σ σ') u.nxt (σ' u.cur) v.nxt = σ' v.cur
    rw [update_apply]
    by_cases hn : v.nxt = u.nxt
    · rw [ite_yes hn, hwf.nxt_cur v hv u List.mem_cons_self hn]
    · rw [ite_no hn]
      have hvus : v ∈ us := by
        rcases List.mem_cons.1 hv with h | h
        · exact absurd (h ▸ rfl) hn
        · exact h
      exact ih hwf.tail v hvus

/-- A current-state variable is not a next-state variable. -/
theorem cur_not_mem_nxt (vars : List VarPair) (hwf : WF vars) :
    ∀ v ∈ vars, v.cur ∉ vars.map VarPair.nxt := by
  intro v hv hm
  obtain ⟨v', hv', he⟩ := List.mem_map.1 hm
  exact hwf.disjoint v' hv' v hv he

/-! ### Renaming -/

theorem renameMap_other (l : List (Nat × Nat)) :
    ∀ (m : Nat → Nat) (w : Nat), w ∉ l.map Prod.fst →
      l.foldl (fun m p => fun w => if w = p.1 then p.2 else m w) m w = m w := by
  induction l with
  | nil => intro m w _; rfl
  | cons p ps ih =>
    intro m w hw
    rw [List.foldl_cons, ih _ w (fun h => hw (List.mem_cons_of_mem _ h))]
    have : w ≠ p.1 := fun h => hw (h ▸ List.mem_cons_self)
    show (if w = p.1 then p.2 else m w) = m w
    rw [ite_no this]

theorem renameMap_key (l : List (Nat × Nat))
    (hfun : ∀ p ∈ l, ∀ q ∈ l, p.1 = q.1 → p.2 = q.2) :
    ∀ (m : Nat → Nat), ∀ p ∈ l,
      l.foldl (fun m p => fun w => if w = p.1 then p.2 else m w) m p.1 = p.2 := by
  induction l with
  | nil => intro m p hp; exact absurd hp List.not_mem_nil
  | cons q qs ih =>
    intro m p hp
    rw [List.foldl_cons]
    have hfun' : ∀ p ∈ qs, ∀ q ∈ qs, p.1 = q.1 → p.2 = q.2 := fun a ha b hb =>
      hfun a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    by_cases hk : p.1 ∈ qs.map Prod.fst
    · obtain ⟨p', hp', he⟩ := List.mem_map.1 hk
      rw [← he, ih hfun' _ p' hp']
      exact hfun p' (List.mem_cons_of_mem _ hp') p hp he
    · rw [renameMap_other qs _ p.1 hk]
      have hpq : p = q := by
        rcases List.mem_cons.1 hp with h | h
        · exact h
        · exact absurd (List.mem_map.2 ⟨p, h, rfl⟩) hk
      subst hpq
      show (if p.1 = p.1 then p.2 else m p.1) = p.2
      rw [ite_yes rfl]

theorem curToNxtMap_cur (vars : List VarPair) (hwf : WF vars) :
    ∀ v ∈ vars, curToNxtMap vars v.cur = v.nxt := by
  intro v hv
  refine renameMap_key _ ?_ id (v.cur, v.nxt) (List.mem_map.2 ⟨v, hv, rfl⟩)
  intro p hp q hq he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
  exact hwf.cur_nxt a ha b hb he

theorem curToNxtMap_other (vars : List VarPair) (w : Nat) (hw : w ∉ vars.map VarPair.cur) :
    curToNxtMap vars w = w := by
  refine renameMap_other _ id w ?_
  rw [List.map_map]
  exact hw

theorem nxtToCurMap_nxt (vars : List VarPair) (hwf : WF vars) :
    ∀ v ∈ vars, nxtToCurMap vars v.nxt = v.cur := by
  intro v hv
  refine renameMap_key _ ?_ id (v.nxt, v.cur) (List.mem_map.2 ⟨v, hv, rfl⟩)
  intro p hp q hq he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
  exact hwf.nxt_cur a ha b hb he

theorem nxtToCurMap_other (vars : List VarPair) (w : Nat) (hw : w ∉ vars.map VarPair.nxt) :
    nxtToCurMap vars w = w := by
  refine renameMap_other _ id w ?_
  rw [List.map_map]
  exact hw

/-- **`current_to_next`** reads its argument with every current-state
variable set to the value of its next-state partner. -/
theorem currentToNext_iff (vars : List VarPair) (hwf : WF vars)
    (b : StateSet Valuation) (τ : Valuation) :
    currentToNext vars b τ ↔ b (shift vars τ) := by
  have : (fun v => τ (curToNxtMap vars v)) = shift vars τ := by
    funext w
    by_cases hw : w ∈ vars.map VarPair.cur
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
      show τ (curToNxtMap vars v.cur) = _
      rw [curToNxtMap_cur vars hwf v hv, shift_cur vars hwf τ v hv]
    · show τ (curToNxtMap vars w) = _
      rw [curToNxtMap_other vars w hw, shift_other vars τ w hw]
  show b (fun v => τ (curToNxtMap vars v)) ↔ _
  rw [this]

/-- A next-state variable is not a current-state variable. -/
theorem nxt_not_mem_cur (vars : List VarPair) (hwf : WF vars) :
    ∀ v ∈ vars, v.nxt ∉ vars.map VarPair.cur := by
  intro v hv hm
  obtain ⟨v', hv', he⟩ := List.mem_map.1 hm
  exact hwf.disjoint v hv v' hv' he.symm

/-! ### `EX_monolithic` -/

/-- `p` depends on the current-state variables only. -/
def CurOnly (vars : List VarPair) (p : StateSet Valuation) : Prop :=
  ∀ σ τ, (∀ v ∈ vars, σ v.cur = τ v.cur) → (p σ ↔ p τ)

theorem curOnly_allOf (vars : List VarPair) (l : List (StateSet Valuation))
    (h : ∀ c ∈ l, CurOnly vars c) : CurOnly vars (StateSet.allOf l) := by
  intro σ τ hστ
  constructor
  · intro hall c hc
    exact (h c hc σ τ hστ).1 (hall c hc)
  · intro hall c hc
    exact (h c hc σ τ hστ).2 (hall c hc)

section EXmonolithic

variable (tr : TransitionRelation) (initial : List (StateSet Valuation))
  (f : StateSet Valuation)

/-- The conjunction that `EX_monolithic` quantifies. -/
theorem conjunction_iff (hwf : WF tr.variables) (τ : Valuation) :
    conjoinAll (conjoinAll (pNext tr f) tr.transitionConjuncts)
        tr.constraintConjuncts τ ↔
      (f (shift tr.variables τ) ∧
        StateSet.allOf tr.constraintConjuncts (shift tr.variables τ)) ∧
      StateSet.allOf tr.transitionConjuncts τ ∧
      StateSet.allOf tr.constraintConjuncts τ := by
  rw [conjoinAll_iff, conjoinAll_iff]
  show (currentToNext tr.variables (conjoinAll f tr.constraintConjuncts) τ ∧ _) ∧ _ ↔ _
  rw [currentToNext_iff _ hwf, conjoinAll_iff]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem EXmonolithic_eq_existsVars :
    EXmonolithic tr f =
      existsVars (quantifiedVars tr)
        (conjoinAll (conjoinAll (pNext tr f) tr.transitionConjuncts)
          tr.constraintConjuncts) := by
  rw [EXmonolithic, projectInputs_eq, projectNext_eq, ← existsVars_append]
  rfl

/-- **`EX_monolithic` computes `EXcode`.** -/
theorem EXmonolithic_eq_EXcode (hwf : WF tr.variables)
    (hf : CurOnly tr.variables f)
    (hC : ∀ c ∈ tr.constraintConjuncts, CurOnly tr.variables c) :
    EXmonolithic tr f = EXcode (toNetlist tr initial) f := by
  have hCall := curOnly_allOf tr.variables _ hC
  apply StateSet.ext
  intro σ
  rw [EXmonolithic_eq_existsVars, existsVars_iff]
  constructor
  · intro ⟨τ, hτ, hconj⟩
    obtain ⟨⟨hfs, hCs⟩, hT, hCτ⟩ := (conjunction_iff tr f hwf τ).1 hconj
    let σ₀ : Valuation := fun w =>
      if w ∈ tr.variables.map VarPair.nxt then σ w else τ w
    have hσ₀cur : ∀ v ∈ tr.variables, σ₀ v.cur = τ v.cur := fun v hv => by
      show (if v.cur ∈ tr.variables.map VarPair.nxt then σ v.cur else τ v.cur) = _
      rw [ite_no (cur_not_mem_nxt _ hwf v hv)]
    have hcomb : combine tr.variables σ₀ (shift tr.variables τ) = τ := by
      funext w
      by_cases hw : w ∈ tr.variables.map VarPair.nxt
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
        rw [combine_nxt _ hwf _ _ v hv, shift_cur _ hwf τ v hv]
      · rw [combine_other _ _ _ w hw]
        show (if w ∈ tr.variables.map VarPair.nxt then σ w else τ w) = _
        rw [ite_no hw]
    refine ⟨σ₀, fun w hw => ?_, (hCall σ₀ τ hσ₀cur).2 hCτ,
      shift tr.variables τ, ?_, hCs, hfs⟩
    · show σ w = if w ∈ tr.variables.map VarPair.nxt then σ w else τ w
      by_cases hn : w ∈ tr.variables.map VarPair.nxt
      · rw [ite_yes hn]
      · rw [ite_no hn]
        exact (hτ w (fun h => by
          rcases List.mem_append.1 h with h | h
          · exact hn h
          · exact hw h)).symm
    · show StateSet.allOf tr.transitionConjuncts
        (combine tr.variables σ₀ (shift tr.variables τ))
      rw [hcomb]
      exact hT
  · intro ⟨s₀, hin, hC₀, s', hT, hCs', hfs'⟩
    let τ := combine tr.variables s₀ s'
    have hshift : ∀ v ∈ tr.variables, shift tr.variables τ v.cur = s' v.cur :=
      fun v hv => (shift_cur _ hwf τ v hv).trans (combine_nxt _ hwf _ _ v hv)
    have hτcur : ∀ v ∈ tr.variables, τ v.cur = s₀ v.cur :=
      fun v hv => combine_other _ _ _ _ (cur_not_mem_nxt _ hwf v hv)
    refine ⟨τ, fun w hw => ?_, (conjunction_iff tr f hwf τ).2
      ⟨⟨(hf _ _ hshift).2 hfs', (hCall _ _ hshift).2 hCs'⟩, hT,
        (hCall _ _ hτcur).2 hC₀⟩⟩
    have hn : w ∉ tr.variables.map VarPair.nxt :=
      fun h => hw (List.mem_append.2 (Or.inl h))
    have hi : w ∉ inputCurs tr.variables :=
      fun h => hw (List.mem_append.2 (Or.inr h))
    exact (combine_other _ _ _ w hn).trans (hin w hi).symm

/-- **`EX_monolithic` is the pre-image of `netlistR`.** -/
theorem EXmonolithic_eq_pre (hwf : WF tr.variables)
    (hf : CurOnly tr.variables f)
    (hC : ∀ c ∈ tr.constraintConjuncts, CurOnly tr.variables c) :
    EXmonolithic tr f = pre (netlistR (toNetlist tr initial)) f := by
  rw [EXmonolithic_eq_EXcode tr initial f hwf hf hC, EXcode_eq_pre]

end EXmonolithic

/-! ### `EX` with a schedule -/

theorem conjoinAll_eq_inter (x : StateSet Valuation) (l : List (StateSet Valuation)) :
    conjoinAll x l = x ∩ conjoinAll StateSet.univ l := by
  apply StateSet.ext
  intro σ
  rw [conjoinAll_iff]
  show _ ↔ x σ ∧ conjoinAll StateSet.univ l σ
  rw [conjoinAll_iff]
  exact ⟨fun ⟨a, b⟩ => ⟨a, trivial, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩

theorem constraintConjunction_eq (tr : TransitionRelation) :
    constraintConjunction tr = StateSet.allOf tr.constraintConjuncts := by
  apply StateSet.ext
  intro σ
  rw [constraintConjunction, conjoinAll_iff]
  exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

theorem conjoinAll_conjoinAll (x : StateSet Valuation) (l l' : List (StateSet Valuation)) :
    conjoinAll (conjoinAll x l) l' = x ∩ StateSet.allOf (l ++ l') := by
  apply StateSet.ext
  intro σ
  rw [conjoinAll_iff, conjoinAll_iff, allOf_append]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

/-- Quantifying two lists with the same members is the same. -/
theorem existsVars_congr_mem {Q Q' : List Nat} (h : ∀ v, v ∈ Q ↔ v ∈ Q')
    (p : StateSet Valuation) : existsVars Q p = existsVars Q' p :=
  existsVars_eq_of_subset Q Q' p (fun v hv => (h v).1 hv)
    (fun v hv hn => absurd ((h v).2 hv) hn)

/-- **`EX` agrees with `EX_monolithic`**, given M3, for every permutation that
`order_conjuncts` may choose, every clustering, every setting of the
options, and every iteration order of `backward_q`.  Unlike the earlier
version, no assumption on `last_use` is needed: `make_schedule` is
modelled and proved correct (`EarlyQuant.applySchedule_eq`). -/
theorem EX_eq_EXmonolithic (P : ImageParams) (hsupp : SupportOK P.support)
    (ordered : List (StateSet Valuation)) (Q : List Nat) (tr : TransitionRelation)
    (f : StateSet Valuation) (hperm : ordered.Perm (imageConjuncts tr))
    (hQ : ∀ v, v ∈ Q ↔ v ∈ quantifiedVars tr) :
    EX P ordered Q tr f = EXmonolithic tr f := by
  have hmono : EXmonolithic tr f = existsVars (quantifiedVars tr)
      (currentToNext tr.variables (f ∩ constraintConjunction tr) ∩
        StateSet.allOf (imageConjuncts tr)) := by
    rw [EXmonolithic_eq_existsVars, conjoinAll_conjoinAll, pNext, conjoinAll_eq_inter]
    rfl
  rw [EX, hmono]
  by_cases he : f ∩ constraintConjunction tr = StateSet.empty
  · rw [ite_yes he, he]
    have : currentToNext tr.variables StateSet.empty ∩ StateSet.allOf (imageConjuncts tr) =
        StateSet.empty := StateSet.ext fun _ => ⟨fun h => h.1, fun h => h.elim⟩
    rw [this, existsVars_empty]
  · rw [ite_no he, applySchedule_eq P hsupp hperm, existsVars_congr_mem hQ]

/-- **The engine's `EX` is the pre-image of `netlistR`**, for the netlist
that the transition relation denotes, given M3 and M8. -/
theorem EX_eq_pre (P : ImageParams) (hsupp : SupportOK P.support)
    (ordered : List (StateSet Valuation)) (Q : List Nat) (tr : TransitionRelation)
    (initial : List (StateSet Valuation)) (f : StateSet Valuation)
    (hperm : ordered.Perm (imageConjuncts tr))
    (hQ : ∀ v, v ∈ Q ↔ v ∈ quantifiedVars tr) (hwf : WF tr.variables)
    (hf : CurOnly tr.variables f)
    (hC : ∀ c ∈ tr.constraintConjuncts, CurOnly tr.variables c) :
    EX P ordered Q tr f = pre (netlistR (toNetlist tr initial)) f := by
  rw [EX_eq_EXmonolithic P hsupp ordered Q tr f hperm hQ,
    EXmonolithic_eq_pre tr initial f hwf hf hC]

/-! ### The forward image `post` -/

/-- `p` depends on the current- and next-state variables only: every BDD
variable belongs to a pair (`allocate_vars` allocates them in pairs).  Needed
for the transition conjuncts in `post`, whose result is read back after
renaming the next-state variables to current-state ones. -/
def PairOnly (vars : List VarPair) (p : StateSet Valuation) : Prop :=
  ∀ σ τ, (∀ v ∈ vars, σ v.cur = τ v.cur ∧ σ v.nxt = τ v.nxt) → (p σ ↔ p τ)

/-- `∃ l. p` does not depend on the variables of `l`. -/
theorem indep_existsVars {l : List Nat} {v : Nat} (hv : v ∈ l) (p : StateSet Valuation) :
    Indep v (existsVars l p) := by
  intro σ b
  rw [existsVars_iff, existsVars_iff]
  have hagree : ∀ τ : Valuation, (∀ w, w ∉ l → τ w = σ w) ↔
      (∀ w, w ∉ l → τ w = update σ v b w) := by
    intro τ
    refine ⟨fun h w hw => ?_, fun h w hw => ?_⟩
    · have hne : w ≠ v := fun he => hw (he ▸ hv)
      rw [update_apply, ite_no hne]
      exact h w hw
    · have hne : w ≠ v := fun he => hw (he ▸ hv)
      rw [h w hw, update_apply, ite_no hne]
  exact ⟨fun ⟨τ, h, hp⟩ => ⟨τ, (hagree τ).1 h, hp⟩,
    fun ⟨τ, h, hp⟩ => ⟨τ, (hagree τ).2 h, hp⟩⟩

/-- The result of `apply_schedule` in `post` (`image_next`) does not depend on
any current-state variable, which is what `next_to_current` needs: the
renaming map `n2c` is then injective on its support, as `mgr.rename`
requires. -/
theorem imageNext_indep_cur (P : ImageParams) (hsupp : SupportOK P.support)
    (ordered : List (StateSet Valuation)) (Q : List Nat) (tr : TransitionRelation)
    (g : StateSet Valuation) (hperm : ordered.Perm (imageConjuncts tr))
    (hQ : ∀ v, v ∈ Q ↔ v ∈ forwardVars tr) :
    ∀ v ∈ tr.variables, Indep v.cur (applySchedule P g (makeSchedule P ordered Q)) := by
  intro v hv
  rw [applySchedule_eq P hsupp hperm]
  exact indep_existsVars ((hQ v.cur).2 (List.mem_map.2 ⟨v, hv, rfl⟩)) _

/-- **`post` computes `postCode`**, given M3 and M8: the inputs of the states
in `f` are quantified, the transition and constraint conjuncts are
conjoined, all current-state variables are quantified, and the next-state
variables are renamed to current-state ones. -/
theorem postImg_eq_postCode (P : ImageParams) (hsupp : SupportOK P.support)
    (ordered : List (StateSet Valuation)) (Q : List Nat) (tr : TransitionRelation)
    (initial : List (StateSet Valuation)) (f : StateSet Valuation)
    (hperm : ordered.Perm (imageConjuncts tr))
    (hQ : ∀ v, v ∈ Q ↔ v ∈ forwardVars tr) (hwf : WF tr.variables)
    (hf : CurOnly tr.variables f)
    (hC : ∀ c ∈ tr.constraintConjuncts, CurOnly tr.variables c)
    (hT : ∀ t ∈ tr.transitionConjuncts, PairOnly tr.variables t) :
    postImg P ordered Q tr f = postCode (toNetlist tr initial) f := by
  have hCall := curOnly_allOf tr.variables _ hC
  have hcode : nextToCurrent tr.variables
      (existsVars (forwardVars tr)
        (existsVars (inputCurs tr.variables) f ∩ StateSet.allOf (imageConjuncts tr))) ∩
      constraintConjunction tr = postCode (toNetlist tr initial) f := by
    apply StateSet.ext
    intro σ'
    rw [constraintConjunction_eq]
    let ρ : Valuation := fun w => σ' (nxtToCurMap tr.variables w)
    have hρ : ∀ v ∈ tr.variables, ρ v.nxt = σ' v.cur :=
      fun v hv => congrArg σ' (nxtToCurMap_nxt _ hwf v hv)
    show existsVars (forwardVars tr) _ ρ ∧ _ ↔ _
    rw [existsVars_iff]
    constructor
    · intro ⟨⟨τ, hτ, hfl, hA⟩, hCσ'⟩
      rw [existsVars_iff] at hfl
      rw [imageConjuncts, allOf_append] at hA
      have hcomb : combine tr.variables τ σ' = τ := by
        funext w
        by_cases hw : w ∈ tr.variables.map VarPair.nxt
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
          rw [combine_nxt _ hwf _ _ v hv, hτ v.nxt (nxt_not_mem_cur _ hwf v hv), hρ v hv]
        · exact combine_other _ _ _ w hw
      refine ⟨τ, hfl, hA.2, ?_, hCσ'⟩
      show StateSet.allOf tr.transitionConjuncts (combine tr.variables τ σ')
      rw [hcomb]
      exact hA.1
    · intro ⟨s₀, ⟨s, hs, hfs⟩, hC₀, hT₀, hCσ'⟩
      let τ : Valuation := fun w => if w ∈ tr.variables.map VarPair.cur then s₀ w else ρ w
      have hτcur : ∀ v ∈ tr.variables, τ v.cur = s₀ v.cur := fun v hv => by
        show (if v.cur ∈ tr.variables.map VarPair.cur then s₀ v.cur else ρ v.cur) = _
        rw [ite_yes (List.mem_map.2 ⟨v, hv, rfl⟩)]
      have hτnxt : ∀ v ∈ tr.variables, τ v.nxt = σ' v.cur := fun v hv => by
        show (if v.nxt ∈ tr.variables.map VarPair.cur then s₀ v.nxt else ρ v.nxt) = _
        rw [ite_no (nxt_not_mem_cur _ hwf v hv), hρ v hv]
      refine ⟨⟨τ, fun w hw => ?_, ?_, ?_⟩, hCσ'⟩
      · show (if w ∈ tr.variables.map VarPair.cur then s₀ w else ρ w) = ρ w
        exact ite_no (c := w ∈ tr.variables.map VarPair.cur) hw
      · rw [existsVars_iff]
        let s' : Valuation := fun w => if w ∈ inputCurs tr.variables then s w else τ w
        refine ⟨s', fun w hw => ?_, ?_⟩
        · show (if w ∈ inputCurs tr.variables then s w else τ w) = τ w
          rw [ite_no hw]
        · refine (hf s s' fun v hv => ?_).1 hfs
          show s v.cur = if v.cur ∈ inputCurs tr.variables then s v.cur else τ v.cur
          by_cases hi : v.cur ∈ inputCurs tr.variables
          · rw [ite_yes hi]
          · rw [ite_no hi, hτcur v hv]
            exact hs v.cur hi
      · rw [imageConjuncts, allOf_append]
        refine ⟨fun t ht => ?_, (hCall _ _ hτcur).2 hC₀⟩
        refine (hT t ht τ (combine tr.variables s₀ σ') fun v hv => ⟨?_, ?_⟩).2 (hT₀ t ht)
        · rw [hτcur v hv, combine_other _ _ _ _ (cur_not_mem_nxt _ hwf v hv)]
        · rw [hτnxt v hv, combine_nxt _ hwf _ _ v hv]
  rw [postImg]
  by_cases he : existsVars (inputCurs tr.variables) f = StateSet.empty
  · rw [ite_yes he, ← hcode, he, empty_inter, existsVars_empty]
    exact StateSet.ext fun _ => ⟨fun h => h.elim, fun h => h.1⟩
  · rw [ite_no he, applySchedule_eq P hsupp hperm, existsVars_congr_mem hQ, hcode]

/-- **The engine's `post` is the image under `netlistR`**, the dual of
`EX_eq_pre`, given M3 and M8 (including `PairOnly` for the transition
conjuncts). -/
theorem postImg_eq_post (P : ImageParams) (hsupp : SupportOK P.support)
    (ordered : List (StateSet Valuation)) (Q : List Nat) (tr : TransitionRelation)
    (initial : List (StateSet Valuation)) (f : StateSet Valuation)
    (hperm : ordered.Perm (imageConjuncts tr))
    (hQ : ∀ v, v ∈ Q ↔ v ∈ forwardVars tr) (hwf : WF tr.variables)
    (hf : CurOnly tr.variables f)
    (hC : ∀ c ∈ tr.constraintConjuncts, CurOnly tr.variables c)
    (hT : ∀ t ∈ tr.transitionConjuncts, PairOnly tr.variables t) :
    postImg P ordered Q tr f = post (netlistR (toNetlist tr initial)) f := by
  rw [postImg_eq_postCode P hsupp ordered Q tr initial f hperm hQ hwf hf hC hT,
    postCode_eq_post]

/-! ### `EX_with_inputs` -/

/-- **`EX_with_inputs` is the pre-image of `designR`**, for the netlist that
the transition relation denotes, given M3 and the hypotheses of `EX_eq_pre`:
quantifying only the next-state variables keeps the current-state inputs,
so a state takes exactly its own transitions. -/
theorem EXwithInputs_eq_pre (P : ImageParams) (hsupp : SupportOK P.support)
    (ordered : List (StateSet Valuation)) (Q : List Nat) (tr : TransitionRelation)
    (initial : List (StateSet Valuation)) (f : StateSet Valuation)
    (hperm : ordered.Perm (imageConjuncts tr))
    (hQ : ∀ v, v ∈ Q ↔ v ∈ nextVars tr) (hwf : WF tr.variables)
    (hf : CurOnly tr.variables f)
    (hC : ∀ c ∈ tr.constraintConjuncts, CurOnly tr.variables c) :
    EXwithInputs P ordered Q tr f = pre (designR (toNetlist tr initial)) f := by
  have hCall := curOnly_allOf tr.variables _ hC
  have key : existsVars (nextVars tr)
      (currentToNext tr.variables (f ∩ constraintConjunction tr) ∩
        StateSet.allOf (imageConjuncts tr)) = pre (designR (toNetlist tr initial)) f := by
    apply StateSet.ext
    intro σ
    rw [existsVars_iff]
    constructor
    · rintro ⟨τ, hτ, hcn, hall⟩
      rw [currentToNext_iff _ hwf] at hcn
      rw [imageConjuncts, allOf_append] at hall
      have hagree : ∀ v ∈ tr.variables, σ v.cur = τ v.cur := fun v hv =>
        (hτ v.cur (cur_not_mem_nxt _ hwf v hv)).symm
      have hcomb : combine tr.variables σ (shift tr.variables τ) = τ := by
        funext w
        by_cases hw : w ∈ tr.variables.map VarPair.nxt
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
          rw [combine_nxt _ hwf _ _ v hv, shift_cur _ hwf τ v hv]
        · rw [combine_other _ _ _ w hw]
          exact (hτ w hw).symm
      refine ⟨shift tr.variables τ, ⟨(hCall σ τ hagree).2 hall.2, ?_, ?_⟩, hcn.1⟩
      · show StateSet.allOf tr.transitionConjuncts
          (combine tr.variables σ (shift tr.variables τ))
        rw [hcomb]
        exact hall.1
      · have := hcn.2
        rw [constraintConjunction_eq] at this
        exact this
    · rintro ⟨s', ⟨hc, ht, hc'⟩, hfs'⟩
      let τ := combine tr.variables σ s'
      have hshift : ∀ v ∈ tr.variables, shift tr.variables τ v.cur = s' v.cur :=
        fun v hv => (shift_cur _ hwf τ v hv).trans (combine_nxt _ hwf _ _ v hv)
      have hτcur : ∀ v ∈ tr.variables, τ v.cur = σ v.cur :=
        fun v hv => combine_other _ _ _ _ (cur_not_mem_nxt _ hwf v hv)
      refine ⟨τ, fun w hw => combine_other _ _ _ w hw, ?_, ?_⟩
      · rw [currentToNext_iff _ hwf]
        refine ⟨(hf _ _ hshift).2 hfs', ?_⟩
        rw [constraintConjunction_eq]
        exact (hCall _ _ hshift).2 hc'
      · rw [imageConjuncts, allOf_append]
        exact ⟨ht, (hCall _ _ hτcur).2 hc⟩
  rw [EXwithInputs]
  by_cases he : f ∩ constraintConjunction tr = StateSet.empty
  · rw [ite_yes he, ← key, he]
    have : currentToNext tr.variables StateSet.empty ∩ StateSet.allOf (imageConjuncts tr) =
        StateSet.empty := StateSet.ext fun _ => ⟨fun h => h.1, fun h => h.elim⟩
    rw [this, existsVars_empty]
  · rw [ite_no he, applySchedule_eq P hsupp hperm, existsVars_congr_mem hQ, key]

end BddEX

end BddEngine
