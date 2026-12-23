/-
Module: Proofs — `EX` over BDD variables

The models of `bdd_model_checkert::EX` and `EX_monolithic` in `Impl.EX`
compute `Impl.Netlist.EXcode`, and hence the pre-image of `netlistR`
(`EX_eq_EXcode`, `EX_eq_pre`, `EXmonolithic_eq_EXcode`,
`EXmonolithic_eq_pre`, `EX_eq_EXmonolithic`), for the netlist `toNetlist`
that the transition relation denotes: they quantify the next-state
variables and the current-state variables of the choices.  The model of `EX`
with `on_transition` computes the choice projection of the pre-image of
`designR` restricted to the transitions that satisfy the conditions
(`EXon_eq_projChoices`).

Hypotheses:

* `WF`: the BDD variable pairs are consistent — a current-state variable is
  never a next-state variable, and no variable is paired with two different
  partners.  `allocate_vars` allocates two fresh variables per pair.
* `CurOnly`: `f` and the constraint conjuncts depend on the current-state
  variables only.  Both are BDDs over current-state variables in the engine.
* For `EX` (also with `on_transition`) only, `LastUseOK`: the `quantify_after` vector that
  `conjoin_and_quantify` computes quantifies each variable after its last
  occurrence, and only quantified variables.  The variables it omits occur
  in no conjunct.  This is what `last_use` and `support()` (M3) are meant to
  establish; it is not proved.
-/

import BddEngine.Impl.EX
import BddEngine.Proof.EarlyQuantification
import BddEngine.Proof.Netlist
import BddEngine.Spec.Liveness

namespace BddEngine

namespace BddEX

open EarlyQuant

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

theorem projectNext_eq (vars : List VarPair) :
    ∀ (b : StateSet Valuation),
      projectNext vars b = existsVars (vars.map VarPair.nxt) b := by
  induction vars with
  | nil => intro b; rfl
  | cons v vs ih => intro b; exact ih (existsVar v.nxt b)

theorem projectInputs_eq (vars : List VarPair) :
    ∀ (b : StateSet Valuation),
      projectInputs vars b = existsVars (inputCurs vars) b := by
  induction vars with
  | nil => intro b; rfl
  | cons v vs ih =>
    intro b
    cases h : v.isInput with
    | true =>
      show projectInputs vs (if v.isInput then existsVar v.cur b else b) = _
      rw [h, ih]
      simp [inputCurs, h]
      rfl
    | false =>
      show projectInputs vs (if v.isInput then existsVar v.cur b else b) = _
      rw [h, ih]
      simp [inputCurs, h]

theorem projectChoices_eq (vars : List VarPair) :
    ∀ (b : StateSet Valuation),
      projectChoices vars b = existsVars (choiceCurs vars) b := by
  induction vars with
  | nil => intro b; rfl
  | cons v vs ih =>
    intro b
    cases h : v.isChoice with
    | true =>
      show projectChoices vs (if v.isChoice then existsVar v.cur b else b) = _
      rw [h, ih]
      simp [choiceCurs, h]
      rfl
    | false =>
      show projectChoices vs (if v.isChoice then existsVar v.cur b else b) = _
      rw [h, ih]
      simp [choiceCurs, h]

/-- The valuation that `current_to_next` reads its argument at: every
current-state variable holds the value of its next-state partner. -/
def shift : List VarPair → Valuation → Valuation
  | [], τ => τ
  | v :: vs, τ => update (shift vs τ) v.cur (shift vs τ v.nxt)

theorem currentToNext_iff (vars : List VarPair) :
    ∀ (b : StateSet Valuation) (τ : Valuation),
      currentToNext vars b τ ↔ b (shift vars τ) := by
  induction vars with
  | nil => intro b τ; exact Iff.rfl
  | cons v vs ih => intro b τ; exact ih (substituteVar b v.cur v.nxt) τ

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
theorem conjunction_iff (τ : Valuation) :
    conjoinAll (conjoinAll (pNext tr f) tr.transitionConjuncts)
        tr.constraintConjuncts τ ↔
      (f (shift tr.variables τ) ∧
        StateSet.allOf tr.constraintConjuncts (shift tr.variables τ)) ∧
      StateSet.allOf tr.transitionConjuncts τ ∧
      StateSet.allOf tr.constraintConjuncts τ := by
  rw [conjoinAll_iff, conjoinAll_iff]
  show (currentToNext tr.variables (conjoinAll f tr.constraintConjuncts) τ ∧ _) ∧ _ ↔ _
  rw [currentToNext_iff, conjoinAll_iff]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem EXmonolithic_eq_existsVars :
    EXmonolithic tr f =
      existsVars (quantifiedVars tr)
        (conjoinAll (conjoinAll (pNext tr f) tr.transitionConjuncts)
          tr.constraintConjuncts) := by
  rw [EXmonolithic, projectChoices_eq, projectNext_eq, ← existsVars_append]
  rfl

/-- Quantifying the next-state variables and any list `Qc` of other
variables of the conjunction of `EX`: the successor is the next-state
part, and the variables of `Qc` are those of some variant `s₀` of the
state. -/
theorem existsVars_conjunction_iff (Qc : List Nat) (hwf : WF tr.variables)
    (hf : CurOnly tr.variables f)
    (hC : ∀ c ∈ tr.constraintConjuncts, CurOnly tr.variables c) (σ : Valuation) :
    existsVars (tr.variables.map VarPair.nxt ++ Qc)
        (conjoinAll (conjoinAll (pNext tr f) tr.transitionConjuncts)
          tr.constraintConjuncts) σ ↔
      ∃ s₀, (∀ w, w ∉ Qc → σ w = s₀ w) ∧ StateSet.allOf tr.constraintConjuncts s₀ ∧
        ∃ s', StateSet.allOf tr.transitionConjuncts (combine tr.variables s₀ s') ∧
          StateSet.allOf tr.constraintConjuncts s' ∧ f s' := by
  have hCall := curOnly_allOf tr.variables _ hC
  rw [existsVars_iff]
  constructor
  · intro ⟨τ, hτ, hconj⟩
    obtain ⟨⟨hfs, hCs⟩, hT, hCτ⟩ := (conjunction_iff tr f τ).1 hconj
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
    · rw [hcomb]
      exact hT
  · intro ⟨s₀, hin, hC₀, s', hT, hCs', hfs'⟩
    let τ := combine tr.variables s₀ s'
    have hshift : ∀ v ∈ tr.variables, shift tr.variables τ v.cur = s' v.cur :=
      fun v hv => (shift_cur _ hwf τ v hv).trans (combine_nxt _ hwf _ _ v hv)
    have hτcur : ∀ v ∈ tr.variables, τ v.cur = s₀ v.cur :=
      fun v hv => combine_other _ _ _ _ (cur_not_mem_nxt _ hwf v hv)
    refine ⟨τ, fun w hw => ?_, (conjunction_iff tr f τ).2
      ⟨⟨(hf _ _ hshift).2 hfs', (hCall _ _ hshift).2 hCs'⟩, hT,
        (hCall _ _ hτcur).2 hC₀⟩⟩
    have hn : w ∉ tr.variables.map VarPair.nxt :=
      fun h => hw (List.mem_append.2 (Or.inl h))
    have hi : w ∉ Qc :=
      fun h => hw (List.mem_append.2 (Or.inr h))
    exact (combine_other _ _ _ w hn).trans (hin w hi).symm

/-- **`EX_monolithic` computes `EXcode`.** -/
theorem EXmonolithic_eq_EXcode (hwf : WF tr.variables)
    (hf : CurOnly tr.variables f)
    (hC : ∀ c ∈ tr.constraintConjuncts, CurOnly tr.variables c) :
    EXmonolithic tr f = EXcode (toNetlist tr initial) f := by
  apply StateSet.ext
  intro σ
  rw [EXmonolithic_eq_existsVars]
  exact existsVars_conjunction_iff tr f _ hwf hf hC σ

/-- **`EX_monolithic` is the pre-image of `netlistR`.** -/
theorem EXmonolithic_eq_pre (hwf : WF tr.variables)
    (hf : CurOnly tr.variables f)
    (hC : ∀ c ∈ tr.constraintConjuncts, CurOnly tr.variables c) :
    EXmonolithic tr f = pre (netlistR (toNetlist tr initial)) f := by
  rw [EXmonolithic_eq_EXcode tr initial f hwf hf hC, EXcode_eq_pre]

end EXmonolithic

/-! ### `EX` with early quantification -/

/-- What the `quantify_after` vector computed by `conjoin_and_quantify` must
satisfy: one entry per conjunct, every variable quantified after its last
occurrence (`ScheduleOK`), only variables of `quantified_vars`, and every
variable of `quantified_vars` that is left out occurs in no conjunct. -/
structure LastUseOK (cs : List (StateSet Valuation)) (Q : List Nat)
    (qa : List (List Nat)) : Prop where
  length : qa.length = cs.length
  schedule : ScheduleOK (cs.zip qa)
  subset : ∀ v ∈ allVars (cs.zip qa), v ∈ Q
  omitted : ∀ v ∈ Q, v ∉ allVars (cs.zip qa) → Indep v (StateSet.allOf cs)

theorem allOf_exConjuncts (tr : TransitionRelation) (f : StateSet Valuation) :
    StateSet.allOf (exConjuncts tr f) =
      conjoinAll (conjoinAll (pNext tr f) tr.transitionConjuncts)
        tr.constraintConjuncts := by
  apply StateSet.ext
  intro τ
  rw [conjoinAll_iff, conjoinAll_iff]
  constructor
  · intro h
    refine ⟨⟨h _ List.mem_cons_self, fun c hc => h c ?_⟩, fun c hc => h c ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_append.2 (Or.inl hc))
    · exact List.mem_cons_of_mem _ (List.mem_append.2 (Or.inr hc))
  · intro ⟨⟨hp, hT⟩, hC⟩ c hc
    rcases List.mem_cons.1 hc with h | h
    · rw [h]; exact hp
    · rcases List.mem_append.1 h with h | h
      · exact hT c h
      · exact hC c h

/-! ### `EX` with `on_transition` -/

/-- `conjoin_and_quantify` on the conjuncts of `EX`, for any set `Q` of
quantified variables, given `LastUseOK`. -/
theorem conjoinAndQuantify_exConjuncts (tr : TransitionRelation) (f : StateSet Valuation)
    (Q : List Nat) (qa : List (List Nat)) (hq : LastUseOK (exConjuncts tr f) Q qa) :
    conjoinAndQuantify ((exConjuncts tr f).zip qa) =
      existsVars Q (StateSet.allOf (exConjuncts tr f)) := by
  obtain ⟨hlen, hok, hsub, hom⟩ := hq
  match qa, hlen, hok, hsub, hom with
  | [], hlen, _, _, _ => exact absurd hlen (by simp [exConjuncts])
  | q :: qs, hlen, hok, hsub, hom =>
    have hfst : ((exConjuncts tr f).zip (q :: qs)).map Prod.fst = exConjuncts tr f :=
      List.map_fst_zip (by rw [hlen]; exact Nat.le_refl _)
    have hzip : (exConjuncts tr f).zip (q :: qs) =
        (pNext tr f, q) :: (tr.transitionConjuncts ++ tr.constraintConjuncts).zip qs :=
      rfl
    rw [hzip, conjoinAndQuantify_eq _ _ _ (hzip ▸ hok), monolithic, ← hzip, hfst]
    exact existsVars_eq_of_subset _ _ _ hsub hom

/-- **`EX` computes `EXcode`**, given `WF`, `CurOnly` and `LastUseOK`. -/
theorem EX_eq_EXcode (tr : TransitionRelation) (initial : List (StateSet Valuation))
    (f : StateSet Valuation) (qa : List (List Nat)) (hwf : WF tr.variables)
    (hf : CurOnly tr.variables f)
    (hC : ∀ c ∈ tr.constraintConjuncts, CurOnly tr.variables c)
    (hq : LastUseOK (exConjuncts tr f) (quantifiedVars tr) qa) :
    EX tr f qa = EXcode (toNetlist tr initial) f := by
  apply StateSet.ext
  intro σ
  rw [EX, conjoinAndQuantify_exConjuncts tr f _ qa hq, allOf_exConjuncts]
  exact existsVars_conjunction_iff tr f _ hwf hf hC σ

/-- **The engine's `EX` is the pre-image of `netlistR`**, for the netlist
that the transition relation denotes. -/
theorem EX_eq_pre (tr : TransitionRelation) (initial : List (StateSet Valuation))
    (f : StateSet Valuation) (qa : List (List Nat)) (hwf : WF tr.variables)
    (hf : CurOnly tr.variables f)
    (hC : ∀ c ∈ tr.constraintConjuncts, CurOnly tr.variables c)
    (hq : LastUseOK (exConjuncts tr f) (quantifiedVars tr) qa) :
    EX tr f qa = pre (netlistR (toNetlist tr initial)) f := by
  rw [EX_eq_EXcode tr initial f qa hwf hf hC hq, EXcode_eq_pre]

/-- **`EX` agrees with `EX_monolithic`**, given `LastUseOK`. -/
theorem EX_eq_EXmonolithic (tr : TransitionRelation) (initial : List (StateSet Valuation))
    (f : StateSet Valuation) (qa : List (List Nat)) (hwf : WF tr.variables)
    (hf : CurOnly tr.variables f)
    (hC : ∀ c ∈ tr.constraintConjuncts, CurOnly tr.variables c)
    (hq : LastUseOK (exConjuncts tr f) (quantifiedVars tr) qa) :
    EX tr f qa = EXmonolithic tr f := by
  rw [EX_eq_EXcode tr initial f qa hwf hf hC hq, EXmonolithic_eq_EXcode tr initial f hwf hf hC]

section EXon

variable (tr : TransitionRelation) (initial : List (StateSet Valuation))
  (f : StateSet Valuation) (on : List (StateSet Valuation))

/-- **`EX(f, on_transition)` is the choice projection of the pre-image of
`designR` restricted to the transitions that satisfy `on`**, for the netlist
that the transition relation denotes, given `WF`, `CurOnly` of `f`, the
constraints and `on`, and `LastUseOK` (M8) for the list of conjuncts. -/
theorem EXon_eq_projChoices (qa : List (List Nat)) (hwf : WF tr.variables)
    (hf : CurOnly tr.variables f)
    (hC : ∀ c ∈ tr.constraintConjuncts, CurOnly tr.variables c)
    (hon : ∀ c ∈ on, CurOnly tr.variables c)
    (hq : LastUseOK (exConjuncts (withOnTransition tr on) f)
      (quantifiedVars (withOnTransition tr on)) qa) :
    EXon tr f on qa =
      projChoices (toNetlist tr initial)
        (pre (designR (toNetlist tr initial)) f ∩ StateSet.allOf on) := by
  rw [EXon, EX_eq_pre (withOnTransition tr on) initial f qa hwf hf hC hq]
  have hall := curOnly_allOf tr.variables _ hon
  apply StateSet.ext
  intro σ
  constructor
  · intro ⟨s', ⟨s₀, hin, hc₀, ht, hc'⟩, hfs'⟩
    have ht' : StateSet.allOf (tr.transitionConjuncts ++ on)
        (combine tr.variables s₀ s') := ht
    have hon₀ : StateSet.allOf on s₀ :=
      (hall _ _ (fun v hv => combine_other _ _ _ _ (cur_not_mem_nxt _ hwf v hv))).1
        (fun c hc => ht' c (List.mem_append.2 (Or.inr hc)))
    exact ⟨s₀, hin, ⟨s', ⟨hc₀,
      fun c hc => ht' c (List.mem_append.2 (Or.inl hc)), hc'⟩, hfs'⟩, hon₀⟩
  · intro ⟨s₀, hin, ⟨s', ⟨hc₀, ht, hc'⟩, hfs'⟩, hon₀⟩
    refine ⟨s', ⟨s₀, hin, hc₀, ?_, hc'⟩, hfs'⟩
    show StateSet.allOf (tr.transitionConjuncts ++ on) (combine tr.variables s₀ s')
    intro c hc
    rcases List.mem_append.1 hc with h | h
    · exact ht c h
    · exact (hall _ _ (fun v hv =>
        combine_other _ _ _ _ (cur_not_mem_nxt _ hwf v hv))).2 hon₀ c h

end EXon

end BddEX

end BddEngine
