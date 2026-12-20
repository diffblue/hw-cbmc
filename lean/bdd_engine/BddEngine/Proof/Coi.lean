/-
Module: Proofs — cone-of-influence reduction, abstractly

`bdd_enginet::cone_of_influence` removes the variables outside a set `V`.
Abstractly, the full state space `S` projects onto the reduced one `T` by
`π`, and the full relation `R` and the reduced relation `Rv` form a
functional bisimulation (`CoiRel`): a full step projects to a reduced step,
and every reduced step from `π s` lifts to a full step from `s`.  The
atomic propositions, constraints and `valid` are preimages under `π`, and
the full initial states are the preimages of the reduced ones, intersected
with a set `D` (the dropped initial literals) that every reduced state can
be extended into.

Then every BDD the engine computes on the full system is the preimage of
the one it computes on the reduced system (`eval_comap`, `evalItems_comap`,
...), and the verdicts are equal: `coi_engine_eq`, `coi_engineFG_eq`,
`coi_deadEndReachable_iff`, and for `check_AGp` the result itself,
including the number `k` of `found(k)` (`coi_checkAGp_eq`), for every pair
of choices on the two sides.  `Proof.CoiNetlist` instantiates this for the
netlist.
-/

import BddEngine.Proof.Engine
import BddEngine.Proof.FGEngine

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S T : Type} {A : Type}

/-- The preimage of a set of reduced states. -/
def comap (π : S → T) (p : StateSet T) : StateSet S := fun s => p (π s)

/-- The full relation `R` is a functional bisimulation of the reduced
relation `Rv` along `π`. -/
structure CoiRel (π : S → T) (R : S → S → Prop) (Rv : T → T → Prop) : Prop where
  surj : ∀ v, ∃ s, π s = v
  proj : ∀ s s', R s s' → Rv (π s) (π s')
  lift : ∀ s v', Rv (π s) v' → ∃ s', π s' = v' ∧ R s s'

section Comap

variable {π : S → T}

theorem comap_inj (hs : ∀ v, ∃ s, π s = v) {p q : StateSet T}
    (h : comap π p = comap π q) : p = q := by
  apply StateSet.ext
  intro v
  obtain ⟨s, rfl⟩ := hs v
  have := congrFun h s
  exact Eq.to_iff this

theorem comap_subset_iff (hs : ∀ v, ∃ s, π s = v) {p q : StateSet T} :
    comap π p ⊆ comap π q ↔ p ⊆ q := by
  constructor
  · intro h v hv
    obtain ⟨s, rfl⟩ := hs v
    exact h s hv
  · intro h s hs'
    exact h _ hs'

variable {R : S → S → Prop} {Rv : T → T → Prop}

theorem pre_comap (h : CoiRel π R Rv) (p : StateSet T) :
    pre R (comap π p) = comap π (pre Rv p) := by
  apply StateSet.ext
  intro s
  constructor
  · intro ⟨s', hR, hp⟩
    exact ⟨π s', h.proj s s' hR, hp⟩
  · intro ⟨v', hR, hp⟩
    obtain ⟨s', rfl, hR'⟩ := h.lift s v' hR
    exact ⟨s', hR', hp⟩

theorem AXsym_comap (h : CoiRel π R Rv) (p : StateSet T) :
    AXsym R (comap π p) = comap π (AXsym Rv p) := by
  show (pre R (comap π p.compl)).compl = _
  rw [pre_comap h]
  rfl

theorem conjunction_map_comap (l : List (StateSet T)) :
    conjunction (l.map (comap π)) = comap π (conjunction l) := by
  rw [conjunction_eq_allOf, conjunction_eq_allOf]
  apply StateSet.ext
  intro s
  constructor
  · intro hall p hp
    exact hall _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  · intro hall p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hall q hq

/-! ### The loops commute with `comap` -/

theorem lfpFrom_comap [Enumerated S] [Enumerated T] (hs : ∀ v, ∃ s, π s = v)
    (τ : StateSet S → StateSet S) (hτ : Inflationary τ)
    (τv : StateSet T → StateSet T) (hτv : Inflationary τv)
    (hc : ∀ x, τ (comap π x) = comap π (τv x)) (x : StateSet T) :
    lfpFrom τ hτ (comap π x) = comap π (lfpFrom τv hτv x) := by
  refine lfpFrom.induct τv hτv
    (motive := fun x => lfpFrom τ hτ (comap π x) = comap π (lfpFrom τv hτv x)) ?_ ?_ x
  · intro x h
    rw [lfpFrom_eq_self τv hτv h, lfpFrom_eq_self τ hτ (by rw [hc, h])]
  · intro x h ih
    rw [lfpFrom_step τv hτv h, lfpFrom_step τ hτ (fun he => h (comap_inj hs (by
      rw [← hc]; exact he))), hc, ih]

theorem gfpFrom_comap [Enumerated S] [Enumerated T] (hs : ∀ v, ∃ s, π s = v)
    (τ : StateSet S → StateSet S) (hτ : Deflationary τ)
    (τv : StateSet T → StateSet T) (hτv : Deflationary τv)
    (hc : ∀ x, τ (comap π x) = comap π (τv x)) (x : StateSet T) :
    gfpFrom τ hτ (comap π x) = comap π (gfpFrom τv hτv x) := by
  refine gfpFrom.induct τv hτv
    (motive := fun x => gfpFrom τ hτ (comap π x) = comap π (gfpFrom τv hτv x)) ?_ ?_ x
  · intro x h
    rw [gfpFrom_eq_self τv hτv h, gfpFrom_eq_self τ hτ (by rw [hc, h])]
  · intro x h ih
    rw [gfpFrom_step τv hτv h, gfpFrom_step τ hτ (fun he => h (comap_inj hs (by
      rw [← hc]; exact he))), hc, ih]

theorem gfpPost_comap [Enumerated S] [Enumerated T] (hs : ∀ v, ∃ s, π s = v)
    (τ : StateSet S → StateSet S) (τv : StateSet T → StateSet T)
    (hc : ∀ x, τ (comap π x) = comap π (τv x)) (x : StateSet T) :
    gfpPost τ (comap π x) = comap π (gfpPost τv x) := by
  refine gfpPost.induct τv
    (motive := fun x => gfpPost τ (comap π x) = comap π (gfpPost τv x)) ?_ ?_ ?_ x
  · intro x h h'
    have h₁ : τ (comap π x) ⊆ comap π x := by rw [hc]; exact (comap_subset_iff hs).2 h
    rw [gfpPost_eq_self τv h h', gfpPost_eq_self τ h₁ (by rw [hc, h'])]
  · intro x h h' ih
    have h₁ : τ (comap π x) ⊆ comap π x := by rw [hc]; exact (comap_subset_iff hs).2 h
    rw [gfpPost_step τv h h', gfpPost_step τ h₁ (fun he => h' (comap_inj hs (by
      rw [← hc]; exact he))), hc, ih]
  · intro x h
    have h₁ : ¬ τ (comap π x) ⊆ comap π x := by rw [hc, comap_subset_iff hs]; exact h
    rw [gfpPost.eq_def, dite_neg h₁, gfpPost.eq_def, dite_neg h]

/-! ### The operators commute with `comap` -/

variable [Enumerated S] [Enumerated T] (h : CoiRel π R Rv)
include h

theorem EFsym_comap (p : StateSet T) : EFsym R (comap π p) = comap π (EFsym Rv p) :=
  lfpFrom_comap h.surj _ _ _ _ (fun x => by
    show comap π x ∪ pre R (comap π x) = _
    rw [pre_comap h]; rfl) p

theorem EGsym_comap (p : StateSet T) : EGsym R (comap π p) = comap π (EGsym Rv p) :=
  gfpFrom_comap h.surj _ _ _ _ (fun x => by
    show comap π x ∩ pre R (comap π x) = _
    rw [pre_comap h]; rfl) p

theorem EUsym_comap (p q : StateSet T) :
    EUsym R (comap π p) (comap π q) = comap π (EUsym Rv p q) :=
  lfpFrom_comap h.surj _ _ _ _ (fun x => by
    show (comap π x ∪ comap π q) ∪ (comap π p ∩ pre R (comap π x)) = _
    rw [pre_comap h]; rfl) q

theorem AUsym_comap (p q : StateSet T) :
    AUsym R (comap π p) (comap π q) = comap π (AUsym Rv p q) :=
  lfpFrom_comap h.surj _ _ _ _ (fun x => by
    show (comap π x ∪ comap π q) ∪ (comap π p ∩ AXsym R (comap π x)) = _
    rw [AXsym_comap h]; rfl) q

theorem tauEGfair_comap (f : StateSet T) (fair : List (StateSet T)) (z : StateSet T) :
    tauEGfair R (comap π f) (fair.map (comap π)) (comap π z) =
      comap π (tauEGfair Rv f fair z) := by
  unfold tauEGfair
  generalize hacc : comap π f = acc
  have : ∀ (l : List (StateSet T)) (a : StateSet T),
      (l.map (comap π)).foldl
          (fun result F => result ∩ pre R (EUsym R (comap π f) (comap π z ∩ F))) (comap π a) =
        comap π (l.foldl (fun result F => result ∩ pre Rv (EUsym Rv f (z ∩ F))) a) := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons F l ih =>
      intro a
      simp only [List.map_cons, List.foldl_cons]
      rw [← ih]
      congr 1
      show comap π a ∩ pre R (EUsym R (comap π f) (comap π (z ∩ F))) = _
      rw [EUsym_comap h, pre_comap h]
      rfl
  rw [← hacc]
  exact this fair f

theorem EGfairsym_comap (f : StateSet T) (fair : List (StateSet T)) :
    EGfairsym R (comap π f) (fair.map (comap π)) = comap π (EGfairsym Rv f fair) := by
  cases fair with
  | nil => exact EGsym_comap h f
  | cons F l =>
    show gfpPost (tauEGfair R (comap π f) ((F :: l).map (comap π))) (comap π f) = _
    exact gfpPost_comap h.surj _ _ (fun x => tauEGfair_comap h f (F :: l) x) f

theorem FGsym_comap (p : StateSet T) : FGsym R (comap π p) = comap π (FGsym Rv p) := by
  show (EGfairsym R (comap π StateSet.univ) ([p.compl].map (comap π))).compl = _
  rw [EGfairsym_comap h]
  rfl

variable {L : A → StateSet S} {Lv : A → StateSet T}

/-- **Every BDD of `bdd_enginet::CTL` on the full system is the preimage of
the one on the reduced system.** -/
theorem eval_comap (hL : ∀ a, L a = comap π (Lv a)) :
    ∀ φ : Formula A, eval R L φ = comap π (eval Rv Lv φ) := by
  intro φ
  induction φ with
  | tru => rfl
  | fls => rfl
  | atom a => exact hL a
  | not f ih => show (eval R L f).compl = _; rw [ih]; rfl
  | and f g ihf ihg => show eval R L f ∩ eval R L g = _; rw [ihf, ihg]; rfl
  | or f g ihf ihg => show eval R L f ∪ eval R L g = _; rw [ihf, ihg]; rfl
  | implies f g ihf ihg => show (eval R L f).compl ∪ eval R L g = _; rw [ihf, ihg]; rfl
  | iff f g ihf ihg =>
    show (fun s => (eval R L f s ↔ eval R L g s)) = _; rw [ihf, ihg]; rfl
  | EX f ih => show pre R (eval R L f) = _; rw [ih, pre_comap h]; rfl
  | EF f ih => show EFsym R (eval R L f) = _; rw [ih, EFsym_comap h]; rfl
  | EG f ih => show EGsym R (eval R L f) = _; rw [ih, EGsym_comap h]; rfl
  | AX f ih => show AXsym R (eval R L f) = _; rw [ih, AXsym_comap h]; rfl
  | AF f ih =>
    show (EGsym R (eval R L f).compl).compl = _
    rw [ih, show (comap π (eval Rv Lv f)).compl = comap π (eval Rv Lv f).compl from rfl,
      EGsym_comap h]; rfl
  | AG f ih =>
    show (EFsym R (eval R L f).compl).compl = _
    rw [ih, show (comap π (eval Rv Lv f)).compl = comap π (eval Rv Lv f).compl from rfl,
      EFsym_comap h]; rfl
  | EU f g ihf ihg => show EUsym R (eval R L f) (eval R L g) = _; rw [ihf, ihg, EUsym_comap h]; rfl
  | AU f g ihf ihg => show AUsym R (eval R L f) (eval R L g) = _; rw [ihf, ihg, AUsym_comap h]; rfl
  | ER f g ihf ihg =>
    show (AUsym R (eval R L f).compl (eval R L g).compl).compl = _
    rw [ihf, ihg, show (comap π (eval Rv Lv f)).compl = comap π (eval Rv Lv f).compl from rfl,
      show (comap π (eval Rv Lv g)).compl = comap π (eval Rv Lv g).compl from rfl,
      AUsym_comap h]; rfl
  | AR f g ihf ihg =>
    show (EUsym R (eval R L f).compl (eval R L g).compl).compl = _
    rw [ihf, ihg, show (comap π (eval Rv Lv f)).compl = comap π (eval Rv Lv f).compl from rfl,
      show (comap π (eval Rv Lv g)).compl = comap π (eval Rv Lv g).compl from rfl,
      EUsym_comap h]; rfl

theorem evalItems_comap (hL : ∀ a, L a = comap π (Lv a)) (items : List (FGItem A)) :
    evalItems R L items = comap π (evalItems Rv Lv items) := by
  have hitem : ∀ it, evalItem R L it = comap π (evalItem Rv Lv it) := by
    intro it
    cases it with
    | fg p => show FGsym R (eval R L p) = _; rw [eval_comap h hL, FGsym_comap h]; rfl
    | ctl f => exact eval_comap h hL f
  unfold evalItems
  rw [show items.map (evalItem R L) = (items.map (evalItem Rv Lv)).map (comap π) by
    rw [List.map_map]; exact List.map_congr_left fun it _ => hitem it]
  exact conjunction_map_comap _

end Comap

/-! ### Initial states and the verdicts -/

section Verdicts

variable [Enumerated S] [Enumerated T] {π : S → T} {R : S → S → Prop} {Rv : T → T → Prop}
  {L : A → StateSet S} {Lv : A → StateSet T}

/-- The full system and the reduced one, with the initial states, the
constraints and `valid`. -/
structure CoiSystem (π : S → T) (R : S → S → Prop) (Rv : T → T → Prop)
    (L : A → StateSet S) (Lv : A → StateSet T)
    (initial constraints : List (StateSet S)) (valid : StateSet S)
    (initialV constraintsV : List (StateSet T)) (validV : StateSet T)
    (dropped : StateSet S) : Prop where
  rel : CoiRel π R Rv
  labels : ∀ a, L a = comap π (Lv a)
  constraints : StateSet.allOf constraints = comap π (StateSet.allOf constraintsV)
  valid : valid = comap π validV
  initial : StateSet.allOf initial = comap π (StateSet.allOf initialV) ∩ dropped
  extend : ∀ v, ∃ s, π s = v ∧ dropped s

variable {initial constraints : List (StateSet S)} {valid : StateSet S}
  {initialV constraintsV : List (StateSet T)} {validV : StateSet T} {D : StateSet S}

omit [Enumerated S] [Enumerated T] in
theorem allOf_append_iff {U : Type} (l m : List (StateSet U)) (u : U) :
    StateSet.allOf (l ++ m) u ↔ StateSet.allOf l u ∧ StateSet.allOf m u :=
  ⟨fun h => ⟨fun p hp => h p (List.mem_append.2 (Or.inl hp)),
      fun p hp => h p (List.mem_append.2 (Or.inr hp))⟩,
    fun ⟨h₁, h₂⟩ p hp => (List.mem_append.1 hp).elim (h₁ p) (h₂ p)⟩

omit [Enumerated S] [Enumerated T] in
theorem nonempty_iff_of_extend (hD : ∀ v, ∃ s, π s = v ∧ D s)
    (X : StateSet T) : (∃ s, comap π X s ∧ D s) ↔ ∃ v, X v := by
  constructor
  · intro ⟨s, hX, _⟩; exact ⟨π s, hX⟩
  · intro ⟨v, hX⟩
    obtain ⟨s, rfl, hD'⟩ := hD v
    exact ⟨s, hX, hD'⟩

omit [Enumerated S] [Enumerated T] in
/-- The test that `check_CTL`, `check_states` and `reject_dead_ends` share:
some initial state that satisfies the constraints is in `comap X`. -/
theorem coi_test_iff
    (hc : CoiSystem π R Rv L Lv initial constraints valid initialV constraintsV validV D)
    (X : StateSet T) :
    conjunction (comap π X :: (initial ++ constraints)) = StateSet.empty ↔
      conjunction (X :: (initialV ++ constraintsV)) = StateSet.empty := by
  have hfull : ∀ s, conjunction (comap π X :: (initial ++ constraints)) s ↔
      comap π (conjunction (X :: (initialV ++ constraintsV))) s ∧ D s := by
    intro s
    show _ ↔ conjunction (X :: (initialV ++ constraintsV)) (π s) ∧ D s
    rw [conjunction_cons_iff, conjunction_cons_iff, allOf_append_iff, allOf_append_iff]
    have hI := Eq.to_iff (congrFun hc.initial s)
    have hC := Eq.to_iff (congrFun hc.constraints s)
    rw [hI, hC]
    exact ⟨fun ⟨a, ⟨b, d⟩, c⟩ => ⟨⟨a, b, c⟩, d⟩, fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, ⟨b, d⟩, c⟩⟩
  rw [StateSet.eq_empty_iff, StateSet.eq_empty_iff]
  constructor
  · intro hno v hv
    obtain ⟨s, rfl, hd⟩ := hc.extend v
    exact hno s ((hfull s).2 ⟨hv, hd⟩)
  · intro hno s hs
    exact hno (π s) ((hfull s).1 hs).1

/-- **The dead-end check gives the same answer on both systems.** -/
theorem coi_deadEndReachable_iff
    (hc : CoiSystem π R Rv L Lv initial constraints valid initialV constraintsV validV D) :
    deadEndReachableCode R valid initial constraints ↔
      deadEndReachableCode Rv validV initialV constraintsV := by
  have : EFsym R (deadEndsCode R valid) = comap π (EFsym Rv (deadEndsCode Rv validV)) := by
    rw [← EFsym_comap hc.rel]
    congr 1
    show valid ∩ (pre R (comap π StateSet.univ)).compl = _
    rw [pre_comap hc.rel, hc.valid]
    rfl
  unfold deadEndReachableCode
  rw [this]
  exact not_congr (coi_test_iff hc _)

theorem coi_checkCTL_eq
    (hc : CoiSystem π R Rv L Lv initial constraints valid initialV constraintsV validV D)
    (φ : Formula A) :
    checkCTL R L initial constraints φ = checkCTL Rv Lv initialV constraintsV φ := by
  unfold checkCTL
  rw [eval_comap hc.rel hc.labels, show (comap π (eval Rv Lv φ)).compl =
    comap π (eval Rv Lv φ).compl from rfl]
  by_cases hv : conjunction ((eval Rv Lv φ).compl :: (initialV ++ constraintsV)) = StateSet.empty
  · rw [ite_yes hv, ite_yes ((coi_test_iff hc _).2 hv)]
  · rw [ite_no hv, ite_no (fun h => hv ((coi_test_iff hc _).1 h))]

omit [Enumerated S] [Enumerated T] in
theorem coi_checkStates_eq
    (hc : CoiSystem π R Rv L Lv initial constraints valid initialV constraintsV validV D)
    (X : StateSet T) :
    checkStates initial constraints (comap π X) = checkStates initialV constraintsV X := by
  unfold checkStates
  rw [show (comap π X).compl = comap π X.compl from rfl]
  by_cases hv : conjunction (X.compl :: (initialV ++ constraintsV)) = StateSet.empty
  · rw [ite_yes hv, ite_yes ((coi_test_iff hc _).2 hv)]
  · rw [ite_no hv, ite_no (fun h => hv ((coi_test_iff hc _).1 h))]

/-! ### Paths and `check_AGp` -/

omit [Enumerated S] [Enumerated T] in
theorem pathN_proj (hr : CoiRel π R Rv) :
    ∀ {n : Nat} {s t : S}, PathN R n s t → PathN Rv n (π s) (π t) := by
  intro n s t hp
  induction hp with
  | refl s => exact PathN.refl _
  | step hR _ ih => exact PathN.step (hr.proj _ _ hR) ih

omit [Enumerated S] [Enumerated T] in
theorem pathN_lift (hr : CoiRel π R Rv) :
    ∀ {n : Nat} {s : S} {w : T}, PathN Rv n (π s) w → ∃ t, π t = w ∧ PathN R n s t := by
  intro n
  induction n with
  | zero => intro s w hp; exact ⟨s, hp.zero_eq, PathN.refl s⟩
  | succ n ih =>
    intro s w hp
    cases hp with
    | step hR hp' =>
      obtain ⟨s', rfl, hR'⟩ := hr.lift s _ hR
      obtain ⟨t, ht, hp''⟩ := ih hp'
      exact ⟨t, ht, PathN.step hR' hp''⟩

omit [Enumerated S] [Enumerated T] in
/-- **The paths from the initial to the bad states have the same lengths.** -/
theorem coi_pathOfLength_iff (hr : CoiRel π R Rv)
    (hD : ∀ v, ∃ s, π s = v ∧ D s) (I B : StateSet T) (n : Nat) :
    PathOfLength R (comap π I ∩ D) (comap π B) n ↔ PathOfLength Rv I B n := by
  constructor
  · intro ⟨s, t, hs, ht, hp⟩
    exact ⟨π s, π t, hs.1, ht, pathN_proj hr hp⟩
  · intro ⟨v, w, hv, hw, hp⟩
    obtain ⟨s, rfl, hd⟩ := hD v
    obtain ⟨t, rfl, hp'⟩ := pathN_lift hr hp
    exact ⟨s, t, ⟨hv, hd⟩, hw, hp'⟩

/-- The result of the search is determined by the path lengths: `saturated`
iff there is no path, `found k` iff the shortest has `k - 1` steps. -/
theorem agpStart_eq_of_paths {I B : StateSet S} {Iv Bv : StateSet T}
    (ch : AGpChoices S) (chv : AGpChoices T)
    (hp : ∀ n, PathOfLength R I B n ↔ PathOfLength Rv Iv Bv n) :
    agpStart R ch I B = agpStart Rv chv Iv Bv := by
  have h₁ := agpStart_spec R I B ch
  have h₂ := agpStart_spec Rv Iv Bv chv
  match e₁ : agpStart R ch I B, e₂ : agpStart Rv chv Iv Bv with
  | .saturated, .saturated => rfl
  | .saturated, .found k =>
    exact absurd ((hp _).2 (h₂.2 k e₂).2.1) (h₁.1 e₁ _)
  | .found k, .saturated =>
    exact absurd ((hp _).1 (h₁.2 k e₁).2.1) (h₂.1 e₂ _)
  | .found k, .found k' =>
    obtain ⟨hk, hp₁, hmin₁⟩ := h₁.2 k e₁
    obtain ⟨hk', hp₂, hmin₂⟩ := h₂.2 k' e₂
    have hlt₁ : ¬ k - 1 < k' - 1 := fun hl => hmin₂ _ hl ((hp _).1 hp₁)
    have hlt₂ : ¬ k' - 1 < k - 1 := fun hl => hmin₁ _ hl ((hp _).2 hp₂)
    have : k = k' := by omega
    rw [this]

/-- **`check_AGp` returns the same result on both systems**, including the
number of states of the counterexample, for any choices of directions and
`restrict_care` on either side. -/
theorem coi_checkAGp_eq
    (hc : CoiSystem π R Rv L Lv initial constraints valid initialV constraintsV validV D)
    (ch : AGpChoices S) (chv : AGpChoices T) (p : Formula A) :
    checkAGp R L initial constraints ch p = checkAGp Rv Lv initialV constraintsV chv p := by
  show agpStart R ch (conjunction initial) ((eval R L p).compl ∩ conjunction constraints) =
    agpStart Rv chv (conjunction initialV) ((eval Rv Lv p).compl ∩ conjunction constraintsV)
  apply agpStart_eq_of_paths ch chv
  intro n
  rw [conjunction_eq_allOf, conjunction_eq_allOf, conjunction_eq_allOf,
    conjunction_eq_allOf, hc.initial, hc.constraints, eval_comap hc.rel hc.labels]
  exact coi_pathOfLength_iff hc.rel hc.extend (StateSet.allOf initialV)
    ((eval Rv Lv p).compl ∩ StateSet.allOf constraintsV) n

/-- **The engine gives the same verdict on both systems**, for every formula
and every choice of directions and `restrict_care` on either side. -/
theorem coi_engine_eq
    (hc : CoiSystem π R Rv L Lv initial constraints valid initialV constraintsV validV D)
    (ch : AGpChoices S) (chv : AGpChoices T) (b : Bool) (φ : Formula A) :
    engine R L initial constraints valid ch b φ =
      engine Rv Lv initialV constraintsV validV chv b φ := by
  unfold engine
  have hd := coi_deadEndReachable_iff hc
  by_cases hf : needsLeftTotal φ = true ∧ deadEndReachableCode Rv validV initialV constraintsV
  · rw [ite_yes hf, ite_yes ⟨hf.1, hd.2 hf.2⟩]
  · rw [ite_no hf, ite_no (fun h => hf ⟨h.1, hd.1 h.2⟩)]
    cases isAGp φ with
    | some p => exact congrArg (agpVerdict b) (coi_checkAGp_eq hc ch chv p)
    | none => exact coi_checkCTL_eq hc φ

/-- **The same for `F G p` and its conjunctions with CTL.** -/
theorem coi_engineFG_eq
    (hc : CoiSystem π R Rv L Lv initial constraints valid initialV constraintsV validV D)
    (items : List (FGItem A)) :
    engineFG R L initial constraints valid items =
      engineFG Rv Lv initialV constraintsV validV items := by
  unfold engineFG
  have hd := coi_deadEndReachable_iff hc
  by_cases hf : needsLeftTotalItems items = true ∧
      deadEndReachableCode Rv validV initialV constraintsV
  · rw [ite_yes hf, ite_yes ⟨hf.1, hd.2 hf.2⟩]
  · rw [ite_no hf, ite_no (fun h => hf ⟨h.1, hd.1 h.2⟩), evalItems_comap hc.rel hc.labels]
    exact coi_checkStates_eq hc _

end Verdicts

end BddEngine
