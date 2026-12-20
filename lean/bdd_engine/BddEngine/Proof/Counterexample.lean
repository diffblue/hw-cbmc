/-
Module: Proofs — counterexamples

`bdd_enginet::compute_counterexample`, called by `check_AGp` with the number
of states of the shortest path it found, returns a trace that is a
counterexample of exactly that length, provided that

* the SAT unwinding is what `Impl.Counterexample.Unwinds` says (M10), and
* the netlist has the shape `UnwindingFaithful` (M9).

The unwinding asserts the constraints of the netlist and the `always`
assumptions in every timeframe, which are the constraints of the BDD engine
(`regression/ebmc/BDD/assumption_counterexample1`).

The unwinding is satisfiable, so `compute_counterexample` does not throw
"SAT solver says UNSAT!", provided that every state that violates `p` and
satisfies the constraints has a successor for the transition constraints of
the netlist (`hbad`). Without it the engine may abort
(`transition_counterexample1_unsat`, and the KNOWNBUG test
`regression/ebmc/BDD/transition_counterexample1`).
-/

import BddEngine.Impl.Counterexample
import BddEngine.Impl.Netlist
import BddEngine.Proof.Engine

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type} {A : Type}

/-! ### Finite paths and `reachWithin` -/

/-- A state in `reachWithin R T n` starts a finite path of at most `n` steps
that ends in `T`. -/
theorem exists_path_of_reachWithin (R : S → S → Prop) (T : StateSet S) :
    ∀ (n : Nat) (s : S), reachWithin R T n s →
      ∃ (m : Nat) (σ : Nat → S), m ≤ n ∧ σ 0 = s ∧ IsFinitePath R m σ ∧ T (σ m) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    exact ⟨0, fun _ => s, Nat.le_refl _, rfl,
      fun i hi => absurd hi (Nat.not_lt_zero _), hs⟩
  | succ n ih =>
    intro s hs
    rcases hs with hT | ⟨s', hR, hs'⟩
    · exact ⟨0, fun _ => s, Nat.zero_le _, rfl,
        fun i hi => absurd hi (Nat.not_lt_zero _), hT⟩
    · obtain ⟨m, σ, hm, h0, hpath, hT⟩ := ih s' hs'
      refine ⟨m + 1, consPath s σ, by omega, rfl, ?_, hT⟩
      intro i hi
      cases i with
      | zero =>
        show R s (σ 0)
        rw [h0]
        exact hR
      | succ j => exact hpath j (by omega)

/-- The converse: a finite path of `m` steps from `σ 0` to `T`. -/
theorem reachWithin_of_path (R : S → S → Prop) (T : StateSet S) :
    ∀ (m : Nat) (σ : Nat → S), IsFinitePath R m σ → T (σ m) →
      reachWithin R T m (σ 0) := by
  intro m
  induction m with
  | zero => intro σ _ hT; exact hT
  | succ m ih =>
    intro σ hpath hT
    refine Or.inr ⟨σ 1, hpath 0 (Nat.succ_pos m), ?_⟩
    exact ih (shift σ 1) (fun i hi => hpath (i + 1) (by omega)) hT

/-! ### The loop of `check_AGp` finds the shortest counterexample -/

/-- A state in `reachWithin R T n` starts a path of at most `n` steps that
ends in `T`, as a `PathN`. -/
theorem pathN_of_reachWithin (R : S → S → Prop) (T : StateSet S) :
    ∀ (n : Nat) (s : S), reachWithin R T n s →
      ∃ (m : Nat) (t : S), m ≤ n ∧ T t ∧ PathN R m s t := by
  intro n
  induction n with
  | zero => intro s hs; exact ⟨0, s, Nat.le_refl _, hs, PathN.refl s⟩
  | succ n ih =>
    intro s hs
    rcases hs with hT | ⟨s', hR, hs'⟩
    · exact ⟨0, s, Nat.zero_le _, hT, PathN.refl s⟩
    · obtain ⟨m, t, hm, hT, hp⟩ := ih s' hs'
      exact ⟨m + 1, t, by omega, hT, PathN.step hR hp⟩

/-- A `PathN` of `n` steps as a finite path `σ` with `σ 0 = s`, `σ n = t`. -/
theorem finitePath_of_pathN (R : S → S → Prop) :
    ∀ (n : Nat) (s t : S), PathN R n s t →
      ∃ σ : Nat → S, σ 0 = s ∧ IsFinitePath R n σ ∧ σ n = t := by
  intro n
  induction n with
  | zero =>
    intro s t h
    cases h
    exact ⟨fun _ => s, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), rfl⟩
  | succ n ih =>
    intro s t h
    cases h with
    | step hR hp =>
      rename_i s'
      obtain ⟨σ, h0, hpath, hn⟩ := ih s' t hp
      refine ⟨consPath s σ, rfl, ?_, hn⟩
      intro i hi
      cases i with
      | zero =>
        show R s (σ 0)
        rw [h0]
        exact hR
      | succ j => exact hpath j (by omega)

section Loop

variable [Enumerated S] (R : S → S → Prop) (ch : AGpChoices S) (init : StateSet S)

/-- **The number of states is minimal.** If `check_AGp` calls `found(k)`, no
initial state reaches the bad states in fewer than `k - 1` steps, for every
direction oracle, `restrict_care` and pattern of abandoned steps. -/
theorem agpStart_found_min (T : StateSet S) (k : Nat)
    (h : agpStart R ch init T = AGpResult.found k) :
    ∀ i, 1 + i < k → ∀ s, init s → ¬ reachWithin R T i s := by
  intro i hi s hinit hr
  obtain ⟨_, _, hmin⟩ := agpStart_found R init T ch h
  obtain ⟨m, t, hm, hT, hp⟩ := pathN_of_reachWithin R T i s hr
  exact hmin m (by omega) ⟨s, t, hinit, hT, hp⟩

/-- **`check_AGp` yields a path of exactly `k - 1` steps** from an initial
state to the bad states when it calls `found(k)`, so a counterexample has
exactly `k` states, which is the number of timeframes that
`compute_counterexample(property, p, k)` unwinds. -/
theorem agpStart_found_path (T : StateSet S) (k : Nat)
    (h : agpStart R ch init T = AGpResult.found k) :
    1 ≤ k ∧ ∃ σ : Nat → S, init (σ 0) ∧ IsFinitePath R (k - 1) σ ∧ T (σ (k - 1)) := by
  obtain ⟨hk, ⟨s, t, hinit, hT, hp⟩, _⟩ := agpStart_found R init T ch h
  obtain ⟨σ, h0, hpath, hn⟩ := finitePath_of_pathN R (k - 1) s t hp
  exact ⟨hk, σ, by rw [h0]; exact hinit, hpath, by rw [hn]; exact hT⟩

end Loop

/-! ### The SAT unwinding and the paths of `netlistR` -/

section Unwinding

variable (N : NetlistSystem S) (initial netC : List (StateSet S))

/-- Every consecutive pair of an unwinding satisfies `trans`. -/
theorem trans_of_unwinds (hF : UnwindingFaithful N initial) {k : Nat}
    {σ : Nat → S} (h : Unwinds N initial netC k σ) :
    ∀ i, i + 1 < k → N.trans (σ i) (σ (i + 1)) := by
  intro i hi
  obtain ⟨s', ht, heq⟩ := h.2.2 i (by omega)
  exact hF.trans_free _ _ _ ht (heq hi)

/-- **A path of `netlistR` gives a model of the unwinding.**  The path of the
engine lets each state take the transitions of an input variant of itself
(`netlistR`); the unwinding uses that variant as the state, so the inputs it
chooses are those the transition needs.  Only the last state needs more: the
unwinding asserts `transition` there too (`hlast_t`). -/
theorem unwinds_of_netlistR_path (hF : UnwindingFaithful N initial)
    (hC : ∀ s, N.constraint s → StateSet.allOf netC s)
    (m : Nat) (σ : Nat → S) (hpath : IsFinitePath (netlistR N) m σ)
    (hinit : StateSet.allOf initial (σ 0)) (hlast_c : StateSet.allOf netC (σ m))
    (hlast_t : ∃ s', N.trans (σ m) s') :
    ∃ σ' : Nat → S, Unwinds N initial netC (m + 1) σ' ∧ σ' m = σ m := by
  have hch : ∀ i, ∃ s₀, i < m →
      (N.inputEq (σ i) s₀ ∧ N.constraint s₀ ∧ N.trans s₀ (σ (i + 1)) ∧
        N.constraint (σ (i + 1))) := by
    intro i
    by_cases hi : i < m
    · obtain ⟨s₀, h⟩ := hpath i hi
      exact ⟨s₀, fun _ => h⟩
    · exact ⟨σ i, fun h => absurd h hi⟩
  obtain ⟨v, hv⟩ : ∃ v : Nat → S, ∀ i, i < m →
      (N.inputEq (σ i) (v i) ∧ N.constraint (v i) ∧ N.trans (v i) (σ (i + 1)) ∧
        N.constraint (σ (i + 1))) :=
    ⟨fun i => Classical.choose (hch i), fun i => Classical.choose_spec (hch i)⟩
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Nat → S, ∀ i, σ' i = if i < m then v i else σ m :=
    ⟨_, fun _ => rfl⟩
  have hlt : ∀ i, i < m → σ' i = v i := fun i hi => by rw [hσ', ite_yes hi]
  have hm : σ' m = σ m := by rw [hσ', ite_no (Nat.lt_irrefl m)]
  refine ⟨σ', ⟨?_, ?_, ?_⟩, hm⟩
  · rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      rw [hm]
      exact hinit
    · rw [hlt 0 hpos]
      exact hF.init_free _ _ (hv 0 hpos).1 hinit
  · intro t ht
    by_cases h : t < m
    · rw [hlt t h]
      exact hC _ (hv t h).2.1
    · have e : t = m := by omega
      rw [e, hm]
      exact hlast_c
  · intro t ht
    by_cases h : t < m
    · refine ⟨σ (t + 1), ?_, ?_⟩
      · rw [hlt t h]
        exact (hv t h).2.2.1
      · intro _
        by_cases h2 : t + 1 < m
        · rw [hlt _ h2]
          exact (hv (t + 1) h2).1
        · have e : t + 1 = m := by omega
          rw [e, hm]
          exact hF.equiv.refl _
    · have e : t = m := by omega
      obtain ⟨s', hs'⟩ := hlast_t
      refine ⟨s', ?_, ?_⟩
      · rw [e, hm]
        exact hs'
      · intro h3
        omega

end Unwinding

/-! ### `compute_counterexample` after `check_AGp` -/

section Cex

variable [Enumerated S] (N : NetlistSystem S) (L : A → StateSet S)
  (initial netC assumptions : List (StateSet S)) (ch : AGpChoices S) (p : Formula A)

/-- **The trace is a counterexample.**  Every model of the unwinding for the
`k` of `found(k)` in `check_AGp`, in which the property fails, is a
counterexample of exactly `k - 1` steps: the failing timeframe is the
last one. -/
theorem cex_of_unwinding_sound (hF : UnwindingFaithful N initial)
    (hcons : ∀ s, N.constraint s ↔ StateSet.allOf (netC ++ assumptions) s)
    (k : Nat)
    (hloop : agpStart (netlistR N) ch (StateSet.allOf initial)
      (StateSet.allOf ((sat (netlistR N) L p).compl :: (netC ++ assumptions))) =
        AGpResult.found k)
    (σ : Nat → S) (hU : Unwinds N initial (netC ++ assumptions) k σ)
    (hFail : FailsIn (sat (netlistR N) L p) k σ) :
    IsCexAG N N.constraint (StateSet.allOf initial) (sat (netlistR N) L p)
      (k - 1) σ := by
  obtain ⟨t0, ht0, hnp⟩ := hFail
  have hcN : ∀ i, i < k → N.constraint (σ i) := fun i hi =>
    (hcons _).2 (hU.2.1 i hi)
  have hpath : IsFinitePath (netlistR N) t0 σ := fun i hi =>
    ⟨σ i, hF.equiv.refl _, hcN i (by omega), trans_of_unwinds N initial (netC ++ assumptions) hF hU i
      (by omega), hcN (i + 1) (by omega)⟩
  have hT : StateSet.allOf ((sat (netlistR N) L p).compl :: (netC ++ assumptions))
      (σ t0) := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hmem
    · exact hnp
    · exact (hcons _).1 (hcN t0 ht0) q hmem
  have hr := reachWithin_of_path (netlistR N) _ t0 σ hpath hT
  have hmin := agpStart_found_min (netlistR N) ch (StateSet.allOf initial) _ k hloop
  have he : t0 = k - 1 := by
    apply Classical.byContradiction
    intro hne
    exact hmin t0 (by omega) (σ 0) hU.1 hr
  refine ⟨hU.1, fun i hi => hcN i (by omega),
    fun i hi => trans_of_unwinds N initial (netC ++ assumptions) hF hU i (by omega), ?_⟩
  rw [← he]
  exact hnp

/-- **The unwinding is satisfiable** when `check_AGp` calls `found(k)`, if every constrained state that violates `p` has a
successor for `trans` (`hbad`). -/
theorem unwinding_sat_of_refuted (hF : UnwindingFaithful N initial)
    (hcons : ∀ s, N.constraint s ↔ StateSet.allOf (netC ++ assumptions) s)
    (k : Nat)
    (hloop : agpStart (netlistR N) ch (StateSet.allOf initial)
      (StateSet.allOf ((sat (netlistR N) L p).compl :: (netC ++ assumptions))) =
        AGpResult.found k)
    (hbad : ∀ s, StateSet.allOf ((sat (netlistR N) L p).compl :: (netC ++ assumptions)) s →
      ∃ s', N.trans s s') :
    ∃ σ, Unwinds N initial (netC ++ assumptions) k σ ∧
      FailsIn (sat (netlistR N) L p) k σ := by
  obtain ⟨hk, σ, hinit, hpath, hT⟩ := agpStart_found_path (netlistR N) ch
    (StateSet.allOf initial) _ k hloop
  have hTc : StateSet.allOf (netC ++ assumptions) (σ (k - 1)) :=
    fun q hq => hT q (List.mem_cons.2 (Or.inr hq))
  obtain ⟨σ', hU, hm⟩ := unwinds_of_netlistR_path N initial (netC ++ assumptions) hF
    (fun s h => (hcons s).1 h) (k - 1) σ hpath hinit hTc (hbad _ hT)
  have hk' : k - 1 + 1 = k := by omega
  rw [hk'] at hU
  refine ⟨σ', hU, k - 1, by omega, ?_⟩
  rw [hm]
  exact hT _ (List.mem_cons.2 (Or.inl rfl))

omit [Enumerated S] in
/-- What `computeCex` returns is a model of the unwinding in which the
property fails. -/
theorem computeCex_trace_spec (pLit : StateSet S) (k : Nat) {σ : Nat → S}
    (h : computeCex N initial netC pLit k = CexResult.trace σ) :
    Unwinds N initial netC k σ ∧ FailsIn pLit k σ := by
  by_cases hex : ∃ σ, Unwinds N initial netC k σ ∧ FailsIn pLit k σ
  · have e : computeCex N initial netC pLit k =
        CexResult.trace (Classical.choose hex) := by
      simp [computeCex, hex]
    rw [e] at h
    cases h
    exact Classical.choose_spec hex
  · have e : computeCex N initial netC pLit k = CexResult.unsat := by
      simp [computeCex, hex]
    rw [e] at h
    cases h

/-- **Soundness of the counterexample of `check_AGp`.**  If `check_AGp` calls
`found(k)`, and `compute_counterexample` returns a trace, then the
trace is a counterexample of `k - 1` steps. -/
theorem computeCex_sound (hF : UnwindingFaithful N initial)
    (hcons : ∀ s, N.constraint s ↔ StateSet.allOf (netC ++ assumptions) s)
    (k : Nat)
    (hloop : agpStart (netlistR N) ch (StateSet.allOf initial)
      (StateSet.allOf ((sat (netlistR N) L p).compl :: (netC ++ assumptions))) =
        AGpResult.found k)
    (σ : Nat → S)
    (h : computeCex N initial (netC ++ assumptions) (sat (netlistR N) L p) k =
      CexResult.trace σ) :
    IsCexAG N N.constraint (StateSet.allOf initial) (sat (netlistR N) L p) (k - 1) σ := by
  obtain ⟨hU, hFail⟩ := computeCex_trace_spec N initial (netC ++ assumptions) _ k h
  exact cex_of_unwinding_sound N L initial netC assumptions ch p hF hcons k hloop σ hU hFail

/-- **Completeness: `compute_counterexample` finds a trace.**  When `check_AGp`
calls `found(k)` and `hbad` holds, `compute_counterexample` does not
throw: it returns a model of the unwinding. -/
theorem computeCex_trace_of_refuted (hF : UnwindingFaithful N initial)
    (hcons : ∀ s, N.constraint s ↔ StateSet.allOf (netC ++ assumptions) s)
    (k : Nat)
    (hloop : agpStart (netlistR N) ch (StateSet.allOf initial)
      (StateSet.allOf ((sat (netlistR N) L p).compl :: (netC ++ assumptions))) =
        AGpResult.found k)
    (hbad : ∀ s, StateSet.allOf ((sat (netlistR N) L p).compl :: (netC ++ assumptions)) s →
      ∃ s', N.trans s s') :
    ∃ σ, computeCex N initial (netC ++ assumptions) (sat (netlistR N) L p) k =
      CexResult.trace σ := by
  have hex := unwinding_sat_of_refuted N L initial netC assumptions ch p hF hcons k hloop hbad
  refine ⟨Classical.choose hex, ?_⟩
  simp [computeCex, hex]

/-- **`check_AGp` and `compute_counterexample` together.**  If `check_AGp`
refutes the property with `found(k)`, then `compute_counterexample` returns
a trace, and every trace it can return is a counterexample of `k - 1` steps,
on the design, from an initial state: no more than `hbad` (no violating state
is a dead end of the transition constraints) is needed beyond M9 and M10. -/
theorem check_AGp_counterexample (hF : UnwindingFaithful N initial)
    (hcons : ∀ s, N.constraint s ↔ StateSet.allOf (netC ++ assumptions) s)
    (hp : temporalFree p = true) (k : Nat)
    (hloop : checkAGp (netlistR N) L initial (netC ++ assumptions) ch p =
      AGpResult.found k)
    (hbad : ∀ s, StateSet.allOf ((sat (netlistR N) L p).compl :: (netC ++ assumptions)) s →
      ∃ s', N.trans s s') :
    ∃ σ, computeCex N initial (netC ++ assumptions) (sat (netlistR N) L p) k =
        CexResult.trace σ ∧
      IsCexAG N N.constraint (StateSet.allOf initial) (sat (netlistR N) L p)
        (k - 1) σ := by
  rw [checkAGp_eq (netlistR N) L initial (netC ++ assumptions) ch p hp] at hloop
  obtain ⟨σ, hσ⟩ := computeCex_trace_of_refuted N L initial netC assumptions ch p hF hcons k
    hloop hbad
  exact ⟨σ, hσ, computeCex_sound N L initial netC assumptions ch p hF hcons k hloop σ hσ⟩

end Cex

/-! ### Where the guarantee stops -/

/-- `regression/ebmc/BDD/transition_counterexample1.smv`: `x` is true
initially, `next(x) := FALSE`, `TRANS x | next(x)`. The path `x = true`,
`x = false` is a counterexample to `AG x` for `netlistR`, but the unwinding
is unsatisfiable: it asserts `TRANS` in the last timeframe too, where
`x = false` has no successor. -/
def deadEndSystem : NetlistSystem Bool where
  trans := fun s s' => s' = false ∧ (s = true ∨ s' = true)
  constraint := fun _ => True
  init := fun s => s = true
  inputEq := Eq
  inputEq_refl := fun _ => rfl

theorem transition_counterexample1_path :
    IsFinitePath (netlistR deadEndSystem) 1 (fun i => decide (i = 0)) ∧
      (fun i => decide (i = 0)) 0 = true := by
  refine ⟨?_, rfl⟩
  intro i hi
  have : i = 0 := by omega
  subst this
  exact ⟨true, rfl, trivial, ⟨rfl, Or.inl rfl⟩, trivial⟩

theorem transition_counterexample1_unsat :
    ¬ ∃ σ : Nat → Bool,
      Unwinds deadEndSystem [deadEndSystem.init] [] 2 σ ∧
        FailsIn (fun s => s = true) 2 σ := by
  rintro ⟨σ, ⟨_, _, ht⟩, _⟩
  obtain ⟨s0, ⟨hs0, _⟩, heq⟩ := ht 0 (by omega)
  obtain ⟨s1, ⟨hs1, hor⟩, _⟩ := ht 1 (by omega)
  have e : s0 = σ 1 := heq (by omega)
  rcases hor with h | h
  · rw [← e, hs0] at h
    exact absurd h (by decide)
  · rw [hs1] at h
    exact absurd h (by decide)

end BddEngine
