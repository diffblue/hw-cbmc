/-
Module: Proofs — counterexamples

`bdd_enginet::compute_counterexample`, called by `check_AGp` with the number
of iterations, returns a trace that is a counterexample of exactly the length
the loop found, provided that

* the SAT unwinding is what `Impl.Counterexample.Unwinds` says (M10),
* the netlist has the shape `UnwindingFaithful` (M9), and
* the `always` assumptions are implied by the constraints of the netlist
  (`hA`). (Without it the trace violates the assumptions, which
  `unwinding_ignores_assumptions` shows at the level of the model and
  `regression/ebmc/BDD/assumption_counterexample1` for the C++.)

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

theorem allOf_append (l₁ l₂ : List (StateSet S)) (s : S) :
    StateSet.allOf (l₁ ++ l₂) s ↔ StateSet.allOf l₁ s ∧ StateSet.allOf l₂ s := by
  constructor
  · intro h
    exact ⟨fun p hp => h p (List.mem_append.2 (Or.inl hp)),
      fun p hp => h p (List.mem_append.2 (Or.inr hp))⟩
  · intro ⟨h₁, h₂⟩ p hp
    rcases List.mem_append.1 hp with h | h
    · exact h₁ p h
    · exact h₂ p h

/-! ### The loop of `check_AGp` finds the shortest counterexample -/

section Loop

variable [Enumerated S] (R : S → S → Prop) (init : StateSet S)

/-- **`iteration` is minimal.** If the loop exits at `iteration == k`, no
initial state reaches the target set in fewer than `k - 1` steps. -/
theorem agpLoop_refuted_min :
    ∀ (iteration : Nat) (states : StateSet S) (k : Nat),
      agpLoop R init iteration states = AGpResult.refutedAt k →
        ∀ i, iteration + 1 + i < k → ∀ s, init s → ¬ reachWithin R states i s := by
  refine agpLoop.induct R init
    (motive := fun iteration states =>
      ∀ k, agpLoop R init iteration states = AGpResult.refutedAt k →
        ∀ i, iteration + 1 + i < k → ∀ s, init s → ¬ reachWithin R states i s)
    ?_ ?_ ?_
  · intro iteration states hreach hfix k heq
    rw [agpLoop_saturated R init hreach hfix] at heq
    exact absurd heq (by simp)
  · intro iteration states hreach hfix ih k heq i hi s hinit hr
    rw [agpLoop_next R init hreach hfix] at heq
    cases i with
    | zero => exact (StateSet.eq_empty_iff.1 hreach s) ⟨hr, hinit⟩
    | succ j =>
      have := ih k heq j (by omega) s hinit
      rw [reachWithin_tauEF] at this
      exact this hr
  · intro iteration states hreach k heq i hi
    rw [agpLoop_refuted R init hreach] at heq
    have hk : k = iteration + 1 := by
      cases heq
      rfl
    exact absurd hi (by omega)

/-- **The loop yields a path of exactly `k - 1` steps** from an initial state
to the target set, so a counterexample has exactly `k` states, which is the
number of timeframes that `compute_counterexample(property, iteration)`
unwinds. -/
theorem agpLoop_refuted_path (T : StateSet S) (k : Nat)
    (h : agpLoop R init 0 T = AGpResult.refutedAt k) :
    1 ≤ k ∧ ∃ σ : Nat → S, init (σ 0) ∧ IsFinitePath R (k - 1) σ ∧ T (σ (k - 1)) := by
  obtain ⟨hk, s, hinit, hw⟩ := agpLoop_refuted_sound R init 0 T k h
  have hmin := agpLoop_refuted_min R init 0 T k h
  obtain ⟨m, σ, hm, h0, hpath, hT⟩ := exists_path_of_reachWithin R T _ s hw
  have hr := reachWithin_of_path R T m σ hpath hT
  rw [h0] at hr
  have hmk : m = k - 1 := by
    apply Classical.byContradiction
    intro hne
    exact hmin m (by omega) s hinit hr
  subst hmk
  exact ⟨by omega, σ, by rw [h0]; exact hinit, hpath, hT⟩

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
  (initial netC assumptions : List (StateSet S)) (p : Formula A)

omit [Enumerated S] in
/-- The constraints of the BDD engine are those of the netlist followed by
the `always` assumptions (`build_BDDs`). -/
theorem constraint_netC (hcons : ∀ s, N.constraint s ↔ StateSet.allOf (netC ++ assumptions) s)
    (s : S) (h : N.constraint s) : StateSet.allOf netC s :=
  ((allOf_append _ _ s).1 ((hcons s).1 h)).1

/-- **The trace is a counterexample.**  Every model of the unwinding for the
`iteration` that `check_AGp` found, in which the property fails, is a
counterexample of exactly `iteration - 1` steps: the failing timeframe is the
last one. -/
theorem cex_of_unwinding_sound (hF : UnwindingFaithful N initial)
    (hcons : ∀ s, N.constraint s ↔ StateSet.allOf (netC ++ assumptions) s)
    (hA : ∀ s, StateSet.allOf netC s → StateSet.allOf assumptions s)
    (k : Nat)
    (hloop : agpLoop (netlistR N) (StateSet.allOf initial) 0
      (StateSet.allOf ((sat (netlistR N) L p).compl :: (netC ++ assumptions))) =
        AGpResult.refutedAt k)
    (σ : Nat → S) (hU : Unwinds N initial netC k σ)
    (hFail : FailsIn (sat (netlistR N) L p) k σ) :
    IsCexAG N N.constraint (StateSet.allOf initial) (sat (netlistR N) L p)
      (k - 1) σ := by
  obtain ⟨t0, ht0, hnp⟩ := hFail
  have hcN : ∀ i, i < k → N.constraint (σ i) := fun i hi =>
    (hcons _).2 ((allOf_append _ _ _).2 ⟨hU.2.1 i hi, hA _ (hU.2.1 i hi)⟩)
  have hpath : IsFinitePath (netlistR N) t0 σ := fun i hi =>
    ⟨σ i, hF.equiv.refl _, hcN i (by omega), trans_of_unwinds N initial netC hF hU i
      (by omega), hcN (i + 1) (by omega)⟩
  have hT : StateSet.allOf ((sat (netlistR N) L p).compl :: (netC ++ assumptions))
      (σ t0) := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hmem
    · exact hnp
    · exact (hcons _).1 (hcN t0 ht0) q hmem
  have hr := reachWithin_of_path (netlistR N) _ t0 σ hpath hT
  have hmin := agpLoop_refuted_min (netlistR N) (StateSet.allOf initial) 0 _ k hloop
  have he : t0 = k - 1 := by
    apply Classical.byContradiction
    intro hne
    exact hmin t0 (by omega) (σ 0) hU.1 hr
  refine ⟨hU.1, fun i hi => hcN i (by omega),
    fun i hi => trans_of_unwinds N initial netC hF hU i (by omega), ?_⟩
  rw [← he]
  exact hnp

/-- **The unwinding is satisfiable** when the loop of `check_AGp` refutes at
`iteration == k`, if every constrained state that violates `p` has a
successor for `trans` (`hbad`). -/
theorem unwinding_sat_of_refuted (hF : UnwindingFaithful N initial)
    (hcons : ∀ s, N.constraint s ↔ StateSet.allOf (netC ++ assumptions) s)
    (k : Nat)
    (hloop : agpLoop (netlistR N) (StateSet.allOf initial) 0
      (StateSet.allOf ((sat (netlistR N) L p).compl :: (netC ++ assumptions))) =
        AGpResult.refutedAt k)
    (hbad : ∀ s, StateSet.allOf ((sat (netlistR N) L p).compl :: (netC ++ assumptions)) s →
      ∃ s', N.trans s s') :
    ∃ σ, Unwinds N initial netC k σ ∧ FailsIn (sat (netlistR N) L p) k σ := by
  obtain ⟨hk, σ, hinit, hpath, hT⟩ := agpLoop_refuted_path (netlistR N)
    (StateSet.allOf initial) _ k hloop
  have hTc : StateSet.allOf netC (σ (k - 1)) :=
    fun q hq => hT q (List.mem_cons.2 (Or.inr (List.mem_append.2 (Or.inl hq))))
  obtain ⟨σ', hU, hm⟩ := unwinds_of_netlistR_path N initial netC hF
    (constraint_netC N netC assumptions hcons) (k - 1) σ hpath hinit hTc (hbad _ hT)
  have hk' : k - 1 + 1 = k := by omega
  rw [hk'] at hU
  refine ⟨σ', hU, k - 1, by omega, ?_⟩
  rw [hm]
  exact hT _ (List.mem_cons.2 (Or.inl rfl))

omit [Enumerated S] in
/-- What `computeCex` returns is a model of the unwinding in which the
property fails. -/
theorem computeCex_trace_spec (pLit : StateSet S) (k : Nat) {σ : Nat → S}
    (h : computeCex N initial netC pLit true k = CexResult.trace σ) :
    Unwinds N initial netC k σ ∧ FailsIn pLit k σ := by
  by_cases hex : ∃ σ, Unwinds N initial netC k σ ∧ FailsIn pLit k σ
  · have e : computeCex N initial netC pLit true k =
        CexResult.trace (Classical.choose hex) := by
      simp [computeCex, hex]
    rw [e] at h
    cases h
    exact Classical.choose_spec hex
  · have e : computeCex N initial netC pLit true k = CexResult.unsat := by
      simp [computeCex, hex]
    rw [e] at h
    cases h

/-- **Soundness of the counterexample of `check_AGp`.**  If the loop refutes
at `iteration == k`, and `compute_counterexample` returns a trace, then the
trace is a counterexample of `k - 1` steps. -/
theorem computeCex_sound (hF : UnwindingFaithful N initial)
    (hcons : ∀ s, N.constraint s ↔ StateSet.allOf (netC ++ assumptions) s)
    (hA : ∀ s, StateSet.allOf netC s → StateSet.allOf assumptions s)
    (k : Nat)
    (hloop : agpLoop (netlistR N) (StateSet.allOf initial) 0
      (StateSet.allOf ((sat (netlistR N) L p).compl :: (netC ++ assumptions))) =
        AGpResult.refutedAt k)
    (σ : Nat → S)
    (h : computeCex N initial netC (sat (netlistR N) L p) true k = CexResult.trace σ) :
    IsCexAG N N.constraint (StateSet.allOf initial) (sat (netlistR N) L p) (k - 1) σ := by
  obtain ⟨hU, hFail⟩ := computeCex_trace_spec N initial netC _ k h
  exact cex_of_unwinding_sound N L initial netC assumptions p hF hcons hA k hloop σ hU hFail

/-- **Completeness: `compute_counterexample` finds a trace.**  When the loop
refutes at `iteration == k` and `hbad` holds, `compute_counterexample` does not
throw: it returns a model of the unwinding. -/
theorem computeCex_trace_of_refuted (hF : UnwindingFaithful N initial)
    (hcons : ∀ s, N.constraint s ↔ StateSet.allOf (netC ++ assumptions) s)
    (k : Nat)
    (hloop : agpLoop (netlistR N) (StateSet.allOf initial) 0
      (StateSet.allOf ((sat (netlistR N) L p).compl :: (netC ++ assumptions))) =
        AGpResult.refutedAt k)
    (hbad : ∀ s, StateSet.allOf ((sat (netlistR N) L p).compl :: (netC ++ assumptions)) s →
      ∃ s', N.trans s s') :
    ∃ σ, computeCex N initial netC (sat (netlistR N) L p) true k = CexResult.trace σ := by
  have hex := unwinding_sat_of_refuted N L initial netC assumptions p hF hcons k hloop hbad
  refine ⟨Classical.choose hex, ?_⟩
  simp [computeCex, hex]

/-- **`check_AGp` and `compute_counterexample` together.**  If `check_AGp`
refutes the property at `iteration == k`, then `compute_counterexample` returns
a trace, and every trace it can return is a counterexample of `k - 1` steps,
on the design, from an initial state: no more than `hbad` (no violating state
is a dead end of the transition constraints) and `hA` (the assumptions are
implied by the constraints of the netlist) are needed beyond M9 and M10. -/
theorem check_AGp_counterexample (hF : UnwindingFaithful N initial)
    (hcons : ∀ s, N.constraint s ↔ StateSet.allOf (netC ++ assumptions) s)
    (hA : ∀ s, StateSet.allOf netC s → StateSet.allOf assumptions s)
    (hp : temporalFree p = true) (k : Nat)
    (hloop : checkAGp (netlistR N) L initial (netC ++ assumptions) p =
      AGpResult.refutedAt k)
    (hbad : ∀ s, StateSet.allOf ((sat (netlistR N) L p).compl :: (netC ++ assumptions)) s →
      ∃ s', N.trans s s') :
    ∃ σ, computeCex N initial netC (sat (netlistR N) L p) true k = CexResult.trace σ ∧
      IsCexAG N N.constraint (StateSet.allOf initial) (sat (netlistR N) L p)
        (k - 1) σ := by
  rw [checkAGp_eq (netlistR N) L initial (netC ++ assumptions) p hp] at hloop
  obtain ⟨σ, hσ⟩ := computeCex_trace_of_refuted N L initial netC assumptions p hF hcons k
    hloop hbad
  exact ⟨σ, hσ, computeCex_sound N L initial netC assumptions p hF hcons hA k hloop σ hσ⟩

end Cex

/-! ### Where the guarantee stops -/

/-- The model of the unwinding does not know the `always` assumptions: they
are part of the BDD engine's constraints, but not of `netlist.constraints`. A
model of the unwinding can violate an assumption (`hA` rules this out).
This is `regression/ebmc/BDD/assumption_counterexample1`. -/
theorem unwinding_ignores_assumptions :
    ∃ (N : NetlistSystem Bool) (σ : Nat → Bool),
      Unwinds N [] [] 1 σ ∧ ¬ StateSet.allOf [N.constraint] (σ 0) := by
  refine ⟨⟨fun _ _ => True, fun s => s = true, fun _ => True, Eq, fun _ => rfl⟩,
    fun _ => false, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    cases hp
  · intro t _ p hp
    cases hp
  · intro t _
    exact ⟨false, trivial, fun h => absurd h (by omega)⟩
  · intro h
    exact absurd (h _ (List.mem_singleton.2 rfl)) (by decide)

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
