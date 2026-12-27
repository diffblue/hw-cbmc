/-
Module: The verdicts of the interpolation loop

`PROVED` is sound: a run of the engine that ends in `PROVED` implies `Safe`.
`REFUTED` is sound: a satisfiable query from the initial states, or a bad
initial state, is a counterexample, and the trace query finds one of at
most the number of states that the engine reports.
-/

import Interpolation.Impl.Imc

namespace Interpolation

variable (N : Netlist)

/-! ## The `bad` literals -/

/-- The invariant and the transition constraints hold in the timeframes
`1` to `t - 1`. -/
def PrefixOk (s : Nat → N.S) (i : Nat → N.I) (t : Nat) : Prop :=
  ∀ j, 1 ≤ j → j < t → N.con (s j) (i j) ∧ N.tc (s j) (i j)

/-- `prefix` after the iteration `n` is the conjunction of the constraints
of the timeframes `1` to `n`. -/
theorem badLoop_fst (s : Nat → N.S) (i : Nat → N.I) (n : Nat) :
    (badLoop N s i n).1 ↔ PrefixOk N s i (n + 1) := by
  induction n with
  | zero =>
    simp only [badLoop, PrefixOk, true_iff]
    intro j h1 h2
    omega
  | succ n ih =>
    simp only [badLoop]
    rw [ih]
    constructor
    · rintro ⟨⟨hp, hc⟩, ht⟩ j hj1 hj2
      by_cases hj : j = n + 1
      · subst hj
        exact ⟨hc, ht⟩
      · exact hp j hj1 (by omega)
    · intro h
      have hn := h (n + 1) (by omega) (by omega)
      exact ⟨⟨fun j hj1 hj2 => h j hj1 (by omega), hn.1⟩, hn.2⟩

/-- One of the `bad` literals is true iff the property fails in one of the
timeframes `1` to `n`, with the constraints holding up to it. -/
theorem badLoop_snd (s : Nat → N.S) (i : Nat → N.I) (n : Nat) :
    (∃ b ∈ (badLoop N s i n).2, b) ↔
      ∃ t, 1 ≤ t ∧ t ≤ n ∧ PrefixOk N s i t ∧ N.con (s t) (i t) ∧
        ¬ N.prop (s t) (i t) := by
  induction n with
  | zero =>
    simp only [badLoop, List.not_mem_nil, false_and, exists_false, false_iff]
    rintro ⟨t, h1, h2, -⟩
    omega
  | succ n ih =>
    simp only [badLoop, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨b, hb | rfl, hbt⟩
      · obtain ⟨t, h1, h2, h3, h4, h5⟩ := ih.1 ⟨b, hb, hbt⟩
        exact ⟨t, h1, by omega, h3, h4, h5⟩
      · obtain ⟨⟨hp, hc⟩, hn⟩ := hbt
        exact ⟨n + 1, by omega, Nat.le_refl _, (badLoop_fst N s i n).1 hp, hc, hn⟩
    · rintro ⟨t, h1, h2, h3, h4, h5⟩
      by_cases ht : t = n + 1
      · subst ht
        exact ⟨_, Or.inr rfl, ⟨(badLoop_fst N s i n).2 h3, h4⟩, h5⟩
      · obtain ⟨b, hb, hbt⟩ := ih.2 ⟨t, h1, by omega, h3, h4, h5⟩
        exact ⟨b, Or.inl hb, hbt⟩

/-! ## `PROVED` -/

/-- The states of a run from an initial state that satisfies the constraints
are in `Reach reach`, for the `reach` and `J` of a run that ends in
`PROVED`. -/
theorem reach_of_run (P : ProvedRun N) (s : Nat → N.S) (i : Nat → N.I) :
    ∀ n, Run N s i 0 n → N.init (s 0) (i 0) →
      (∀ t, t < n → N.con (s t) (i t) ∧ N.tc (s t) (i t)) →
      Reach N P.reach (s n) (i n) := by
  intro n
  induction n with
  | zero => intro _ hinit _; exact Or.inl hinit
  | succ n ih =>
    intro hrun hinit hcon
    have hr := ih (fun t h1 h2 => hrun t h1 (by omega)) hinit
      (fun t ht => hcon t (by omega))
    have hJ : P.J (s (n + 1)) := by
      have := P.answer.img (fun t => s (n + t)) (fun t => i (n + t))
        ⟨hr, (hcon n (by omega)).1, (hcon n (by omega)).2,
          hrun n (Nat.zero_le _) (by omega)⟩
      simpa using this
    exact P.contained _ _ hJ

/-- Every interpolant that the inner loop collects answers some query. -/
theorem iterates_answer {k : Nat} {reach : List (N.S → Prop)} (h : Iterates N k reach) :
    ∀ J ∈ reach, ∃ r, ItpAnswer N r k J := by
  induction h with
  | nil => intro J hJ; cases hJ
  | snoc _ hans ih =>
    intro J hJ
    rcases List.mem_append.1 hJ with hJ | hJ
    · exact ih J hJ
    · rw [List.mem_singleton.1 hJ]
      exact ⟨_, hans⟩

/-- A run of the netlist from `x`, with the input `u` in every timeframe:
timeframe `1` is `x`.  The next-state functions are total, so a solution of
B can start in any state. -/
def extend (x : N.S) (u : N.I) : Nat → N.S
  | 0 => x
  | 1 => x
  | t + 2 => N.next (extend x u (t + 1)) u

/-- A state that satisfies the invariant constraints and violates the
property starts a solution of B, for any bound `k ≥ 1`. -/
theorem queryB_of_bad {k : Nat} (hk : 1 ≤ k) (x : N.S) (u : N.I)
    (hc : N.con x u) (hp : ¬ N.prop x u) :
    QueryB N k (extend N x u) (fun _ => u) := by
  refine ⟨fun t h1 _ => ?_, (badLoop_snd N _ _ k).2 ⟨1, Nat.le_refl _, hk, ?_, hc, hp⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    rfl
  · intro j h1 h2
    omega

/-- **`PROVED` is sound.**  A run of the engine that ends in `PROVED`: the
initial state is not bad, the interpolants of the inner loop for a bound
`k ≥ 1` answer their queries, and the last one is contained in the states
before it. -/
theorem safe_of_proved (P : ProvedRun N) : Safe N := by
  intro n ⟨s, i, hrun, hinit, hcon, htc, hbad⟩
  have hr := reach_of_run N P s i n hrun hinit
    (fun t ht => ⟨hcon t (by omega), htc t ht⟩)
  rcases hr with hI | ⟨J, hJ, hJs⟩
  · exact hbad (P.initial _ _ hI (hcon n (Nat.le_refl _)))
  · obtain ⟨_, hans⟩ := iterates_answer N P.iterates J hJ
    exact hans.excl _ _ (queryB_of_bad N P.pos (s n) (i n) (hcon n (Nat.le_refl _)) hbad) hJs

/-! ## `REFUTED` -/

/-- `initial_state_is_bad` returned true: a counterexample with one
state. -/
theorem counterexample_of_initial_bad {x : N.S} {u : N.I}
    (hinit : N.init x u) (hc : N.con x u) (hp : ¬ N.prop x u) : Counterexample N 0 :=
  ⟨fun _ => x, fun _ => u, fun _ _ h => by omega, hinit,
    fun _ _ => hc, fun _ h => by omega, hp⟩

/-- A satisfiable query from the initial states (`reach.empty()`) is a
counterexample with at most `k + 1` states. -/
theorem counterexample_of_querySat {k : Nat} (h : QuerySat N [] k) :
    ∃ t, 1 ≤ t ∧ t ≤ k ∧ Counterexample N t := by
  obtain ⟨s, i, ⟨hreach, hc0, htc0, hs1⟩, hrun, hbad⟩ := h
  have hinit : N.init (s 0) (i 0) := by
    rcases hreach with h | ⟨_, h, _⟩
    · exact h
    · cases h
  obtain ⟨t, h1, h2, hpre, hct, hpt⟩ := (badLoop_snd N s i k).1 hbad
  refine ⟨t, h1, h2, s, i, fun t' _ ht' => ?_, hinit, fun t' ht' => ?_, fun t' ht' => ?_, hpt⟩
  · by_cases h0 : t' = 0
    · subst h0; exact hs1
    · exact hrun t' (by omega) (by omega)
  · by_cases h0 : t' = 0
    · subst h0; exact hc0
    · by_cases ht : t' = t
      · subst ht; exact hct
      · exact (hpre t' (by omega) (by omega)).1
  · by_cases h0 : t' = 0
    · subst h0; exact htc0
    · exact (hpre t' (by omega) (by omega)).2

/-- The trace query with `n ≥ 1` timeframes is satisfiable iff there is a
counterexample with `n` states. -/
theorem traceQuery_iff {n : Nat} (hn : 1 ≤ n) :
    (∃ s i, TraceQuery N n s i) ↔ Counterexample N (n - 1) := by
  constructor
  · rintro ⟨s, i, hrun, hinit, hcon, htc, hp⟩
    exact ⟨s, i, hrun, hinit, fun t ht => hcon t (by omega),
      fun t ht => htc t (by omega), hp⟩
  · rintro ⟨s, i, hrun, hinit, hcon, htc, hp⟩
    exact ⟨s, i, hrun, hinit, fun t ht => hcon t (by omega),
      fun t ht => htc t (by omega), hp⟩

/-- **`REFUTED` comes with a trace.**  After a satisfiable query from the
initial states with bound `k`, the engine calls
`imct::counterexample(k + 1)`, which tries `n = 1, …, k + 1` timeframes:
one of these trace queries is satisfiable. -/
theorem trace_of_querySat {k : Nat} (h : QuerySat N [] k) :
    ∃ n, 1 ≤ n ∧ n ≤ k + 1 ∧ ∃ s i, TraceQuery N n s i := by
  obtain ⟨t, h1, h2, hcex⟩ := counterexample_of_querySat N h
  exact ⟨t + 1, by omega, by omega, (traceQuery_iff N (n := t + 1) (by omega)).2 hcex⟩

end Interpolation
