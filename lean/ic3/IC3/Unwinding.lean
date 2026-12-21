/-
Module: The counterexample trace of the engine

Author: generated for diffblue/hw-cbmc, src/ic3/ic3_engine.cpp

`ic3_solvert::solve` reports `REFUTED` with the number of states of its
counterexample, but no states: its proof obligations are cubes.  When a
trace is to be shown, `compute_counterexample` in `ic3_engine.cpp` obtains
one from a SAT query on the netlist unwound for that number of timeframes:

    const bmc_mapt bmc_map{prop_netlist, number_of_states, solver};
    ::unwind(prop_netlist, bmc_map, message, solver);
    ...
    // the property fails in the last timeframe
    solver.l_set_to(prop_bv.back(), false);

`::unwind` asserts the initial-state constraint in timeframe 0, the
invariant and the transition constraints in every timeframe, the last one
included, and joins the latches of consecutive timeframes by the
next-state functions.  That is `Unwinding`, and with the property failing
in the last timeframe `ExactQuery`.

* `exactQuery_of_run` — the query is satisfiable when the solver has
  reached its `REFUTED` exit, with the length that it reports, `depth + 1`.
  This needs `Denotes`, i.e., assumption 2 of `README.md`, and
  `InitInputFree`: the initial-state constraint does not restrict the
  inputs of timeframe 0 beyond the constraints.  That is the part of
  assumption 2 that fails for `--reset`.  `exactQuery_of_bad_initial_state`
  is the same for the `initial_state_is_bad()` exit.
* `exactQuery_of_anyFrameQuery` — the second query of `check_property`,
  issued when the first one is unsatisfiable, asks for the property to fail
  in *some* timeframe of a longer unwinding:

      // the property fails in some timeframe
      solver.lcnf(failed);

  and `compute_counterexample` cuts the trace after the first state in which
  the property fails.  The cut trace is an answer of `ExactQuery` for its
  own length.
* `counterexample_of_exactQuery` — the converse of the first item: under
  the converse of `InitInputFree`, an answer of the query is a
  `Counterexample` of `ts`.  For the design, the trace is a counterexample
  by construction of the unwinding, which this module does not model.
* Section `Sanity`: `regression/ebmc/ic3/reset_trace1` in miniature.  The
  solver's counterexample with one state exists in `ts`, but the
  initial-state constraint fixes the input that the property is about, so
  `ExactQuery` has no answer of length 1, and `AnyFrameQuery` has one of
  length 2.  `InitInputFree` carries weight.

So the fallback search of `check_property` and the `FAILURE` of
`ic3_engine` ("IC3 counterexample cannot be reproduced") are reached only
when assumption 1 or assumption 2 of `README.md` fails; neither changes a
step of `Algorithm.lean`.

Not modelled: the unwinding itself (`bmc_mapt`, `::unwind`), the SAT solver
of the trace query, and `compute_trans_trace`.  They are those of bounded
model checking.
-/

import IC3.Algorithm
import IC3.Lift

namespace IC3

variable {S I : Type}

/-! ## The unwinding -/

/-- The values that the trace query assigns, `st t` and `inp t` being the
latches and the inputs of timeframe `t`, satisfy the unwinding of the
netlist for `k` timeframes with the initial-state constraint `init`.

`init` takes the inputs of timeframe 0 as well: `netlist.initial` is a list
of literals over the variables of timeframe 0, and `--reset` puts an input
in it. -/
structure Unwinding (n : Netlist S I) (init : S → I → Prop) (k : Nat)
    (st : Nat → S) (inp : Nat → I) : Prop where
  /-- `netlist.initial`, in timeframe 0. -/
  init : init (st 0) (inp 0)
  /-- `netlist.constraints` and `netlist.transition`, in every timeframe. -/
  con : ∀ t, t < k → n.con (st t) (inp t)
  /-- `unwind_latches`: the latches of timeframe `t + 1` are the next
  state of timeframe `t`. -/
  step : ∀ t, t + 1 < k → st (t + 1) = n.step (st t) (inp t)

/-- The first trace query, for `k = number_of_states` timeframes: the
property fails in the last timeframe. `PRECONDITION(number_of_states >= 1)`
is `0 < k`. -/
def ExactQuery (n : Netlist S I) (init : S → I → Prop) (k : Nat)
    (st : Nat → S) (inp : Nat → I) : Prop :=
  0 < k ∧ Unwinding n init k st inp ∧ n.viol (st (k - 1)) (inp (k - 1))

/-- The second trace query, with `any_frame` set: the property fails in some
timeframe. -/
def AnyFrameQuery (n : Netlist S I) (init : S → I → Prop) (k : Nat)
    (st : Nat → S) (inp : Nat → I) : Prop :=
  Unwinding n init k st inp ∧ ∃ t, t < k ∧ n.viol (st t) (inp t)

/-- The initial-state constraint of the netlist does not restrict the inputs
beyond the constraints: an initial state of `ts`, with any input that
satisfies the constraints, satisfies it.

This is what `TS.init`, a predicate over the latches, takes for granted
(see `TS`).  It fails when the constraint mentions an input, which `--reset`
makes it do. -/
def InitInputFree (ts : TS S) (n : Netlist S I) (init : S → I → Prop) : Prop :=
  ∀ s i, ts.init s → n.con s i → init s i

/-- The converse: the initial-state constraint describes initial states of
`ts`. -/
def InitSound (ts : TS S) (n : Netlist S I) (init : S → I → Prop) : Prop :=
  ∀ s i, init s i → n.con s i → ts.init s

/-! ## From a counterexample of `ts` to an answer of the query -/

/-- The sequence `a, f 0, f 1, …`. -/
def prepend {α : Type} (a : α) (f : Nat → α) : Nat → α
  | 0 => a
  | j + 1 => f j

@[simp] theorem prepend_zero {α : Type} (a : α) (f : Nat → α) :
    prepend a f 0 = a := rfl

@[simp] theorem prepend_succ {α : Type} (a : α) (f : Nat → α) (j : Nat) :
    prepend a f (j + 1) = f j := rfl

/-- A trace has at least one state. -/
theorem Trace.length_pos {ts : TS S} {s t : S} {l : List S}
    (h : Trace ts s l t) : 0 < l.length := by
  cases h <;> simp

/-- A path to a bad state, as values of the timeframes: the latches, and
inputs under which every timeframe satisfies the constraints, the latches
follow the next-state functions, and the property fails in the last
timeframe. -/
theorem unwinding_of_trace {ts : TS S} {n : Netlist S I} (hn : Denotes ts n)
    {s t : S} {l : List S} (htrace : Trace ts s l t) :
    ts.bad t →
    ∃ (st : Nat → S) (inp : Nat → I), st 0 = s ∧
      (∀ j, j < l.length → n.con (st j) (inp j)) ∧
      (∀ j, j + 1 < l.length → st (j + 1) = n.step (st j) (inp j)) ∧
      n.viol (st (l.length - 1)) (inp (l.length - 1)) := by
  induction htrace with
  | single s =>
    intro hbad
    obtain ⟨i, hcon, hviol⟩ := (hn.bad _).1 hbad
    refine ⟨fun _ => s, fun _ => i, rfl, fun _ _ => hcon, ?_, hviol⟩
    intro j hj
    simp at hj
  | @cons s s' t l step rest ih =>
    intro hbad
    obtain ⟨st, inp, h0, hcon, hstep, hviol⟩ := ih hbad
    obtain ⟨i, hc, hs'⟩ := (hn.next _ _).1 step
    obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 :=
      ⟨l.length - 1, by have := rest.length_pos; omega⟩
    refine ⟨prepend s st, prepend i inp, rfl, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact hc
      | succ j => exact hcon j (by simp at hj; omega)
    · intro j hj
      cases j with
      | zero => simp [h0, hs']
      | succ j => exact hstep j (by simp at hj; omega)
    · simp only [List.length_cons, hm] at hviol ⊢
      simpa using hviol

/-- **A counterexample of `ts` is an answer of the trace query** of the same
length. -/
theorem exactQuery_of_counterexample {ts : TS S} {n : Netlist S I}
    {init : S → I → Prop} (hn : Denotes ts n) (hinit : InitInputFree ts n init)
    {k : Nat} (h : Counterexample ts k) :
    ∃ (st : Nat → S) (inp : Nat → I), ExactQuery n init k st inp := by
  obtain ⟨s, t, l, hs, hbad, htrace, hlen⟩ := h
  obtain ⟨st, inp, h0, hcon, hstep, hviol⟩ := unwinding_of_trace hn htrace hbad
  have hpos := htrace.length_pos
  subst hlen
  refine ⟨st, inp, hpos, ⟨?_, hcon, hstep⟩, hviol⟩
  have hc0 := hcon 0 hpos
  rw [h0] at hc0 ⊢
  exact hinit s (inp 0) hs hc0

/-- **The trace query is satisfiable at the `REFUTED` exit of
`block_frame`**, for the length that the solver reports, `depth + 1`, when
`ts` is what the netlist denotes and the initial-state constraint does not
restrict the inputs.

The premises of the exit are those of `counterexample_of_run`:
`init_intersects(cube)` for a queued obligation of a run. -/
theorem exactQuery_of_run {ts : TS S} {n : Netlist S I} {init : S → I → Prop}
    (hn : Denotes ts n) (hinit : InitInputFree ts n init)
    {c : Config S} (hrun : Steps ts (Config.start S) c)
    {o : Obligation S} (ho : o ∈ c.queue) {s : S} (hs : o.cube s)
    (hs0 : ts.init s) :
    ∃ (st : Nat → S) (inp : Nat → I), ExactQuery n init (o.depth + 1) st inp :=
  exactQuery_of_counterexample hn hinit (counterexample_of_run hrun ho hs hs0)

/-- The same for the `initial_state_is_bad()` exit of `solve`, which reports
one state. -/
theorem exactQuery_of_bad_initial_state {ts : TS S} {n : Netlist S I}
    {init : S → I → Prop} (hn : Denotes ts n) (hinit : InitInputFree ts n init)
    {s : S} (hs : ts.init s) (hbad : ts.bad s) :
    ∃ (st : Nat → S) (inp : Nat → I), ExactQuery n init 1 st inp :=
  exactQuery_of_counterexample hn hinit (counterexample_of_bad_initial_state hs hbad)

/-! ## The fallback query, and the trace it gives -/

/-- A prefix of an unwinding is an unwinding. -/
theorem Unwinding.prefix {n : Netlist S I} {init : S → I → Prop} {k k' : Nat}
    {st : Nat → S} {inp : Nat → I} (h : Unwinding n init k st inp)
    (hk : k' ≤ k) : Unwinding n init k' st inp :=
  ⟨h.init, fun t ht => h.con t (by omega), fun t ht => h.step t (by omega)⟩

/-- The least witness of a predicate on `Nat`. -/
private theorem exists_least {p : Nat → Prop} :
    ∀ t, p t → ∃ t₀, t₀ ≤ t ∧ p t₀ ∧ ∀ t', t' < t₀ → ¬ p t' := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro ht
    by_cases hmin : ∀ t', t' < t → ¬ p t'
    · exact ⟨t, Nat.le_refl t, ht, hmin⟩
    · have : ∃ t', t' < t ∧ p t' := by
        apply Classical.byContradiction
        intro hne
        exact hmin fun t' hlt hp => hne ⟨t', hlt, hp⟩
      obtain ⟨t', hlt, hp⟩ := this
      obtain ⟨t₀, hle, hp₀, hmin₀⟩ := ih t' hlt hp
      exact ⟨t₀, by omega, hp₀, hmin₀⟩

/-- **The fallback trace, cut after the first failure, is an answer of the
exact query for its own length**, and the property holds in every state
before the last. -/
theorem exactQuery_of_anyFrameQuery {n : Netlist S I} {init : S → I → Prop}
    {k : Nat} {st : Nat → S} {inp : Nat → I} (h : AnyFrameQuery n init k st inp) :
    ∃ t, t < k ∧ ExactQuery n init (t + 1) st inp ∧
      ∀ t', t' < t → ¬ n.viol (st t') (inp t') := by
  obtain ⟨hunw, t, ht, hviol⟩ := h
  obtain ⟨t₀, hle, hviol₀, hmin⟩ :=
    exists_least (p := fun t => n.viol (st t) (inp t)) t hviol
  exact ⟨t₀, by omega, ⟨by omega, hunw.prefix (by omega), by simpa using hviol₀⟩, hmin⟩

/-! ## From an answer of the query to a counterexample of `ts` -/

/-- **An answer of the trace query is a counterexample of `ts`** of its
length, when the initial-state constraint describes initial states of
`ts`. -/
theorem counterexample_of_exactQuery {ts : TS S} {n : Netlist S I}
    {init : S → I → Prop} (hn : Denotes ts n) (hinit : InitSound ts n init)
    {k : Nat} {st : Nat → S} {inp : Nat → I} (h : ExactQuery n init k st inp) :
    Counterexample ts k := by
  obtain ⟨hpos, hunw, hviol⟩ := h
  -- the trace from timeframe `j` to the last one
  have key : ∀ d j, j + d + 1 = k →
      ∃ l, Trace ts (st j) l (st (k - 1)) ∧ l.length = d + 1 := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have : j = k - 1 := by omega
      subst this
      exact ⟨[st (k - 1)], Trace.single _, rfl⟩
    | succ d ih =>
      intro j hj
      obtain ⟨l, htr, hlen⟩ := ih (j + 1) (by omega)
      have hnext : ts.next (st j) (st (j + 1)) :=
        (hn.next _ _).2 ⟨inp j, hunw.con j (by omega), hunw.step j (by omega)⟩
      exact ⟨st j :: l, Trace.cons hnext htr, by simp [hlen]⟩
  obtain ⟨l, htr, hlen⟩ := key (k - 1) 0 (by omega)
  refine ⟨st 0, st (k - 1), l, ?_, ?_, htr, by omega⟩
  · exact hinit _ _ hunw.init (hunw.con 0 hpos)
  · exact (hn.bad _).2 ⟨inp (k - 1), hunw.con (k - 1) (by omega), hviol⟩

/-! ## Sanity: `regression/ebmc/ic3/reset_trace1` in miniature -/

section Sanity

/-- `assert property (rst)` with `--reset main.rst`, latches abstracted to a
counter of the timeframes: the state is the number of the timeframe, the
input is `rst`, and the property is `rst`. -/
def resetNetlist : Netlist Nat Bool where
  step := fun s _ => s + 1
  con := fun _ _ => True
  viol := fun _ i => i = false

/-- What the solver sees: the initial state over the latches alone. -/
def resetTS : TS Nat where
  init := fun s => s = 0
  next := fun s s' => s' = s + 1
  bad := fun _ => True

/-- `--reset main.rst`: `rst` is 1 in timeframe 0. -/
def resetInit : Nat → Bool → Prop := fun s i => s = 0 ∧ i = true

theorem reset_denotes : Denotes resetTS resetNetlist where
  next := fun s s' => by
    simp only [resetTS, resetNetlist, true_and]
    exact ⟨fun h => ⟨true, h⟩, fun ⟨_, h⟩ => h⟩
  bad := fun s => by
    simp only [resetTS, resetNetlist, true_and, true_iff]
    exact ⟨false, rfl⟩

/-- **`InitInputFree` carries weight.**  The solver's counterexample with one
state exists in `ts`, but the query has no answer of length 1: the
initial-state constraint sets `rst`, and the property fails only without
it.  Its answer of the fallback query, of length 2, is cut to 2 states. -/
theorem reset_trace_shape :
    Counterexample resetTS 1 ∧
    ¬ InitInputFree resetTS resetNetlist resetInit ∧
    (¬ ∃ (st : Nat → Nat) (inp : Nat → Bool),
        ExactQuery resetNetlist resetInit 1 st inp) ∧
    AnyFrameQuery resetNetlist resetInit 2 (fun t => t) (fun t => t == 0) := by
  refine ⟨counterexample_of_bad_initial_state (ts := resetTS) rfl trivial, ?_, ?_, ?_⟩
  · intro h
    have := (h 0 false rfl trivial).2
    cases this
  · rintro ⟨st, inp, -, hunw, hviol⟩
    have h1 : inp 0 = true := hunw.init.2
    have h2 : inp 0 = false := hviol
    rw [h1] at h2
    cases h2
  · refine ⟨⟨⟨rfl, rfl⟩, fun _ _ => trivial, fun t ht => ?_⟩, 1, by omega, rfl⟩
    rfl

end Sanity

end IC3
