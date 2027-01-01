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
invariant constraints in every timeframe, and the transition constraints
in every timeframe but the last one, and joins the latches of consecutive
timeframes by the next-state functions.  That is `Unwinding`, and with the
property failing in the last timeframe `ExactQuery`.

There is no transition out of the last timeframe: safety is decided by
finite reachability (#2860), and the last state of a trace need not have a
successor.  The solver asks for more: its bad states satisfy the transition
constraints as well (`Denotes.bad`), so every counterexample of the solver
is an answer of the query, but not the other way round.

* `exactQuery_of_run` — the query is satisfiable when the solver has
  reached its `REFUTED` exit, with the length that it reports, `depth + 1`.
  This needs `Denotes`, i.e., assumption 2 of `README.md`, and
  `InitInputFree`: the initial-state constraint does not restrict the
  inputs of timeframe 0 beyond the constraints.  That is the part of
  assumption 2 that fails when it mentions an input.
  `exactQuery_of_bad_initial_state` is the same for the `initial_state_is_bad()` exit.
* `exactQuery_of_anyFrameQuery` — the second query of `check_property`,
  issued when the first one is unsatisfiable, asks for the property to fail
  in *some* timeframe of a longer unwinding:

      // the property fails in some timeframe
      solver.lcnf(failed);

  and `compute_counterexample` cuts the trace after the first state in which
  the property fails.  The cut trace is an answer of `ExactQuery` for its
  own length.
* `path_of_exactQuery` — the converse of the first item: an answer of the
  query is a path of `ts` from a state that satisfies the initial-state
  constraint to a state that satisfies the invariant constraints and
  falsifies the property.
* `reachesViolation_of_exactQuery`, `exactQuery_of_reachesViolation` — the
  query asks for exactly a violation by finite reachability
  (`ReachesViolation`): a path of `ts` from an initial state to a state
  that satisfies the invariant constraints and falsifies the property,
  with or without a successor.  A `Counterexample` of `ts` is one
  (`reachesViolation_of_counterexample`).
* `counterexample_of_exactQuery` — under the converse of `InitInputFree`,
  the answer is a `Counterexample` of `ts` when its last timeframe
  satisfies the transition constraints as well, i.e., when the last state
  has a successor under its input.
* Section `Sanity`: `regression/ebmc/ic3/reset_trace1` in miniature.  The
  solver's counterexample with one state exists in `ts`, but the
  initial-state constraint fixes the input that the property is about, so
  `ExactQuery` has no answer of length 1, and `AnyFrameQuery` has one of
  length 2.  `InitInputFree` carries weight.
  `dead_end_trace_shape` is `regression/ebmc/ic3/trans_dead_end1` in
  miniature: the query has an answer that ends in a state without
  successor, and `ts` has no counterexample.  The premise about the last
  timeframe carries weight, and the answer is a violation by finite
  reachability (`deadEndTrace_reachesViolation`).  The engine does not get there: the query is
  issued after `REFUTED` only, and the solver reports `PROVED` for this
  design, which is the KNOWNBUG test.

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

/-- `inv` are the invariant constraints of the netlist,
`netlist.constraints`, on their own.  `Netlist.con` is `constraint_lit`,
their conjunction with the transition constraints `netlist.transition`;
this is the half of that which the theorems below use. -/
def InState (n : Netlist S I) (inv : S → I → Prop) : Prop :=
  ∀ s i, n.con s i → inv s i

/-- The values that the trace query assigns, `st t` and `inp t` being the
latches and the inputs of timeframe `t`, satisfy the unwinding of the
netlist for `k` timeframes with the invariant constraints `inv` and the
initial-state constraint `init`.

The transition from timeframe `t` to `t + 1` is constrained for every
timeframe but the last one: `unwind` asserts `netlist.transition` and
joins the latches under `if(!last)`.

`init` takes the inputs of timeframe 0 as well: `netlist.initial` is a list
of literals over the variables of timeframe 0, which may include inputs. -/
structure Unwinding (n : Netlist S I) (inv init : S → I → Prop) (k : Nat)
    (st : Nat → S) (inp : Nat → I) : Prop where
  /-- `netlist.initial`, in timeframe 0. -/
  init : init (st 0) (inp 0)
  /-- `netlist.constraints`, in every timeframe. -/
  inv : ∀ t, t < k → inv (st t) (inp t)
  /-- `netlist.transition`, in every timeframe but the last one.  With
  `netlist.constraints` in the same timeframe, that is `Netlist.con`. -/
  con : ∀ t, t + 1 < k → n.con (st t) (inp t)
  /-- `unwind_latches`: the latches of timeframe `t + 1` are the next
  state of timeframe `t`. -/
  step : ∀ t, t + 1 < k → st (t + 1) = n.step (st t) (inp t)

/-- The first trace query, for `k = number_of_states` timeframes: the
property fails in the last timeframe. `PRECONDITION(number_of_states >= 1)`
is `0 < k`. -/
def ExactQuery (n : Netlist S I) (inv init : S → I → Prop) (k : Nat)
    (st : Nat → S) (inp : Nat → I) : Prop :=
  0 < k ∧ Unwinding n inv init k st inp ∧ n.viol (st (k - 1)) (inp (k - 1))

/-- The second trace query, with `any_frame` set: the property fails in some
timeframe. -/
def AnyFrameQuery (n : Netlist S I) (inv init : S → I → Prop) (k : Nat)
    (st : Nat → S) (inp : Nat → I) : Prop :=
  Unwinding n inv init k st inp ∧ ∃ t, t < k ∧ n.viol (st t) (inp t)

/-- The initial-state constraint of the netlist does not restrict the inputs
beyond the constraints: an initial state of `ts`, with any input that
satisfies the constraints, satisfies it.

This is what `TS.init`, a predicate over the latches, takes for granted
(see `TS`).  It fails when the constraint mentions an input. -/
def InitInputFree (ts : TS S) (n : Netlist S I) (init : S → I → Prop) : Prop :=
  ∀ s i, ts.init s → n.con s i → init s i

/-- The converse: the initial-state constraint describes initial states of
`ts`, for any input that satisfies the invariant constraints `inv`.  It is
stated over `inv` rather than `Netlist.con`, as the last timeframe of the
query, which is the first one for a trace with one state, satisfies `inv`
only. -/
def InitSound (ts : TS S) (inv init : S → I → Prop) : Prop :=
  ∀ s i, init s i → inv s i → ts.init s

/-- **A violation of the property by finite reachability** (#2860), with
`k` states: a path of `ts` from an initial state to a state that satisfies
the invariant constraints `inv` and falsifies the property under some
input.  Unlike a bad state of `ts` (`Denotes.bad`), the last state need not
satisfy the transition constraints, i.e., it need not have a successor.
A `Counterexample` of `ts` is one (`reachesViolation_of_counterexample`),
but not the other way round (`dead_end_trace_shape`).

`inv` is `netlist.constraints`; what it means for the design is assumption
2 of `README.md`, as for `ts`. -/
def ReachesViolation (ts : TS S) (n : Netlist S I) (inv : S → I → Prop)
    (k : Nat) : Prop :=
  ∃ (s t : S) (l : List S) (i : I),
    ts.init s ∧ Trace ts s l t ∧ l.length = k ∧ inv t i ∧ n.viol t i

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

/-- A path to a state that satisfies `inv` and falsifies the property under
the input `i`, as values of the timeframes: every timeframe satisfies
`inv`, every timeframe but the last one the constraints, and the latches
follow the next-state functions. -/
theorem unwinding_of_trace_to {ts : TS S} {n : Netlist S I}
    {inv : S → I → Prop} (hn : Denotes ts n) (hinv : InState n inv)
    {s t : S} {l : List S} (htrace : Trace ts s l t) (i : I) :
    inv t i → n.viol t i →
    ∃ (st : Nat → S) (inp : Nat → I), st 0 = s ∧
      (∀ j, j < l.length → inv (st j) (inp j)) ∧
      (∀ j, j + 1 < l.length → n.con (st j) (inp j)) ∧
      (∀ j, j + 1 < l.length → st (j + 1) = n.step (st j) (inp j)) ∧
      n.viol (st (l.length - 1)) (inp (l.length - 1)) := by
  induction htrace with
  | single s =>
    intro hi hviol
    refine ⟨fun _ => s, fun _ => i, rfl, fun _ _ => hi, ?_, ?_, hviol⟩ <;>
      (intro j hj; simp at hj)
  | @cons s s' t l step rest ih =>
    intro hi hviol
    obtain ⟨st, inp, h0, hinvs, hcon, hstep, hviol'⟩ := ih hi hviol
    obtain ⟨i₀, hc, hs'⟩ := (hn.next _ _).1 step
    obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 :=
      ⟨l.length - 1, by have := rest.length_pos; omega⟩
    refine ⟨prepend s st, prepend i₀ inp, rfl, ?_, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact hinv _ _ hc
      | succ j => exact hinvs j (by simp at hj; omega)
    · intro j hj
      cases j with
      | zero => exact hc
      | succ j => exact hcon j (by simp at hj; omega)
    · intro j hj
      cases j with
      | zero => simp [h0, hs']
      | succ j => exact hstep j (by simp at hj; omega)
    · simp only [List.length_cons, hm] at hviol' ⊢
      simpa using hviol'

/-- **A counterexample of `ts` is an answer of the trace query** of the same
length.  The counterexample satisfies the transition constraints in its
last state as well, which the query does not ask for. -/
theorem exactQuery_of_counterexample {ts : TS S} {n : Netlist S I}
    {inv init : S → I → Prop} (hn : Denotes ts n) (hinv : InState n inv)
    (hinit : InitInputFree ts n init) {k : Nat} (h : Counterexample ts k) :
    ∃ (st : Nat → S) (inp : Nat → I), ExactQuery n inv init k st inp := by
  obtain ⟨s, t, l, hs, hbad, htrace, hlen⟩ := h
  obtain ⟨st, inp, h0, hcon, hstep, hviol⟩ := unwinding_of_trace hn htrace hbad
  have hpos := htrace.length_pos
  subst hlen
  refine ⟨st, inp, hpos,
    ⟨?_, fun t ht => hinv _ _ (hcon t ht), fun t ht => hcon t (by omega), hstep⟩,
    hviol⟩
  have hc0 := hcon 0 hpos
  rw [h0] at hc0 ⊢
  exact hinit s (inp 0) hs hc0

/-- **The trace query is satisfiable at the `REFUTED` exit of
`block_frame`**, for the length that the solver reports, `depth + 1`, when
`ts` is what the netlist denotes and the initial-state constraint does not
restrict the inputs.

The premises of the exit are those of `counterexample_of_run`:
`init_intersects(cube)` for a queued obligation of a run. -/
theorem exactQuery_of_run {ts : TS S} {n : Netlist S I}
    {inv init : S → I → Prop} (hn : Denotes ts n) (hinv : InState n inv)
    (hinit : InitInputFree ts n init)
    {c : Config S} (hrun : Steps ts (Config.start S) c)
    {o : Obligation S} (ho : o ∈ c.queue) {s : S} (hs : o.cube s)
    (hs0 : ts.init s) :
    ∃ (st : Nat → S) (inp : Nat → I),
      ExactQuery n inv init (o.depth + 1) st inp :=
  exactQuery_of_counterexample hn hinv hinit
    (counterexample_of_run hrun ho hs hs0)

/-- The same for the `initial_state_is_bad()` exit of `solve`, which reports
one state. -/
theorem exactQuery_of_bad_initial_state {ts : TS S} {n : Netlist S I}
    {inv init : S → I → Prop} (hn : Denotes ts n) (hinv : InState n inv)
    (hinit : InitInputFree ts n init)
    {s : S} (hs : ts.init s) (hbad : ts.bad s) :
    ∃ (st : Nat → S) (inp : Nat → I), ExactQuery n inv init 1 st inp :=
  exactQuery_of_counterexample hn hinv hinit
    (counterexample_of_bad_initial_state hs hbad)

/-! ## The fallback query, and the trace it gives -/

/-- A prefix of an unwinding is an unwinding. -/
theorem Unwinding.prefix {n : Netlist S I} {inv init : S → I → Prop}
    {k k' : Nat} {st : Nat → S} {inp : Nat → I}
    (h : Unwinding n inv init k st inp) (hk : k' ≤ k) :
    Unwinding n inv init k' st inp :=
  ⟨h.init, fun t ht => h.inv t (by omega), fun t ht => h.con t (by omega),
    fun t ht => h.step t (by omega)⟩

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
theorem exactQuery_of_anyFrameQuery {n : Netlist S I}
    {inv init : S → I → Prop} {k : Nat} {st : Nat → S} {inp : Nat → I}
    (h : AnyFrameQuery n inv init k st inp) :
    ∃ t, t < k ∧ ExactQuery n inv init (t + 1) st inp ∧
      ∀ t', t' < t → ¬ n.viol (st t') (inp t') := by
  obtain ⟨hunw, t, ht, hviol⟩ := h
  obtain ⟨t₀, hle, hviol₀, hmin⟩ :=
    exists_least (p := fun t => n.viol (st t) (inp t)) t hviol
  exact ⟨t₀, by omega, ⟨by omega, hunw.prefix (by omega), by simpa using hviol₀⟩, hmin⟩

/-! ## From an answer of the query to a counterexample -/

/-- **An answer of the trace query is a path of `ts` to a state in which
the property fails.**  The path starts in a state that satisfies the
initial-state and the invariant constraints, and each of its steps is a
transition of `ts`.  Its last state satisfies the invariant constraints
and falsifies the property under the input of the last timeframe.

That state need not satisfy the transition constraints, i.e., it need not
have a successor, and then it is not a bad state of `ts`
(`Denotes.bad`).  This is a counterexample by finite reachability. -/
theorem path_of_exactQuery {ts : TS S} {n : Netlist S I}
    {inv init : S → I → Prop} (hn : Denotes ts n)
    {k : Nat} {st : Nat → S} {inp : Nat → I}
    (h : ExactQuery n inv init k st inp) :
    ∃ l, Trace ts (st 0) l (st (k - 1)) ∧ l.length = k ∧
      init (st 0) (inp 0) ∧ inv (st 0) (inp 0) ∧
      inv (st (k - 1)) (inp (k - 1)) ∧ n.viol (st (k - 1)) (inp (k - 1)) := by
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
  exact ⟨l, htr, by omega, hunw.init, hunw.inv 0 hpos,
    hunw.inv (k - 1) (by omega), hviol⟩

/-- **An answer of the trace query is a violation by finite reachability**,
when the initial-state constraint describes initial states of `ts`. -/
theorem reachesViolation_of_exactQuery {ts : TS S} {n : Netlist S I}
    {inv init : S → I → Prop} (hn : Denotes ts n) (hinit : InitSound ts inv init)
    {k : Nat} {st : Nat → S} {inp : Nat → I}
    (h : ExactQuery n inv init k st inp) : ReachesViolation ts n inv k := by
  obtain ⟨l, htr, hlen, hi, hi0, hinvk, hviol⟩ := path_of_exactQuery hn h
  exact ⟨st 0, st (k - 1), l, inp (k - 1), hinit _ _ hi hi0, htr, hlen, hinvk, hviol⟩

/-- **A violation by finite reachability gives an answer of the trace
query** of the same length, when the initial-state constraint does not
restrict the inputs beyond `inv`.  With `reachesViolation_of_exactQuery`,
the trace query asks for exactly a violation by finite reachability: its
last state need not have a successor. -/
theorem exactQuery_of_reachesViolation {ts : TS S} {n : Netlist S I}
    {inv init : S → I → Prop} (hn : Denotes ts n) (hinv : InState n inv)
    (hinit : ∀ s i, ts.init s → inv s i → init s i) {k : Nat}
    (h : ReachesViolation ts n inv k) :
    ∃ (st : Nat → S) (inp : Nat → I), ExactQuery n inv init k st inp := by
  obtain ⟨s, t, l, i, hs, htrace, hlen, hi, hviol⟩ := h
  obtain ⟨st, inp, h0, hinvs, hcon, hstep, hviol'⟩ :=
    unwinding_of_trace_to hn hinv htrace i hi hviol
  have hpos := htrace.length_pos
  subst hlen
  refine ⟨st, inp, hpos, ⟨?_, hinvs, hcon, hstep⟩, hviol'⟩
  have hi0 := hinvs 0 hpos
  rw [h0] at hi0 ⊢
  exact hinit s (inp 0) hs hi0

/-- A counterexample of `ts` is a violation by finite reachability. -/
theorem reachesViolation_of_counterexample {ts : TS S} {n : Netlist S I}
    {inv : S → I → Prop} (hn : Denotes ts n) (hinv : InState n inv) {k : Nat}
    (h : Counterexample ts k) : ReachesViolation ts n inv k := by
  obtain ⟨s, t, l, hs, hbad, htrace, hlen⟩ := h
  obtain ⟨i, hcon, hviol⟩ := (hn.bad _).1 hbad
  exact ⟨s, t, l, i, hs, htrace, hlen, hinv _ _ hcon, hviol⟩

/-- **An answer of the trace query is a counterexample of `ts`** of its
length, when the initial-state constraint describes initial states of `ts`
and the last timeframe satisfies the transition constraints as well
(`hlast`), i.e., the last state has a successor under its input.  The
query does not ask for `hlast`; `dead_end_trace_shape` is an answer
without it. -/
theorem counterexample_of_exactQuery {ts : TS S} {n : Netlist S I}
    {inv init : S → I → Prop} (hn : Denotes ts n) (hinit : InitSound ts inv init)
    {k : Nat} {st : Nat → S} {inp : Nat → I}
    (h : ExactQuery n inv init k st inp)
    (hlast : n.con (st (k - 1)) (inp (k - 1))) :
    Counterexample ts k := by
  obtain ⟨l, htr, hlen, hi, hi0, -, hviol⟩ := path_of_exactQuery hn h
  exact ⟨st 0, st (k - 1), l, hinit _ _ hi hi0,
    (hn.bad _).2 ⟨inp (k - 1), hlast, hviol⟩, htr, hlen⟩

/-! ## Sanity: `regression/ebmc/ic3/reset_trace1` in miniature -/

section Sanity

/-- `assert property (rst)` with `--reset main.rst`, latches abstracted to a
counter of the timeframes: the state is the number of the timeframe, the
input is `rst`, and the property is `rst`.  (The engine now makes `rst` a
latch for `--reset`; here, it is an input.) -/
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
        ExactQuery resetNetlist (fun _ _ => True) resetInit 1 st inp) ∧
    AnyFrameQuery resetNetlist (fun _ _ => True) resetInit 2
      (fun t => t) (fun t => t == 0) := by
  refine ⟨counterexample_of_bad_initial_state (ts := resetTS) rfl trivial, ?_, ?_, ?_⟩
  · intro h
    have := (h 0 false rfl trivial).2
    cases this
  · rintro ⟨st, inp, -, hunw, hviol⟩
    have h1 : inp 0 = true := hunw.init.2
    have h2 : inp 0 = false := hviol
    rw [h1] at h2
    cases h2
  · refine ⟨⟨⟨rfl, rfl⟩, fun _ _ => trivial, fun _ _ => trivial, fun t ht => ?_⟩,
      1, by omega, rfl⟩
    rfl

/-! ### `regression/ebmc/ic3/trans_dead_end1` in miniature -/

/-- A latch `x` that is initially 1 and becomes 0, with the transition
constraint `x` and the property `x`: the state `x = 0` falsifies the
property and has no successor.  There are no invariant constraints and no
inputs.

The transition constraint stands for the `TRANS` of `trans_dead_end1.smv`,
which mentions the next state and hence is a transition constraint of the
netlist.  A literal `TRANS x` would not be: `trans_to_netlist` makes a
conjunct without `next` an invariant constraint (KNOWNBUG test
`regression/ebmc/BDD/trans_current_state1`). -/
def deadEndTraceNetlist : Netlist Bool Unit where
  step := fun _ _ => false
  con := fun s _ => s = true
  viol := fun s _ => s = false

/-- What the solver sees: a state is bad when it falsifies the property
and satisfies the transition constraint, which no state does. -/
def deadEndTraceTS : TS Bool where
  init := fun s => s = true
  next := fun s s' => s = true ∧ s' = false
  bad := fun _ => False

/-- The initial-state constraint: `x` is 1. -/
def deadEndTraceInit : Bool → Unit → Prop := fun s _ => s = true

theorem deadEndTrace_denotes : Denotes deadEndTraceTS deadEndTraceNetlist where
  next := by
    intro s s'
    constructor
    · intro ⟨hs, hs'⟩; exact ⟨(), hs, hs'⟩
    · intro ⟨_, hcon, h⟩; exact ⟨hcon, h⟩
  bad := by
    intro s
    constructor
    · intro h; exact h.elim
    · intro ⟨_, hcon, hviol⟩
      have hcon' : s = true := hcon
      have hviol' : s = false := hviol
      rw [hcon'] at hviol'
      exact Bool.noConfusion hviol'

/-- **The premise of `counterexample_of_exactQuery` about the last timeframe
carries weight.**  The other premises hold: the netlist denotes `ts`, and
the initial-state constraint describes the initial states of `ts`.  The
trace query has the answer `x = 1, x = 0`, which is a violation of the
property by finite reachability.  And `ts` has no counterexample of any
length, since a bad state of the solver has a successor. -/
theorem dead_end_trace_shape :
    Denotes deadEndTraceTS deadEndTraceNetlist ∧
    InitSound deadEndTraceTS (fun _ _ => True) deadEndTraceInit ∧
    ExactQuery deadEndTraceNetlist (fun _ _ => True) deadEndTraceInit 2
      (fun t => t == 0) (fun _ => ()) ∧
    ¬ ∃ k, Counterexample deadEndTraceTS k := by
  refine ⟨deadEndTrace_denotes, fun _ _ h _ => h,
    ⟨by omega, ⟨rfl, fun _ _ => trivial, fun t ht => ?_, fun t ht => ?_⟩, rfl⟩, ?_⟩
  · have : t = 0 := by omega
    subst this
    rfl
  · have : t = 0 := by omega
    subst this
    rfl
  · rintro ⟨k, _, _, _, _, hbad, _⟩
    exact hbad

/-- The answer of `dead_end_trace_shape` is a violation by finite
reachability, which `ts` does not have as a counterexample. -/
theorem deadEndTrace_reachesViolation :
    ReachesViolation deadEndTraceTS deadEndTraceNetlist (fun _ _ => True) 2 :=
  reachesViolation_of_exactQuery deadEndTrace_denotes (fun _ _ h _ => h)
    dead_end_trace_shape.2.2.1

end Sanity

end IC3
