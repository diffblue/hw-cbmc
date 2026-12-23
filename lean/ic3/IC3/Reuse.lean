/-
Module: Reusing the models of satisfiable queries

Author: generated for diffblue/hw-cbmc, src/ic3/ic3_solver.cpp

Two optimizations answer a frame-solver query without a SAT call, from the
model of an earlier satisfiable query:

* the *pool of counterexamples to induction* (`cti_pool`, `pool_insert`,
  `pool_lookup`) keeps the last transitions `s -> t` that satisfiable
  queries returned, and answers a query for `(level, cube)` with
  "satisfiable" when it holds a transition with `t` in the cube, `s` not in
  the cube and `s` still in `F_level`:

      if(const ctit *e = pool_lookup(level, cube))
      {
        ...
        return false;
      }

* the *push witness* (`frame_clauset::witness`) keeps, with a clause that
  could not be pushed from `F_i`, the known latch values of a state of
  `F_i` whose successor violates the clause, and `propagate()` skips the
  push query for as long as that state is still in `F_i`.

Neither can make a verdict wrong: a query that is taken to be satisfiable
makes the engine *not* drop a literal, *not* push a clause, or look for a
predecessor, and the first two are not steps of `Step` at all.  What has to
be shown is that the reused answer is the answer of the SAT oracle, so that
the engine with these optimizations takes the steps that `Algorithm.lean`
describes and no others, and in particular does not stop making progress
because of a stale answer.  That is the content of this module:

* `Frames.mem_F_of_addsOnly` — a state of `F_i` stays in `F_i` as long as it
  satisfies every clause that the log records at a level `≥ i`.  Both
  optimizations decide "still in the frame" this way, from

      std::vector<std::pair<std::size_t, clauset>> lemma_log;

  which `add_clause` and `propagate` append to;
* `Step.addsOnly` — every step of the engine changes the frames by at most
  one logged clause, and says which;
* `Stored.inFrames_advance` — the replay of the log that `pool_lookup` does,
  which raises the level an entry is valid from, is correct;
* `query_sat_of_hit`, `not_justified_of_hit` — a pool hit is a model of the
  relative-induction query, so the oracle could not have answered "unsat";
* `not_pushable_of_hit`, `not_pushable_of_witness` — the same for the push
  query of `propagate()`;
* `predecessorQuery_of_stored` — for an obligation query, the stored state
  and input values are a predecessor that `lift` may start from;
* `witness_of_failed_push`, `witness_of_model`, `witness_of_hit` — the
  witness that `block_frame` attaches to a new clause, from a SAT call or
  from the pool, has a completion in the frame.

A stored state is a *set* of states here (`Stored.src`), because the models
of the frame solvers are partial once the solver only branches on the
latches and inputs a query depends on (`prepare_query`): the engine stores
the known values, and every completion of them is a model.  `Domain.lean`
proves that claim for the CNF; this module takes it as the hypothesis
`Stored.Genuine`.  A total model is the case of a one-element set.
-/

import IC3.Algorithm
import IC3.Lift

namespace IC3

variable {S I : Type} {ts : TS S}

attribute [local instance] Classical.propDecidable

/-! ## The clause log -/

/-- An entry of `lemma_log`: the level a clause is added at or moved up to,
and the clause, as the set of states it permits. -/
abbrev LogEntry (S : Type) := Nat × Pred S

namespace Frames

variable {f f' f'' : Frames S}

/-- `AddsOnly f f' L`: every clause of `f'` is a clause of `f` at the same
level, or is recorded in `L` with its level.

This is all the log has to guarantee.  Clauses may also disappear from `f`
(`add_clause` deletes subsumed clauses, `propagate` removes the clause it
moves from its old level); that only makes frames larger and needs no
record. -/
def AddsOnly (f f' : Frames S) (L : List (LogEntry S)) : Prop :=
  ∀ j, ∀ d ∈ f'.lemmas j, d ∈ f.lemmas j ∨ (j, d) ∈ L

/-- Nothing changed, nothing logged. -/
theorem AddsOnly.refl (f : Frames S) : AddsOnly f f [] :=
  fun _ _ hd => Or.inl hd

/-- Logs concatenate along a sequence of updates. -/
theorem AddsOnly.trans {L L' : List (LogEntry S)} (h₁ : AddsOnly f f' L)
    (h₂ : AddsOnly f' f'' L') : AddsOnly f f'' (L ++ L') := by
  intro j d hd
  rcases h₂ j d hd with hmid | hlog
  · rcases h₁ j d hmid with hold | hlog
    · exact Or.inl hold
    · exact Or.inr (List.mem_append.2 (Or.inl hlog))
  · exact Or.inr (List.mem_append.2 (Or.inr hlog))

/-- `add_clause(m, cl)`, in the form of `Step.block` and `Step.blockAtZero`:
the log entry is `(m, cl)`.

    lemma_log.emplace_back(level, new_clause.clause); -/
theorem AddsOnly.of_block {m : Nat} {cl : Pred S}
    (hprov : ∀ j, ∀ d ∈ f'.lemmas j, d ∈ f.lemmas j ∨ (j = m ∧ d = cl)) :
    AddsOnly f f' [(m, cl)] := by
  intro j d hd
  rcases hprov j d hd with hold | ⟨hj, hd⟩
  · exact Or.inl hold
  · exact Or.inr (by rw [hj, hd]; exact List.mem_singleton.2 rfl)

/-- `propagate()` moving `cl` from level `i` to level `i + 1`, in the form of
`Step.propagate`: the log entry is `(i + 1, cl)`.

    lemma_log.emplace_back(i + 1, fc.clause); -/
theorem AddsOnly.of_push {i : Nat} {cl : Pred S}
    (hmem : ∀ j d, d ∈ f'.lemmas j ↔
      ((d ∈ f.lemmas j ∧ ¬ (j = i ∧ d = cl)) ∨ (j = i + 1 ∧ d = cl))) :
    AddsOnly f f' [(i + 1, cl)] := by
  intro j d hd
  rcases (hmem j d).1 hd with ⟨hold, _⟩ | ⟨hj, hd⟩
  · exact Or.inl hold
  · exact Or.inr (by rw [hj, hd]; exact List.mem_singleton.2 rfl)

/-- `new_frame()` adds no clause and logs nothing. -/
theorem AddsOnly.of_newFrame (hmem : ∀ j d, d ∈ f'.lemmas j ↔ d ∈ f.lemmas j) :
    AddsOnly f f' [] :=
  fun j d hd => Or.inl ((hmem j d).1 hd)

/-- **A state stays in `F_i` as long as it satisfies the logged clauses of
level `i` and above.**

A logged clause of a level below `i` is not a clause of `F_i` and is not
looked at; that is the test `if(lemma_log[pos].first < i) continue;` of
`propagate()` and `if(entry.first < e.vlevel) continue;` of `pool_lookup`.
The initial-state constraint of `F_0` is not affected by any update. -/
theorem mem_F_of_addsOnly {L : List (LogEntry S)} (h : AddsOnly f f' L)
    {i : Nat} {s : S} (hs : f.F ts i s)
    (hlog : ∀ e ∈ L, i ≤ e.1 → e.2 s) : f'.F ts i s := by
  refine ⟨hs.1, ?_⟩
  intro j hj d hd
  rcases h j d hd with hold | hnew
  · exact hs.2 j hj d hold
  · exact hlog (j, d) hnew hj

end Frames

/-- **Every step of the engine changes the frames by at most one logged
clause.**  The entry is `(m, cl)` for the two blocking steps, `(i + 1, cl)`
for a clause that `propagate()` moves up, and there is none for the steps
that only touch the obligation queue and for `new_frame()`.

The audit obligation on the C++ side is that `lemma_log` receives these
entries; it gets them in `add_clause` and in `propagate()`, the only two
places that add a clause to `frame_clauses`. -/
theorem Step.addsOnly {c c' : Config S} (hstep : Step ts c c') :
    ∃ L : List (LogEntry S), L.length ≤ 1 ∧ c.frames.AddsOnly c'.frames L := by
  cases hstep with
  | newFrame _ hmem => exact ⟨[], Nat.zero_le _, Frames.AddsOnly.of_newFrame hmem⟩
  | pushBad _ => exact ⟨[], Nat.zero_le _, Frames.AddsOnly.refl _⟩
  | drop _ => exact ⟨[], Nat.zero_le _, Frames.AddsOnly.refl _⟩
  | pushPredecessor _ _ _ => exact ⟨[], Nat.zero_le _, Frames.AddsOnly.refl _⟩
  | @block o rest f' cl m level' _ _ _ _ hprov _ =>
    exact ⟨[(m, cl)], Nat.le_refl _, Frames.AddsOnly.of_block hprov⟩
  | @blockAtZero o rest f' cl _ _ _ _ hprov _ =>
    exact ⟨[(0, cl)], Nat.le_refl _, Frames.AddsOnly.of_block hprov⟩
  | @propagate f' i cl _ _ _ hmem =>
    exact ⟨[(i + 1, cl)], Nat.le_refl _, Frames.AddsOnly.of_push hmem⟩

/-- A run of the engine together with a log of it: the log of a run is the
concatenation of logs of its steps. -/
inductive LoggedSteps (ts : TS S) : Config S → List (LogEntry S) → Config S → Prop
  /-- The empty run has the empty log. -/
  | refl {c : Config S} : LoggedSteps ts c [] c
  /-- A step extends the log by entries that cover its frame update. -/
  | tail {c c' c'' : Config S} {L L' : List (LogEntry S)}
      (hs : LoggedSteps ts c L c') (h : Step ts c' c'')
      (hlog : c'.frames.AddsOnly c''.frames L') : LoggedSteps ts c (L ++ L') c''

/-- The log of a run covers the frame update of the whole run. -/
theorem LoggedSteps.addsOnly {c c' : Config S} {L : List (LogEntry S)}
    (h : LoggedSteps ts c L c') : c.frames.AddsOnly c'.frames L := by
  induction h with
  | refl => exact Frames.AddsOnly.refl _
  | tail _ _ hlog ih => exact ih.trans hlog

/-- Every run has a log, with at most one entry per step. -/
theorem Steps.logged {c c' : Config S} (h : Steps ts c c') :
    ∃ L, LoggedSteps ts c L c' := by
  induction h with
  | refl => exact ⟨[], LoggedSteps.refl⟩
  | tail _ hstep ih =>
    obtain ⟨L, hL⟩ := ih
    obtain ⟨L', _, hL'⟩ := hstep.addsOnly
    exact ⟨L ++ L', LoggedSteps.tail hL hstep hL'⟩

/-! ## Replaying the log -/

/-- A conditional whose condition holds. -/
private theorem ite_pos' {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

/-- A conditional whose condition fails. -/
private theorem ite_neg' {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-- The replay of the log for a pool entry, `pool_lookup`:

    for(; e.log_pos < lemma_log.size(); e.log_pos++)
    {
      const auto &entry = lemma_log[e.log_pos];
      if(entry.first < e.vlevel)
        continue;
      ... // satisfied: does the stored state satisfy the clause?
      if(!satisfied)
        e.vlevel = entry.first + 1;
    }

`v` is the level the entry is valid from, and `ok e` says that the stored
state is known to satisfy the logged clause `e`.  A clause at or above `v`
that is not known to be satisfied raises `v` above the clause's level, where
the clause no longer applies. -/
noncomputable def replay (ok : LogEntry S → Prop) : Nat → List (LogEntry S) → Nat
  | v, [] => v
  | v, e :: L => replay ok (if v ≤ e.1 ∧ ¬ ok e then e.1 + 1 else v) L

/-- A logged clause at or above the level that is not known to be satisfied
raises the level above the clause. -/
theorem replay_cons_raise {ok : LogEntry S → Prop} {v : Nat} {e : LogEntry S}
    (L : List (LogEntry S)) (hv : v ≤ e.1) (hnot : ¬ ok e) :
    replay ok v (e :: L) = replay ok (e.1 + 1) L := by
  show replay ok (if v ≤ e.1 ∧ ¬ ok e then e.1 + 1 else v) L = _
  rw [ite_pos' ⟨hv, hnot⟩]

/-- Any other logged clause leaves the level as it is. -/
theorem replay_cons_keep {ok : LogEntry S → Prop} {v : Nat} {e : LogEntry S}
    (L : List (LogEntry S)) (h : ¬ (v ≤ e.1 ∧ ¬ ok e)) :
    replay ok v (e :: L) = replay ok v L := by
  show replay ok (if v ≤ e.1 ∧ ¬ ok e then e.1 + 1 else v) L = _
  rw [ite_neg' h]

/-- The replay never lowers the level. -/
theorem le_replay (ok : LogEntry S → Prop) (L : List (LogEntry S)) :
    ∀ v, v ≤ replay ok v L := by
  induction L with
  | nil => exact fun v => Nat.le_refl v
  | cons e L ih =>
    intro v
    by_cases h : v ≤ e.1 ∧ ¬ ok e
    · rw [replay_cons_raise L h.1 h.2]
      exact Nat.le_trans (Nat.le_succ_of_le h.1) (ih _)
    · rw [replay_cons_keep L h]
      exact ih v

/-- After the replay, every logged clause at or above the resulting level is
known to be satisfied. -/
theorem ok_of_replay_le (ok : LogEntry S → Prop) (L : List (LogEntry S)) :
    ∀ v, ∀ e ∈ L, replay ok v L ≤ e.1 → ok e := by
  induction L with
  | nil => exact fun _ _ he => absurd he (List.not_mem_nil)
  | cons e₀ L ih =>
    intro v e he hle
    rcases List.mem_cons.1 he with rfl | he
    · -- the head: had it failed the test, the level would be above it now
      apply Classical.byContradiction
      intro hnot
      by_cases hv : v ≤ e.1
      · rw [replay_cons_raise L hv hnot] at hle
        exact absurd (Nat.le_trans (le_replay ok L _) hle) (Nat.not_succ_le_self _)
      · exact hv (Nat.le_trans (le_replay ok (e :: L) v) hle)
    · exact ih _ e he hle

/-- Replaying a log in two parts is replaying it at once: this is why the
entry can remember how far it has got (`log_pos`) and continue from there. -/
theorem replay_append (ok : LogEntry S → Prop) (L L' : List (LogEntry S)) :
    ∀ v, replay ok v (L ++ L') = replay ok (replay ok v L) L' := by
  induction L with
  | nil => exact fun _ => rfl
  | cons e L ih => exact fun v => ih _

/-! ## The pool of counterexamples to induction -/

/-- An entry of `cti_pool`, modelling `ctit`.

The engine stores the values that the model of a satisfiable query gives to
the latches (`s`), to the inputs (`inputs`) and to the next-state functions
(`t`), each a `partial_assignmentt`.  A value can be missing, so each of the
three is modelled by the set of its completions: the states, or inputs, that
agree with the known values. -/
structure Stored (S I : Type) where
  /-- The completions of the stored state `s`. -/
  src : Pred S
  /-- The completions of the stored input values. -/
  inp : Pred I
  /-- The states that agree with the known values of the successor `t`. -/
  dst : Pred S
  /-- `vlevel`: the stored state is in `F_i` for all `i ≥ vlevel`. -/
  vlevel : Nat

namespace Stored

variable {n : Netlist S I} {e : Stored S I} {f f' : Frames S}

/-- What the model of a satisfiable frame-solver query gives: under every
completion of the known values, the constraints hold and the successor has
the stored values.

For a total model this is what "the assignment satisfies the clauses of the
query" says about the netlist.  For a partial model it is the statement that
every completion of the model is a model, which `Domain.completion_is_model`
proves for the CNF. -/
def Genuine (n : Netlist S I) (e : Stored S I) : Prop :=
  (∃ i, e.inp i) ∧ ∀ s, e.src s → ∀ i, e.inp i → n.con s i ∧ e.dst (n.step s i)

/-- The validity invariant of an entry: every completion of the stored state
is in every frame from `vlevel` on. -/
def InFrames (ts : TS S) (f : Frames S) (e : Stored S I) : Prop :=
  ∀ i, e.vlevel ≤ i → e.src ⊆ f.F ts i

/-- `pool_insert(S, level)`: the model of the solver of `level` satisfies
the clauses of all levels `≥ level`, so the entry starts with
`vlevel = level`.  Being in `F_level` is enough, by monotonicity. -/
theorem inFrames_of_subset (h : e.src ⊆ f.F ts e.vlevel) : e.InFrames ts f :=
  fun _ hi s hs => Frames.F_mono hi s (h s hs)

/-- The stored state is known to satisfy a logged clause: all its
completions do.  The engine's test, `known_values_satisfy`, reads the known
values only,

    if(s.is_known(i) && s.value(i) != l.sign())
      return true;

and so establishes this, never more.  The witness check of `propagate()` uses
the same test. -/
def Satisfies (e : Stored S I) (le : LogEntry S) : Prop := e.src ⊆ le.2

/-- The entry after replaying a piece of the log. -/
noncomputable def advance (e : Stored S I) (L : List (LogEntry S)) : Stored S I :=
  { e with vlevel := replay e.Satisfies e.vlevel L }

/-- **The log replay keeps a pool entry valid.**  If the frames changed from
`f` to `f'` by the logged clauses `L`, the entry with its level advanced by
the replay of `L` is valid for `f'`. -/
theorem inFrames_advance {L : List (LogEntry S)} (hadd : f.AddsOnly f' L)
    (h : e.InFrames ts f) : (e.advance L).InFrames ts f' := by
  intro i hi s hs
  have hv : e.vlevel ≤ i := Nat.le_trans (le_replay e.Satisfies L e.vlevel) hi
  refine Frames.mem_F_of_addsOnly hadd (h i hv s hs) ?_
  intro le hle hlevel
  exact ok_of_replay_le e.Satisfies L e.vlevel le hle (Nat.le_trans hi hlevel) s hs

/-- The replay does not touch what was stored. -/
theorem genuine_advance {L : List (LogEntry S)} (h : e.Genuine n) :
    (e.advance L).Genuine n := h

/-- Validity along a run of the engine: an entry that is valid at some point
and is advanced by the log of the run from there is valid at the end. -/
theorem inFrames_of_run {c c' : Config S} {L : List (LogEntry S)}
    (hrun : LoggedSteps ts c L c') (h : e.InFrames ts c.frames) :
    (e.advance L).InFrames ts c'.frames :=
  inFrames_advance hrun.addsOnly h

/-- The test of `pool_lookup` for a query at `level` with the cube `cube`:
the entry is valid for the level, the stored successor is in the cube
according to its known values, and the stored state is not in the cube, for
which one completion outside the cube is enough.

    // The successor must be in the cube: every latch of the cube has a
    // known value in t, and it is the value the cube asks for.
    ...
    // The predecessor must not be in the cube
    ...
    if(e.vlevel <= level)
      return &e; -/
def Hits (e : Stored S I) (level : Nat) (cube : Pred S) : Prop :=
  e.vlevel ≤ level ∧ e.dst ⊆ cube ∧ ∃ s, e.src s ∧ ¬ cube s

end Stored

variable {n : Netlist S I} {e : Stored S I} {f : Frames S}

/-- **A pool hit is a model of the relative-induction query**
`F_level ∧ ¬cube ∧ T ∧ cube'`: there is a state of `F_level` outside the
cube with a successor in the cube. -/
theorem query_sat_of_hit (hn : Denotes ts n) (hg : e.Genuine n)
    (hf : e.InFrames ts f) {level : Nat} {cube : Pred S}
    (hit : e.Hits level cube) :
    ∃ s s', f.F ts level s ∧ ¬ cube s ∧ ts.next s s' ∧ cube s' := by
  obtain ⟨hlevel, hdst, s, hs, hout⟩ := hit
  obtain ⟨⟨i, hi⟩, hmodel⟩ := hg
  obtain ⟨hcon, hstep⟩ := hmodel s hs i hi
  exact ⟨s, n.step s i, hf level hlevel s hs, hout,
    (hn.next s _).2 ⟨i, hcon, rfl⟩, hdst _ hstep⟩

/-- **On a pool hit, the SAT oracle cannot answer "unsat".**  The clause
`¬cube` is not inductive relative to `F_level`, so `relative_induction`
would not have delivered the `Justified` that `Step.block` needs to store
the clause at `level + 1`.  The engine therefore does what it does after a
satisfiable SAT call, and takes no step that the oracle would not allow. -/
theorem not_justified_of_hit (hn : Denotes ts n) (hg : e.Genuine n)
    (hf : e.InFrames ts f) {level : Nat} {cube : Pred S}
    (hit : e.Hits level cube) :
    ¬ Justified ts f (fun s => ¬ cube s) (level + 1) := by
  intro hjust
  obtain ⟨s, s', hF, hout, hnext, hin⟩ := query_sat_of_hit hn hg hf hit
  exact hjust.2 level rfl s s' hF hout hnext hin

/-- **On a pool hit in `propagate()`, the clause cannot be pushed.**  The
push query for a clause `cl` of the delta of `F_i` is `F_i ∧ T ∧ ¬cl'`; the
lookup uses the cube `¬cl`.  The hypothesis `hquery` of `Step.propagate`
does not hold, so skipping the SAT call skips no step. -/
theorem not_pushable_of_hit (hn : Denotes ts n) (hg : e.Genuine n)
    (hf : e.InFrames ts f) {i : Nat} {cl : Pred S}
    (hit : e.Hits i (fun s => ¬ cl s)) :
    ¬ ∀ s s', f.F ts i s → ts.next s s' → cl s' := by
  intro hquery
  obtain ⟨s, s', hF, _, hnext, hin⟩ := query_sat_of_hit hn hg hf hit
  exact hin (hquery s s' hF hnext)

/-- **A pool entry gives `lift` a predecessor to start from.**  For an
obligation query (`solve_relative`), the stored state and input values take
the place of the solver model:

    lift_inputs_override = &inputs;
    *predecessor = lift(*lift_minisat, state, target_clause);

If the lifting query is unsatisfiable, its core proves `PredecessorQuery`
for the lifted cube as for any other state and input values.  If it is not,
`lift` returns the state it was given; this theorem shows that this state,
with every completion of the stored input values, is a predecessor too. -/
theorem predecessorQuery_of_stored (hg : e.Genuine n) {target : Pred S}
    (hdst : e.dst ⊆ target) {i : I} (hi : e.inp i) :
    PredecessorQuery n e.src i target :=
  fun s hs => ⟨(hg.2 s hs i hi).1, hdst _ (hg.2 s hs i hi).2⟩

/-- The stored state, as the cube of its completions, lifts into the target:
the hypothesis `hlift` of `Step.pushPredecessor` for an obligation that the
pool answers. -/
theorem liftsInto_of_stored (hn : Denotes ts n) (hg : e.Genuine n)
    {target : Pred S} (hdst : e.dst ⊆ target) :
    Obligation.LiftsInto ts e.src target := by
  obtain ⟨i, hi⟩ := hg.1
  exact liftsInto_of_query hn (predecessorQuery_of_stored hg hdst hi)

/-- **The lifting query with input values missing.**  When the query solver
leaves an input unassigned, `lift` does not assume a value for it:

    for(auto l : input_lits)
    {
      auto val = query_solver.modelValue(to_minisat(l));
      if(val == l_True)
        assumptions.push(to_minisat(l));
      else if(val == l_False)
        assumptions.push(to_minisat(!l));
    }

The unsatisfiable core then proves the postcondition for every completion
`i` of the assumed input values, here the set `J`.  One completion exists,
and that is all `LiftsInto` needs. -/
theorem liftsInto_of_partial_inputs (hn : Denotes ts n) {pred target : Pred S}
    {J : Pred I} (hne : ∃ i, J i)
    (hquery : ∀ i, J i → PredecessorQuery n pred i target) :
    Obligation.LiftsInto ts pred target := by
  obtain ⟨i, hi⟩ := hne
  exact liftsInto_of_query hn (hquery i hi)

/-! ## The push witness

A push witness of a clause `cl` in the delta of `F_i` is, like a pool entry,
the set `src` of the completions of the known latch values.  The engine
keeps two facts about it:

* every completion has a successor that violates `cl`;
* *some* completion is a state of `F_i`.

The second fact is weaker than "every completion is a state of `F_i`", and
it has to be: a witness that `block_frame` takes from a pool entry may lack
values for latches of the new clause, and then some of its completions
violate the new clause and are not in `F_i` once the clause is added
(`Sanity.pool_witness_is_partial`).  The check of `propagate()` only ever
tests the known values, that is, all completions at once, so the one
completion that is in `F_i` stays there for as long as the check passes. -/

/-- **A clause with a valid push witness cannot be pushed.**

`src` is the set of completions of the witness of the clause `cl` in the
delta of `F_i`: each has a successor that violates `cl`, and one of them is a
state of `F_i`.  The push query `F_i ∧ T ∧ ¬cl'` is satisfiable, so the
hypothesis `hquery` of `Step.propagate` does not hold, and `propagate()`
skips no step when it skips the SAT call:

    if(fc.witness && push_witness_is_valid(fc, i))
    {
      ...
      continue;
    } -/
theorem not_pushable_of_witness {i : Nat} {cl src : Pred S}
    (hin : ∃ s, src s ∧ f.F ts i s)
    (hviol : ∀ s, src s → ∃ s', ts.next s s' ∧ ¬ cl s') :
    ¬ ∀ s s', f.F ts i s → ts.next s s' → cl s' := by
  intro hquery
  obtain ⟨s, hs, hF⟩ := hin
  obtain ⟨s', hnext, hnot⟩ := hviol s hs
  exact hnot (hquery s s' hF hnext)

/-- **The witness check of `propagate()` is correct.**  If a completion of
the witness was in `F_i` when the witness was taken, or when it was last
checked (`log_pos`), then a completion is in `F_i` now, provided all
completions satisfy every clause logged since at a level `≥ i`
(`push_witness_is_valid`):

    for(std::size_t pos = fc.log_pos; pos < lemma_log.size(); pos++)
      if(
        lemma_log[pos].first >= level &&
        !known_values_satisfy(*fc.witness, lemma_log[pos].second))
      {
        return false;
      }
    return true; -/
theorem witness_valid_of_log {f' : Frames S} {L : List (LogEntry S)}
    (hadd : f.AddsOnly f' L) {i : Nat} {src : Pred S}
    (hin : ∃ s, src s ∧ f.F ts i s)
    (hlog : ∀ le ∈ L, i ≤ le.1 → src ⊆ le.2) : ∃ s, src s ∧ f'.F ts i s := by
  obtain ⟨s, hs, hF⟩ := hin
  exact ⟨s, hs, Frames.mem_F_of_addsOnly hadd hF
    (fun le hle hlevel => hlog le hle hlevel s hs)⟩

/-- The witness that `block_frame` takes from the query that ends the eager
push loop.  That query is `F_m ∧ ¬g ∧ T ∧ g'` for the new clause `cl = ¬g`.
Every completion of the witness is a state of `F_m` before the clause is
added, and at least one satisfies the clause; that one is in `F_m` of the
*updated* frames, since the only logged clause is the new one.

    std::shared_ptr<const partial_assignmentt> witness;
    while(push_to < k && relative_induction(
                           push_to, generalized, nullptr, false,
                           WITH_NEGATED_CUBE ? &witness : nullptr))
      push_to++;
    add_clause(push_to, negate_cube(generalized), std::move(witness));

and, in `add_clause`, after the clause has been logged:

    new_clause.witness = std::move(witness);
    new_clause.log_pos = lemma_log.size();

`relative_induction` sets `witness` only when it returns `false`, which ends
the loop, from the SAT model or from the pool entry; the theorem needs only
what both give, `hin` and `hcl`.

`hcl` holds for both sources of the witness: for the model of a SAT call,
every completion satisfies the clause (`witness_of_model`); for a pool
entry, `Stored.Hits` provides one completion outside the cube
(`witness_of_hit`). -/
theorem witness_of_failed_push {f' : Frames S} {m : Nat} {cl src : Pred S}
    (hadd : f.AddsOnly f' [(m, cl)]) (hin : src ⊆ f.F ts m)
    (hcl : ∃ s, src s ∧ cl s) : ∃ s, src s ∧ f'.F ts m s := by
  obtain ⟨s, hs, hc⟩ := hcl
  refine ⟨s, hs, Frames.mem_F_of_addsOnly hadd (hin s hs) ?_⟩
  intro le hle _
  rw [List.mem_singleton.1 hle]
  exact hc

/-- A witness from the model of a SAT call: the model gives values to the
latches of the cube (`prepare_query`, item (b)) and satisfies the clause
`¬cube` of the query, so every completion satisfies it. -/
theorem witness_of_model {cl src : Pred S} (hne : ∃ s, src s) (hcl : src ⊆ cl) :
    ∃ s, src s ∧ cl s := by
  obtain ⟨s, hs⟩ := hne
  exact ⟨s, hs, hcl s hs⟩

/-- **A witness from the pool.**  When the pool answers the query that ends
the eager push loop, the witness is the stored state of the entry:

    if(witness != nullptr)
    {
      ...
      *witness = std::make_shared<partial_assignmentt>(e->s);
    }

Every completion is a state of `F_m` and has a successor in the cube, which
violates the new clause `¬cube`; at least one completion is outside the
cube.  That is all that `witness_of_failed_push` and, afterwards,
`not_pushable_of_witness` need.  It is not true in general that every
completion satisfies the new clause (`Sanity.pool_witness_is_partial`). -/
theorem witness_of_hit (hn : Denotes ts n) (hg : e.Genuine n)
    (hf : e.InFrames ts f) {m : Nat} {cube : Pred S} (hit : e.Hits m cube) :
    e.src ⊆ f.F ts m ∧ (∃ s, e.src s ∧ ¬ cube s) ∧
      ∀ s, e.src s → ∃ s', ts.next s s' ∧ ¬ ¬ cube s' := by
  obtain ⟨hlevel, hdst, hout⟩ := hit
  obtain ⟨⟨i, hi⟩, hmodel⟩ := hg
  refine ⟨hf m hlevel, hout, ?_⟩
  intro s hs
  obtain ⟨hcon, hstep⟩ := hmodel s hs i hi
  exact ⟨n.step s i, (hn.next s _).2 ⟨i, hcon, rfl⟩,
    fun h => h (hdst _ hstep)⟩

end IC3
