/-
Module: The algorithm as a step relation

Author: generated for diffblue/hw-cbmc, src/ic3/ic3_solver.cpp

`Soundness.lean` and `Refutation.lean` prove the two verdicts correct *given*
the frame invariant and the obligation-queue invariant.  This module closes
that gap: it transcribes every state-changing action of `ic3_solvert::solve`,
`block_frame`, `propagate` and `ctg_down` into a step relation and proves that each one
preserves both invariants, starting from the initial configuration.

What a step constructor's hypotheses stand for is the *result of a SAT query*.
`Step.block`, for instance, carries a `Justified`, which is what the
`relative_induction` query delivers when it reports unsat.  The oracle is
therefore not modelled as a function at all: the proofs hold for any solver
whose answers mean what the implementation takes them to mean, and the
hypotheses are the audit obligations on the C++ side.

A constructor hypothesis must state *exactly* what the implementation has in
hand at that point — no more.  Demanding more is the dangerous direction: the
real transition then fails to be an instance of `Step` at all, and the
soundness theorems quietly stop applying to the shipped code, with nothing in
the build to show it.  `Justified` is weakened for precisely this reason (see
`Frames.lean`), and the frame updates below are stated as a one-directional
provenance plus a containment, rather than as an exact description of the new
clause sets, so that the clause *deletion* in `add_clause` is covered:

    // Remove clauses the new one subsumes; they are at levels <= level,
    cls.erase(std::remove_if(...), cls.end());

Heuristics are deliberately absent.  Which obligation the priority queue hands
out next, how `generalize` chooses literals to drop, the activity order, the
MIC early abort and the Bloom-filter subsumption test all influence *which*
step is taken, never whether a step is legal, so none of them can affect the
verdict.  That is a claim this module makes precise rather than assumes: the
queue is a plain list from which a step may take any member, and the clause a
`block` step stores is arbitrary as long as it is `Justified`.
-/

import IC3.Frames
import IC3.Refutation
import IC3.Soundness

namespace IC3

variable {S : Type} {ts : TS S}

/-- The engine's mutable state: the frames (`frame_clauses` and the per-level
solvers derived from them) and the obligation queue.

The queue is a list, not a priority queue: `Obligation.sound_requeue` already
shows that the level a cube is queued at cannot affect soundness, so modelling
the order would add detail without adding content.

For this abstraction to cover the implementation, the steps that consume an
obligation must be able to take *any* queued obligation, not only the head of
the list: `std::priority_queue` with `std::greater` pops the minimum level,
which after a re-queue is in general not the obligation pushed last.  So these
steps take `hq : c.queue.Perm (o :: rest)` rather than an equation, and
`Step.pop_any` supplies it for every `o ∈ c.queue`. -/
structure Config (S : Type) where
  /-- The frame sequence. -/
  frames : Frames S
  /-- The pending proof obligations. -/
  queue : List (Obligation S)

/-- A configuration is valid when the frame invariant holds and every queued
obligation really does reach a bad state in its `depth` transitions. -/
structure Valid (ts : TS S) (c : Config S) : Prop where
  /-- The frame invariant of `IC3.Invariant`. -/
  frames_invariant : Invariant c.frames ts
  /-- The obligation-queue invariant of `IC3.Obligation.Sound`. -/
  queue_sound : ∀ o ∈ c.queue, o.Sound ts

/-- The initial configuration: one frame, no clauses, no obligations.

`ic3_solvert`'s constructor builds the base CNF and creates `F_0`; the
obligation queue is local to `block_frame` and starts empty. -/
def Config.start (S : Type) : Config S where
  frames := { depth := 0, lemmas := fun _ => [], lemmas_empty_above := fun _ _ => rfl }
  queue := []

theorem Config.start_valid : Valid ts (Config.start S) where
  frames_invariant :=
    { lemmas_hold_initially := by intro _ _ hc; exact absurd hc (by simp [Config.start])
      lemmas_relatively_inductive := by
        intro _ _ hc; exact absurd hc (by simp [Config.start]) }
  queue_sound := by intro _ ho; exact absurd ho (by simp [Config.start])

/-- One state-changing action of the engine.

Each constructor names the C++ statement it transcribes.  A frame update is
described by two facts only — where each surviving clause came from
(`hprov`), and that no state was added to any frame (`hshrink`) — so that the
whole of `add_clause` is covered: the append, the deletion of subsumed
clauses, and the early return when the new clause is already subsumed.

`hshrink` is an **audit obligation**, not something the model can prove. For
the deletion it amounts to "the clause that subsumes implies the clause that
was deleted", i.e. the step from `subsumes`'s sorted-vector inclusion to
semantic implication. Clauses here are opaque state predicates, so that step
has no vocabulary in this model; it is discharged by inspecting `subsumes`
and `negate_cube`, and a cube/clause syntax layer is what would turn it into
a theorem. -/
inductive Step (ts : TS S) : Config S → Config S → Prop
  /-- `solve()`: `new_frame()` appends a frame.  The clauses are unchanged;
  only `depth` grows. -/
  | newFrame {c : Config S} {f' : Frames S}
      (hdepth : f'.depth = c.frames.depth + 1)
      (hmem : ∀ j d, d ∈ f'.lemmas j ↔ d ∈ c.frames.lemmas j) :
      Step ts c ⟨f', c.queue⟩
  /-- `block_frame`: `obligations.push({bad_cube.value(), k, 0})`.  The cube
  comes from `solve_bad(k)`, which lifts the satisfying state against the
  property clause, so every state of the cube is bad (`bad_of_query` in
  `Lift.lean`).

  Nothing is said about `F_k`.  The state that the level-`k` solver returns
  is in `F_k`, but `lift` widens it to a cube, and the cube is not: lifting
  drops literals, among them ones that a frame clause needs. -/
  | pushBad {c : Config S} {cube : Pred S} {k : Nat}
      (hbad : cube ⊆ ts.bad) :
      Step ts c ⟨c.frames, ⟨cube, k, 0⟩ :: c.queue⟩
  /-- `block_frame`: `if(is_blocked(cube, level)) continue;` — the obligation
  is discarded.  Nothing needs to be known about it: a wrongly dropped
  obligation costs a repeated `solve_bad(k)`, never a wrong verdict, which is
  why `is_blocked`'s incompleteness cannot hurt. -/
  | drop {c : Config S} {o : Obligation S} {rest : List (Obligation S)}
      (hq : c.queue.Perm (o :: rest)) :
      Step ts c ⟨c.frames, rest⟩
  /-- `block_frame`: a predecessor was found, so
  `obligations.push({pred.value(), level - 1, depth + 1})` and the obligation
  itself goes back on the queue.

  `hlift` is the postcondition of `ic3_solvert::lift`, which
  `liftsInto_of_query` in `Lift.lean` derives from the lifting query.
  `hlevel` records that
  `solve_relative` is only reached when `level > 0` — the `level == 0` case is
  dispatched to `blockAtZero` above it — without which the relation would
  admit a level-0 obligation re-pushing itself at level `0 - 1 = 0` forever.
  As for `pushBad`, the lifted cube `pred` need not lie in `F_{level-1}`,
  and nothing here says that it does. -/
  | pushPredecessor {c : Config S} {o : Obligation S} {rest : List (Obligation S)}
      {pred : Pred S}
      (hq : c.queue.Perm (o :: rest))
      (hlevel : 0 < o.level)
      (hlift : Obligation.LiftsInto ts pred o.cube) :
      Step ts c ⟨c.frames, ⟨pred, o.level - 1, o.depth + 1⟩ :: o :: rest⟩
  /-- `block_frame`: the obligation is inductively blocked, so
  `add_clause(push_to, negate_cube(generalized))`, and the cube is re-queued at
  `push_to + 1`.

  The clause is first justified at `level`: `init_intersects(cube)` returning
  false gives `ts.init ⊆ cl`, and `solve_relative(level - 1, cube)` returning
  unsat gives relative induction.  Then the eager-push loop
  `while(push_to < k && relative_induction(push_to, generalized))
  push_to++` raises the storage level `m = push_to` one step at a time, and
  each successful query is exactly the relative induction that `Justified`
  asks for at the next level.  So the step only needs the final `Justified cl m`
  with `level ≤ m`; `m = level` is the loop running zero times.  The clause
  `cl` is otherwise arbitrary, which is what makes every choice `generalize`
  could make admissible. -/
  | block {c : Config S} {o : Obligation S} {rest : List (Obligation S)}
      {f' : Frames S} {cl : Pred S} {m level' : Nat}
      (hq : c.queue.Perm (o :: rest))
      (hm : o.level ≤ m)
      (hjust : Justified ts c.frames cl m)
      (hdepth : f'.depth = c.frames.depth)
      (hprov : ∀ j, ∀ d ∈ f'.lemmas j,
        d ∈ c.frames.lemmas j ∨ (j = m ∧ d = cl))
      (hshrink : ∀ j, f'.F ts j ⊆ c.frames.F ts j) :
      Step ts c ⟨f', ⟨o.cube, level', o.depth⟩ :: rest⟩
  /-- `block_frame`: the `level == 0` branch, which blocks and does *not*
  re-queue.  A level-0 clause needs no relative induction, and `Justified`
  asks for none when the level is 0. -/
  | blockAtZero {c : Config S} {o : Obligation S} {rest : List (Obligation S)}
      {f' : Frames S} {cl : Pred S}
      (hq : c.queue.Perm (o :: rest))
      (hlevel : o.level = 0)
      (hinit : ts.init ⊆ cl)
      (hdepth : f'.depth = c.frames.depth)
      (hprov : ∀ j, ∀ d ∈ f'.lemmas j, d ∈ c.frames.lemmas j ∨ (j = 0 ∧ d = cl))
      (hshrink : ∀ j, f'.F ts j ⊆ c.frames.F ts j) :
      Step ts c ⟨f', rest⟩
  /-- `ctg_down`: the CTG branch stores a clause and leaves the obligation
  queue alone.

      if(relative_induction(level - 1, predecessor, &pred_pred, false))
      {
        add_clause(level, negate_cube(core));

  `ctg_down(level, cand)` has found a predecessor in `F_level` of the
  candidate cube, and `init_intersects(predecessor)` is false.  The query
  against `F_{level-1}` coming back unsat makes `negate_cube(core)`
  `Justified` at `level` (`justified_of_core` with `j + 1 = level`), and
  that is the level it is stored at.  EXCTG is two more steps of the same
  kind: the predecessor's predecessor, found by the query that failed, is
  checked against `F_{level-2}` and blocked at `level - 1`, and the retry of
  the predecessor against `F_{level-1}`, which now contains that clause, is
  blocked at `level`.  The query of each step runs against the frames as
  they are at that step, i.e., after the earlier CTG clauses, which is what
  `hjust` refers to.

  The obligation that `generalize` is working for has been popped from the
  C++ queue already, but it is still in the model's queue: the model consumes
  it in the `block` step that follows.  So the queue is unchanged here.  That
  `block` step needs its clause `Justified` against the frames *after* the
  CTG clauses, while the query that produced it may have run before them;
  `Justified.of_steps` carries it over.

  The frame update is that of `Step.block`, so the deletion of subsumed
  clauses and the redundancy early return of `add_clause` are covered in
  the same way. -/
  | ctg {c : Config S} {f' : Frames S} {cl : Pred S} {m : Nat}
      (hjust : Justified ts c.frames cl m)
      (hdepth : f'.depth = c.frames.depth)
      (hprov : ∀ j, ∀ d ∈ f'.lemmas j,
        d ∈ c.frames.lemmas j ∨ (j = m ∧ d = cl))
      (hshrink : ∀ j, f'.F ts j ⊆ c.frames.F ts j) :
      Step ts c ⟨f', c.queue⟩
  /-- `propagate()`: a clause moves from level `i` to level `i + 1` because
  the query `F_i ∧ T ∧ cube'` came back unsat.  Here the new clause sets are
  described exactly, since no subsumption is involved. -/
  | propagate {c : Config S} {f' : Frames S} {i : Nat} {cl : Pred S}
      (hcl : cl ∈ c.frames.lemmas i)
      (hquery : ∀ s s', c.frames.F ts i s → ts.next s s' → cl s')
      (hdepth : f'.depth = c.frames.depth)
      (hmem : ∀ j d, d ∈ f'.lemmas j ↔
        ((d ∈ c.frames.lemmas j ∧ ¬ (j = i ∧ d = cl)) ∨ (j = i + 1 ∧ d = cl))) :
      Step ts c ⟨f', c.queue⟩

/-- **Every step preserves validity.**  This is the theorem that connects the
implementation's actions to the hypotheses of `safe_of_converged` and
`counterexample_of_initial_obligation`. -/
theorem Step.preserves_valid {c c' : Config S} (hv : Valid ts c) (hstep : Step ts c c') :
    Valid ts c' := by
  cases hstep with
  | @newFrame f' hdepth hmem =>
    refine ⟨?_, hv.queue_sound⟩
    refine hv.frames_invariant.of_strengthening (fun j d hd => Or.inl ((hmem j d).1 hd)) ?_
    exact fun j s hs => (Frames.F_eq_of_newFrame hmem j s).1 hs
  | @pushBad cube k hbad =>
    refine ⟨hv.frames_invariant, ?_⟩
    intro o ho
    rcases List.mem_cons.1 ho with rfl | ho
    · exact Obligation.sound_bad hbad
    · exact hv.queue_sound o ho
  | @drop o rest hq =>
    exact ⟨hv.frames_invariant,
      fun o ho => hv.queue_sound o (hq.mem_iff.2 (List.mem_cons_of_mem _ ho))⟩
  | @pushPredecessor o rest pred hq hlevel hlift =>
    refine ⟨hv.frames_invariant, ?_⟩
    intro o' ho'
    have hoq : o ∈ c.queue := hq.mem_iff.2 (by simp)
    rcases List.mem_cons.1 ho' with rfl | ho'
    · exact Obligation.sound_predecessor (hv.queue_sound o hoq) hlift
    · exact hv.queue_sound o' (hq.mem_iff.2 ho')
  | @block o rest f' cl m level' hq hm hjust hdepth hprov hshrink =>
    refine ⟨hv.frames_invariant.of_strengthening ?_ hshrink, ?_⟩
    · intro j d hd
      rcases hprov j d hd with hold | ⟨hjl, hdcl⟩
      · exact Or.inl hold
      · exact Or.inr (by rw [hdcl, hjl]; exact hjust)
    · intro o' ho'
      have hoq : o ∈ c.queue := hq.mem_iff.2 (by simp)
      rcases List.mem_cons.1 ho' with rfl | ho'
      · exact Obligation.sound_requeue (hv.queue_sound o hoq) _
      · exact hv.queue_sound o' (hq.mem_iff.2 (List.mem_cons_of_mem _ ho'))
  | @ctg f' cl m hjust hdepth hprov hshrink =>
    refine ⟨hv.frames_invariant.of_strengthening ?_ hshrink, hv.queue_sound⟩
    intro j d hd
    rcases hprov j d hd with hold | ⟨hjl, hdcl⟩
    · exact Or.inl hold
    · exact Or.inr (by rw [hdcl, hjl]; exact hjust)
  | @blockAtZero o rest f' cl hq hlevel hinit hdepth hprov hshrink =>
    refine ⟨hv.frames_invariant.of_strengthening ?_ hshrink, ?_⟩
    · intro j d hd
      rcases hprov j d hd with hold | ⟨hj0, hdcl⟩
      · exact Or.inl hold
      · exact Or.inr (by
          rw [hdcl, hj0]
          exact ⟨hinit, by intro j' hj'; exact absurd hj' (by omega)⟩)
    · exact fun o ho => hv.queue_sound o (hq.mem_iff.2 (List.mem_cons_of_mem _ ho))
  | @propagate f' i cl hcl hquery hdepth hmem =>
    refine ⟨?_, hv.queue_sound⟩
    refine hv.frames_invariant.of_strengthening ?_ (fun j => Frames.F_subset_of_push hmem j)
    intro j d hd
    rcases (hmem j d).1 hd with ⟨hold, -⟩ | ⟨hji, hdcl⟩
    · exact Or.inl hold
    · refine Or.inr ⟨?_, ?_⟩
      · rw [hdcl]; exact hv.frames_invariant.lemmas_hold_initially _ _ hcl
      · intro j' hj' s s' hs _ step
        rw [hdcl]
        have hij : j' = i := by omega
        exact hquery s s' (by rw [← hij]; exact hs) step

/-- **Any queued obligation can be popped.**  Whatever order the priority queue
uses, the obligation `obligations.top()` returns is a member of the queue, and
the queue-consuming steps (`drop`, `pushPredecessor`, `block`, `blockAtZero`)
accept it, with the remaining obligations in any order. -/
theorem Step.pop_any {c : Config S} {o : Obligation S} (ho : o ∈ c.queue) :
    ∃ rest, c.queue.Perm (o :: rest) := by
  obtain ⟨front, back, h⟩ := List.append_of_mem ho
  exact ⟨front ++ back, h ▸ List.perm_middle⟩

/-- No step removes a frame: `depth` never decreases. -/
theorem Step.depth_le {c c' : Config S} (hstep : Step ts c c') :
    c.frames.depth ≤ c'.frames.depth := by
  cases hstep with
  | @newFrame f' hdepth _ =>
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq hdepth.symm)
  | pushBad _ => exact Nat.le_refl _
  | drop _ => exact Nat.le_refl _
  | pushPredecessor _ _ _ => exact Nat.le_refl _
  | @block o rest f' cl m level' _ _ _ hdepth _ _ => exact Nat.le_of_eq hdepth.symm
  | @ctg f' cl m _ hdepth _ _ => exact Nat.le_of_eq hdepth.symm
  | @blockAtZero o rest f' cl _ _ _ hdepth _ _ => exact Nat.le_of_eq hdepth.symm
  | @propagate f' i cl _ _ hdepth _ => exact Nat.le_of_eq hdepth.symm

/-- A step that does not append a frame only removes states from the frames.

For the two blocking steps and `ctg` this is their `hshrink` hypothesis; for
`propagate` it is a consequence of the clause move; the three queue-only
steps do not touch the frames at all. -/
theorem Step.frames_shrink {c c' : Config S} (hstep : Step ts c c')
    (hdepth : c'.frames.depth = c.frames.depth) :
    ∀ j, c'.frames.F ts j ⊆ c.frames.F ts j := by
  cases hstep with
  | @newFrame f' hd _ => exact absurd (hd.symm.trans hdepth) (by omega)
  | pushBad _ => exact fun j => Pred.subset_refl _
  | drop _ => exact fun j => Pred.subset_refl _
  | pushPredecessor _ _ _ => exact fun j => Pred.subset_refl _
  | block _ _ _ _ _ hshrink => exact hshrink
  | ctg _ _ _ hshrink => exact hshrink
  | blockAtZero _ _ _ _ _ hshrink => exact hshrink
  | @propagate f' i cl _ _ _ hmem => exact fun j => Frames.F_subset_of_push hmem j

/-- Reflexive-transitive closure of `Step`: the configurations the engine can
be in after any number of actions. -/
inductive Steps (ts : TS S) : Config S → Config S → Prop
  | refl {c : Config S} : Steps ts c c
  | tail {c c' c'' : Config S} (hs : Steps ts c c') (h : Step ts c' c'') : Steps ts c c''

/-- Validity is an invariant of the whole run. -/
theorem Steps.preserves_valid {c c' : Config S} (hv : Valid ts c) (hsteps : Steps ts c c') :
    Valid ts c' := by
  induction hsteps with
  | refl => exact hv
  | tail _ h ih => exact h.preserves_valid ih

/-- Runs compose. -/
theorem Steps.trans {c c' c'' : Config S} (h₁ : Steps ts c c') (h₂ : Steps ts c' c'') :
    Steps ts c c'' := by
  induction h₂ with
  | refl => exact h₁
  | tail _ h ih => exact Steps.tail ih h

theorem Steps.depth_le {c c' : Config S} (hsteps : Steps ts c c') :
    c.frames.depth ≤ c'.frames.depth := by
  induction hsteps with
  | refl => exact Nat.le_refl _
  | tail _ h ih => exact Nat.le_trans ih h.depth_le

/-- **`BadBlocked` survives a run that appends no frame.**

This is what connects the program point where `block_frame(k)` establishes
that the top frame excludes the bad states to the point, several clause moves
later inside `propagate()`, where convergence is tested. -/
theorem Steps.badBlocked {c c' : Config S} (hsteps : Steps ts c c')
    (hbad : BadBlocked c.frames ts) :
    c'.frames.depth = c.frames.depth → BadBlocked c'.frames ts := by
  induction hsteps with
  | refl => exact fun _ => hbad
  | @tail c₁ c₂ hs h ih =>
    intro he
    -- Depth never decreases, so equal endpoints force every step to keep it.
    have h1 : c.frames.depth ≤ c₁.frames.depth := hs.depth_le
    have h2 : c₁.frames.depth ≤ c₂.frames.depth := h.depth_le
    have e1 : c₁.frames.depth = c.frames.depth := by omega
    have e2 : c₂.frames.depth = c₁.frames.depth := by omega
    exact BadBlocked.of_shrink (ih e1) e2 (h.frames_shrink e2)

/-- A run that appends no frame only removes states from the frames. -/
theorem Steps.frames_shrink {c c' : Config S} (hsteps : Steps ts c c') :
    c'.frames.depth = c.frames.depth → ∀ j, c'.frames.F ts j ⊆ c.frames.F ts j := by
  induction hsteps with
  | refl => exact fun _ j => Pred.subset_refl _
  | @tail c₁ c₂ hs h ih =>
    intro hdepth
    have h1 : c.frames.depth ≤ c₁.frames.depth := hs.depth_le
    have h2 : c₁.frames.depth ≤ c₂.frames.depth := h.depth_le
    have e1 : c₁.frames.depth = c.frames.depth := by omega
    have e2 : c₂.frames.depth = c₁.frames.depth := by omega
    exact fun j s hs₂ => ih e1 j s (h.frames_shrink e2 j s hs₂)

/-- **A query answer stays valid across the CTG clauses of `generalize`.**

`block_frame` stores the clause that `generalize` returns, or the one the
eager-push loop raised, at the end of the `block` step.  With CTG enabled,
the query behind that clause may have run before `ctg_down` stored further
clauses (`Step.ctg`): the last successful literal drop of MIC can be followed
by failed ones that block counterexamples to generalization, and when no
drop succeeds the clause is the core of `solve_relative(level - 1, cube)`
itself.  Those steps append no frame, so the answer is still a `Justified`
against the frames that `Step.block` takes. -/
theorem Justified.of_steps {c c' : Config S} {cl : Pred S} {m : Nat}
    (hjust : Justified ts c.frames cl m) (hsteps : Steps ts c c')
    (hdepth : c'.frames.depth = c.frames.depth) :
    Justified ts c'.frames cl m :=
  hjust.of_shrink (hsteps.frames_shrink hdepth)

/-- Every configuration the engine can reach is valid. -/
theorem valid_of_reachable {c : Config S} (h : Steps ts (Config.start S) c) : Valid ts c :=
  h.preserves_valid Config.start_valid

/-! ## The verdicts, end to end -/

/-- **`PROVED` is correct.**  If the engine reaches a configuration in which
`propagate()` finds an empty delta at a level `1 ≤ i ≤ depth` and the bad
states are blocked at the top frame, the property holds.

Both remaining hypotheses are results of SAT queries, not claims about the
implementation's bookkeeping: `hbad` is `solve_bad(k)` reporting unsat, and
`hconv` is the `frame_clauses[i].empty()` test.  `safe_of_run_after_block`
below is the form that matches *when* the implementation knows each of
them. -/
theorem safe_of_run {c : Config S} (hrun : Steps ts (Config.start S) c)
    (hbad : BadBlocked c.frames ts) {i : Nat}
    (hlow : 1 ≤ i) (hhigh : i ≤ c.frames.depth) (hconv : c.frames.lemmas i = []) :
    Safe ts :=
  safe_of_converged (valid_of_reachable hrun).frames_invariant hbad hlow hhigh hconv

/-- **`PROVED` is correct, with each hypothesis taken where the engine
actually has it.**

`block_frame(k)` returns without a verdict, which is where `solve_bad(k)`
reports unsat and so where `hbad` holds.  `solve()` then runs `propagate()`,
whose clause moves are the steps of `hprop`, and only then tests
`frame_clauses[i].empty()`.  `hdepth` is what distinguishes those moves from
a `new_frame()`: `propagate` never appends a frame, and appending one would
indeed invalidate `hbad`. -/
theorem safe_of_run_after_block {c c' : Config S}
    (hrun : Steps ts (Config.start S) c) (hbad : BadBlocked c.frames ts)
    (hprop : Steps ts c c') (hdepth : c'.frames.depth = c.frames.depth)
    {i : Nat} (hlow : 1 ≤ i) (hhigh : i ≤ c'.frames.depth)
    (hconv : c'.frames.lemmas i = []) : Safe ts :=
  safe_of_run (hrun.trans hprop) (hprop.badBlocked hbad hdepth) hlow hhigh hconv

/-- **`REFUTED` is correct.**  If the engine reaches a configuration whose
queue holds an obligation with an initial state in its cube — the
`init_intersects(cube)` test in `block_frame` — then the system has a genuine
counterexample with `depth + 1` states.

"Genuine" is relative to `ts`.  It is a counterexample of the design only if
the design is faithfully an instance of `TS`, which requires that the
initial-state constraint mentions no input (see `TS`); for `--reset` it does
not hold, and the engine's `REFUTED` can be wrong
(`regression/ebmc/ic3/reset1`). -/
theorem counterexample_of_run {c : Config S} (hrun : Steps ts (Config.start S) c)
    {o : Obligation S} (ho : o ∈ c.queue) {s : S} (hs : o.cube s) (hinit : ts.init s) :
    Counterexample ts (o.depth + 1) :=
  counterexample_of_initial_obligation ((valid_of_reachable hrun).queue_sound o ho) hs hinit

end IC3
