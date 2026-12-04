/-
Module: The algorithm as a step relation

Author: generated for diffblue/hw-cbmc, src/new-ic3/ic3_solver.cpp

`Soundness.lean` and `Refutation.lean` prove the two verdicts correct *given*
the frame invariant and the obligation-queue invariant.  This module closes
that gap: it transcribes every state-changing action of `ic3_solvert::solve`,
`block_frame` and `propagate` into a step relation and proves that each one
preserves both invariants, starting from the initial configuration.

What a step constructor's hypotheses stand for is the *result of a SAT query*.
`Step.block`, for instance, carries a `Justified`, which is what the
`relative_induction` query delivers when it reports unsat.  The oracle is
therefore not modelled as a function at all: the proofs hold for any solver
whose answers mean what the implementation takes them to mean, and the
hypotheses are the audit obligations on the C++ side.

Heuristics are deliberately absent.  Which obligation the priority queue hands
out next, how `generalize` chooses literals to drop, the activity order, the
MIC early abort and the Bloom-filter subsumption test all influence *which*
step is taken, never whether a step is legal, so none of them can affect the
verdict.  That is a claim this module makes precise rather than assumes: the
queue is a plain list, and the clause a `block` step stores is arbitrary as
long as it is `Justified`.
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
the order would add detail without adding content. -/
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
specified by characterising the clause sets of the new frames (`hmem`), not by
computing them: clauses are state predicates, and the implementation's
bookkeeping — subsumption, the Bloom signature, the delta erase in
`propagate` — is detail the specification should not have to mirror. -/
inductive Step (ts : TS S) : Config S → Config S → Prop
  /-- `solve()`: `new_frame()` appends a frame.  The clauses are unchanged;
  only `depth` grows. -/
  | newFrame {c : Config S} {f' : Frames S}
      (hdepth : f'.depth = c.frames.depth + 1)
      (hmem : ∀ j d, d ∈ f'.lemmas j ↔ d ∈ c.frames.lemmas j) :
      Step ts c ⟨f', c.queue⟩
  /-- `block_frame`: `obligations.push({bad_cube.value(), k, 0})`.  The cube
  comes from `solve_bad(k)`, which lifts the satisfying state against the
  property clause, so every state of the cube is bad. -/
  | pushBad {c : Config S} {cube : Pred S} {k : Nat}
      (hbad : cube ⊆ ts.bad) :
      Step ts c ⟨c.frames, ⟨cube, k, 0⟩ :: c.queue⟩
  /-- `block_frame`: `if(is_blocked(cube, level)) continue;` — the obligation
  is discarded.  Nothing needs to be known about it. -/
  | drop {c : Config S} {o : Obligation S} {rest : List (Obligation S)}
      (hq : c.queue = o :: rest) :
      Step ts c ⟨c.frames, rest⟩
  /-- `block_frame`: a predecessor was found, so
  `obligations.push({pred.value(), level - 1, depth + 1})` and the obligation
  itself goes back on the queue.  `hlift` is the postcondition of
  `ic3_solvert::lift`. -/
  | pushPredecessor {c : Config S} {o : Obligation S} {rest : List (Obligation S)}
      {pred : Pred S}
      (hq : c.queue = o :: rest)
      (hlift : Obligation.LiftsInto ts pred o.cube) :
      Step ts c ⟨c.frames, ⟨pred, o.level - 1, o.depth + 1⟩ :: o :: rest⟩
  /-- `block_frame`: the obligation is inductively blocked, so
  `add_clause(level, negate_cube(generalized))`, and the cube is re-queued at
  `level + 1` to push the clause higher.

  `hjust` is what the two queries deliver: `init_intersects(cube)` returning
  false gives `ts.init ⊆ cl`, and `solve_relative(level - 1, cube)` returning
  unsat gives relative induction.  The clause `cl` is otherwise arbitrary,
  which is what makes every choice `generalize` could make admissible. -/
  | block {c : Config S} {o : Obligation S} {rest : List (Obligation S)}
      {f' : Frames S} {cl : Pred S} {level' : Nat}
      (hq : c.queue = o :: rest)
      (hjust : Justified ts c.frames cl o.level)
      (hdepth : f'.depth = c.frames.depth)
      (hmem : ∀ j d, d ∈ f'.lemmas j ↔
        (d ∈ c.frames.lemmas j ∨ (j = o.level ∧ d = cl))) :
      Step ts c ⟨f', ⟨o.cube, level', o.depth⟩ :: rest⟩
  /-- `block_frame`: the `level == 0` branch, which blocks and does *not*
  re-queue.  A level-0 clause needs no relative induction, and `Justified`
  asks for none when the level is 0. -/
  | blockAtZero {c : Config S} {o : Obligation S} {rest : List (Obligation S)}
      {f' : Frames S} {cl : Pred S}
      (hq : c.queue = o :: rest)
      (hlevel : o.level = 0)
      (hinit : ts.init ⊆ cl)
      (hdepth : f'.depth = c.frames.depth)
      (hmem : ∀ j d, d ∈ f'.lemmas j ↔ (d ∈ c.frames.lemmas j ∨ (j = 0 ∧ d = cl))) :
      Step ts c ⟨f', rest⟩
  /-- `propagate()`: a clause moves from level `i` to level `i + 1` because
  the query `F_i ∧ T ∧ cube'` came back unsat. -/
  | propagate {c : Config S} {f' : Frames S} {i : Nat} {cl : Pred S}
      (hcl : cl ∈ c.frames.lemmas i)
      (hquery : ∀ s s', c.frames.F ts i s → ts.next s s' → cl s')
      (hdepth : f'.depth = c.frames.depth)
      (hmem : ∀ j d, d ∈ f'.lemmas j ↔
        ((d ∈ c.frames.lemmas j ∧ ¬ (j = i ∧ d = cl)) ∨ (j = i + 1 ∧ d = cl))) :
      Step ts c ⟨f', c.queue⟩

/-- Storing one justified clause preserves the frame invariant. -/
private theorem invariant_of_addLemma {f f' : Frames S} {cl : Pred S} {L : Nat}
    (inv : Invariant f ts) (hjust : Justified ts f cl L)
    (hmem : ∀ j d, d ∈ f'.lemmas j ↔ (d ∈ f.lemmas j ∨ (j = L ∧ d = cl))) :
    Invariant f' ts := by
  refine inv.of_strengthening ?_ (fun j => Frames.F_subset_of_addLemma hmem j)
  intro j d hd
  rcases (hmem j d).1 hd with hold | ⟨hjL, hdcl⟩
  · exact Or.inl hold
  · exact Or.inr (by rw [hdcl, hjL]; exact hjust)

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
    exact ⟨hv.frames_invariant, fun o ho => hv.queue_sound o (by rw [hq]; exact List.mem_cons_of_mem _ ho)⟩
  | @pushPredecessor o rest pred hq hlift =>
    refine ⟨hv.frames_invariant, ?_⟩
    intro o' ho'
    have hoq : o ∈ c.queue := by rw [hq]; simp
    rcases List.mem_cons.1 ho' with rfl | ho'
    · exact Obligation.sound_predecessor (hv.queue_sound o hoq) hlift
    · exact hv.queue_sound o' (by rw [hq]; exact ho')
  | @block o rest f' cl level' hq hjust hdepth hmem =>
    refine ⟨invariant_of_addLemma hv.frames_invariant hjust hmem, ?_⟩
    intro o' ho'
    have hoq : o ∈ c.queue := by rw [hq]; simp
    rcases List.mem_cons.1 ho' with rfl | ho'
    · exact Obligation.sound_requeue (hv.queue_sound o hoq) _
    · exact hv.queue_sound o' (by rw [hq]; exact List.mem_cons_of_mem _ ho')
  | @blockAtZero o rest f' cl hq hlevel hinit hdepth hmem =>
    refine ⟨invariant_of_addLemma hv.frames_invariant
      (cl := cl) (L := 0) ⟨hinit, by intro j' hj'; exact absurd hj' (by omega)⟩
      hmem, ?_⟩
    exact fun o ho => hv.queue_sound o (by rw [hq]; exact List.mem_cons_of_mem _ ho)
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

/-- Every configuration the engine can reach is valid. -/
theorem valid_of_reachable {c : Config S} (h : Steps ts (Config.start S) c) : Valid ts c :=
  h.preserves_valid Config.start_valid

/-! ## The verdicts, end to end -/

/-- **`PROVED` is correct.**  If the engine reaches a configuration in which
`propagate()` finds an empty delta at a level `1 ≤ i ≤ depth` and
`block_frame` has blocked the bad states at the top frame, the property holds.

Both remaining hypotheses are results of SAT queries, not claims about the
implementation's bookkeeping: `hbad` is `solve_bad(k)` reporting unsat, and
`hconv` is the `frame_clauses[i].empty()` test. -/
theorem safe_of_run {c : Config S} (hrun : Steps ts (Config.start S) c)
    (hbad : BadBlocked c.frames ts) {i : Nat}
    (hlow : 1 ≤ i) (hhigh : i ≤ c.frames.depth) (hconv : c.frames.lemmas i = []) :
    Safe ts :=
  safe_of_converged (valid_of_reachable hrun).frames_invariant hbad hlow hhigh hconv

/-- **`REFUTED` is correct.**  If the engine reaches a configuration whose
queue holds an obligation with an initial state in its cube — the
`init_intersects(cube)` test in `block_frame` — then the system has a genuine
counterexample with `depth + 1` states. -/
theorem counterexample_of_run {c : Config S} (hrun : Steps ts (Config.start S) c)
    {o : Obligation S} (ho : o ∈ c.queue) {s : S} (hs : o.cube s) (hinit : ts.init s) :
    Counterexample ts (o.depth + 1) :=
  counterexample_of_initial_obligation ((valid_of_reachable hrun).queue_sound o ho) hs hinit

end IC3
