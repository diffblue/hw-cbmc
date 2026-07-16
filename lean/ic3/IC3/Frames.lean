/-
Module: Frames

Author: generated for diffblue/hw-cbmc, src/ic3/ic3_solver.cpp

The frame sequence `F_0, F_1, …, F_depth` and the three invariants that the
engine maintains.  The representation follows the implementation's *delta*
encoding, quoted from `ic3_solver.h`:

    Frames are kept as deltas: a clause stored at level j holds in
    F_i for all i <= j, and the solver for level i contains the
    clauses of all levels >= i. F_0 additionally contains the initial
    state constraint.

Modelling that encoding directly, rather than keeping a separate set per
frame, pays off twice: monotonicity of the frame sequence (`F_mono`) becomes a
theorem about the representation instead of an invariant that the code has to
maintain, and so does the step property `F_i ∧ T ⊆ F_{i+1}`
(`next_mem_succ`).
-/

import IC3.Basic

namespace IC3

variable {S : Type}

/-- The frame sequence, in the implementation's delta encoding.

`lemmas j` is the list of clauses stored at level `j`, each as the set of
states it *permits* (a clause is the negation of a blocked cube, so the
permitted set is the complement of that cube).  This mirrors
`ic3_solvert::frame_clauses`. -/
structure Frames (S : Type) where
  /-- The highest level, `k` in `ic3_solvert::solve`. -/
  depth : Nat
  /-- The clauses stored at each level, by the set of states each permits. -/
  lemmas : Nat → List (Pred S)
  /-- `frame_clauses` has `depth + 1` entries; there is nothing above. -/
  lemmas_empty_above : ∀ j, depth < j → lemmas j = []

namespace Frames

/-- `F f ts i` is the frame `F_i`: the states that satisfy every clause stored
at level `i` or above, and, at level 0, the initial-state constraint. -/
def F (f : Frames S) (ts : TS S) (i : Nat) : Pred S :=
  fun s => (i = 0 → ts.init s) ∧ ∀ j, i ≤ j → ∀ c ∈ f.lemmas j, c s

variable {f : Frames S} {ts : TS S}

/-- The frames are monotonically weaker: `F_i ⊆ F_j` for `i ≤ j`.

In the delta encoding this holds by construction — a higher level is
constrained by fewer clauses — so the engine never has to do anything to
maintain it. -/
theorem F_mono {i j : Nat} (hij : i ≤ j) : f.F ts i ⊆ f.F ts j := by
  intro s ⟨hinit, hcl⟩
  refine ⟨?_, fun j' hj' => hcl j' (Nat.le_trans hij hj')⟩
  -- `j = 0` forces `i = 0`, and then the initial-state constraint is available.
  intro hj0
  exact hinit (by omega)

/-- A state of `F_i` satisfies every clause at level `i` or above. -/
theorem lemma_mem {i j : Nat} {c : Pred S} {s : S}
    (hs : f.F ts i s) (hij : i ≤ j) (hc : c ∈ f.lemmas j) : c s :=
  hs.2 j hij c hc

end Frames

/-- The invariants the engine maintains *at every step*.  Each one
corresponds to a specific check in `ic3_solver.cpp`; see the field
documentation.

Note what is *not* here: nothing requires a clause at level 0 to be
relatively inductive.  `block_frame` adds a clause at level 0 knowing only
that the cube is disjoint from the initial states
(`if(level == 0) { add_clause(0, negate_cube(cube)); continue; }`), and
`next_mem_succ` below shows that this is enough.

The property "the top frame excludes the bad states" is deliberately *not* a
field: `new_frame()` invalidates it, and `block_frame(k)` re-establishes it.
It is a separate predicate, `BadBlocked`. -/
structure Invariant (f : Frames S) (ts : TS S) : Prop where
  /-- Every stored clause holds in every initial state.

  The engine guarantees this by never blocking a cube that intersects the
  initial states: `block_frame` tests `init_intersects(cube)` before blocking,
  and `generalize`/`ctg_down` re-establish it with `repair_init`. -/
  lemmas_hold_initially : ∀ j, ∀ c ∈ f.lemmas j, ts.init ⊆ c
  /-- Every clause stored at a level `j + 1` is inductive relative to `F_j`.

  This is the postcondition of the `relative_induction` query that justified
  adding the clause: `block_frame` adds the generalized clause at `level`
  after `solve_relative(level - 1, cube)` reported unsat. -/
  lemmas_relatively_inductive :
    ∀ j, ∀ c ∈ f.lemmas (j + 1), ∀ s s', f.F ts j s → ts.next s s' → c s'

/-- The top frame excludes the bad states.

Established by `block_frame(k)` returning without a verdict: at that point
`solve_bad(k)` is unsat.  Invalidated by `new_frame()`, which is why this is
not a field of `Invariant`. -/
def BadBlocked (f : Frames S) (ts : TS S) : Prop :=
  ∀ s, f.F ts f.depth s → ¬ ts.bad s

namespace Invariant

variable {f : Frames S} {ts : TS S}

/-- The initial states are contained in `F_0`. -/
theorem init_subset_F_zero (inv : Invariant f ts) : ts.init ⊆ f.F ts 0 :=
  fun _ hs => ⟨fun _ => hs, fun j _ c hc => inv.lemmas_hold_initially j c hc _ hs⟩

/-- The step property: a successor of a state of `F_i` lies in `F_{i+1}`.

Like monotonicity, this is a consequence of the delta encoding: every clause
of `F_{i+1}` sits at some level `j + 1` with `i ≤ j`, so `F_i ⊆ F_j` lets the
clause's relative-induction hypothesis be discharged. -/
theorem next_mem_succ (inv : Invariant f ts) {i : Nat} {s s' : S}
    (hs : f.F ts i s) (step : ts.next s s') : f.F ts (i + 1) s' := by
  refine ⟨by omega, ?_⟩
  intro j hj c hc
  -- `i + 1 ≤ j`, so `j = j' + 1` with `i ≤ j'`.
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact inv.lemmas_relatively_inductive j' c hc s s' (Frames.F_mono (by omega) s hs) step

end Invariant

namespace BadBlocked

variable {f : Frames S} {ts : TS S}

/-- Every frame at or below `depth` excludes the bad states. -/
theorem excludes_bad (hbad : BadBlocked f ts) {i : Nat} (hi : i ≤ f.depth) :
    ∀ s, f.F ts i s → ¬ ts.bad s :=
  fun s hs => hbad s (Frames.F_mono hi s hs)

/-- An update that keeps the depth and only removes states preserves the
property.

This is what carries `BadBlocked` from the program point where
`block_frame(k)` establishes it — `solve_bad(k)` unsat — across the clause
moves of `propagate()` to the point where `frame_clauses[i].empty()` is
tested.  Without it the two facts `safe_of_converged` needs would be known at
different configurations. -/
theorem of_shrink (hbad : BadBlocked f ts) {f' : Frames S}
    (hdepth : f'.depth = f.depth) (hshrink : ∀ j, f'.F ts j ⊆ f.F ts j) :
    BadBlocked f' ts := by
  intro s hs
  exact hbad s (hshrink f.depth s (by rw [← hdepth]; exact hs))

end BadBlocked

/-! ## Frame updates

The engine changes the frames in three ways: `add_clause` stores a new clause,
`propagate` moves a clause one level up, and `new_frame` appends a frame.  Each
update is specified here by *characterising* the resulting clause sets, not by
computing them — a clause is a state predicate, equality of which is
undecidable, and the implementation's bookkeeping (subsumption, the Bloom
signature, the delta erase in `propagate`) is detail that the specification
should not have to mirror.
-/

/-- What the engine must know before storing clause `c` at level `j`: it holds
in the initial states, and, unless `j = 0`, it is inductive relative to
`F_{j-1}`.

These are exactly the two facts the implementation obtains from
`init_intersects` (negated) and from the `relative_induction` query.

Note the hypothesis `c s` in the second conjunct: the query may assume that
the blocked cube does *not* hold at the current frame, which is what the
activation literal under `WITH_NEGATED_CUBE` asserts:

    // Activation literal for ¬cube at timeframe 0
    act = mkLit(S.newVar());

Without it the obligation would be strictly stronger than what the
implementation establishes.  It is legitimate because of the delta encoding:
once the clause is stored at level `j + 1` it is part of `F_j` as well, so
`Invariant.lemmas_relatively_inductive` — which quantifies over the *updated*
frames — says the same thing either way. -/
def Justified (ts : TS S) (f : Frames S) (c : Pred S) (j : Nat) : Prop :=
  ts.init ⊆ c ∧ ∀ j', j = j' + 1 → ∀ s s', f.F ts j' s → c s → ts.next s s' → c s'

/-- **A justification survives a strengthening of the frames.**

`Justified` quantifies over the states of `F_{j-1}`, so it only gets easier
to satisfy as the frames lose states.  This is what lets a query answer be
used after clauses were added in the meantime: `generalize` obtains the
clause it returns from a `relative_induction` query, and the CTG branch of
`ctg_down` may store further clauses afterwards, before `block_frame` stores
the returned one (`Justified.of_steps` in `Algorithm.lean`). -/
theorem Justified.of_shrink {ts : TS S} {f f' : Frames S} {c : Pred S} {j : Nat}
    (h : Justified ts f c j) (hshrink : ∀ i, f'.F ts i ⊆ f.F ts i) :
    Justified ts f' c j :=
  ⟨h.1, fun j' hj' s s' hs => h.2 j' hj' s s' (hshrink j' s hs)⟩

namespace Invariant

variable {f f' : Frames S} {ts : TS S}

/-- **Preservation of the invariant under any strengthening update.**

If every clause of the new frame set either sat at the same level before or is
`Justified`, and the new frames are contained in the old ones, the invariant
survives.  The containment hypothesis is what makes the relative-induction
field of *old* clauses carry over: its hypothesis `F_j s` only gets harder to
satisfy as the frames shrink. -/
theorem of_strengthening (inv : Invariant f ts)
    (hprov : ∀ j, ∀ c ∈ f'.lemmas j, c ∈ f.lemmas j ∨ Justified ts f c j)
    (hshrink : ∀ j, f'.F ts j ⊆ f.F ts j) : Invariant f' ts where
  lemmas_hold_initially := by
    intro j c hc
    rcases hprov j c hc with hold | hnew
    · exact inv.lemmas_hold_initially j c hold
    · exact hnew.1
  lemmas_relatively_inductive := by
    intro j c hc s s' hs step
    rcases hprov (j + 1) c hc with hold | hnew
    · exact inv.lemmas_relatively_inductive j c hold s s' (hshrink j s hs) step
    · -- The clause is stored at level `j + 1`, hence holds throughout `F_j`;
      -- that is the assumption the query was allowed to make.
      exact hnew.2 j rfl s s' (hshrink j s hs) (Frames.lemma_mem hs (by omega) hc) step

end Invariant

namespace Frames

variable {f f' : Frames S} {ts : TS S}

/-- Storing a clause only removes states from the frames.

`depth` plays no part: `F_i` is determined by the clauses at levels `≥ i`. -/
theorem F_subset_of_addLemma {L : Nat} {c : Pred S}
    (hmem : ∀ j d, d ∈ f'.lemmas j ↔ (d ∈ f.lemmas j ∨ (j = L ∧ d = c)))
    (j : Nat) : f'.F ts j ⊆ f.F ts j := by
  intro s ⟨hinit, hcl⟩
  exact ⟨hinit, fun j' hj' d hd => hcl j' hj' d ((hmem j' d).2 (Or.inl hd))⟩

/-- Moving a clause from level `i` to level `i + 1` only removes states from
the frames: the clause is still enforced in every frame that enforced it
before, because those are the frames at levels `≤ i < i + 1`. -/
theorem F_subset_of_push {i : Nat} {c : Pred S}
    (hmem : ∀ j d, d ∈ f'.lemmas j ↔
      ((d ∈ f.lemmas j ∧ ¬ (j = i ∧ d = c)) ∨ (j = i + 1 ∧ d = c)))
    (j : Nat) : f'.F ts j ⊆ f.F ts j := by
  intro s ⟨hinit, hcl⟩
  refine ⟨hinit, ?_⟩
  intro j' hj' d hd
  by_cases hmoved : j' = i ∧ d = c
  · -- The clause moved up to level `i + 1`, which is still at or above `j`.
    obtain ⟨hlevel, hclause⟩ := hmoved
    exact hcl (i + 1) (by omega) d ((hmem (i + 1) d).2 (Or.inr ⟨rfl, hclause⟩))
  · exact hcl j' hj' d ((hmem j' d).2 (Or.inl ⟨hd, hmoved⟩))

/-- Appending a frame leaves every frame unchanged: `F_i` depends on the
clauses at levels `≥ i`, not on `depth`. -/
theorem F_eq_of_newFrame (hmem : ∀ j d, d ∈ f'.lemmas j ↔ d ∈ f.lemmas j)
    (j : Nat) : ∀ s, f'.F ts j s ↔ f.F ts j s := by
  intro s
  constructor
  · exact fun ⟨hinit, hcl⟩ => ⟨hinit, fun j' hj' d hd => hcl j' hj' d ((hmem j' d).2 hd)⟩
  · exact fun ⟨hinit, hcl⟩ => ⟨hinit, fun j' hj' d hd => hcl j' hj' d ((hmem j' d).1 hd)⟩

end Frames

end IC3
