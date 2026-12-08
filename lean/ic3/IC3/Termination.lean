/-
Module: Progress and termination

Author: generated for diffblue/hw-cbmc, src/ic3/ic3_solver.cpp

The engine's loops are all `while(true)`:

    while(true)           // solve(): one iteration per frame
    while(true)           // block_frame(): one iteration per solve_bad query
      while(!obligations.empty())
    while(true)           // ctg_down()

This module proves the part of termination that the frames are responsible
for: **at a fixed depth, only finitely many steps can strengthen a frame**, so
`block_frame` and `propagate` cannot run forever without either adding a frame
or reaching a verdict.

The measure is the total number of states left in the frames.  Every
strengthening step removes at least one of them, and a strictly decreasing
sequence of naturals cannot be infinite.

The cardinality machinery below mirrors
`lean/bdd_engine/BddEngine/Basic/Cardinality.lean` from the BDD-engine
development.  The two are separate Lake packages without dependencies, so
the module is duplicated rather than shared.

### What is *not* proved here

The remaining half of termination is the obligation queue: that the inner loop
of `block_frame` cannot cycle.  It is the known hard spot, because
`block_frame` re-pushes the *same* cube at the *same* level after finding a
predecessor —

    obligations.push({pred.value(), level - 1, depth + 1});
    obligations.push({std::move(cube), level, depth});

— so "the level strictly decreases" does not discharge it.  The progress it
relies on is exactly the measure proved here: the re-pushed obligation can
only be popped again after the frames have been strengthened, and that can
happen only finitely often.  Turning that sentence into a proof needs the
queue's pop order in the model, which `Algorithm.lean` deliberately abstracts
away; see README.md.
-/

import IC3.Algorithm

namespace IC3

-- Membership in a state set is an arbitrary proposition, so the counting
-- function below is noncomputable.  It is only ever used as a measure inside
-- proofs, never run.
attribute [local instance] Classical.propDecidable

variable {S : Type}

/-- A finite state space: a list that contains every state.  A netlist has
finitely many latches, so the state space of the engine is finite. -/
class Enumerated (S : Type) where
  /-- A list containing every state; duplicates are harmless. -/
  elems : List S
  /-- Completeness of the list. -/
  complete : ∀ s : S, s ∈ elems

/-! ## Counting states -/

/-- Number of list positions whose state satisfies `p`. -/
noncomputable def countOn (p : Pred S) : List S → Nat
  | [] => 0
  | s :: rest => (if p s then 1 else 0) + countOn p rest

theorem countOn_cons (p : Pred S) (s : S) (rest : List S) :
    countOn p (s :: rest) = (if p s then 1 else 0) + countOn p rest := by
  simp [countOn]

theorem countOn_mono {p q : Pred S} (h : p ⊆ q) :
    ∀ l : List S, countOn p l ≤ countOn q l := by
  intro l
  induction l with
  | nil => simp [countOn]
  | cons s rest ih =>
    rw [countOn_cons, countOn_cons]
    have : (if p s then 1 else 0) ≤ (if q s then 1 else 0) := by
      by_cases hp : p s
      · simp [hp, h s hp]
      · simp [hp]
    omega

theorem countOn_lt {p q : Pred S} (h : p ⊆ q) {s₀ : S} (hq : q s₀) (hp : ¬ p s₀) :
    ∀ {l : List S}, s₀ ∈ l → countOn p l < countOn q l := by
  intro l hmem
  induction l with
  | nil => exact absurd hmem (by simp)
  | cons s rest ih =>
    rw [countOn_cons, countOn_cons]
    rcases List.mem_cons.1 hmem with heq | hrest
    · subst heq
      have hle := countOn_mono h rest
      simp [hq, hp]
      omega
    · have hlt := ih hrest
      have : (if p s then 1 else 0) ≤ (if q s then 1 else 0) := by
        by_cases hps : p s
        · simp [hps, h s hps]
        · simp [hps]
      omega

/-- The number of states satisfying `p`. -/
noncomputable def card [Enumerated S] (p : Pred S) : Nat :=
  countOn p Enumerated.elems

theorem card_mono [Enumerated S] {p q : Pred S} (h : p ⊆ q) : card p ≤ card q :=
  countOn_mono h _

/-- A strictly smaller set has a strictly smaller count: the basis of the
measure. -/
theorem card_lt_card [Enumerated S] {p q : Pred S} (h : p ⊆ q) {s₀ : S}
    (hq : q s₀) (hp : ¬ p s₀) : card p < card q :=
  countOn_lt h hq hp (Enumerated.complete s₀)

/-! ## The frame measure -/

/-- Total number of states in the frames at the listed levels. -/
noncomputable def sumCard [Enumerated S] (ts : TS S) (f : Frames S) : List Nat → Nat
  | [] => 0
  | i :: rest => card (f.F ts i) + sumCard ts f rest

/-- Pointwise containment makes the sum no larger. -/
theorem sumCard_mono [Enumerated S] {ts : TS S} {f f' : Frames S}
    (hshrink : ∀ j, f'.F ts j ⊆ f.F ts j) :
    ∀ l : List Nat, sumCard ts f' l ≤ sumCard ts f l := by
  intro l
  induction l with
  | nil => simp [sumCard]
  | cons i rest ih =>
    have := card_mono (hshrink i)
    simp only [sumCard]
    omega

/-- Pointwise containment with one strict level makes the sum strictly
smaller. -/
theorem sumCard_lt [Enumerated S] {ts : TS S} {f f' : Frames S}
    (hshrink : ∀ j, f'.F ts j ⊆ f.F ts j) {i₀ : Nat} {s₀ : S}
    (hin : f.F ts i₀ s₀) (hout : ¬ f'.F ts i₀ s₀) :
    ∀ {l : List Nat}, i₀ ∈ l → sumCard ts f' l < sumCard ts f l := by
  intro l hmem
  induction l with
  | nil => exact absurd hmem (by simp)
  | cons i rest ih =>
    have hhead : card (f'.F ts i) ≤ card (f.F ts i) := card_mono (hshrink i)
    have htail : sumCard ts f' rest ≤ sumCard ts f rest := sumCard_mono hshrink rest
    rcases List.mem_cons.1 hmem with heq | hrest
    · have : card (f'.F ts i) < card (f.F ts i) := by
        subst heq
        exact card_lt_card (hshrink i₀) hin hout
      simp only [sumCard]
      omega
    · have := ih hrest
      simp only [sumCard]
      omega

/-- The measure of a frame sequence: the states left in `F_0, …, F_depth`.

`add_clause` and `propagate` can only make this smaller; `new_frame` is the
only step that makes it bigger, and it does so by at most one frame's
worth. -/
noncomputable def Frames.measure [Enumerated S] (f : Frames S) (ts : TS S) : Nat :=
  sumCard ts f (List.range (f.depth + 1))

/-! ## Progress -/

/-- A step of the algorithm that genuinely strengthens a frame: it appends no
frame, and it excludes at least one state that a frame at or below `depth`
used to contain.

Only two fields are needed: that no state is *added* to a frame follows from
the step itself (`Step.frames_shrink`), so `shrinks` below is a theorem rather
than an assumption.

`effective` is an assumption about the step, and the implementation does
**not** guarantee it.  `is_blocked` is a syntactic subsumption test, so when
`F_level` already excludes the cube by a *conjunction* of stored clauses and
no single one subsumes `negate_cube(cube)`, the engine blocks it again and the
new clause removes no state from any frame.  Such a step keeps the depth,
shrinks nothing, and leaves the measure where it was.  The genuine bound on
blocking steps at a fixed depth is therefore combinatorial — finitely many
distinct clauses over finitely many latches — and is not proved here; what is
proved is that the *effective* ones cannot go on forever. -/
structure Strengthens (ts : TS S) (c c' : Config S) : Prop where
  /-- It is a step of the algorithm. -/
  step : Step ts c c'
  /-- `add_clause` and `propagate` leave `depth` alone. -/
  same_depth : c'.frames.depth = c.frames.depth
  /-- Some state is newly excluded. -/
  effective : ∃ (i : Nat) (s : S),
    i ≤ c.frames.depth ∧ c.frames.F ts i s ∧ ¬ c'.frames.F ts i s

/-- A strengthening step loses no constraint.  This is where the structure is
tied to the algorithm: the containment comes from the step, not from an
assumption. -/
theorem Strengthens.shrinks {ts : TS S} {c c' : Config S} (h : Strengthens ts c c') :
    ∀ j, c'.frames.F ts j ⊆ c.frames.F ts j :=
  h.step.frames_shrink h.same_depth

/-- Every strengthening step strictly decreases the measure. -/
theorem Strengthens.measure_lt [Enumerated S] {ts : TS S} {c c' : Config S}
    (h : Strengthens ts c c') : c'.frames.measure ts < c.frames.measure ts := by
  obtain ⟨i, s, hle, hin, hout⟩ := h.effective
  have hmem : i ∈ List.range (c.frames.depth + 1) := by
    simp [List.mem_range]; omega
  have := sumCard_lt h.shrinks hin hout hmem
  unfold Frames.measure
  rw [h.same_depth]
  exact this

/-- A strictly decreasing sequence of naturals is impossible. -/
private theorem no_infinite_descent (m : Nat → Nat) (h : ∀ n, m (n + 1) < m n) : False := by
  have key : ∀ n, m n + n ≤ m 0 := by
    intro n
    induction n with
    | zero => omega
    | succ k ih => have := h k; omega
  have := key (m 0 + 1)
  omega

/-- **Progress.**  The engine cannot take strengthening steps forever: at a
fixed depth there is no infinite run of `add_clause`/`propagate` steps that
each exclude a state.

Consequently a `block_frame` loop that runs forever must, from some point on,
take only steps that are *not* effective: ones that add a clause no frame was
missing.  Ruling those out needs the combinatorial argument of the structure
docstring above, which is not proved here. -/
theorem no_infinite_strengthening [Enumerated S] {ts : TS S} (run : Nat → Config S)
    (h : ∀ n, Strengthens ts (run n) (run (n + 1))) : False :=
  no_infinite_descent (fun n => (run n).frames.measure ts) (fun n => (h n).measure_lt)

/-- The measure is bounded by the number of frames times the size of the state
space, so the bound on the number of strengthening steps at a fixed depth is
explicit. -/
theorem countOn_le_length (p : Pred S) : ∀ l : List S, countOn p l ≤ l.length := by
  intro l
  induction l with
  | nil => simp [countOn]
  | cons s rest ih =>
    rw [countOn_cons]
    have : (if p s then 1 else 0) ≤ 1 := by by_cases h : p s <;> simp [h]
    simp only [List.length_cons]
    omega

theorem card_le [Enumerated S] (p : Pred S) :
    card p ≤ (Enumerated.elems : List S).length :=
  countOn_le_length p _

theorem measure_le [Enumerated S] {ts : TS S} (f : Frames S) :
    f.measure ts ≤ (f.depth + 1) * (Enumerated.elems : List S).length := by
  unfold Frames.measure
  suffices h : ∀ l : List Nat,
      sumCard ts f l ≤ l.length * (Enumerated.elems : List S).length by
    have := h (List.range (f.depth + 1))
    simpa using this
  intro l
  induction l with
  | nil => simp [sumCard]
  | cons i rest ih =>
    have := card_le (f.F ts i)
    simp only [sumCard, List.length_cons, Nat.succ_mul]
    omega

end IC3
