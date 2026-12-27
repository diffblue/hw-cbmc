/-
Module: Transition systems

Author: generated for diffblue/hw-cbmc, src/ic3/ic3_solver.cpp

The transition system that the IC3 engine reasons about, reachability, and
counterexample traces.  Nothing here is specific to IC3.
-/

namespace IC3

/-- A set of states, represented by its characteristic predicate.

The engine stores sets of states as cubes and clauses over the latch
variables; at this level of abstraction only the denoted set matters. -/
abbrev Pred (S : Type) := S → Prop

namespace Pred

variable {S : Type}

instance : HasSubset (Pred S) := ⟨fun p q => ∀ s, p s → q s⟩

@[simp] theorem subset_iff {p q : Pred S} : p ⊆ q ↔ ∀ s, p s → q s := Iff.rfl

theorem subset_refl (p : Pred S) : p ⊆ p := fun _ h => h

theorem subset_trans {p q r : Pred S} (h₁ : p ⊆ q) (h₂ : q ⊆ r) : p ⊆ r :=
  fun s h => h₂ s (h₁ s h)

end Pred

/-- A transition system.

This models the netlist that `ic3_solvert` is constructed from: `init` is the
initial-state constraint (`init_units` plus the invariant and the transition
constraints), `bad` is the negation of the property (`!prop_current`,
weakened by these constraints), and `next s s'` holds when *some* input
drives `s` to `s'`.

The input is existentially quantified in `next`.  That is deliberate: a
lifted predecessor cube is sound if every state in it has *some* input
leading into the target.  The lifting query fixes the values of the inputs,
though, so `Lift.lean` brings them back, together with the constraints, to
say what the query establishes (`Netlist`, `Denotes`).

**Limitation: `init` is a predicate over the latches alone.**  A netlist
whose initial-state constraint mentions an input, as `--reset` makes it, is
not an instance of `TS`: the initial state and a bad state at timeframe 0
share one input value there, whereas `init` and `bad` here quantify their
inputs separately.  A `Counterexample` of `TS` is then not necessarily one
of the design.  `regression/ebmc/ic3/reset1` is a design with this shape on
which the engine reports a wrong `REFUTED`; `README.md` (assumption 2) and
`AUDIT.md` §3.9 describe it.  The theorems about `TS` hold, and say
nothing about such designs. -/
structure TS (S : Type) where
  /-- The initial states.  Over the latches only, see the limitation
  above. -/
  init : Pred S
  /-- `next s s'`: some input drives `s` to `s'` in one step.

  The invariant and the transition constraints are absorbed here: the
  engine's frame solvers assert `constraint_lit` as a unit, so a query answer
  only covers constraint-satisfying source states, and `next` has to be read
  as carrying the source state's constraints for the query postconditions to
  mean what this model takes them to mean.  `Lift.lean` makes the constraints
  explicit for the lifting query (`Netlist.con`); for the frame queries,
  `AUDIT.md` §5.1 is the open item. -/
  next : S → S → Prop
  /-- The states that violate the property.

  Input-existential, like `next`: `ic3_solvert`'s `prop_current` may depend on
  the inputs, and `solve_bad` lifts against it with the query solver's input
  values fixed, so a state is bad when *some* input makes the property fail.
  That is what makes a trace through these states a genuine counterexample —
  the witnessing inputs exist by construction. -/
  bad : Pred S

variable {S : Type} {ts : TS S}

/-- `ReachableIn ts n s`: `s` is reachable from an initial state in exactly
`n` transitions. -/
inductive ReachableIn (ts : TS S) : Nat → S → Prop
  | zero {s : S} (h : ts.init s) : ReachableIn ts 0 s
  | succ {n : Nat} {s s' : S} (h : ReachableIn ts n s) (step : ts.next s s') :
      ReachableIn ts (n + 1) s'

/-- `s` is reachable from an initial state. -/
def Reachable (ts : TS S) (s : S) : Prop := ∃ n, ReachableIn ts n s

/-- The property holds: no reachable state is bad.  This is what the engine
claims when it returns `PROVED`. -/
def Safe (ts : TS S) : Prop := ∀ s, Reachable ts s → ¬ ts.bad s

/-- `p` is closed under the transition relation. -/
def Closed (ts : TS S) (p : Pred S) : Prop := ∀ s s', p s → ts.next s s' → p s'

/-- The induction principle behind every IC3 proof: a set that contains the
initial states and is closed under transitions contains every reachable
state. -/
theorem mem_of_reachable {p : Pred S} (hinit : ts.init ⊆ p) (hclosed : Closed ts p) :
    ∀ s, Reachable ts s → p s := by
  intro s ⟨n, hn⟩
  induction hn with
  | zero h => exact hinit _ h
  | succ _ step ih => exact hclosed _ _ ih step

/-- An *inductive invariant* that excludes the bad states proves the
property. -/
theorem safe_of_inductive_invariant {p : Pred S}
    (hinit : ts.init ⊆ p) (hclosed : Closed ts p) (hbad : ∀ s, p s → ¬ ts.bad s) :
    Safe ts :=
  fun s hr => hbad s (mem_of_reachable hinit hclosed s hr)

/-! ## Counterexample traces -/

/-- `ReachesBadIn ts d s`: some path of exactly `d` transitions leads from `s`
to a bad state.

This is the property that the engine's proof obligations carry in their
`depth` field. -/
inductive ReachesBadIn (ts : TS S) : Nat → S → Prop
  | zero {s : S} (h : ts.bad s) : ReachesBadIn ts 0 s
  | succ {d : Nat} {s s' : S} (step : ts.next s s') (rest : ReachesBadIn ts d s') :
      ReachesBadIn ts (d + 1) s

/-- `Trace ts s l t`: `l` is the list of states of a path that starts in `s`
and ends in `t`.  The list contains *all* states of the path, so its length is
the number of states, which is one more than the number of transitions. -/
inductive Trace (ts : TS S) : S → List S → S → Prop
  | single (s : S) : Trace ts s [s] s
  | cons {s s' t : S} {l : List S} (step : ts.next s s') (rest : Trace ts s' l t) :
      Trace ts s (s :: l) t

/-- A counterexample with `n` states: an initial state, a bad state, and a
path of `n` states between them.

`n` is counted the way `ic3_resultt::refuted` counts it: the trace has states
at timeframes `0, …, n-1` and the property-violating state is at timeframe
`n-1`. -/
def Counterexample (ts : TS S) (n : Nat) : Prop :=
  ∃ (s t : S) (l : List S),
    ts.init s ∧ ts.bad t ∧ Trace ts s l t ∧ l.length = n

/-- Walking a path preserves reachability. -/
theorem reachable_of_trace {s t : S} {l : List S} (htrace : Trace ts s l t) :
    Reachable ts s → Reachable ts t := by
  induction htrace with
  | single s => exact id
  | cons step _ ih => exact fun ⟨n, hn⟩ => ih ⟨n + 1, ReachableIn.succ hn step⟩

/-- A counterexample means the system is not safe.  This is the sanity check
that `Counterexample` says what it is supposed to say: without it, a
`Counterexample` could be vacuous and the refutation theorem would be
worthless. -/
theorem not_safe_of_counterexample {n : Nat} (h : Counterexample ts n) : ¬ Safe ts := by
  obtain ⟨s, t, l, hinit, hbad, htrace, -⟩ := h
  exact fun hsafe => hsafe t (reachable_of_trace htrace ⟨0, ReachableIn.zero hinit⟩) hbad

end IC3
