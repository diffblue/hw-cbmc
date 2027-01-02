/-
Module: Proofs — `unwind` / `compute_counterexample`

What `lastTransition`, i.e., asserting the transition constraints in the
last timeframe as `unwind` did before #2575, changes in `unwindSat`, and
the worked example behind
`regression/ebmc/BDD/transition_counterexample1.desc` that shows why
requiring the last state of the counterexample to have a successor was
wrong.
-/

import BddEngine.Impl.Unwind
import BddEngine.Proof.Counterexample

namespace BddEngine

variable {S : Type} {N : NetlistSystem S}

/-! ### A finite path through `R` reaches `Reach`

Generic in `R`; not specific to `unwind` or to netlists. -/

/-- A path of exactly `n` steps through `R`, ending in `p`, witnesses
`Reach R p` at its start.  (`reachWithin`/`Reach` in `Spec.TransitionSystem`
are stated without reference to an explicit path; this is the bridge from
`unwindSat`'s explicit sequence of states to them.  Unlike
`Proof.ModelChecker.reach_of_path`, the path here is finite: `R` need only
hold up to index `n - 1`, which is what `unwindSat` provides.) -/
theorem reach_of_bounded_path {R : S → S → Prop} {p : StateSet S} :
    ∀ (n : Nat) (π : Nat → S),
      (∀ t < n, R (π t) (π (t + 1))) → p (π n) → Reach R p (π 0) := by
  intro n
  induction n with
  | zero => intro π _ hp; exact Reach.base hp
  | succ k ih =>
    intro π hstep hp
    exact Reach.step (hstep 0 (by omega))
      (ih (fun t => π (t + 1)) (fun t ht => hstep (t + 1) (by omega)) hp)

/-! ### `UnwindPath` is a reading of `Unwinds` -/

/-- **The state-level reading agrees with `Unwinds`.**  Under M9
(`UnwindingFaithful`), with the constraints and the initial-state
constraint of `Unwinds` being those of `N`, a sequence of states is a model
of `Unwinds` with `n + 1` timeframes in which `target` holds at the last
frame iff it is an `UnwindPath` without `lastTransition`.  So the theorems
below, which are stated over `UnwindPath` and `unwindSat`, are about the
CNF that `computeCex` and `check_AGp_counterexample` are about. -/
theorem unwindPath_iff_unwinds {initial C : List (StateSet S)}
    (hF : UnwindingFaithful N initial)
    (hcons : ∀ s, N.constraint s ↔ StateSet.allOf C s)
    (hinit : ∀ s, N.init s ↔ StateSet.allOf initial s)
    {target : StateSet S} {n : Nat} {π : Nat → S} :
    UnwindPath N False target n π ↔
      Unwinds N initial C (n + 1) π ∧ target (π n) := by
  constructor
  · rintro ⟨hi, hc0, hstep, _, ht⟩
    refine ⟨⟨(hinit _).1 hi, fun t htn => (hcons _).1 ?_, fun t htn =>
      ⟨π (t + 1), (hstep t (by omega)).2.1, hF.equiv.refl _⟩⟩, ht⟩
    cases t with
    | zero => exact hc0
    | succ t => exact (hstep t (by omega)).2.2
  · rintro ⟨hU, ht⟩
    have hc : ∀ t, t ≤ n → N.constraint (π t) :=
      fun t htn => (hcons _).2 (hU.2.1 t (by omega))
    refine ⟨(hinit _).2 hU.1, hc 0 (Nat.zero_le _), fun t htn =>
      ⟨hc t (by omega), trans_of_unwinds N initial C hF hU t (by omega),
        hc (t + 1) htn⟩, fun h => h.elim, ht⟩

/-! ### `lastTransition` -/

/-- Every counterexample the old encoding (`lastTransition` always asked
for) could find, the new one still finds: dropping a conjunct only weakens
the formula.  So the change cannot turn a found counterexample into a missed
one. -/
theorem unwindSat_true_imp_false {target : StateSet S} {n : Nat}
    (h : unwindSat N True target n) : unwindSat N False target n := by
  obtain ⟨π, hinit, hconstraint, hstep, _, htarget⟩ := h
  exact ⟨π, hinit, hconstraint, hstep, fun h => h.elim, htarget⟩

/-- **Soundness of the relaxed encoding**: if it is satisfiable, a genuine
counterexample exists — some initial, constraint-satisfying state can reach
the target along `designR N`.  This is what justifies reporting the
counterexample once the solver says SATISFIABLE. -/
theorem unwindSat_false_sound {target : StateSet S} {n : Nat}
    (h : unwindSat N False target n) :
    ∃ s0, N.init s0 ∧ N.constraint s0 ∧ Reach (designR N) target s0 := by
  obtain ⟨π, hinit, hconstraint, hstep, _, htarget⟩ := h
  exact ⟨π 0, hinit, hconstraint, reach_of_bounded_path n π hstep htarget⟩

/-- When `N.trans` is left-total, `lastTransition` makes no difference: the
last state always has *some* successor to assert the transition constraints
against, satisfied or not. Only with a reachable deadend can the two
encodings disagree — exactly the situation #2624's dead-end check is also
about. -/
theorem unwindSat_iff_of_leftTotal {target : StateSet S} {n : Nat}
    (hR : LeftTotal N.trans) :
    unwindSat N True target n ↔ unwindSat N False target n :=
  ⟨unwindSat_true_imp_false, fun ⟨π, hinit, hconstraint, hstep, _, htarget⟩ =>
    ⟨π, hinit, hconstraint, hstep, fun _ => hR (π n), htarget⟩⟩

/-! ### The worked example: `transition_counterexample1`

`regression/ebmc/BDD/transition_counterexample1.smv`:

    VAR x : boolean;
    ASSIGN init(x) := TRUE;
    ASSIGN next(x) := FALSE;
    TRANS x | next(x);
    SPEC AG x

There are no inputs, so a state is just the Boolean value of `x`; `x = TRUE`
is the only initial state, and `x = FALSE` is a deadend, since `TRANS` forces
`next(x) := FALSE` to fail there. `AG x` is refuted by the two-state prefix
`x = TRUE, x = FALSE` (one transition, so `n = 1`). -/

namespace Unwind

/-- The netlist of `transition_counterexample1.smv`: `deadEndSystem` of
`Proof.Counterexample`, with `trans s s'` being `next(x) = FALSE` and
`TRANS x | next(x)`. -/
abbrev exampleNetlist : NetlistSystem Bool := deadEndSystem

/-- `x = FALSE` is a deadend. -/
theorem exampleNetlist_deadend : ¬ ∃ s', exampleNetlist.trans false s' := by
  rintro ⟨s', hs', hor⟩
  rcases hor with h | h
  · exact Bool.noConfusion h
  · rw [hs'] at h
    exact Bool.noConfusion h

/-- The states that falsify `AG x`. -/
def exampleTarget : StateSet Bool := fun s => s = false

/-- The two-state path `x = TRUE, x = FALSE`. -/
def examplePath : Nat → Bool
  | 0 => true
  | _ + 1 => false

/-- **The fix**: with `lastTransition = False`, the counterexample is found. -/
theorem exampleNetlist_unwindSat_false_true :
    unwindSat exampleNetlist False exampleTarget 1 := by
  refine ⟨examplePath, rfl, trivial, ?_, fun h => h.elim, rfl⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  exact ⟨trivial, ⟨rfl, Or.inl rfl⟩, trivial⟩

/-- **The bug**: with `lastTransition = True` — the behaviour before this
change — the same instance is unsatisfiable, not because no counterexample
exists, but because the deadend state `x = FALSE` has no successor to assert
the transition constraints against. -/
theorem exampleNetlist_unwindSat_true_false :
    ¬ unwindSat exampleNetlist True exampleTarget 1 := by
  rintro ⟨π, hinit, hconstraint, hstep, hlast, htarget⟩
  obtain ⟨s', hs'⟩ := hlast trivial
  have htarget' : π 1 = false := htarget
  rw [htarget'] at hs'
  exact exampleNetlist_deadend ⟨s', hs'⟩

/-- A genuine counterexample exists, obtained from the general soundness
theorem applied to the concrete, satisfiable instance. -/
theorem exampleNetlist_reach :
    Reach (designR exampleNetlist) exampleTarget true := by
  obtain ⟨s0, hinit, _, hreach⟩ :=
    unwindSat_false_sound exampleNetlist_unwindSat_false_true
  have hs0 : s0 = true := hinit
  rwa [hs0] at hreach

/-- The point of this PR, stated for this example: a genuine two-state
counterexample exists; the relaxed encoding finds it; the old encoding
could not, solely because of the deadend at the end of the path. -/
theorem fix_matters :
    Reach (designR exampleNetlist) exampleTarget true ∧
      unwindSat exampleNetlist False exampleTarget 1 ∧
      ¬ unwindSat exampleNetlist True exampleTarget 1 :=
  ⟨exampleNetlist_reach, exampleNetlist_unwindSat_false_true,
    exampleNetlist_unwindSat_true_false⟩

end Unwind

/-! ### Current-state constraints among the transition constraints

The theorems above are about the netlist: `designR N` is the system that
the netlist denotes (M4).  They are only about the design if the
transition constraints of the netlist are those of the design, and its
in-state constraints are those of the design.  An in-state constraint `c`
of the design holds in every state, including the last one of a path.  If
the netlist puts it among the transition constraints (`moveToTrans`), then the relaxed unwinding enforces `c` only
on the states that have a successor, and finds violations in the last
state that the design does not have.  Before #2575, `trans_to_netlist`
did this with the additional definitions of a net, e.g. a second driver
(`regression/verilog-rtl/primitive_gates/nand4.sv`).  The converse
mistake, a transition constraint of the design among the in-state
constraints of the netlist, removes the states that violate it instead of
making them dead ends; `convert_constraints` in `trans_to_netlist` does
this with a conjunct of an SMV `TRANS` that does not mention the next
state (KNOWNBUG test `regression/ebmc/BDD/trans_current_state1`). -/

/-- The design with the in-state constraint `c`, as it should be built. -/
def addConstraint (N : NetlistSystem S) (c : StateSet S) : NetlistSystem S :=
  { N with constraint := fun s => N.constraint s ∧ c s }

/-- The netlist with the in-state constraint `c` put among the transition
constraints instead. -/
def moveToTrans (N : NetlistSystem S) (c : StateSet S) : NetlistSystem S :=
  { N with trans := fun s s' => c s ∧ N.trans s s' }

/-- With `c` among the transition constraints, a model of the relaxed
unwinding is a model for the design iff its last state satisfies `c`.  The
spurious models are exactly those whose last state violates `c`: before
the last state, the transition constraint enforces `c`. -/
theorem unwindPath_moveToTrans_iff {c target : StateSet S} {n : Nat}
    {π : Nat → S} (h : UnwindPath (moveToTrans N c) False target n π) :
    UnwindPath (addConstraint N c) False target n π ↔ c (π n) := by
  obtain ⟨hinit, hcon, hstep, _, htarget⟩ := h
  constructor
  · rintro ⟨_, hcon', hstep', _, _⟩
    cases n with
    | zero => exact hcon'.2
    | succ m => exact (hstep' m (by omega)).2.2.2
  · intro hlast
    have hc : ∀ t, t ≤ n → c (π t) := by
      intro t ht
      rcases Nat.lt_or_eq_of_le ht with ht | rfl
      · exact (hstep t ht).2.1.1
      · exact hlast
    refine ⟨hinit, ⟨hcon, hc 0 (Nat.zero_le _)⟩, ?_, fun h => h.elim, htarget⟩
    intro t ht
    obtain ⟨h1, ⟨_, h2⟩, h3⟩ := hstep t ht
    exact ⟨⟨h1, hc t (Nat.le_of_lt ht)⟩, h2, ⟨h3, hc (t + 1) ht⟩⟩

/-- With `lastTransition`, the unwinding of `moveToTrans N c` enforces `c`
in the last state as well.  This is why the netlist's mistake showed as
"SAT solver says UNSAT!" before #2575 rather than as a wrong
counterexample. -/
theorem unwindSat_moveToTrans_true_last {c target : StateSet S} {n : Nat}
    (h : unwindSat (moveToTrans N c) True target n) :
    unwindSat (moveToTrans N c) True (fun s => target s ∧ c s) n := by
  obtain ⟨π, hinit, hcon, hstep, hlast, htarget⟩ := h
  obtain ⟨_, hc, _⟩ := hlast trivial
  exact ⟨π, hinit, hcon, hstep, hlast, htarget, hc⟩

namespace Misplaced

/-! The netlist of a net `o` with two drivers, `o = ~a` twice, where `a`
is an input and there are no latches; this is
`regression/verilog-rtl/primitive_gates/nand4.sv` cut down to one bit.  A
state is the pair `(a, o)`.  The first driver gives `o` its value; the
second is the in-state constraint `c`.  The property `o == ~a` holds. -/

/-- The netlist without the constraint of the second driver. -/
def base : NetlistSystem (Bool × Bool) where
  trans _ _ := True
  constraint := StateSet.univ
  init := StateSet.univ
  inputEq _ _ := True
  inputEq_refl _ := trivial
  choiceEq := Eq
  choiceEq_refl _ := rfl

/-- The equality of the second driver. -/
def c : StateSet (Bool × Bool) := fun s => s.2 = !s.1

/-- The states that violate `o == ~a`. -/
def target : StateSet (Bool × Bool) := fun s => s.2 ≠ !s.1

/-- The design has no counterexample. -/
theorem no_cex :
    ¬ ∃ s0, (addConstraint base c).init s0 ∧
      (addConstraint base c).constraint s0 ∧
      Reach (designR (addConstraint base c)) target s0 := by
  rintro ⟨s0, _, hcon, hreach⟩
  induction hreach with
  | base ht => exact ht hcon.2
  | step hR _ ih => exact ih trivial hR.2.2

/-- With the constraint among the transition constraints (`trans_to_netlist`
before #2575), the relaxed unwinding finds a spurious counterexample with
one state. -/
theorem spurious : unwindSat (moveToTrans base c) False target 0 :=
  ⟨fun _ => (false, false), trivial, trivial, fun _ h => absurd h (by omega),
   fun h => h.elim, by simp [target]⟩

/-- Every model of the relaxed unwinding of the old netlist is spurious:
its last state violates `c` (`unwindPath_moveToTrans_iff`). -/
theorem spurious_last {n : Nat} {π : Nat → Bool × Bool}
    (h : UnwindPath (moveToTrans base c) False target n π) : ¬ c (π n) :=
  fun hc => h.2.2.2.2 hc

/-- The unwinding with `lastTransition` (before #2575) has no model: the
"SAT solver says UNSAT!" of `nand4.sv`. -/
theorem old_unsat : ¬ unwindSat (moveToTrans base c) True target 0 := by
  rintro ⟨π, _, _, _, hlast, htarget⟩
  obtain ⟨_, hc, _⟩ := hlast trivial
  exact htarget hc

/-- With the constraint among the in-state constraints (`trans_to_netlist`
since #2575), the relaxed unwinding has no model. -/
theorem fixed_unsat : ¬ unwindSat (addConstraint base c) False target 0 := by
  intro h
  exact no_cex (unwindSat_false_sound h)

/-- The point, for this example: the design has no counterexample; the
relaxed unwinding of the old netlist finds one; that of the new netlist
does not. -/
theorem in_state_matters :
    (¬ ∃ s0, (addConstraint base c).init s0 ∧
      (addConstraint base c).constraint s0 ∧
      Reach (designR (addConstraint base c)) target s0) ∧
      unwindSat (moveToTrans base c) False target 0 ∧
      ¬ unwindSat (addConstraint base c) False target 0 :=
  ⟨no_cex, spurious, fixed_unsat⟩

end Misplaced

end BddEngine
