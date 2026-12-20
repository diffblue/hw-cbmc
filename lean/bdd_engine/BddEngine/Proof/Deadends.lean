/-
Module: Proofs — dead ends

Why the engine has to reject some formulas when a dead end is reachable, on
the smallest system with a dead end: one state, no transitions.

* `EF true`: the engine's fixed point (finite reachability) contains the
  state, but there is no infinite path, so `sat` says no.  Without the check
  in `reject_dead_ends`, the engine would prove `EF true`; with it, the engine
  reports `failure` (`engine_rejects_EF_true`).
* `AF false`: the engine and `sat` agree (no infinite path, so `AF false`
  holds vacuously), which is why `AF` is not rejected.  But the result
  differs from the maximal-path semantics, under which a path that cannot be
  extended counts (`engine_disagrees_with_maximal_paths`).  With no dead ends
  the two semantics agree (`AFmax_eq_satAF`).

A dead end can come from `TRANS` (`trans` need not be left-total), from an
INVAR or from an `always p` assumption (`constraint`).

* `stateInput_deadEnd`: a regression lemma for a dead end caused by an
  input that is part of the state (`regression/ebmc/BDD/deadend_input1`).
  An earlier `dead_ends`, `valid & !project_inputs(EX(true))`
  (`deadEndsOldCode`), quantified all inputs and missed it, so the engine
  proved `EF true`, which does not hold there; the current `dead_ends`,
  `valid & !EX(true)`, finds it and the engine reports `failure`.
-/

import BddEngine.Proof.FGEngine

namespace BddEngine

namespace Deadends

/-- A one-state system whose only state has no successor. -/
def R : Unit → Unit → Prop := fun _ _ => False

instance : Enumerated Unit where
  elems := [()]
  complete := fun s => by cases s; simp

theorem not_leftTotal : ¬ LeftTotal R := by
  intro h
  obtain ⟨_, hR⟩ := h ()
  exact hR

theorem pre_eq_empty (p : StateSet Unit) : pre R p = StateSet.empty := by
  apply StateSet.ext
  intro s
  constructor
  · intro ⟨_, hR, _⟩
    exact hR
  · intro h
    exact h.elim

theorem empty_ne_univ : (StateSet.empty : StateSet Unit) ≠ StateSet.univ := by
  intro h
  have : (StateSet.empty : StateSet Unit) () := by rw [h]; trivial
  exact this

theorem compl_empty : (StateSet.empty : StateSet Unit).compl = StateSet.univ := by
  apply StateSet.ext
  intro _
  exact ⟨fun _ => trivial, fun _ h => h.elim⟩

/-- `EG true` is empty, correctly: there is no infinite path. -/
theorem EGsym_univ : EGsym R (StateSet.univ : StateSet Unit) = StateSet.empty := by
  have h1 : tauEG R (StateSet.univ : StateSet Unit) = StateSet.empty := by
    apply StateSet.ext
    intro s
    rw [tauEG]
    constructor
    · intro h
      rw [pre_eq_empty] at h
      exact h.2
    · intro h
      exact h.elim
  have h2 : tauEG R (StateSet.empty : StateSet Unit) = StateSet.empty := by
    apply StateSet.ext
    intro s
    rw [tauEG]
    exact ⟨fun h => h.1, fun h => h.elim⟩
  have hne : ¬ tauEG R (StateSet.univ : StateSet Unit) = StateSet.univ := by
    rw [h1]
    exact empty_ne_univ
  rw [EGsym, gfpFrom_step _ _ hne, h1, gfpFrom_eq_self _ _ h2]

/-- The engine reports that `AF false` holds at the dead-end state. -/
theorem AFsym_false_is_univ :
    AFsym R (StateSet.empty : StateSet Unit) = StateSet.univ := by
  rw [AFsym, compl_empty, EGsym_univ, compl_empty]

/-! ### `EF true` -/

/-- The engine's `EF true` contains the dead-end state… -/
theorem eval_EF_true :
    eval R (fun (_ : Unit) => StateSet.univ) (Formula.EF Formula.tru) () := by
  rw [eval, eval, EFsym_eq_reach]
  exact Reach.base trivial

/-- …but `EF true` does not hold there: there is no infinite path. -/
theorem not_sat_EF_true :
    ¬ sat R (fun (_ : Unit) => StateSet.univ) (Formula.EF Formula.tru) () := by
  intro ⟨π, hpath, _, _⟩
  exact hpath 0

/-- With the dead-end check, the engine declines to decide `EF true`. -/
theorem engine_rejects_EF_true :
    engine R (fun (_ : Unit) => StateSet.univ) [StateSet.univ] []
      (deadEndsCode R StateSet.univ) false (Formula.EF Formula.tru) = Verdict.failure := by
  rw [engine_failure_iff]
  refine ⟨rfl, (), Reachable.init ?_, trivial, fun ⟨_, h, _⟩ => h⟩
  intro p hp
  simp at hp
  rw [hp]
  trivial

/-! ### Maximal-path semantics

Under the semantics one wants for a system with dead ends, a path that cannot
be extended also counts, so `AF f` must require that a successor exists. -/

/-- `AF f` over maximal (possibly finite) paths. -/
inductive AFmax {S : Type} (R : S → S → Prop) (f : StateSet S) : S → Prop
  | base {s : S} : f s → AFmax R f s
  | step {s : S} : (∃ s', R s s') → (∀ s', R s s' → AFmax R f s') → AFmax R f s

/-- …and under that semantics `AF false` does *not* hold. -/
theorem not_AFmax_false : ¬ AFmax R (StateSet.empty : StateSet Unit) () := by
  intro h
  cases h with
  | base hf => exact hf
  | step hex _ =>
    obtain ⟨_, hR⟩ := hex
    exact hR

/-- The infinite-path semantics used as the reference in `Spec/CTL.lean` is itself
vacuous here: the engine and `sat` agree, and both differ from the
maximal-path reading. -/
theorem satAF_false_is_univ :
    satAF R (StateSet.empty : StateSet Unit) = StateSet.univ := by
  apply StateSet.ext
  intro s
  refine ⟨fun _ => trivial, fun _ π hpath _ => ?_⟩
  exact absurd (hpath 0) (fun h => h)

/-- The discrepancy, stated as one theorem: the engine's `AF` and the
maximal-path `AF` disagree on this system. -/
theorem engine_disagrees_with_maximal_paths :
    AFsym R (StateSet.empty : StateSet Unit) () ∧
      ¬ AFmax R (StateSet.empty : StateSet Unit) () := by
  refine ⟨?_, not_AFmax_false⟩
  rw [AFsym_false_is_univ]
  trivial

/-! ### Under left-totality the two semantics agree

With no dead ends, maximal paths are infinite paths, so the two readings
agree. -/

theorem hasSucc_eq_univ {S : Type} {R' : S → S → Prop} (hR : LeftTotal R') :
    (fun s => ∃ s', R' s s') = (StateSet.univ : StateSet S) := by
  apply StateSet.ext
  intro s
  exact ⟨fun _ => trivial, fun _ => hR s⟩

theorem satAU_univ {S : Type} (R' : S → S → Prop) (q : StateSet S) :
    satAU R' StateSet.univ q = satAF R' q := by
  apply StateSet.ext
  intro s
  constructor
  · intro h π hpath h0
    obtain ⟨n, hq, _⟩ := h π hpath h0
    exact ⟨n, hq⟩
  · intro h π hpath h0
    obtain ⟨n, hq⟩ := h π hpath h0
    exact ⟨n, hq, fun _ _ => trivial⟩

/-- `AFmax` is `AUntil` with "a successor exists" as the left operand. -/
theorem AFmax_eq_auntil {S : Type} (R' : S → S → Prop) (f : StateSet S) :
    AFmax R' f = AUntil R' (fun s => ∃ s', R' s s') f := by
  apply StateSet.subset_antisymm
  · intro s hs
    induction hs with
    | base hf => exact AUntil.base hf
    | step hex _ ih => exact AUntil.step hex ih
  · intro s hs
    induction hs with
    | base hf => exact AFmax.base hf
    | step hex _ ih => exact AFmax.step hex ih

/-- With no dead ends, the maximal-path `AF` is the infinite-path `AF`. -/
theorem AFmax_eq_satAF {S : Type} (R' : S → S → Prop) (hR : LeftTotal R')
    (f : StateSet S) : AFmax R' f = satAF R' f := by
  rw [AFmax_eq_auntil, hasSucc_eq_univ hR, auntil_eq_satAU R' hR, satAU_univ]

/-! ### A dead end caused by an input that is part of the state -/

/-- `VAR i : boolean; TRANS !i`, `i` unassigned: an input that is part of
the state (not a choice), and the state `i = true` has no successor. -/
def inputDE : NetlistSystem Bool where
  trans := fun s _ => s = false
  constraint := fun _ => True
  init := fun _ => True
  inputEq := fun _ _ => True
  inputEq_refl := fun _ => trivial
  choiceEq := fun s t => s = t
  choiceEq_refl := fun _ => rfl

instance : Enumerated Bool where
  elems := [false, true]
  complete := fun s => by cases s <;> simp

/-- The earlier `dead_ends`, `valid & !project_inputs(EX(mgr.True()))` with
`valid = project_inputs(constraints)`: it quantifies all inputs, also those
that are part of the state. -/
def deadEndsOldCode {S : Type} (N : NetlistSystem S) : StateSet S :=
  fun s => (∃ s₀, N.inputEq s s₀ ∧ N.constraint s₀) ∧
    ¬ ∃ s₀, N.inputEq s s₀ ∧ EXcode N StateSet.univ s₀

/-- The earlier `dead_ends` is empty: every state has an input-variant
(`i = false`) with a successor. -/
theorem deadEndsOldCode_inputDE : deadEndsOldCode inputDE = StateSet.empty := by
  apply StateSet.ext
  intro s
  refine ⟨fun ⟨_, hno⟩ => hno ⟨false, trivial, false, rfl, trivial, false, rfl, trivial,
    trivial⟩, fun h => h.elim⟩

theorem not_netlistR_inputDE_true (s' : Bool) : ¬ netlistR inputDE true s' := by
  intro ⟨s₀, he, _, ht, _⟩
  have h1 : s₀ = true := he.symm
  have h2 : s₀ = false := ht
  rw [h1] at h2
  cases h2

/-- **A dead end caused by an input of the state**: the initial state
`i = true` is a reachable dead end of `netlistR`.  With the earlier
`dead_ends` the engine did not fail and proved `EF true`, which does not
hold in `i = true`; with the current one it reports `failure`. -/
theorem stateInput_deadEnd :
    DeadEndReachable (netlistR inputDE) (validCode inputDE)
        (StateSet.allOf [StateSet.univ]) ∧
      engine (netlistR inputDE) (fun (_ : Unit) => StateSet.univ) [StateSet.univ] []
        (deadEndsOldCode inputDE) false (Formula.EF Formula.tru) = Verdict.proved ∧
      engine (netlistR inputDE) (fun (_ : Unit) => StateSet.univ) [StateSet.univ] []
        (deadEndsNetCode inputDE) false (Formula.EF Formula.tru) = Verdict.failure ∧
      ¬ Holds (netlistR inputDE) (fun (_ : Unit) => StateSet.univ)
        (StateSet.allOf ([StateSet.univ] ++ [])) (Formula.EF Formula.tru) := by
  have hI : StateSet.allOf [StateSet.univ] true := by
    intro p hp
    simp at hp
    rw [hp]
    trivial
  have hdead : DeadEnd (netlistR inputDE) (validCode inputDE) true :=
    ⟨⟨true, rfl, trivial⟩, fun ⟨s', h⟩ => not_netlistR_inputDE_true s' h⟩
  refine ⟨⟨true, Reachable.init hI, hdead⟩, ?_, ?_, ?_⟩
  · have hv : engine (netlistR inputDE) (fun (_ : Unit) => StateSet.univ) [StateSet.univ] []
        (deadEndsOldCode inputDE) false (Formula.EF Formula.tru) ≠ Verdict.failure := by
      intro h
      obtain ⟨_, _, _, hd⟩ := (engine_failure_iff _ _ _ _ _ _ _).1 h
      rw [deadEndsOldCode_inputDE] at hd
      exact hd
    rw [engine_eq_checkCTL _ _ _ _ _ _ _ rfl hv, checkCTL_eq_checkStates,
      checkStates_proved_iff]
    intro s _
    rw [eval, eval, EFsym_eq_reach]
    exact Reach.base trivial
  · rw [engine_failure_iff]
    refine ⟨rfl, true, Reachable.init hI, ?_⟩
    rw [deadEnds_netlist]
    exact hdead
  · intro h
    obtain ⟨π, hπ, h0, _⟩ := h true hI
    have := hπ 0
    rw [h0] at this
    exact not_netlistR_inputDE_true _ this

end Deadends

end BddEngine
