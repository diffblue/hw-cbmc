/-
Module: Proofs — the netlist

The engine's `EX` (`Impl.Netlist.EXcode`) is exactly the pre-image of
`netlistR`, and `valid` (`Impl.Netlist.validCode`) contains the constrained
initial states and every successor, so `dead_ends`
(`Impl.Netlist.deadEndsNetCode`) is exactly the set of dead ends
(`deadEnds_netlist`) and contains every reachable one
(`deadComplete_deadEndsNetCode`).  So the theorems of `Proof.Engine` apply
to the netlist with `R = netlistR N`, without any assumption on `N`.  `Proof.EX` shows that the model of the C++
`EX` at the level of BDD variables computes `EXcode`.

`netlistR` lets a state take the transitions of its `choiceEq`-variants
(`netlistR_iff_designR`).  When no input is a choice, it is `designR`
(`netlistR_eq_designR`), and the verdicts are those over `designR`
(`netlist_engine_proved_iff_designR`): `regression/ebmc/BDD/AX_input1`
(`VAR a`) is decided correctly (`axInputState_AX`).  For a choice (an SMV
`IVAR`) the engine quantifies the input, as NuSMV does, and this changes
the verdict for `AX` compared with `designR` (`designR_ne_netlistR`).
-/

import BddEngine.Impl.Netlist
import BddEngine.Proof.Engine

namespace BddEngine

variable {S : Type} {A : Type}

/-- **The engine's `EX` is a pre-image.**  Exact: no assumption on the
netlist, the constraints or the inputs is needed. -/
theorem EXcode_eq_pre (N : NetlistSystem S) (f : StateSet S) :
    EXcode N f = pre (netlistR N) f := by
  apply StateSet.ext
  intro s
  constructor
  · intro ⟨s₀, heq, hc₀, s', ht, hc', hf⟩
    exact ⟨s', ⟨s₀, heq, hc₀, ht, hc'⟩, hf⟩
  · intro ⟨s', ⟨s₀, heq, hc₀, ht, hc'⟩, hf⟩
    exact ⟨s₀, heq, hc₀, s', ht, hc', hf⟩

/-- Successors always satisfy the in-state constraints, so a path of
`netlistR` stays inside `constraint` from its second state on. -/
theorem netlistR_constraint_right (N : NetlistSystem S) {s s' : S}
    (h : netlistR N s s') : N.constraint s' := by
  obtain ⟨_, _, _, _, hc'⟩ := h
  exact hc'

/-- The source of a transition satisfies the constraints up to the values
of the choices. -/
theorem netlistR_constraint_left (N : NetlistSystem S) {s s' : S}
    (h : netlistR N s s') : ∃ s₀, N.choiceEq s s₀ ∧ N.constraint s₀ := by
  obtain ⟨s₀, heq, hc₀, _, _⟩ := h
  exact ⟨s₀, heq, hc₀⟩

/-- `check_AGp` starts from `!p` conjoined with the constraints, so the whole
chain it explores lies in `constraint` (up to input values).  This is the
sense in which the engine's reachability answer is relativised to the
constraints. -/
theorem reach_in_constraint (N : NetlistSystem S) (T : StateSet S)
    (hT : T ⊆ N.constraint) {s : S} (h : Reach (netlistR N) T s) :
    ∃ s₀, N.choiceEq s s₀ ∧ N.constraint s₀ := by
  cases h with
  | base hp => exact ⟨s, N.choiceEq_refl s, hT s hp⟩
  | step hR _ => exact netlistR_constraint_left N hR

/-- When `netlistR` is left-total on all valuations.  This fails as soon as a
`TRANS` removes all successors of some valuation, or the constraints (INVAR,
supported `always p` assumptions) exclude some latch valuation for every
input, even if no reachable state is a dead end.  The engine therefore does
not rely on it; see `netlist_engine_proved_iff`. -/
theorem leftTotal_netlistR_iff (N : NetlistSystem S) :
    LeftTotal (netlistR N) ↔ ∀ s, ∃ s₀ s', N.choiceEq s s₀ ∧ N.constraint s₀ ∧
      N.trans s₀ s' ∧ N.constraint s' := by
  constructor
  · intro h s
    obtain ⟨s', s₀, heq, hc₀, ht, hc'⟩ := h s
    exact ⟨s₀, s', heq, hc₀, ht, hc'⟩
  · intro h s
    obtain ⟨s₀, s', heq, hc₀, ht, hc'⟩ := h s
    exact ⟨s', s₀, heq, hc₀, ht, hc'⟩

/-- The constrained initial states are valid. -/
theorem validCode_init (N : NetlistSystem S) (initial constraints : List (StateSet S))
    (hC : ∀ s, StateSet.allOf constraints s → N.constraint s) :
    ∀ s, StateSet.allOf (initial ++ constraints) s → validCode N s := by
  intro s hs
  refine ⟨s, N.choiceEq_refl s, hC s ?_⟩
  intro c hc
  exact hs c (List.mem_append.2 (Or.inr hc))

/-- Every successor is valid. -/
theorem validCode_succ (N : NetlistSystem S) :
    ∀ s s', netlistR N s s' → validCode N s' :=
  fun _ s' h => ⟨s', N.choiceEq_refl s', netlistR_constraint_right N h⟩

/-- **`dead_ends` computes the dead ends of `netlistR`**: `EX(true)` is
`EXcode N univ`, the states with a successor. -/
theorem deadEnds_netlist (N : NetlistSystem S) :
    deadEndsNetCode N = DeadEnd (netlistR N) (validCode N) := by
  rw [deadEndsNetCode, EXcode_eq_pre, ← deadEndsCode_eq]
  rfl

/-! ### `dead_ends` -/

theorem deadSound_deadEndsNetCode (N : NetlistSystem S) (I : StateSet S) :
    DeadSound (netlistR N) (validCode N) I (deadEndsNetCode N) := by
  intro z _ hd
  rw [deadEnds_netlist] at hd
  exact hd

/-- **`dead_ends` contains every reachable dead end**: the constrained
initial states and all successors are valid.  No assumption. -/
theorem deadComplete_deadEndsNetCode (N : NetlistSystem S)
    (initial constraints : List (StateSet S))
    (hC : ∀ s, StateSet.allOf constraints s → N.constraint s) :
    DeadComplete (netlistR N) (StateSet.allOf (initial ++ constraints)) (deadEndsNetCode N) := by
  have h := deadComplete_deadEndsCode (netlistR N) (validCode N) _
    (validCode_init N initial constraints hC) (validCode_succ N)
  rw [deadEndsCode_eq, ← deadEnds_netlist] at h
  exact h

/-! ### `netlistR` and the intended relation `designR` -/

/-- A state takes the transitions of its `choiceEq`-variants. -/
theorem netlistR_iff_designR (N : NetlistSystem S) (s s' : S) :
    netlistR N s s' ↔ ∃ s₀, N.choiceEq s s₀ ∧ designR N s₀ s' := by
  constructor
  · intro ⟨s₀, heq, hc₀, ht, hc'⟩
    exact ⟨s₀, heq, hc₀, ht, hc'⟩
  · intro ⟨s₀, heq, hc₀, ht, hc'⟩
    exact ⟨s₀, heq, hc₀, ht, hc'⟩

theorem designR_le_netlistR (N : NetlistSystem S) {s s' : S}
    (h : designR N s s') : netlistR N s s' :=
  (netlistR_iff_designR N s s').2 ⟨s, N.choiceEq_refl s, h⟩

/-- **Without choices, the engine's relation is `designR`.** -/
theorem netlistR_eq_designR (N : NetlistSystem S) (h : ∀ s t, N.choiceEq s t → s = t) :
    netlistR N = designR N := by
  funext s s'
  apply propext
  rw [netlistR_iff_designR]
  constructor
  · intro ⟨s₀, he, hd⟩
    rw [h s s₀ he]
    exact hd
  · intro hd
    exact ⟨s, N.choiceEq_refl s, hd⟩

/-- `IVAR a; VAR b; next(b) := a`, with a state as the pair `(b, a)`: `a`
is a choice. -/
def axInput : NetlistSystem (Bool × Bool) where
  trans := fun s s' => s'.1 = s.2
  constraint := fun _ => True
  init := fun _ => True
  inputEq := fun s s₀ => s.1 = s₀.1
  inputEq_refl := fun _ => rfl
  choiceEq := fun s s₀ => s.1 = s₀.1
  choiceEq_refl := fun _ => rfl

/-- **For a choice, `netlistR` differs from `designR`.**  In the state
`b = false`, `a = true`, every successor has `b` under `designR`, but not
under `netlistR`: with `a` an `IVAR`, the engine refutes `AG (a -> AX b)`,
as NuSMV does, which quantifies an `IVAR` existentially. -/
theorem designR_ne_netlistR :
    preAll (designR axInput) (fun s => s.1 = true) (false, true) ∧
      ¬ preAll (netlistR axInput) (fun s => s.1 = true) (false, true) := by
  constructor
  · intro s' ⟨_, ht, _⟩
    exact ht
  · intro h
    have := h (false, false) ⟨(false, false), rfl, trivial, rfl, trivial⟩
    exact Bool.false_ne_true this

/-- `regression/ebmc/BDD/AX_input1.smv` (`VAR a; VAR b; next(b) := a`, `a`
unassigned): `a` is an input that is part of the state, not a choice. -/
def axInputState : NetlistSystem (Bool × Bool) where
  trans := fun s s' => s'.1 = s.2
  constraint := fun _ => True
  init := fun _ => True
  inputEq := fun s s₀ => s.1 = s₀.1
  inputEq_refl := fun _ => rfl
  choiceEq := fun s s₀ => s = s₀
  choiceEq_refl := fun _ => rfl

/-- **With the input in the state, the engine's `AX` is that of `designR`**:
in the state `b = false`, `a = true`, every `netlistR` successor has `b`,
so `AG (a -> AX b)` is proved (the CORE test `AX_input1`). -/
theorem axInputState_AX :
    preAll (netlistR axInputState) (fun s => s.1 = true) (false, true) := by
  rw [netlistR_eq_designR axInputState (fun _ _ h => h)]
  intro s' ⟨_, ht, _⟩
  exact ht

section Engine

variable [Enumerated S] (N : NetlistSystem S) (L : A → StateSet S)
  (initial constraints : List (StateSet S))
  (hC : ∀ s, StateSet.allOf constraints s → N.constraint s)

include hC

/-- **The engine on a netlist fails exactly when it has to**: the formula
needs left-totality and a dead end is reachable.  No assumption. -/
theorem netlist_engine_failure_iff (b : Bool) (φ : Formula A) :
    engine (netlistR N) L initial constraints (deadEndsNetCode N) b φ = Verdict.failure ↔
      needsLeftTotal φ = true ∧
        DeadEndReachable (netlistR N) (validCode N) (StateSet.allOf (initial ++ constraints)) := by
  rw [engine_failure_iff, deadEndReachable_iff_of _ _ _ _
    (deadComplete_deadEndsNetCode N initial constraints hC)
    (deadSound_deadEndsNetCode N _)]

/-- **The engine on a netlist**, `proved`: no assumption on the netlist, the
constraints or the assumptions; the engine either fails or is right. -/
theorem netlist_engine_proved_iff (b : Bool) (φ : Formula A)
    (hφ : isAGp φ = none)
    (hv : engine (netlistR N) L initial constraints (deadEndsNetCode N) b φ ≠ Verdict.failure) :
    engine (netlistR N) L initial constraints (deadEndsNetCode N) b φ = Verdict.proved ↔
      Holds (netlistR N) L (StateSet.allOf (initial ++ constraints)) φ :=
  engine_proved_iff (netlistR N) L initial constraints (deadEndsNetCode N)
    (deadComplete_deadEndsNetCode N initial constraints hC) b φ hφ hv

/-- **The engine on a netlist**, `refuted`. -/
theorem netlist_engine_refuted_iff (b : Bool) (φ : Formula A)
    (hφ : isAGp φ = none)
    (hv : engine (netlistR N) L initial constraints (deadEndsNetCode N) b φ ≠ Verdict.failure) :
    engine (netlistR N) L initial constraints (deadEndsNetCode N) b φ = Verdict.refuted ↔
      ¬ Holds (netlistR N) L (StateSet.allOf (initial ++ constraints)) φ :=
  engine_refuted_iff (netlistR N) L initial constraints (deadEndsNetCode N)
    (deadComplete_deadEndsNetCode N initial constraints hC) b φ hφ hv

/-- **Without choices, the CTL verdicts are those over `designR`**, the
transition system in which the inputs are part of the state: unless the
engine fails, it reports `proved` iff the property holds over `designR`. -/
theorem netlist_engine_proved_iff_designR (hch : ∀ s t, N.choiceEq s t → s = t)
    (b : Bool) (φ : Formula A) (hφ : isAGp φ = none)
    (hv : engine (netlistR N) L initial constraints (deadEndsNetCode N) b φ ≠ Verdict.failure) :
    engine (netlistR N) L initial constraints (deadEndsNetCode N) b φ = Verdict.proved ↔
      Holds (designR N) L (StateSet.allOf (initial ++ constraints)) φ := by
  rw [netlist_engine_proved_iff N L initial constraints hC b φ hφ hv,
    netlistR_eq_designR N hch]

end Engine

end BddEngine
