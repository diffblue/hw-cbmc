/-
Module: Proofs — the netlist

The engine's `EX` (`Impl.Netlist.EXcode`) is exactly the pre-image of
`netlistR`, its forward image `post` (`Impl.Netlist.postCode`) exactly the
image, and `valid` (`Impl.Netlist.validCode`) contains the constrained
initial states and every successor.  So the theorems of `Proof.Engine` apply
to the netlist with `R = netlistR N` and `valid = validCode N`, without any
assumption on `N`.  `Proof.EX` shows that the model of the C++ `EX` at the
level of BDD variables computes `EXcode`.

`netlistR` is not the intended relation `designR`: it lets a state take the
transitions of any of its `inputEq`-variants (`netlistR_iff_designR`), and
this changes the verdict for `AX` (`designR_ne_netlistR`, the KNOWNBUG test
`regression/ebmc/BDD/AX_input1`).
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

/-- **The engine's forward image is the image of `netlistR`**, the dual of
`EXcode_eq_pre`.  Exact: no assumption on the netlist is needed. -/
theorem postCode_eq_post (N : NetlistSystem S) (f : StateSet S) :
    postCode N f = post (netlistR N) f := by
  apply StateSet.ext
  intro s'
  constructor
  · intro ⟨s₀, ⟨s, heq, hf⟩, hc₀, ht, hc'⟩
    exact ⟨s, hf, s₀, heq, hc₀, ht, hc'⟩
  · intro ⟨s, hf, s₀, heq, hc₀, ht, hc'⟩
    exact ⟨s₀, ⟨s, heq, hf⟩, hc₀, ht, hc'⟩

/-- Successors always satisfy the in-state constraints, so a path of
`netlistR` stays inside `constraint` from its second state on. -/
theorem netlistR_constraint_right (N : NetlistSystem S) {s s' : S}
    (h : netlistR N s s') : N.constraint s' := by
  obtain ⟨_, _, _, _, hc'⟩ := h
  exact hc'

/-- The source of a transition satisfies the constraints up to the choice of
input values.  (The engine's sets do not distinguish `inputEq`-variants of a
latch state, which is why the constraint appears here under `inputEq`.) -/
theorem netlistR_constraint_left (N : NetlistSystem S) {s s' : S}
    (h : netlistR N s s') : ∃ s₀, N.inputEq s s₀ ∧ N.constraint s₀ := by
  obtain ⟨s₀, heq, hc₀, _, _⟩ := h
  exact ⟨s₀, heq, hc₀⟩

/-- `check_AGp` starts from `!p` conjoined with the constraints, so the whole
chain it explores lies in `constraint` (up to input values).  This is the
sense in which the engine's reachability answer is relativised to the
constraints. -/
theorem reach_in_constraint (N : NetlistSystem S) (T : StateSet S)
    (hT : T ⊆ N.constraint) {s : S} (h : Reach (netlistR N) T s) :
    ∃ s₀, N.inputEq s s₀ ∧ N.constraint s₀ := by
  cases h with
  | base hp => exact ⟨s, N.inputEq_refl s, hT s hp⟩
  | step hR _ => exact netlistR_constraint_left N hR

/-- When `netlistR` is left-total on all valuations.  This fails as soon as a
`TRANS` removes all successors of some valuation, or the constraints (INVAR,
supported `always p` assumptions) exclude some latch valuation for every
input, even if no reachable state is a dead end.  The engine therefore does
not rely on it; see `netlist_engine_proved_iff`. -/
theorem leftTotal_netlistR_iff (N : NetlistSystem S) :
    LeftTotal (netlistR N) ↔ ∀ s, ∃ s₀ s', N.inputEq s s₀ ∧ N.constraint s₀ ∧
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
  refine ⟨s, N.inputEq_refl s, hC s ?_⟩
  intro c hc
  exact hs c (List.mem_append.2 (Or.inr hc))

/-- Every successor is valid. -/
theorem validCode_succ (N : NetlistSystem S) :
    ∀ s s', netlistR N s s' → validCode N s' :=
  fun _ s' h => ⟨s', N.inputEq_refl s', netlistR_constraint_right N h⟩

/-- `dead_ends` computes the dead ends of `netlistR`: `EX(true)` is
`EXcode N univ`, the states with a successor. -/
theorem deadEnds_netlist (N : NetlistSystem S) :
    (validCode N ∩ (EXcode N StateSet.univ).compl) =
      DeadEnd (netlistR N) (validCode N) := by
  rw [EXcode_eq_pre, ← deadEndsCode_eq]
  rfl

/-! ### `netlistR` and the intended relation `designR` -/

/-- A state takes the transitions of its `inputEq`-variants. -/
theorem netlistR_iff_designR (N : NetlistSystem S) (s s' : S) :
    netlistR N s s' ↔ ∃ s₀, N.inputEq s s₀ ∧ designR N s₀ s' := by
  constructor
  · intro ⟨s₀, heq, hc₀, ht, hc'⟩
    exact ⟨s₀, heq, hc₀, ht, hc'⟩
  · intro ⟨s₀, heq, hc₀, ht, hc'⟩
    exact ⟨s₀, heq, hc₀, ht, hc'⟩

theorem designR_le_netlistR (N : NetlistSystem S) {s s' : S}
    (h : designR N s s') : netlistR N s s' :=
  (netlistR_iff_designR N s s').2 ⟨s, N.inputEq_refl s, h⟩

/-- `regression/ebmc/BDD/AX_input1.smv` (`IVAR a; VAR b; next(b) := a`), with
a state as the pair `(b, a)`. -/
def axInput : NetlistSystem (Bool × Bool) where
  trans := fun s s' => s'.1 = s.2
  constraint := fun _ => True
  init := fun _ => True
  inputEq := fun s s₀ => s.1 = s₀.1
  inputEq_refl := fun _ => rfl

/-- **`netlistR` differs from `designR`.**  In the state `b = false`,
`a = true`, every successor has `b` under `designR`, but not under
`netlistR`: the engine refutes `AG (a -> AX b)`, which holds. -/
theorem designR_ne_netlistR :
    preAll (designR axInput) (fun s => s.1 = true) (false, true) ∧
      ¬ preAll (netlistR axInput) (fun s => s.1 = true) (false, true) := by
  constructor
  · intro s' ⟨_, ht, _⟩
    exact ht
  · intro h
    have := h (false, false) ⟨(false, false), rfl, trivial, rfl, trivial⟩
    exact Bool.false_ne_true this

section Engine

variable [Enumerated S] (N : NetlistSystem S) (L : A → StateSet S)
  (initial constraints : List (StateSet S)) (ch : AGpChoices S)
  (hC : ∀ s, StateSet.allOf constraints s → N.constraint s)

include hC

/-- **The engine on a netlist**, `proved`: no assumption on the netlist, the
constraints or the assumptions; the engine either fails or is right. -/
theorem netlist_engine_proved_iff (b : Bool) (φ : Formula A) (hφ : isAGp φ = none)
    (hv : engine (netlistR N) L initial constraints (validCode N) ch b φ ≠ Verdict.failure) :
    engine (netlistR N) L initial constraints (validCode N) ch b φ = Verdict.proved ↔
      Holds (netlistR N) L (StateSet.allOf (initial ++ constraints)) φ :=
  engine_proved_iff (netlistR N) L initial constraints (validCode N) ch
    (validCode_init N initial constraints hC) (validCode_succ N) b φ hφ hv

/-- **The engine on a netlist**, `refuted`. -/
theorem netlist_engine_refuted_iff (b : Bool) (φ : Formula A) (hφ : isAGp φ = none)
    (hv : engine (netlistR N) L initial constraints (validCode N) ch b φ ≠ Verdict.failure) :
    engine (netlistR N) L initial constraints (validCode N) ch b φ = Verdict.refuted ↔
      ¬ Holds (netlistR N) L (StateSet.allOf (initial ++ constraints)) φ :=
  engine_refuted_iff (netlistR N) L initial constraints (validCode N) ch
    (validCode_init N initial constraints hC) (validCode_succ N) b φ hφ hv

end Engine

end BddEngine
