/-
Module: From the netlist to the transition relation

`bdd_enginet::build_BDDs` fills in

    transition_relation.variables            -- current/next pairs, is_input
    transition_relation.transition_conjuncts -- next-state functions, TRANS
    transition_relation.constraint_conjuncts -- netlist constraints, assumptions
    initial_BDDs                             -- initial-state conjuncts

and `bdd_model_checkert::EX` then computes a pre-image over those.  This
module shows that the pre-image the C++ computes — with the in-state
constraints conjoined on both sides and the current-state copies of the
*input* variables existentially quantified — is exactly `pre R` for the
relation `R` defined here.  Everything proved in `ModelChecker.lean` and
`Engine.lean` about `pre R` therefore applies to the engine.
-/

import BddEngine.Engine

namespace BddEngine

variable {S : Type}

/-- The netlist as the BDD engine sees it.  A state is a valuation of all BDD
variables, i.e. of the latches *and* the inputs. -/
structure NetlistSystem (S : Type) where
  /-- Conjunction of `transition_relation.transition_conjuncts`: the
  next-state functions of the latches together with any `TRANS` constraints. -/
  trans : S → S → Prop
  /-- Conjunction of `transition_relation.constraint_conjuncts`: the netlist
  constraints plus the supported `always p` assumptions. -/
  constraint : StateSet S
  /-- Conjunction of `initial_BDDs`. -/
  init : StateSet S
  /-- Two valuations that agree on every latch variable, differing at most on
  the input variables.  `EX` quantifies the current-state copies of the input
  variables (`project_inputs`, and the `is_input` half of
  `quantified_vars` in `EX`), so the engine's results are closed under this
  relation. -/
  inputEq : S → S → Prop
  inputEq_refl : ∀ s, inputEq s s

/-- What `bdd_model_checkert::EX` computes:

    for(const auto &c : constraint_conjuncts) f = f & c;   -- target in C
    mini_bddt p_next = current_to_next(f);
    conjuncts = { p_next } ∪ transition_conjuncts ∪ constraint_conjuncts;
    quantified_vars = all next-state vars ∪ current vars of inputs;
    return conjoin_and_quantify(conjuncts, quantified_vars);

Reading the quantifiers: the next-state variables are the successor state
`s'`, and the current-state input variables are the `inputEq`-variants `s₀`
of the state the result is evaluated at. -/
def EXcode (N : NetlistSystem S) (f : StateSet S) : StateSet S :=
  fun s => ∃ s₀, N.inputEq s s₀ ∧ N.constraint s₀ ∧
    ∃ s', N.trans s₀ s' ∧ N.constraint s' ∧ f s'

/-- The transition relation the engine effectively model-checks. -/
def netlistR (N : NetlistSystem S) : S → S → Prop :=
  fun s s' => ∃ s₀, N.inputEq s s₀ ∧ N.constraint s₀ ∧ N.trans s₀ s' ∧
    N.constraint s'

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

/-- Dead ends are exactly the states from which no constrained successor
exists.  Since `constraint` carries the supported `always` assumptions, an
assumption can make `netlistR` fail to be left-total even when the
netlist's own transition relation is — which is what `Deadends.lean` is
about. -/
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

end BddEngine
