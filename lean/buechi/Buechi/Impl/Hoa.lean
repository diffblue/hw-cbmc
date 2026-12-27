/-
Module: Implementation — from the HOA automaton to the product

Models what `ltl_to_buechi` (src/temporal-logic/ltl_to_buechi.cpp) builds from
the HOA automaton that `ltl2tgba` prints: the initial state constraint, the
transition constraint, `is_error_state`, `is_safety_only`, the liveness signal
and the error signal, after `hoat::buechi_acceptance_cleanup`
(src/temporal-logic/hoa.cpp).

A state of the automaton is its HOA state number, as in the C++, where the
fresh state variable has type `integer_range_typet{0, max_state_number}`.
An edge label is evaluated on the current model state; `atom n` is the state
predicate that `ltl_sva_to_string.atom(ap_map[n])` denotes.  Parsing the HOA
text, `hoa_label_to_expr` and the renaming of the state symbol are not
modelled.
-/

import Buechi.Impl.Encoding

namespace Buechi
namespace Hoa

/-- `hoat::labelt`, as far as `hoa_label_to_expr` interprets it. -/
inductive Label where
  | t
  | f
  | or (a b : Label)
  | and (a b : Label)
  | not (a : Label)
  | ap (n : Nat)

/-- The meaning of `hoa_label_to_expr(label, ...)` on a model state. -/
def Label.eval (atom : Nat → S → Prop) : Label → S → Prop
  | .t, _ => True
  | .f, _ => False
  | .or a b, s => a.eval atom s ∨ b.eval atom s
  | .and a b, s => a.eval atom s ∧ b.eval atom s
  | .not a, s => ¬ a.eval atom s
  | .ap n, s => atom n s

/-- `hoat::edget` with its single destination; `ltl_to_buechi` throws
"edge must have one destination state" otherwise. -/
structure Edge where
  label : Label
  dest : Nat

/-- One entry of `hoat::body`: the state's number, whether it is accepting
(`is_accepting()`, a non-empty `acc_sig`), and its edges. -/
structure State where
  number : Nat
  accepting : Bool
  edges : List Edge

/-- The parsed automaton: the `Start:` headers and the body. -/
structure Automaton where
  start : List Nat
  body : List State

variable (h : Automaton)

/-! ### `buechi_acceptance_cleanup` -/

/-- An edge of `hoat::graph()`: labels are ignored. -/
def GraphEdge (a b : Nat) : Prop :=
  ∃ st ∈ h.body, st.number = a ∧ ∃ e ∈ st.edges, e.dest = b

/-- A non-empty path in `hoat::graph()`. -/
inductive GraphPath : Nat → Nat → Prop
  | edge {a b : Nat} : GraphEdge h a b → GraphPath a b
  | step {a b c : Nat} : GraphEdge h a b → GraphPath b c → GraphPath a c

/-- `shortest_loop(state.first.number, loop_path)` returns a non-empty path.
That `grapht::shortest_loop` finds a loop exactly when there is one is
assumed, not proved. -/
def OnCycle (n : Nat) : Prop := GraphPath h n n

open Classical in
/-- `hoat::buechi_acceptance_cleanup`:

    for(auto &state : body)
    {
      if(state.first.is_accepting())
      {
        hoa_grapht::patht loop_path;
        as_graph.shortest_loop(state.first.number, loop_path);
        // when this state is not part of any cycle,
        // then we cannot have Buechi acceptance via this state
        if(loop_path.empty())
          state.first.acc_sig.clear();
      }
    } -/
noncomputable def cleanup : Automaton where
  start := h.start
  body := h.body.map fun st =>
    { st with accepting := st.accepting && decide (OnCycle h st.number) }

/-! ### The automaton that `ltl_to_buechi` builds -/

/-- The automaton that `init` and `trans` of `buechi_transt` describe:

    for(auto &item : hoa.header)
      if(item.first == "Start:")
      {
        ...
        init_disjuncts.push_back(
          equal_exprt{buechi_state, from_integer(state_number, state_type)});
      }
    ...
    for(auto &state : hoa.body)
    {
      auto pre =
        equal_exprt{buechi_state, from_integer(state.first.number, state_type)};
      for(auto &edge : state.second)
      {
        ...
        auto cond = hoa_label_to_expr(edge.label, ltl_sva_to_string, ap_map);
        auto post = equal_exprt{
          buechi_next_state,
          from_integer(edge.dest_states.front(), state_type)};
        trans_disjuncts.push_back(and_exprt{pre, cond, post});
      }
    }

`instrument_buechi` conjoins these with the initial states and the
transition relation of the model, which is `product`.  The accepting states
are those with `is_accepting()`. -/
def toAutomaton (atom : Nat → S → Prop) : Buechi.Automaton S Nat where
  init q := q ∈ h.start
  step q s q' := ∃ st ∈ h.body, st.number = q ∧
    ∃ e ∈ st.edges, e.label.eval atom s ∧ e.dest = q'
  accepting q := ∃ st ∈ h.body, st.number = q ∧ st.accepting = true

/-- `is_error_state`: an accepting state with an edge labelled `t` to
itself.

    if(!state.first.is_accepting())
      return false;

    for(auto &edge : state.second)
    {
      if(edge.label.id() == "t")
        for(auto &dest : edge.dest_states)
          if(dest == state.first.number)
            return true;
    }

    return false; -/
def IsErrorState (st : State) : Prop :=
  st.accepting = true ∧ ∃ e ∈ st.edges, e.label = .t ∧ e.dest = st.number

/-- `is_safety_only`: all accepting states are error states.

    for(auto &state : hoa.body)
      if(state.first.is_accepting() && !is_error_state(state))
        return false;

    return true; -/
def IsSafetyOnly : Prop :=
  ∀ st ∈ h.body, st.accepting = true → IsErrorState st

/-- The destination test in the error-signal loop, via `state_map`:

    auto dest_state_it = state_map.find(edge.dest_states.front());
    CHECK_RETURN(dest_state_it != state_map.end());
    if(is_error_state(dest_state_it->second)) -/
def ErrorNumber (n : Nat) : Prop :=
  ∃ st ∈ h.body, st.number = n ∧ IsErrorState st

/-- `liveness_signal`: `false` if the automaton is safety only, otherwise
the disjunction of `buechi_state == n` over the accepting states `n`. -/
def livenessSignal (q : Nat) : Prop :=
  ¬ IsSafetyOnly h ∧ ∃ st ∈ h.body, st.accepting = true ∧ st.number = q

/-- `error_signal`: the disjunction of `buechi_state == n && cond` over the
edges, with label `cond`, from a state `n` into an error state.

    auto pre = equal_exprt{
      buechi_state, from_integer(state.first.number, state_type)};
    auto cond = hoa_label_to_expr(edge.label, ltl_sva_to_string, ap_map);
    error_disjuncts.push_back(and_exprt{pre, cond}); -/
def errorSignal (atom : Nat → S → Prop) (q : Nat) (s : S) : Prop :=
  ∃ st ∈ h.body, st.number = q ∧
    ∃ e ∈ st.edges, e.label.eval atom s ∧ ErrorNumber h e.dest

/-- The path condition that `instrument_buechi` emits for the automaton
`ltl_to_buechi` returns: `F G !liveness_signal` and `G !error_signal` (the
latter as `AG !error_signal` when there is no liveness component, which is
`G` on a single path). -/
def EncodedPath (atom : Nat → S → Prop) (path : Path (S × Nat)) : Prop :=
  EventuallyAlways (fun n => ¬ livenessSignal h (path n).2) ∧
    ∀ n, ¬ errorSignal h atom (path n).2 (path n).1

/-- The HOA state numbers are distinct. -/
def WellFormed : Prop :=
  ∀ a ∈ h.body, ∀ b ∈ h.body, a.number = b.number → a = b

/-- `n` is the number of a state in the body. -/
def IsState (n : Nat) : Prop := ∃ st ∈ h.body, st.number = n

/-- What `ltl2tgba --complete` provides, read on model states: the start
states and all edge destinations are states of the body (as in any valid HOA
automaton), and every state has, for every model state, an edge whose label
holds.  Unlike `Buechi.Complete` for all of `Nat`, this can hold: numbers
that are not states have no edges. -/
def Complete (atom : Nat → S → Prop) : Prop :=
  (∀ q ∈ h.start, IsState h q) ∧
    ∀ st ∈ h.body, (∀ e ∈ st.edges, IsState h e.dest) ∧
      ∀ s, ∃ e ∈ st.edges, e.label.eval atom s

end Hoa
end Buechi
