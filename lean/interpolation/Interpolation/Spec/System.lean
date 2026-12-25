/-
Module: Netlists and counterexamples

The transition system that `interpolation_engine`
(src/interpolation/interpolation_engine.cpp) checks, and what its verdicts
claim.  Nothing here models code.
-/

namespace Interpolation

/-- The netlist, at the level of states and inputs.

A state `S` is a valuation of the latches, an input `I` a valuation of the
inputs (including the nondeterministic AIG variables).  The next-state
functions of the latches are total: `next s i` is the successor of `s` under
the input `i`.  The initial-state predicate, the invariant constraints
(`netlist.constraints`, which include the assumptions), the transition
constraints (`netlist.transition`) and the property may all depend on the
input of their timeframe; `--reset` makes the initial-state predicate depend
on an input. -/
structure Netlist where
  S : Type
  I : Type
  next : S → I → S
  init : S → I → Prop
  con : S → I → Prop
  tc : S → I → Prop
  prop : S → I → Prop

variable (N : Netlist)

/-- The states `s` and inputs `i` form a run from timeframe `a` to
timeframe `b`: each state from `a + 1` to `b` is the successor of the
previous one. -/
def Run (s : Nat → N.S) (i : Nat → N.I) (a b : Nat) : Prop :=
  ∀ t, a ≤ t → t < b → s (t + 1) = N.next (s t) (i t)

/-- A counterexample with `n + 1` states, i.e., timeframes `0` to `n`: an
initial state, the invariant constraints in all timeframes, the transition
constraints on all transitions, and the property failing in the last
timeframe.

The constraints are required up to the failing state only, and not of an
infinite continuation: these are the semantics of the netlist BMC engine
(`unwind`, which adds no transition constraints in the last timeframe) and
of the counterexample trace that `imct::counterexample` computes. -/
def Counterexample (n : Nat) : Prop :=
  ∃ (s : Nat → N.S) (i : Nat → N.I),
    Run N s i 0 n ∧ N.init (s 0) (i 0) ∧
    (∀ t, t ≤ n → N.con (s t) (i t)) ∧
    (∀ t, t < n → N.tc (s t) (i t)) ∧
    ¬ N.prop (s n) (i n)

/-- The property holds: there is no counterexample, of any length.  This is
what `PROVED` claims. -/
def Safe : Prop := ∀ n, ¬ Counterexample N n

theorem not_safe_of_counterexample {n : Nat} (h : Counterexample N n) :
    ¬ Safe N :=
  fun hsafe => hsafe n h

end Interpolation
