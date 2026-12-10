/-
Module: AIGER 1.9 denotational semantics

Author: generated for diffblue/hw-cbmc

This module is independent of EBMC.  It defines the behavior of an elaborated
AIGER model after literals and AND gates have been interpreted as Boolean
functions.  Syntax, literal numbering, symbol tables, and ASCII/binary parsing
are deliberately outside this semantic layer.
-/

namespace Aiger

/-- A Boolean valuation of AIGER variables at one time frame. -/
abbrev Valuation (Var : Type) := Var → Bool

/-- The denotation of an AIGER literal or combinational AIG. -/
abbrev Signal (Var : Type) := Valuation Var → Bool

/-- A Boolean condition over one time frame. -/
abbrev Condition (Var : Type) := Valuation Var → Prop

/-- The semantic content of an AIGER latch declaration.  `none` is AIGER's
uninitialized reset value (the latch literal used as its own reset). -/
structure Latch (Var : Type) where
  nextValue : Signal Var
  reset : Option Bool

/-- An elaborated AIGER 1.9 model.  Variables not returned by `latch` are free
at each time frame; this covers primary inputs. -/
structure Model (Var : Type) where
  latch : Var → Option (Latch Var)
  constraint : Condition Var
  outputs : List (Signal Var)
  bad : List (Signal Var)
  fairness : List (Signal Var)
  justice : List (List (Signal Var))

/-- An infinite sequence of AIGER valuations. -/
abbrev Trace (Var : Type) := Nat → Valuation Var

/-- A predicate holds infinitely often. -/
def InfinitelyOften (p : Nat → Prop) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ p m

/-- The reset relation of an elaborated AIGER model. -/
def ResetsHold (model : Model Var) (valuation : Valuation Var) : Prop :=
  ∀ var latch value,
    model.latch var = some latch → latch.reset = some value →
      valuation var = value

/-- The latch transition relation at one time frame. -/
def LatchesStep (model : Model Var)
    (current next : Valuation Var) : Prop :=
  ∀ var latch, model.latch var = some latch →
    next var = latch.nextValue current

/-- The standard infinite-trace semantics of an AIGER model. -/
def IsTrace (model : Model Var) (trace : Trace Var) : Prop :=
  ResetsHold model (trace 0) ∧
    (∀ n, LatchesStep model (trace n) (trace (n + 1))) ∧
    (∀ n, model.constraint (trace n))

/-- A bad-state signal is asserted at this time frame. -/
def BadAt (model : Model Var) (trace : Trace Var) (n : Nat) : Prop :=
  ∃ bad, bad ∈ model.bad ∧ bad (trace n) = true

/-- No bad-state signal is asserted on the trace. -/
def Safe (model : Model Var) (trace : Trace Var) : Prop :=
  ∀ n, ¬ BadAt model trace n

/-- Every AIGER fairness signal occurs infinitely often. -/
def Fair (model : Model Var) (trace : Trace Var) : Prop :=
  ∀ signal, signal ∈ model.fairness →
    InfinitelyOften (fun n => signal (trace n) = true)

/-- Acceptance part of one justice set: fairness and every member recur. -/
def JusticeAcceptance (model : Model Var)
    (justice : List (Signal Var)) (trace : Trace Var) : Prop :=
  Fair model trace ∧
    ∀ signal, signal ∈ justice →
      InfinitelyOften (fun n => signal (trace n) = true)

/-- One justice set is witnessed by a valid fair trace. -/
def JusticeWitness (model : Model Var) (justice : List (Signal Var))
    (trace : Trace Var) : Prop :=
  IsTrace model trace ∧ JusticeAcceptance model justice trace

/-- Values of all ordinary AIGER outputs at one time frame. -/
def OutputValues (model : Model Var) (trace : Trace Var) (n : Nat) :
    List Bool :=
  model.outputs.map (fun output => output (trace n))

end Aiger
