/-
Module: Specification — quantification over BDD variables

What `apply_schedule` and `conjoin_and_quantify` are supposed to compute:
the monolithic `∃ vars. (c₀ ∧ … ∧ cₙ)`; the condition on the quantification
schedule under which interleaving is allowed; and assumption M3 on
`support()`.
-/

import BddEngine.Basic.StateSets

namespace BddEngine

namespace EarlyQuant

/-- A state is a valuation of the BDD variables. -/
abbrev Valuation := Nat → Bool

/-- Change the value of one variable. -/
def update (σ : Valuation) (v : Nat) (b : Bool) : Valuation :=
  fun w => if w = v then b else σ w

/-- `∃ v. p`; this is the meaning of `exists` on one variable; `mgr.exists(bdd, cube)`
is `existsVars` of the variables of the cube. -/
def existsVar (v : Nat) (p : StateSet Valuation) : StateSet Valuation :=
  fun σ => ∃ b, p (update σ v b)

/-- Quantify a list of variables, in order. -/
def existsVars : List Nat → StateSet Valuation → StateSet Valuation
  | [], p => p
  | v :: vs, p => existsVars vs (existsVar v p)

/-- `p` does not depend on `v`.  This is what "`v` is not in the support of
`p`" gives us (assumption M3). -/
def Indep (v : Nat) (p : StateSet Valuation) : Prop :=
  ∀ σ b, p σ ↔ p (update σ v b)

/-- Assumption M3: `support()` is complete, i.e. a BDD does not depend on a
variable that is not in its support. -/
def SupportOK (support : StateSet Valuation → List Nat) : Prop :=
  ∀ b v, v ∉ support b → Indep v b

/-- A conjunct together with the variables quantified immediately after it,
i.e. one entry `(conjuncts[i], quantify_after[i])` of the C++ loop. -/
abbrev Entry := StateSet Valuation × List Nat

/-- All variables quantified by a schedule, in order. -/
def allVars : List Entry → List Nat
  | [] => []
  | (_, vs) :: rest => vs ++ allVars rest

/-- The monolithic result: conjoin everything, then quantify. -/
def monolithic (l : List Entry) : StateSet Valuation :=
  existsVars (allVars l) (StateSet.allOf (l.map Prod.fst))

/-- The property `last_use` establishes: a variable quantified after conjunct
`i` does not occur in any later conjunct (`Proof.EarlyQuantification`
proves it for the model of `make_schedule`, given `SupportOK`). -/
def ScheduleOK : List Entry → Prop
  | [] => True
  | (_, vs) :: rest =>
      (∀ v ∈ vs, ∀ c ∈ rest.map Prod.fst, Indep v c) ∧ ScheduleOK rest

end EarlyQuant

end BddEngine
