/-
Module: Specification — Boolean functions over variables

What a BDD denotes: a Boolean function of an assignment of truth values to
the variables `0, 1, 2, …`.  Nothing in this module models code.

* `upd a v b` is the assignment `a` with variable `v` set to `b`;
* `Indep F v`: `F` does not depend on `v`;
* `exists1 v F` and `exQ vs F` are existential quantification over one and
  over a list of variables; `ExSet` is the same, as a proposition about the
  set of quantified variables, so that the order of the list is evidently
  irrelevant (`exQ_iff` in `Proof/Basic.lean` connects the two);
* `renameFn m F` is `F` with each variable `v` replaced by `m v`.
-/

namespace HwBdd

/-- An assignment of truth values to the variables. -/
abbrev Assign := Nat → Bool

/-- A Boolean function of the variables. -/
abbrev BoolFun := Assign → Bool

/-- `a` with variable `v` set to `b`. -/
def upd (a : Assign) (v : Nat) (b : Bool) : Assign :=
  fun w => if w = v then b else a w

/-- `F` does not depend on variable `v`. -/
def Indep (F : BoolFun) (v : Nat) : Prop :=
  ∀ a b, F (upd a v b) = F a

/-- Existential quantification of one variable. -/
def exists1 (v : Nat) (F : BoolFun) : BoolFun :=
  fun a => F (upd a v false) || F (upd a v true)

/-- Existential quantification of a list of variables. -/
def exQ : List Nat → BoolFun → BoolFun
  | [], F => F
  | v :: vs, F => exists1 v (exQ vs F)

/-- Existential quantification over the set of variables `P`: some
assignment that agrees with `a` outside `P` satisfies `F`. -/
def ExSet (P : Nat → Prop) (F : BoolFun) (a : Assign) : Prop :=
  ∃ b : Assign, (∀ v, ¬ P v → b v = a v) ∧ F b = true

/-- `F` with each variable `v` replaced by the variable `m v`. -/
def renameFn (m : Nat → Nat) (F : BoolFun) : BoolFun :=
  fun a => F (fun v => a (m v))

end HwBdd
