/-
Module: Clauses and Craig interpolants

What a Craig interpolant is.  Nothing here models code: this is the
specification that `Proof/McMillan.lean` establishes for the interpolant
that `cadical_itpt::interpolant` (src/interpolation/cadical_itp.cpp)
computes.
-/

namespace Interpolation

/-- A literal, as CaDiCaL reports it to the proof tracer: the DIMACS integer
`l` is the literal with variable `|l|`, positive if `l > 0`. -/
structure Lit where
  var : Nat
  pos : Bool
  deriving DecidableEq, Repr

namespace Lit

/-- The complement, `-l` in DIMACS. -/
def neg (l : Lit) : Lit := ⟨l.var, !l.pos⟩

/-- The value of the literal under the assignment `σ`. -/
def eval (σ : Nat → Bool) (l : Lit) : Bool := σ l.var == l.pos

@[simp] theorem neg_var (l : Lit) : l.neg.var = l.var := rfl

@[simp] theorem neg_neg (l : Lit) : l.neg.neg = l := by
  cases l; simp [neg]

theorem neg_inj {l m : Lit} (h : l.neg = m.neg) : l = m := by
  have := congrArg Lit.neg h
  simpa using this

@[simp] theorem eval_neg (σ : Nat → Bool) (l : Lit) : l.neg.eval σ = !l.eval σ := by
  cases l with
  | mk v p => cases p <;> cases h : σ v <;> simp [eval, neg, h]

end Lit

/-- A clause: the disjunction of its literals. -/
abbrev Clause := List Lit

/-- A CNF formula: the conjunction of its clauses. -/
abbrev Cnf := List Clause

/-- `σ` satisfies the clause `c`. -/
def ClauseSat (σ : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, l.eval σ = true

/-- `σ` satisfies every clause of `F`. -/
def CnfSat (σ : Nat → Bool) (F : Cnf) : Prop := ∀ c ∈ F, ClauseSat σ c

/-- The variable `v` occurs in a clause of `F`. -/
def Occurs (F : Cnf) (v : Nat) : Prop := ∃ c ∈ F, ∃ l ∈ c, l.var = v

/-- The value of `f` depends only on the variables in `vars`. -/
def DependsOnly (f : (Nat → Bool) → Bool) (vars : Nat → Prop) : Prop :=
  ∀ σ τ : Nat → Bool, (∀ v, vars v → σ v = τ v) → f σ = f τ

/-- `I` is a Craig interpolant of the pair `(A, B)`: `A` implies `I`, `I` is
inconsistent with `B`, and `I` speaks only about the variables that occur in
both `A` and `B`. -/
structure IsInterpolant (A B : Cnf) (I : (Nat → Bool) → Bool) : Prop where
  implied : ∀ σ, CnfSat σ A → I σ = true
  inconsistent : ∀ σ, CnfSat σ B → I σ = true → False
  shared : DependsOnly I (fun v => Occurs A v ∧ Occurs B v)

/-- An interpolant exists only for an unsatisfiable `A ∧ B`.  This is the
check that `IsInterpolant` is not vacuous in the wrong direction. -/
theorem IsInterpolant.unsat {A B : Cnf} {I : (Nat → Bool) → Bool}
    (h : IsInterpolant A B I) (σ : Nat → Bool) (hA : CnfSat σ A) (hB : CnfSat σ B) :
    False :=
  h.inconsistent σ hB (h.implied σ hA)

end Interpolation
