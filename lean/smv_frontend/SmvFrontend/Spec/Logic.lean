/-
Module: models, CTL and LTL

Specification.  A type-checked SMV module denotes a transition system;
`CTLSPEC` and `LTLSPEC` are given their meaning over the *infinite* paths
of that system, as everywhere in ebmc.

The model mirrors what `smv_typecheckt::convert` builds, a `transt` with
three conjunctions:

* `invar`: the `INVAR` constraints and `ASSIGN x := …`;
* `init`: `INIT` constraints and `ASSIGN init(x) := …`;
* `trans`: `TRANS` constraints and `ASSIGN next(x) := …`.

The C++ additionally adds one `INVAR` constraint `d = body` per `DEFINE`
`d`, and makes `d` a state variable.  Here a define is evaluated as the
body it stands for, so that defines are not part of the state.

States assign every variable (`VAR` and `IVAR`) a value of its type, so
that an infinite path also fixes the input of every step: the value of an
`IVAR` in a state is the input of the step that leaves it.  A formula
speaks about the `VAR`s: a path quantifier `E…` chooses the inputs of the
state it starts in, and so does `Live`.  This is what NuSMV does (inputs
are quantified existentially in the pre-image) and what ebmc's BDD engine
does.  In an LTL formula, which is evaluated along one path, an input is
the input of that step.
-/

import SmvFrontend.Spec.Eval
-- for the compiled code only: the `@[csimp]` theorems that make `eval`,
-- `usesNext` and `hasOp` fast on chains of defines
import SmvFrontend.Impl.Memo

namespace Smv

/-- A property, as in the symbol table: a name and a typed formula -/
structure Property where
  name : String
  ltl : Bool
  formula : TExpr
  line : Nat
deriving Repr, Inhabited

structure Model where
  vars : List (String × Ty)
  /-- the names of the `IVAR`s, a subset of `vars` -/
  inputs : List String := []
  invar : List TExpr
  init : List TExpr
  trans : List TExpr
  properties : List Property
deriving Repr, Inhabited

abbrev State := String → Option Value

/-- the environment of a single state: `next` is undefined -/
def Env.at1 (s : State) : Env := ⟨s, fun _ => none⟩

namespace Model

variable (M : Model)

/-- every variable has a value of its type -/
def Valid (s : State) : Prop :=
  ∀ x t, (x, t) ∈ M.vars → ∃ v, s x = some v ∧ t.has v = true

def Invar (s : State) : Prop := ∀ c ∈ M.invar, Holds (Env.at1 s) c

def Initial (s : State) : Prop :=
  M.Valid s ∧ M.Invar s ∧ ∀ c ∈ M.init, Holds (Env.at1 s) c

def Trans (s s' : State) : Prop :=
  M.Valid s ∧ M.Valid s' ∧ M.Invar s ∧ M.Invar s' ∧
  ∀ c ∈ M.trans, Holds ⟨s, s'⟩ c

/-- two states that agree on the `VAR`s: they differ at most in the
inputs -/
def Same (s t : State) : Prop := ∀ x, x ∉ M.inputs → s x = t x

/-- an infinite path -/
def Path (π : Nat → State) : Prop := ∀ i, M.Trans (π i) (π (i + 1))

end Model

/-- CTL with infinite-path quantifiers; the universal operators are
derived (`CTL.AX` and friends below). -/
inductive CTL where
  | atom (e : TExpr)
  | not (φ : CTL)
  | and (φ ψ : CTL)
  | or (φ ψ : CTL)
  | EX (φ : CTL)
  | EU (φ ψ : CTL)
  | EG (φ : CTL)
  /-- `EBF lo..hi φ`, `EBG lo..hi φ`, `E[φ BU lo..hi ψ]` -/
  | EBF (lo hi : Int) (φ : CTL)
  | EBG (lo hi : Int) (φ : CTL)
  | EBU (lo hi : Int) (φ ψ : CTL)
deriving Repr, Inhabited

namespace CTL

def tt : CTL := .atom TExpr.tt
def implies (φ ψ : CTL) : CTL := .or (.not φ) ψ
def iff (φ ψ : CTL) : CTL := .and (implies φ ψ) (implies ψ φ)
def EF (φ : CTL) : CTL := .EU tt φ
def AX (φ : CTL) : CTL := .not (.EX (.not φ))
def AF (φ : CTL) : CTL := .not (.EG (.not φ))
def AG (φ : CTL) : CTL := .not (EF (.not φ))
/-- `A[φ U ψ] = ¬(E[¬ψ U (¬φ ∧ ¬ψ)] ∨ EG ¬ψ)` -/
def AU (φ ψ : CTL) : CTL :=
  .not (.or (.EU (.not ψ) (.and (.not φ) (.not ψ))) (.EG (.not ψ)))
/-- `E[φ R ψ] = ¬A[¬φ U ¬ψ]` -/
def ER (φ ψ : CTL) : CTL := .not (AU (.not φ) (.not ψ))
/-- `A[φ R ψ] = ¬E[¬φ U ¬ψ]` -/
def AR (φ ψ : CTL) : CTL := .not (.EU (.not φ) (.not ψ))
def ABF (lo hi : Int) (φ : CTL) : CTL := .not (.EBG lo hi (.not φ))
def ABG (lo hi : Int) (φ : CTL) : CTL := .not (.EBF lo hi (.not φ))

end CTL

/-- When `k : Nat` lies in `[lo, hi]` -/
def InBounds (lo hi : Int) (k : Nat) : Prop := lo ≤ (k : Int) ∧ (k : Int) ≤ hi

/-- The meaning of a CTL formula in a state.  Atoms are state predicates;
the path quantifiers range over infinite paths that start in a state with
the same `VAR`s. -/
def CTL.Sat (M : Model) : CTL → State → Prop
  | .atom e, s => Holds (Env.at1 s) e
  | .not φ, s => ¬ CTL.Sat M φ s
  | .and φ ψ, s => CTL.Sat M φ s ∧ CTL.Sat M ψ s
  | .or φ ψ, s => CTL.Sat M φ s ∨ CTL.Sat M ψ s
  | .EX φ, s => ∃ π, M.Path π ∧ M.Same (π 0) s ∧ CTL.Sat M φ (π 1)
  | .EU φ ψ, s => ∃ π, M.Path π ∧ M.Same (π 0) s ∧
      ∃ k, CTL.Sat M ψ (π k) ∧ ∀ j < k, CTL.Sat M φ (π j)
  | .EG φ, s => ∃ π, M.Path π ∧ M.Same (π 0) s ∧ ∀ k, CTL.Sat M φ (π k)
  | .EBF lo hi φ, s => ∃ π, M.Path π ∧ M.Same (π 0) s ∧
      ∃ k, InBounds lo hi k ∧ CTL.Sat M φ (π k)
  | .EBG lo hi φ, s => ∃ π, M.Path π ∧ M.Same (π 0) s ∧
      ∀ k, InBounds lo hi k → CTL.Sat M φ (π k)
  | .EBU lo hi φ ψ, s => ∃ π, M.Path π ∧ M.Same (π 0) s ∧
      ∃ k, InBounds lo hi k ∧ CTL.Sat M ψ (π k) ∧ ∀ j < k, CTL.Sat M φ (π j)

/-- LTL with past operators; `F`, `G`, `O` and `H` are derived. -/
inductive LTL where
  | atom (e : TExpr)
  | not (φ : LTL)
  | and (φ ψ : LTL)
  | or (φ ψ : LTL)
  | X (φ : LTL)
  | U (φ ψ : LTL)
  | R (φ ψ : LTL)
  | Y (φ : LTL)
  | Z (φ : LTL)
  | S (φ ψ : LTL)
  | T (φ ψ : LTL)
deriving Repr, Inhabited

namespace LTL

def tt : LTL := .atom TExpr.tt
def ff : LTL := .atom TExpr.ff
def implies (φ ψ : LTL) : LTL := .or (.not φ) ψ
def iff (φ ψ : LTL) : LTL := .and (implies φ ψ) (implies ψ φ)
def F (φ : LTL) : LTL := .U tt φ
def G (φ : LTL) : LTL := .R ff φ
def O (φ : LTL) : LTL := .S tt φ
def H (φ : LTL) : LTL := .T ff φ

end LTL

/-- The meaning of an LTL formula at position `i` of a path. `Y` is false
and `Z` true at the first position. -/
def LTL.Sat (M : Model) (π : Nat → State) : LTL → Nat → Prop
  | .atom e, i => Holds (Env.at1 (π i)) e
  | .not φ, i => ¬ LTL.Sat M π φ i
  | .and φ ψ, i => LTL.Sat M π φ i ∧ LTL.Sat M π ψ i
  | .or φ ψ, i => LTL.Sat M π φ i ∨ LTL.Sat M π ψ i
  | .X φ, i => LTL.Sat M π φ (i + 1)
  | .U φ ψ, i => ∃ k ≥ i, LTL.Sat M π ψ k ∧ ∀ j, i ≤ j → j < k → LTL.Sat M π φ j
  | .R φ ψ, i => ∀ k ≥ i, LTL.Sat M π ψ k ∨ ∃ j, i ≤ j ∧ j < k ∧ LTL.Sat M π φ j
  | .Y φ, i => i > 0 ∧ LTL.Sat M π φ (i - 1)
  | .Z φ, i => i = 0 ∨ LTL.Sat M π φ (i - 1)
  | .S φ ψ, i => ∃ k ≤ i, LTL.Sat M π ψ k ∧ ∀ j, k < j → j ≤ i → LTL.Sat M π φ j
  | .T φ ψ, i => ∀ k ≤ i, LTL.Sat M π ψ k ∨ ∃ j, k < j ∧ j ≤ i ∧ LTL.Sat M π φ j

/-! ## From typed expressions to formulas

The Boolean connectives are recognised wherever they occur; any other
operator applied to a temporal operand is not a formula, and the
translation returns `none`.  A subexpression without temporal operators is
an atom. -/

def CTL.foldAnd : List CTL → Option CTL
  | [] => some CTL.tt
  | φ :: φs => some (φs.foldl .and φ)

def CTL.foldOr : List CTL → Option CTL
  | [] => some (.not CTL.tt)
  | φ :: φs => some (φs.foldl .or φ)

mutual

def toCTL : TExpr → Option CTL
  | e@(.app op args _) =>
    if !e.isTemporal then some (.atom e) else
    match op, args with
    | .not, [a] => (toCTL a).map .not
    | .and, as => do CTL.foldAnd (← toCTLList as)
    | .or, as => do CTL.foldOr (← toCTLList as)
    | .implies, [a, b] => do some (CTL.implies (← toCTL a) (← toCTL b))
    | .eq, [a, b] | .iff, [a, b] => do some (CTL.iff (← toCTL a) (← toCTL b))
    | .setin _, [a] => toCTL a
    | .xnor, [a, b] => do some (CTL.iff (← toCTL a) (← toCTL b))
    | .ne, [a, b] => do some (.not (CTL.iff (← toCTL a) (← toCTL b)))
    | .AX, [a] => (toCTL a).map CTL.AX
    | .AF, [a] => (toCTL a).map CTL.AF
    | .AG, [a] => (toCTL a).map CTL.AG
    | .EX, [a] => (toCTL a).map .EX
    | .EF, [a] => (toCTL a).map CTL.EF
    | .EG, [a] => (toCTL a).map .EG
    | .AU, [a, b] => do some (CTL.AU (← toCTL a) (← toCTL b))
    | .EU, [a, b] => do some (.EU (← toCTL a) (← toCTL b))
    | .AR, [a, b] => do some (CTL.AR (← toCTL a) (← toCTL b))
    | .ER, [a, b] => do some (CTL.ER (← toCTL a) (← toCTL b))
    | .EBF lo hi, [a] => (toCTL a).map (.EBF lo hi)
    | .ABF lo hi, [a] => (toCTL a).map (CTL.ABF lo hi)
    | .EBG lo hi, [a] => (toCTL a).map (.EBG lo hi)
    | .ABG lo hi, [a] => (toCTL a).map (CTL.ABG lo hi)
    | .EBU lo hi, [a, b] => do some (.EBU lo hi (← toCTL a) (← toCTL b))
    | _, _ => none
  | e => if e.isTemporal then none else some (.atom e)

def toCTLList : List TExpr → Option (List CTL)
  | [] => some []
  | e :: es => do
    let φ ← toCTL e
    let φs ← toCTLList es
    some (φ :: φs)

end

mutual

def toLTL : TExpr → Option LTL
  | e@(.app op args _) =>
    if !e.isTemporal then some (.atom e) else
    match op, args with
    | .not, [a] => (toLTL a).map .not
    | .and, a :: as => do
      let φs ← toLTLList as
      some (φs.foldl .and (← toLTL a))
    | .or, a :: as => do
      let φs ← toLTLList as
      some (φs.foldl .or (← toLTL a))
    | .implies, [a, b] => do some (LTL.implies (← toLTL a) (← toLTL b))
    | .eq, [a, b] | .iff, [a, b] => do some (LTL.iff (← toLTL a) (← toLTL b))
    | .setin _, [a] => toLTL a
    | .xnor, [a, b] => do some (LTL.iff (← toLTL a) (← toLTL b))
    | .ne, [a, b] => do some (.not (LTL.iff (← toLTL a) (← toLTL b)))
    | .X, [a] => (toLTL a).map .X
    | .F, [a] => (toLTL a).map LTL.F
    | .G, [a] => (toLTL a).map LTL.G
    | .U, [a, b] => do some (.U (← toLTL a) (← toLTL b))
    | .R, [a, b] => do some (.R (← toLTL a) (← toLTL b))
    | .Y, [a] => (toLTL a).map .Y
    | .Z, [a] => (toLTL a).map .Z
    | .H, [a] => (toLTL a).map LTL.H
    | .O, [a] => (toLTL a).map LTL.O
    | .S, [a, b] => do some (.S (← toLTL a) (← toLTL b))
    | .T, [a, b] => do some (.T (← toLTL a) (← toLTL b))
    | _, _ => none
  | e => if e.isTemporal then none else some (.atom e)

def toLTLList : List TExpr → Option (List LTL)
  | [] => some []
  | e :: es => do
    let φ ← toLTL e
    let φs ← toLTLList es
    some (φ :: φs)

end

/-- A state from which an infinite path starts, with some input -/
def Model.Live (M : Model) (s : State) : Prop :=
  ∃ π, M.Path π ∧ M.Same (π 0) s

/-- What `PROVED` means for a property. A property that is not a formula
(`toCTL`/`toLTL` fail) is never proved.

A CTL property is checked in the initial states from which an infinite
path starts only, as NuSMV does (its "fair initial states").  An initial
state without an infinite path is not the start of a computation, and an
LTL property, which quantifies over the paths, ignores it anyway. -/
def Property.Proved (M : Model) (p : Property) : Prop :=
  if p.ltl then
    ∃ φ, toLTL p.formula = some φ ∧
      ∀ π, M.Path π → M.Initial (π 0) → LTL.Sat M π φ 0
  else
    ∃ φ, toCTL p.formula = some φ ∧
      ∀ s, M.Initial s → M.Live s → CTL.Sat M φ s

end Smv
