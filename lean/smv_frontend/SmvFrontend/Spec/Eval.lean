/-
Module: evaluation of typed SMV expressions

Specification.  `eval ρ e` is the value of `e` in the pair of states `ρ`
(current and next), or `none` if it is *undefined*.  Undefined are: an
array index outside the array, a `case` in which no condition holds,
division by zero, and temporal operators (which `Spec/Logic.lean` gives a
meaning to).  A constraint holds exactly when it evaluates to `TRUE`, so an
undefined constraint does not hold.

This is a choice, and it is not the C++'s.  NuSMV reports an error when a
`case` has no applicable branch; ebmc lowers `case` to `cond_exprt`, whose
value is then unconstrained.  See the README.

`&`, `|` and `->` are evaluated left to right with short-circuit, so
`FALSE & e` is `FALSE` even if `e` is undefined.  `?:` and `case` only
evaluate the branch that is taken.

Integer arithmetic is exact: the type checker gives `x + 1` with `x : 0..3`
the type `1..4`.  A `typecast` to a range does not change the value; if the
value lies outside the range, then an equality with a variable of that type
is false, so the constraint does not hold.  Word arithmetic is modulo
`2 ^ width`, signed division truncates towards zero, and signed `mod` has
the sign of the dividend, as in C.
-/

import SmvFrontend.Spec.Core

namespace Smv

/-- The values of the variables in the current and in the next state -/
structure Env where
  cur : String → Option Value
  nxt : String → Option Value

namespace Eval

def asBool : Value → Option Bool
  | .bool b => some b
  | _ => none

def asInt : Value → Option Int
  | .int i => some i
  | _ => none

/-- the integer a word or an integer denotes -/
def toInt : Value → Option Int
  | .int i => some i
  | .word s w b => some (Value.wordToInt s w b)
  | .bool b => some (if b then 1 else 0)
  | _ => none

def bits : Value → Option (Bool × Nat × Nat)
  | .word s w b => some (s, w, b)
  | _ => none

def mask (w : Nat) : Nat := 2 ^ w - 1

/-- A word operation on bit patterns, result width `w` -/
def bitwise (f : Nat → Nat → Nat) (s : Bool) (w : Nat) (vs : List Value) :
    Option Value := do
  let bs ← vs.mapM fun v => (bits v).map (·.2.2)
  match bs with
  | [] => none
  | b :: rest => some (.word s w (rest.foldl f b % 2 ^ w))

/-- Conversion of a value to a type: `typecast_exprt`. -/
def cast (t : Ty) (v : Value) : Option Value :=
  match t, v with
  | .range _ _, .int i => some (.int i)
  | .range _ _, .bool b => some (.int (if b then 1 else 0))
  | .bool, .bool b => some (.bool b)
  | .bool, .int i => some (.bool (i != 0))
  | .enum _, .enum s => some (.enum s)
  | .word s w, .word s' w' b =>
    -- sign extension if the source is signed, else zero extension;
    -- truncation keeps the low bits
    some (Value.ofInt s w (Value.wordToInt s' w' b))
  | .natural, .int i => some (.int i)
  | _, _ => none

/-- The strict operators: all operands are evaluated first.  `t` is the
type of the result. -/
def applyOp (op : Op) (t : Ty) (vs : List Value) : Option Value :=
  match op, vs with
  | .not, [.bool b] => some (.bool !b)
  | .xor, _ => do
    let bs ← vs.mapM asBool
    some (.bool (bs.foldl (· != ·) false))
  | .xnor, [.bool a, .bool b] => some (.bool (a == b))
  | .bitnot, [.word s w b] => some (.word s w (mask w - b))
  | .bitand, _ => match t with
    | .word s w => bitwise Nat.land s w vs
    | _ => none
  | .bitor, _ => match t with
    | .word s w => bitwise Nat.lor s w vs
    | _ => none
  | .bitxor, _ => match t with
    | .word s w => bitwise Nat.xor s w vs
    | _ => none
  | .bitxnor, [.word s w a, .word _ _ b] | .bitiff, [.word s w a, .word _ _ b] =>
    some (.word s w (mask w - Nat.xor a b))
  | .bitimplies, [.word s w a, .word _ _ b] =>
    some (.word s w (Nat.lor (mask w - a) b))
  | .eq, [a, b] | .iff, [a, b] => some (.bool (a == b))
  | .setin _, [v] => some v
  | .ne, [a, b] => some (.bool (a != b))
  | .lt, [a, b] => do some (.bool ((← toInt a) < (← toInt b)))
  | .le, [a, b] => do some (.bool ((← toInt a) ≤ (← toInt b)))
  | .gt, [a, b] => do some (.bool ((← toInt a) > (← toInt b)))
  | .ge, [a, b] => do some (.bool ((← toInt a) ≥ (← toInt b)))
  | .neg, [a] => do
    let i ← toInt a
    match t with
    | .word s w => some (Value.ofInt s w (-i))
    | _ => some (.int (-i))
  | .add, [a, b] => arith (· + ·) a b
  | .sub, [a, b] => arith (· - ·) a b
  | .mul, [a, b] => arith (· * ·) a b
  | .div, [a, b] => do
    let (x, y) := (← toInt a, ← toInt b)
    if y == 0 then none else
    match t with
    | .word s w => some (Value.ofInt s w (if s then x.tdiv y else x / y))
    | _ => none
  | .mod, [a, b] => do
    let (x, y) := (← toInt a, ← toInt b)
    if y == 0 then none else
    match t with
    | .word s w => some (Value.ofInt s w (if s then x.tmod y else x % y))
    | _ => none
  | .index, [.array lo es, i] => do
    let i ← toInt i
    if i < lo then none else es[(i - lo).toNat]?
  | .extract hi lo, [.word _ _ b] =>
    some (.word false (hi - lo + 1) ((b >>> lo) % 2 ^ (hi - lo + 1)))
  | .concat, [.word _ _ a, .word _ wb b] => match t with
    | .word _ w => some (.word false w ((a <<< wb) + b))
    | _ => none
  | .shl d, [.word s w b] => some (.word s w ((b <<< d) % 2 ^ w))
  | .lshr d, [.word s w b] => some (.word s w (b >>> d))
  | .ashr d, [.word s w b] =>
    some (Value.ofInt s w ((Value.wordToInt s w b) >>> d))
  | .abs, [.int i] => some (.int i.natAbs)
  | .max, [.int a, .int b] => some (.int (if a ≥ b then a else b))
  | .min, [.int a, .int b] => some (.int (if a ≤ b then a else b))
  | .toBool, [.bool b] => some (.bool b)
  | .toBool, [.int i] => some (.bool (i != 0))
  | .toBool, [.word _ _ b] => some (.bool (b != 0))
  | .count, _ => do
    let bs ← vs.mapM asBool
    some (.int (bs.filter id).length)
  | .toint, [v] => do some (.int (← toInt v))
  | .word1, [.bool b] => some (.word false 1 (if b then 1 else 0))
  | .signedCast, [.word _ w b] => some (.word true w b)
  | .unsignedCast, [.word _ w b] => some (.word false w b)
  | .resize, [v] => cast t v
  | .extend, [v] => cast t v
  | _, _ => none
where
  arith (f : Int → Int → Int) (a b : Value) : Option Value := do
    let r := f (← toInt a) (← toInt b)
    match t with
    | .word s w => some (Value.ofInt s w r)
    | _ => some (.int r)

end Eval

mutual

def eval (ρ : Env) : TExpr → Option Value
  | .const v _ => some v
  | .var x false _ => ρ.cur x
  | .var x true _ => ρ.nxt x
  | .define _ _ b => eval ρ b
  | .typecast e t => do Eval.cast t (← eval ρ e)
  | .app .and args _ => evalAnd ρ args
  | .app .or args _ => evalOr ρ args
  | .app .implies [a, b] _ => do
    match ← eval ρ a with
    | .bool false => some (.bool true)
    | .bool true => eval ρ b
    | _ => none
  | .app .ite [c, a, b] _ => do
    match ← eval ρ c with
    | .bool true => eval ρ a
    | .bool false => eval ρ b
    | _ => none
  | .app op args t => do Eval.applyOp op t (← evalList ρ args)
  | .cases cs _ => evalCases ρ cs

def evalList (ρ : Env) : List TExpr → Option (List Value)
  | [] => some []
  | e :: es => do
    let v ← eval ρ e
    let vs ← evalList ρ es
    some (v :: vs)

def evalAnd (ρ : Env) : List TExpr → Option Value
  | [] => some (.bool true)
  | e :: es => do
    match ← eval ρ e with
    | .bool false => some (.bool false)
    | .bool true => evalAnd ρ es
    | _ => none

def evalOr (ρ : Env) : List TExpr → Option Value
  | [] => some (.bool false)
  | e :: es => do
    match ← eval ρ e with
    | .bool true => some (.bool true)
    | .bool false => evalOr ρ es
    | _ => none

def evalCases (ρ : Env) : List (TExpr × TExpr) → Option Value
  | [] => none
  | (c, v) :: cs => do
    match ← eval ρ c with
    | .bool true => eval ρ v
    | .bool false => evalCases ρ cs
    | _ => none

end

/-- A constraint holds if it evaluates to `TRUE`. -/
def holds (ρ : Env) (e : TExpr) : Bool :=
  match eval ρ e with
  | some (.bool true) => true
  | _ => false

def Holds (ρ : Env) (e : TExpr) : Prop := holds ρ e = true

end Smv
