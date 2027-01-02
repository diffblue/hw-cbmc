/-
Module: typed SMV expressions

Specification: the language the type checker produces, and to which
`Spec/Eval.lean` gives a meaning.  It corresponds to the `exprt` trees that
`smv_typecheckt` leaves behind before `lower`, with three simplifications:

* identifiers are resolved: `var` is a variable of the flattened model,
  `define` a `DEFINE` together with its typed body;
* `next(x)` is a flag on `var` (the C++ uses `ID_next_symbol`);
* constant operands that the C++ keeps as operands (shift distances,
  bit-select bounds, bounds of `EBF` and friends) are parameters of the
  operator.

`a <-> b` is `iff` on Booleans and `bitiff` on words.  The C++ keeps
`ID_equal` and `ID_bitxnor` with the flag `ID_C_smv_iff`; here the flag is
an operator of its own, so that printing can tell `<->` from `=` and `xnor`.
`a in S` is `setin`, which keeps the text of `a in S` for printing; its only
operand is the predicate that `set_to_predicate` makes of it.  The three
operators evaluate as `eq`, `bitxnor` and their operand, respectively.
-/

import SmvFrontend.Spec.Types

namespace Smv

inductive Op where
  -- Boolean; `and`, `or`, `xor` take any number of operands
  | not | and | or | xor | xnor | implies
  -- bit-wise, on words
  | bitnot | bitand | bitor | bitxor | bitxnor | bitimplies
  | eq | ne | lt | le | gt | ge
  /-- display only: `a <-> b`, which means the same as `eq` -/
  | iff
  /-- display only: `a <-> b` on words, which means the same as `bitxnor` -/
  | bitiff
  /-- display only: `a in S`; `shown` is its text, the operand the predicate -/
  | setin (shown : String)
  -- arithmetic on integers or on words, as the result type says
  | neg | add | sub | mul | div | mod
  | ite
  | index
  /-- `e[hi:lo]` -/
  | extract (hi lo : Nat)
  | concat
  /-- shift by a constant -/
  | shl (distance : Nat) | lshr (distance : Nat) | ashr (distance : Nat)
  | abs | max | min | toBool | count | toint | word1
  /-- reinterpret and resize; the result type gives the width -/
  | signedCast | unsignedCast | resize | extend
  /-- set expressions, only as the right-hand side of an assignment or
  of `in`, where `setToPredicate` removes them -/
  | setLit | setRange
  -- CTL
  | AX | AF | AG | EX | EF | EG | AU | EU | AR | ER
  | EBF (lo hi : Int) | ABF (lo hi : Int) | EBG (lo hi : Int) | ABG (lo hi : Int)
  | EBU (lo hi : Int) | ABU (lo hi : Int)
  -- LTL, with past
  | X | F | G | U | R | Y | Z | H | O | S | T
deriving Repr, BEq, DecidableEq, Inhabited

namespace Op

def isCTL : Op → Bool
  | .AX | .AF | .AG | .EX | .EF | .EG | .AU | .EU | .AR | .ER
  | .EBF .. | .ABF .. | .EBG .. | .ABG .. | .EBU .. | .ABU .. => true
  | _ => false

def isLTL : Op → Bool
  | .X | .F | .G | .U | .R | .Y | .Z | .H | .O | .S | .T => true
  | _ => false

end Op

inductive TExpr where
  | const (v : Value) (t : Ty)
  /-- a variable, in the current state or, if `next`, in the next one -/
  | var (name : String) (next : Bool) (t : Ty)
  /-- a use of a `DEFINE`, in the next state if `next`; the body is already
  shifted accordingly -/
  | define (name : String) (next : Bool) (body : TExpr)
  | app (op : Op) (args : List TExpr) (t : Ty)
  | typecast (e : TExpr) (t : Ty)
  /-- `case c1 : v1; … esac` -/
  | cases (cs : List (TExpr × TExpr)) (t : Ty)
deriving Repr, BEq, Inhabited

namespace TExpr

def ty : TExpr → Ty
  | .const _ t | .var _ _ t | .app _ _ t | .typecast _ t | .cases _ t => t
  | .define _ _ b => b.ty

def isConst : TExpr → Bool
  | .const .. => true
  | _ => false

def tt : TExpr := .const (.bool true) .bool
def ff : TExpr := .const (.bool false) .bool

/-- `conjunction` of `util/std_expr.h`: `TRUE` for the empty list, the
operand itself for a singleton. -/
def conjunction : List TExpr → TExpr
  | [] => tt
  | [e] => e
  | es => .app .and es .bool

def disjunction : List TExpr → TExpr
  | [] => ff
  | [e] => e
  | es => .app .or es .bool

mutual
/-- Does a variable that satisfies `p`, or a define that satisfies `pd`,
occur?  The bodies of the defines are not looked into: `pd` is to say
whether they read such a variable. -/
def readsVar (p pd : String → Bool) : TExpr → Bool
  | .const .. => false
  | .var x _ _ => p x
  | .define x _ _ => pd x
  | .app _ args _ => readsVarList p pd args
  | .typecast e _ => readsVar p pd e
  | .cases cs _ => readsVarCases p pd cs
def readsVarList (p pd : String → Bool) : List TExpr → Bool
  | [] => false
  | e :: es => readsVar p pd e || readsVarList p pd es
def readsVarCases (p pd : String → Bool) : List (TExpr × TExpr) → Bool
  | [] => false
  | (c, v) :: cs => readsVar p pd c || readsVar p pd v || readsVarCases p pd cs
end

mutual
/-- Does a `next` occur, including inside the defines used? -/
def usesNext : TExpr → Bool
  | .const .. => false
  | .var _ n _ => n
  | .define _ n b => n || usesNext b
  | .app _ args _ => usesNextList args
  | .typecast e _ => usesNext e
  | .cases cs _ => usesNextCases cs
def usesNextList : List TExpr → Bool
  | [] => false
  | e :: es => usesNext e || usesNextList es
def usesNextCases : List (TExpr × TExpr) → Bool
  | [] => false
  | (c, v) :: cs => usesNext c || usesNext v || usesNextCases cs
end

mutual
/-- Does an operator satisfying `p` occur?  Defines are not looked into:
a define cannot contain temporal operators. -/
def hasOp (p : Op → Bool) : TExpr → Bool
  | .const .. | .var .. => false
  | .define _ _ b => hasOp p b
  | .app op args _ => p op || hasOpList p args
  | .typecast e _ => hasOp p e
  | .cases cs _ => hasOpCases p cs
def hasOpList (p : Op → Bool) : List TExpr → Bool
  | [] => false
  | e :: es => hasOp p e || hasOpList p es
def hasOpCases (p : Op → Bool) : List (TExpr × TExpr) → Bool
  | [] => false
  | (c, v) :: cs => hasOp p c || hasOp p v || hasOpCases p cs
end

def isTemporal (e : TExpr) : Bool := e.hasOp fun o => o.isCTL || o.isLTL

end TExpr

end Smv
