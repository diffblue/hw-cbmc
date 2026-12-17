/-
Module: printing typed expressions in SMV syntax

Only for messages and for the names of properties in the output; nothing
depends on the exact format.
-/

import SmvFrontend.Spec.Core

namespace Smv

namespace Op

def symbol : Op → String
  | .not | .bitnot => "!"
  | .and | .bitand => "&"
  | .or | .bitor => "|"
  | .xor | .bitxor => "xor"
  | .xnor | .bitxnor => "xnor"
  | .implies | .bitimplies => "->"
  | .eq => "=" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">"
  | .ge => ">="
  | .neg => "-" | .add => "+" | .sub => "-" | .mul => "*" | .div => "/"
  | .mod => "mod"
  | .concat => "::"
  | .shl _ => "<<" | .lshr _ | .ashr _ => ">>"
  | .U => "U" | .R => "V" | .S => "S" | .T => "T"
  | .abs => "abs" | .max => "max" | .min => "min" | .toBool => "bool"
  | .count => "count" | .toint => "toint" | .word1 => "word1"
  | .signedCast => "signed" | .unsignedCast => "unsigned"
  | .resize => "resize" | .extend => "extend"
  | .AX => "AX" | .AF => "AF" | .AG => "AG" | .EX => "EX" | .EF => "EF"
  | .EG => "EG" | .X => "X" | .F => "F" | .G => "G" | .Y => "Y" | .Z => "Z"
  | .H => "H" | .O => "O"
  | .EBF .. => "EBF" | .ABF .. => "ABF" | .EBG .. => "EBG" | .ABG .. => "ABG"
  | _ => "?"

def isInfix : Op → Bool
  | .and | .or | .xor | .xnor | .implies | .bitand | .bitor | .bitxor
  | .bitxnor | .bitimplies | .eq | .ne | .lt | .le | .gt | .ge | .add | .sub
  | .mul | .div | .mod | .concat | .U | .R | .S | .T => true
  | _ => false

end Op

def TExpr.isInfixApp : TExpr → Bool
  | .app o _ _ => o.isInfix
  | _ => false

mutual

def TExpr.toSmv : TExpr → String
  | .const v _ => v.toString
  | .var x false _ => x
  | .var x true _ => s!"next({x})"
  | .define x false _ => x
  | .define x true _ => s!"next({x})"
  | .typecast e _ => e.toSmv
  | .cases cs _ =>
    "case " ++ " ".intercalate (TExpr.caseList cs) ++ " esac"
  | .app op args _ =>
    match op, args with
    | .ite, [c, a, b] => s!"{c.paren} ? {a.paren} : {b.paren}"
    | .index, [a, i] => s!"{a.paren}[{i.toSmv}]"
    | .extract hi lo, [a] => s!"{a.paren}[{hi}:{lo}]"
    | .shl d, [a] | .lshr d, [a] | .ashr d, [a] => s!"{a.paren} {op.symbol} {d}"
    | .setLit, es => "{" ++ ", ".intercalate (TExpr.list es) ++ "}"
    | .setRange, [a, b] => s!"{a.toSmv}..{b.toSmv}"
    | .AU, [a, b] => s!"A[{a.toSmv} U {b.toSmv}]"
    | .EU, [a, b] => s!"E[{a.toSmv} U {b.toSmv}]"
    | .AR, [a, b] => s!"A[{a.toSmv} R {b.toSmv}]"
    | .ER, [a, b] => s!"E[{a.toSmv} R {b.toSmv}]"
    | .EBF lo hi, [a] | .ABF lo hi, [a] | .EBG lo hi, [a] | .ABG lo hi, [a] =>
      s!"{op.symbol} {lo}..{hi} {a.paren}"
    | .EBU lo hi, [a, b] => s!"E[{a.toSmv} BU {lo}..{hi} {b.toSmv}]"
    | .ABU lo hi, [a, b] => s!"A[{a.toSmv} BU {lo}..{hi} {b.toSmv}]"
    | .not, [a] | .bitnot, [a] => s!"!{a.paren}"
    | .neg, [a] => s!"-{a.paren}"
    | o, [a] =>
      if o.isCTL || o.isLTL then s!"{o.symbol} {a.paren}" else s!"{o.symbol}({a.toSmv})"
    | o, es =>
      if o.isInfix then s!" {o.symbol} ".intercalate (TExpr.parenList es)
      else s!"{o.symbol}(" ++ ", ".intercalate (TExpr.list es) ++ ")"
termination_by e => (sizeOf e, 0)

/-- an operand: parenthesised if it is an infix application -/
def TExpr.paren (e : TExpr) : String :=
  if e.isInfixApp then s!"({e.toSmv})" else e.toSmv
termination_by (sizeOf e, 1)

def TExpr.list : List TExpr → List String
  | [] => []
  | e :: es => e.toSmv :: TExpr.list es
termination_by es => (sizeOf es, 0)

def TExpr.caseList : List (TExpr × TExpr) → List String
  | [] => []
  | (c, v) :: cs => s!"{c.toSmv} : {v.toSmv};" :: TExpr.caseList cs
termination_by cs => (sizeOf cs, 0)

def TExpr.parenList : List TExpr → List String
  | [] => []
  | e :: es => e.paren :: TExpr.parenList es
termination_by es => (sizeOf es, 0)

end

end Smv
