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

end Op

/-! The parenthesisation follows `src/smvlang/expr2smv.cpp`: an operand is
parenthesised if the precedence of the operator is at least that of the
operand.  Precedences, from `expr2smv_class.h`: -/

def precMax := 16
def precIndex := 15
def precNot := 14
def precUminus := 13
def precConcat := 12
def precMult := 11
def precPlus := 10
def precShift := 9
def precUnion := 8
def precIn := 7
def precRel := 6
def precTemporal := 5
def precAnd := 4
def precOr := 3
def precIf := 2
def precImplies := 1

def parenIf (c : Bool) (s : String) : String := if c then s!"({s})" else s

/-- an operand and its precedence -/
abbrev Printed := Nat × String

def binaryPrinted (p : Nat) (symbol : String) (a b : Printed) : Printed :=
  (p, parenIf (p ≥ a.1) a.2 ++ s!" {symbol} " ++ parenIf (p ≥ b.1) b.2)

/-- The number of operands, as `exprt` counts them. -/
def TExpr.arity : TExpr → Nat
  | .const .. | .var .. | .define .. => 0
  | .typecast e _ => e.arity
  | .cases cs _ => 2 * cs.length
  | .app _ args _ => args.length

def TExpr.isConcat : TExpr → Bool
  | .typecast e _ => e.isConcat
  | .app .concat _ _ => true
  | _ => false

def TExpr.isBitnot : TExpr → Bool
  | .typecast e _ => e.isBitnot
  | .app .bitnot _ _ => true
  | _ => false

/-- `convert_unary`: the operand is parenthesised unless it has exactly one
operand itself; for `!`, any operand with operands is; so is a concatenation. -/
def unaryPrinted (p : Nat) (symbol : String) (isNot : Bool) (e : TExpr)
    (a : Printed) : Printed :=
  let n := e.arity
  let par :=
    if n == 1 then false
    else if isNot && n != 0 then true
    else if e.isConcat then true
    else p ≥ a.1
  (p, symbol ++ parenIf par a.2)

def TExpr.sameOp (op : Op) : TExpr → Bool
  | .app o _ _ => o == op
  | _ => false

mutual

def TExpr.pp : TExpr → Printed
  | .const v _ => (precMax, v.toString)
  | .var x false _ => (precMax, x)
  | .var x true _ => (precMax, s!"next({x})")
  | .define x false _ => (precMax, x)
  | .define x true _ => (precMax, s!"next({x})")
  | .typecast e _ => e.pp
  | .cases cs _ => (precMax, "case " ++ String.join (TExpr.caseList cs) ++ "esac")
  | .app op args _ =>
    match op, args with
    | .ite, [c, a, b] =>
      let c' := c.pp
      let b' := b.pp
      (precIf, parenIf (precIf ≥ c'.1) c'.2 ++ "?" ++ a.pp.2 ++ ":" ++
        parenIf (precIf > b'.1) b'.2)
    | .index, [a, i] =>
      let a' := a.pp
      (precIndex, parenIf (precIndex > a'.1) a'.2 ++ s!"[{i.pp.2}]")
    | .extract hi lo, [a] =>
      let a' := a.pp
      (precIndex, parenIf (precIndex > a'.1) a'.2 ++ s!"[{hi}:{lo}]")
    | .shl d, [a] | .lshr d, [a] | .ashr d, [a] =>
      binaryPrinted precShift op.symbol a.pp (precMax, toString d)
    | .setLit, es => (precMax, "{ " ++ ", ".intercalate (TExpr.list es) ++ " }")
    | .setRange, [a, b] => binaryPrinted precUnion ".." a.pp b.pp
    | .AU, [a, b] => (precTemporal, "A [" ++ (binaryPrinted precTemporal "U" a.pp b.pp).2 ++ "]")
    | .EU, [a, b] => (precTemporal, "E [" ++ (binaryPrinted precTemporal "U" a.pp b.pp).2 ++ "]")
    | .AR, [a, b] => (precTemporal, "A [" ++ (binaryPrinted precTemporal "R" a.pp b.pp).2 ++ "]")
    | .ER, [a, b] => (precTemporal, "E [" ++ (binaryPrinted precTemporal "R" a.pp b.pp).2 ++ "]")
    | .EBF lo hi, [a] | .ABF lo hi, [a] | .EBG lo hi, [a] | .ABG lo hi, [a] =>
      (precTemporal, s!"{op.symbol} {lo}..{hi} {a.pp.2}")
    | .EBU lo hi, [a, b] => (precTemporal, s!"E[{a.pp.2} BU {lo}..{hi} {b.pp.2}]")
    | .ABU lo hi, [a, b] => (precTemporal, s!"A[{a.pp.2} BU {lo}..{hi} {b.pp.2}]")
    | .not, [a] | .bitnot, [a] => unaryPrinted precNot "!" true a a.pp
    | .neg, [a] => unaryPrinted precUminus "-" false a a.pp
    | .eq, [a, b] => binaryPrinted precRel "=" a.pp b.pp
    | .iff, [a, b] | .bitiff, [a, b] => binaryPrinted precImplies "<->" a.pp b.pp
    | .setin shown, [_] => (precIn, shown)
    | .ne, [a, b] => binaryPrinted precRel "!=" a.pp b.pp
    | .lt, [a, b] => binaryPrinted precRel "<" a.pp b.pp
    | .le, [a, b] => binaryPrinted precRel "<=" a.pp b.pp
    | .gt, [a, b] => binaryPrinted precRel ">" a.pp b.pp
    | .ge, [a, b] => binaryPrinted precRel ">=" a.pp b.pp
    | .implies, [a, b] | .bitimplies, [a, b] =>
      binaryPrinted precImplies "->" a.pp b.pp
    | .xnor, [a, b] | .bitxnor, [a, b] => binaryPrinted precOr "xnor" a.pp b.pp
    | .div, [a, b] => binaryPrinted precMult "/" a.pp b.pp
    | .mod, [a, b] => binaryPrinted precMult "mod" a.pp b.pp
    | .U, [a, b] => binaryPrinted precTemporal "U" a.pp b.pp
    | .R, [a, b] => binaryPrinted precTemporal "V" a.pp b.pp
    | .S, [a, b] => binaryPrinted precTemporal "S" a.pp b.pp
    | .T, [a, b] => binaryPrinted precTemporal "T" a.pp b.pp
    | .and, es | .bitand, es => assoc precAnd "&" op es
    | .or, es | .bitor, es => assoc precOr "|" op es
    | .xor, es | .bitxor, es => assoc precOr "xor" op es
    | .add, es => assoc precPlus "+" op es
    | .sub, es => assoc precPlus "-" op es
    | .mul, es => assoc precMult "*" op es
    | .concat, es => assoc precConcat "::" op es
    | o, [a] =>
      if o.isCTL || o.isLTL then unaryPrinted precTemporal (o.symbol ++ " ") false a a.pp
      else (precMax, s!"{o.symbol}({a.pp.2})")
    | o, es => (precMax, s!"{o.symbol}(" ++ ", ".intercalate (TExpr.list es) ++ ")")
termination_by e => (sizeOf e, 0)

/-- `convert_binary_associative`: no parentheses around an operand with the
same operator -/
def TExpr.assoc (p : Nat) (symbol : String) (op : Op) (es : List TExpr) :
    Printed :=
  (p, s!" {symbol} ".intercalate (TExpr.assocList p op es))
termination_by (sizeOf es, 1)

def TExpr.assocList (p : Nat) (op : Op) : List TExpr → List String
  | [] => []
  | e :: es =>
    let r := e.pp
    let par :=
      if e.sameOp op then false
      else if op == .concat && e.isBitnot then true
      else p ≥ r.1
    parenIf par r.2 :: TExpr.assocList p op es
termination_by es => (sizeOf es, 0)

def TExpr.list : List TExpr → List String
  | [] => []
  | e :: es => e.pp.2 :: TExpr.list es
termination_by es => (sizeOf es, 0)

def TExpr.caseList : List (TExpr × TExpr) → List String
  | [] => []
  | (c, v) :: cs => s!"{c.pp.2}: {v.pp.2}; " :: TExpr.caseList cs
termination_by cs => (sizeOf cs, 0)

end

def TExpr.toSmv (e : TExpr) : String := e.pp.2

end Smv
