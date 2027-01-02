/-
Module: SMV type checker

Models `src/smvlang/smv_typecheck.cpp` (`smv_typecheckt`), and produces a
`Model` (`Spec/Logic.lean`).  The functions follow the C++ ones, in the
same order of steps:

| C++                                  | here                         |
|--------------------------------------|------------------------------|
| `typecheck()`                        | `typecheckModule`            |
| `check_duplicate_module_names`       | `checkDuplicateModules`      |
| `smv_indext` (enum names)            | `allEnumNames`               |
| `variable_checks`                    | `variableChecks`             |
| `flatten_hierarchy`, `instantiate`   | `flatten`, `instantiate`     |
| `create_var_symbols`, `check_type`   | `createVarSymbols`, `checkType` |
| `convert(exprt &)`                   | `convertExpr`                |
| `collect_define`                     | `collectDefines`             |
| `typecheck_defines`, `typecheck_define` | `typecheckDefine`         |
| `typecheck(element)`                 | `typecheckElement`           |
| `typecheck_expr_node`, `process_smv_next_rec` | `tc`                |
| `convert_expr_to`                    | `convertTo`                  |
| `type_union`, `set_type_union`       | `typeUnion`, `setTypeUnion`  |
| `convert_type`                       | `rangeOf`                    |
| `assignment_lhs_checks`              | `assignmentLhsChecks`        |
| `typecheck_assignment`               | `typecheckAssignment`        |
| `set_to_predicate`                   | `setToPredicate`             |
| `convert_word_constant`              | `convertWordConstant`        |

The C++ type checks bottom-up with `visit_post` and then resolves `next`
in a second pass; `tc` does both in one recursion, with a flag that says
whether it is below a `next`.  The C++ `modet` only decides which symbols
are flagged as state variables and has no effect on the model; it is
omitted.

Where the C++ aborts with a failed `PRECONDITION` or
`DATA_INVARIANT` on user input, this reports an error instead; and where
the C++ deviates from what its own regression tests (`KNOWNBUG`) or NuSMV
specify, this implements the specified behaviour.  Each such point is
marked `DIFFERENCE` and listed in the README.
-/

import Std.Data.HashMap
import SmvFrontend.Syntax.Ast
import SmvFrontend.Spec.Logic
import SmvFrontend.Impl.Print
import SmvFrontend.Impl.Range

namespace Smv

structure TcError where
  line : Nat
  msg : String

inductive SymKind where
  | var (input : Bool) (t : Ty)
  | define
deriving Inhabited

structure DefineInfo where
  value : Expr
  line : Nat
  typed : Option TExpr := none
  /-- `shiftNext` of `typed`, shared among the uses of `next` of the
  define; see `shiftNextShared` -/
  nextTyped : Option TExpr := none
  inProgress : Bool := false

structure Assigned where
  current : Bool := false
  init : Bool := false
  next : Bool := false

structure TcState where
  enumNames : List String
  modules : List Module
  syms : Std.HashMap String SymKind := {}
  /-- variables in the order of declaration -/
  varOrder : Array (String × Ty) := #[]
  defines : Std.HashMap String DefineInfo := {}
  defineOrder : Array String := #[]
  assigned : Std.HashMap String Assigned := {}
  line : Nat := 0

abbrev TcM := StateT TcState (Except TcError)

namespace Tc

def err {α} (msg : String) : TcM α := do
  throw ⟨(← get).line, msg⟩

def setLine (l : Nat) : TcM Unit := modify fun s => { s with line := l }

/-! ## Names -/

/-- `merge_complex_identifier`, on the parse tree -/
def mergeComplexIdentifier : Expr → TcM String
  | .ident x => pure x
  | .sym x => pure x
  | .member e c => do pure ((← mergeComplexIdentifier e) ++ "." ++ c)
  | .bin .index a i => do
    let v ← match i with
      | .num n => pure n
      | .word w => pure w
      | .tt => pure "true"
      | .ff => pure "false"
      | .enumLit e => pure e
      -- DIFFERENCE: the C++ fails a PRECONDITION
      | _ => err "unexpected complex_identifier"
    pure ((← mergeComplexIdentifier a) ++ "." ++ v)
  -- DIFFERENCE: the C++ fails a DATA_INVARIANT
  | _ => err "unexpected complex_identifier"

/-! ## Types -/

/-- `require_integer_constant`, on an unconverted expression -/
def requireIntegerConstant : Expr → TcM Int
  | .num n => pure n.toInt!
  | .tt | .ff | .word _ => err "expected integer expression"
  | _ => err "expected constant expression"

/-- `check_type` -/
def checkType : TypeSpec → TcM Ty
  | .bool => pure .bool
  | .word signed w => do
    let w ← requireIntegerConstant w
    if w < 1 then err "word width must be 1 or larger"
    pure (.word (signed == some true) w.toNat)
  | .enum es => pure (.enum (es.toArray.qsort (· < ·)).toList)
  | .range lo hi => do
    let (lo, hi) := (lo.toInt!, hi.toInt!)
    if lo > hi then err "range is empty"
    pure (.range lo hi)
  | .array lo hi t => do
    let lo ← requireIntegerConstant lo
    let hi ← requireIntegerConstant hi
    if hi < lo then err s!"array must end with number >= `{lo}'"
    pure (.array lo hi (← checkType t))
  | .inst m _ | .process m _ => pure (.inst m)

/-- `convert_type`: the range of values of a scalar type -/
def rangeOf : Ty → TcM (Int × Int)
  | .bool => pure (0, 1)
  | .range lo hi => pure (lo, hi)
  | .enum es => pure (0, if es.isEmpty then 0 else es.length - 1)
  | t => err s!"Unexpected type: `{t}'"

def isSubset (a b : List String) : Bool := a.all (b.contains ·)

/-- `type_union` -/
def typeUnion (t1 t2 : Ty) : TcM Ty := do
  if t1.isSet || t2.isSet then err "set types not allowed here"
  if t1 == t2 then return t1
  if t1.isWord || t2.isWord then
    err s!"no type union for types {t1} and {t2}"
  match t1, t2 with
  | .enum e1, .enum e2 =>
    if isSubset e2 e1 then return t1
    if isSubset e1 e2 then return t2
    -- std::set: sorted, without duplicates
    let all := (e1 ++ e2).toArray.qsort (· < ·)
    return .enum (all.toList.eraseDups)
  | .enum _, _ | _, .enum _ => err s!"no type union for types {t1} and {t2}"
  | _, _ =>
    let (lo1, hi1) ← rangeOf t1
    let (lo2, hi2) ← rangeOf t2
    let (lo, hi) := (min lo1 lo2, max hi1 hi2)
    if (t1 == .bool || t2 == .bool) && lo == 0 && hi == 1 then return .bool
    return .range lo hi

/-- `set_type_union`: sets decay to their element type -/
def setTypeUnion (ts : List Ty) : TcM Ty := do
  let decay : Ty → Ty
    | .set t => t
    | t => t
  match ts with
  | [] => err "set_type_union of no types"
  | t :: rest =>
    let mut u := decay t
    for t' in rest do
      u ← typeUnion u (decay t')
    if ts.any Ty.isSet then return .set u else return u

/-! ## Conversions -/

def typeMismatch {α} (dest : Ty) (e : TExpr) : TcM α :=
  -- ebmc names the element type of a set expression, not `set of ...`
  let shown := match e.ty with
    | .set t => t
    | t => t
  err s!"Expected expression of type `{dest}', but got expression \
    `{e.toSmv}', which is of type `{shown}'"

/-- `convert_expr_to` -/
def convertTo (e : TExpr) (dest : Ty) : TcM TExpr := do
  let src := e.ty
  if src == dest then return e
  match dest with
  | .word _ _ => typeMismatch dest e -- no implicit conversion
  | .range lo hi =>
    match src, e with
    | .range _ _, .const (.int v) _ =>
      if lo ≤ v && v ≤ hi then return .const (.int v) dest
      else typeMismatch dest e
    | .range _ _, _ => return .typecast e dest
    | _, _ => typeMismatch dest e
  | .bool =>
    -- legacy: 0 and 1 are FALSE and TRUE
    match src with
    | .range 0 0 => return TExpr.ff
    | .range 1 1 => return TExpr.tt
    | _ => typeMismatch dest e
  | .enum de =>
    match src with
    | .enum se =>
      if isSubset se de then
        match e with
        | .const v _ => return .const v dest
        | .typecast op _ =>
          match op.ty with
          | .enum _ => convertTo op dest
          | _ => return .typecast e dest
        | _ => return .typecast e dest
      else typeMismatch dest e
    | _ => typeMismatch dest e
  | .set _ =>
    let u ← setTypeUnion [dest, src]
    if u == dest then return e else typeMismatch dest e
  | _ => typeMismatch dest e

/-- `typecast_exprt::conditional_cast` -/
def conditionalCast (e : TExpr) (t : Ty) : TExpr :=
  if e.ty == t then e else .typecast e t

mutual
/-- `set_to_predicate`: the constraint that `var` is an element of `set` -/
def setToPredicate (var set : TExpr) : TcM TExpr := do
  match set.ty with
  | .set elementType =>
    match set with
    | .app .setLit es _ => do
      return TExpr.disjunction (← setToPredicateList var es)
    | .app .setRange [lo, hi] _ => do
      let u ← typeUnion var.ty elementType
      let v := conditionalCast var u
      return .app .and
        [ .app .ge [v, conditionalCast lo u] .bool,
          .app .le [v, conditionalCast hi u] .bool ] .bool
    | .define _ _ b => setToPredicate var b
    | .app .ite [c, t, f] _ => do
      let t' ← setToPredicate var t
      let f' ← setToPredicate var f
      return .app .ite [c, t', f'] t'.ty
    | .cases cs _ => do
      -- The C++ goes through `cond_exprt::lower()`, which ignores the
      -- condition of the last case.  DIFFERENCE: here no case applying is
      -- undefined, as for any `case`.
      return .cases (← setToPredicateCases var cs) .bool
    | _ => err "unexpected set expression"
  | _ => do
    let u ← typeUnion var.ty set.ty
    let a ← convertTo var u
    let b ← convertTo set u
    return .app .eq [a, b] .bool
termination_by (sizeOf set, 0)

def setToPredicateList (var : TExpr) : List TExpr → TcM (List TExpr)
  | [] => return []
  | e :: es => do
    let p ← setToPredicate var e
    return p :: (← setToPredicateList var es)
termination_by es => (sizeOf es, 0)

def setToPredicateCases (var : TExpr) :
    List (TExpr × TExpr) → TcM (List (TExpr × TExpr))
  | [] => return []
  | (c, v) :: cs => do
    let p ← setToPredicate var v
    return (c, p) :: (← setToPredicateCases var cs)
termination_by cs => (sizeOf cs, 0)
end

/-! ## Expressions -/

/-- `convert_word_constant` -/
def convertWordConstant (src : String) : TcM TExpr := do
  let cs := src.toList.toArray
  let mut i := 1
  let mut signed := false
  match cs.getD i ' ' with
  | 's' | 'S' => signed := true; i := i + 1
  | 'u' | 'U' => i := i + 1
  | _ => pure ()
  let base ← match cs.getD i ' ' with
    | 'd' | 'D' => pure 10
    | 'h' | 'H' => pure 16
    | 'b' | 'B' => pure 2
    | 'o' | 'O' => pure 8
    | _ => err "word constant base"
  i := i + 1
  let mut bitsStr := ""
  while i < cs.size && (cs.getD i ' ').isDigit do
    bitsStr := bitsStr.push (cs.getD i ' ')
    i := i + 1
  let digits := (cs.extract i cs.size).toList.filter (· != '_')
  let bits ← if bitsStr.isEmpty then
      if base == 10 then err "decimal word constant without width"
      else pure (digits.length * (if base == 2 then 1 else if base == 8 then 3 else 4))
    else pure bitsStr.toNat!
  -- DIFFERENCE: the C++ does not check the digits (KNOWNBUG
  -- typecheck-errors/invalid_word_digit1)
  let digitValue (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
    else none
  let mut value := 0
  for c in digits do
    match digitValue c with
    | some d =>
      if d ≥ base then err "invalid digit in word constant"
      value := value * base + d
    | none => err "invalid digit in word constant"
  if bits < 1 then err "word width must be 1 or larger"
  -- DIFFERENCE: the C++ keeps the low bits (`from_integer`); NuSMV
  -- rejects the constant (KNOWNBUG word/word_constant_out_of_range1, 2).
  -- Binary, octal and hexadecimal digits give the bit pattern, so
  -- `0sb7_1011001` is -39; a signed decimal constant is a magnitude.
  if value ≥ 2 ^ (if signed && base == 10 then bits - 1 else bits) then
    err "word constant out of range"
  return .const (.word signed bits value) (.word signed bits)

def boolTy : Ty := .bool

def constInt : TExpr → Option Int
  | .const (.int i) _ => some i
  | _ => none

mutual
/-- shift every variable into the next state -/
def shiftNext : TExpr → TExpr
  | .var x _ t => .var x true t
  | .define x _ b => .define x true (shiftNext b)
  | .app op args t => .app op (shiftNextList args) t
  | .typecast e t => .typecast (shiftNext e) t
  | .cases cs t => .cases (shiftNextCases cs) t
  | e => e
termination_by e => (sizeOf e, 0)

def shiftNextList : List TExpr → List TExpr
  | [] => []
  | e :: es => shiftNext e :: shiftNextList es
termination_by es => (sizeOf es, 0)

def shiftNextCases : List (TExpr × TExpr) → List (TExpr × TExpr)
  | [] => []
  | (c, v) :: cs => (shiftNext c, shiftNext v) :: shiftNextCases cs
termination_by cs => (sizeOf cs, 0)
end

mutual
/-- `shiftNext`, with the shifted bodies of the defines taken from `defs`.
Those bodies are shared, so the result has linear size in memory even when
a define uses another one many times. -/
def shiftNextShared (defs : Std.HashMap String DefineInfo) : TExpr → TExpr
  | .var x _ t => .var x true t
  | .define x _ b =>
    match defs[x]? with
    | some { nextTyped := some nb, .. } => .define x true nb
    | _ => .define x true (shiftNextShared defs b)
  | .app op args t => .app op (shiftNextSharedList defs args) t
  | .typecast e t => .typecast (shiftNextShared defs e) t
  | .cases cs t => .cases (shiftNextSharedCases defs cs) t
  | e => e
termination_by e => (sizeOf e, 0)

def shiftNextSharedList (defs : Std.HashMap String DefineInfo) :
    List TExpr → List TExpr
  | [] => []
  | e :: es => shiftNextShared defs e :: shiftNextSharedList defs es
termination_by es => (sizeOf es, 0)

def shiftNextSharedCases (defs : Std.HashMap String DefineInfo) :
    List (TExpr × TExpr) → List (TExpr × TExpr)
  | [] => []
  | (c, v) :: cs =>
    (shiftNextShared defs c, shiftNextShared defs v) :: shiftNextSharedCases defs cs
termination_by cs => (sizeOf cs, 0)
end

def intConstOf (s : String) : TExpr :=
  let v := s.toInt!
  .const (.int v) (.range v v)

def isIntegerTy : Ty → Bool
  | .range _ _ | .natural => true
  | _ => false

/-- Boolean or bit-wise, as decided by the type of the first operand -/
def logical (boolOp bitOp : Op) (ops : List TExpr) : TcM TExpr := do
  let t := match ops.head? with
    | some e => if e.ty.isWord then e.ty else .bool
    | none => .bool
  let ops' ← ops.mapM (convertTo · t)
  return .app (if t.isWord then bitOp else boolOp) ops' t

/-- The type checker is recursive over the expression, with a unit of fuel
for every call.  An expression nested deeper than this is rejected, as the
C++ would run out of stack. -/
def exprDepthLimit : Nat := 10000

mutual

/-- `typecheck_expr_node` and `process_smv_next_rec`.  `next` says whether
the expression is below a `next(...)`. -/
def tc (fuel : Nat) (next : Bool) (e : Expr) : TcM TExpr :=
  match fuel with
  | 0 => err "expression nested too deeply"
  | fuel + 1 => do
      match e with
      | .tt => return TExpr.tt
      | .ff => return TExpr.ff
      | .num n => return intConstOf n
      | .word w => convertWordConstant w
      | .enumLit x => return .const (.enum x) (.enum [x])
      | .sym x => symbol next x
      | .un .next a =>
        if next then err "next(next(...)) encountered"
        tc fuel true a
      | .un .not a => logical .not .bitnot [← tc fuel next a]
      | .nary .and as => logical .and .bitand (← as.mapM (tc fuel next))
      | .nary .or as => logical .or .bitor (← as.mapM (tc fuel next))
      | .nary .xor as => logical .xor .bitxor (← as.mapM (tc fuel next))
      | .bin .xnor a b => logical .xnor .bitxnor [← tc fuel next a, ← tc fuel next b]
      | .bin .implies a b =>
        logical .implies .bitimplies [← tc fuel next a, ← tc fuel next b]
      | .bin .iff a b => do
        let a ← tc fuel next a
        let b ← tc fuel next b
        if a.ty.isWord then
          return .app .bitiff [a, ← convertTo b a.ty] a.ty
        else
          return .app .iff [← convertTo a .bool, ← convertTo b .bool] .bool
      | .bin .eq a b => tcRelation fuel next .eq a b
      | .bin .ne a b => tcRelation fuel next .ne a b
      | .bin .lt a b => tcRelation fuel next .lt a b
      | .bin .le a b => tcRelation fuel next .le a b
      | .bin .gt a b => tcRelation fuel next .gt a b
      | .bin .ge a b => tcRelation fuel next .ge a b
      | .ite c t f => do
        let c ← tc fuel next c
        let t ← tc fuel next t
        let f ← tc fuel next f
        let c ← convertTo c .bool
        let ty ← setTypeUnion [t.ty, f.ty]
        return .app .ite [c, ← convertTo t ty, ← convertTo f ty] ty
      | .bin .add a b => tcArith fuel next .add a b
      | .bin .sub a b => tcArith fuel next .sub a b
      | .bin .mul a b => tcArith fuel next .mul a b
      | .bin .div a b => tcArith fuel next .div a b
      | .bin .mod a b => tcArith fuel next .mod a b
      | .cases cs => do
        if cs.isEmpty then err "Expected at least one case for cases expression"
        let cs ← cs.mapM fun (c, v) => do pure (← tc fuel next c, ← tc fuel next v)
        let ty ← setTypeUnion (cs.map (·.2.ty))
        let cs ← cs.mapM fun (c, v) => do pure (← convertTo c .bool, ← convertTo v ty)
        return .cases cs ty
      | .un .AG a => tcTemporalUnary fuel next .AG a
      | .un .AX a => tcTemporalUnary fuel next .AX a
      | .un .AF a => tcTemporalUnary fuel next .AF a
      | .un .EG a => tcTemporalUnary fuel next .EG a
      | .un .EX a => tcTemporalUnary fuel next .EX a
      | .un .EF a => tcTemporalUnary fuel next .EF a
      | .un .X a => tcTemporalUnary fuel next .X a
      | .un .F a => tcTemporalUnary fuel next .F a
      | .un .G a => tcTemporalUnary fuel next .G a
      | .un .H a => tcTemporalUnary fuel next .H a
      | .un .O a => tcTemporalUnary fuel next .O a
      | .un .Y a => tcTemporalUnary fuel next .Y a
      | .un .Z a => tcTemporalUnary fuel next .Z a
      | .bin .AU a b => tcTemporalBinary fuel next .AU a b
      | .bin .EU a b => tcTemporalBinary fuel next .EU a b
      | .bin .AR a b => tcTemporalBinary fuel next .AR a b
      | .bin .ER a b => tcTemporalBinary fuel next .ER a b
      | .bin .U a b => tcTemporalBinary fuel next .U a b
      | .bin .R a b => tcTemporalBinary fuel next .R a b
      | .bin .S a b => tcTemporalBinary fuel next .S a b
      | .bin .T a b => tcTemporalBinary fuel next .T a b
      | .rt op lo hi a => do
        let a ← convertTo (← tc fuel next a) .bool
        let (lo, hi) := (lo.toInt!, hi.toInt!)
        let op' := match op with
          | .EBF => Op.EBF lo hi | .ABF => .ABF lo hi | .EBG => .EBG lo hi
          | .ABG => .ABG lo hi
        return .app op' [a] .bool
      | .bu universal a lo hi b => do
        let a ← convertTo (← tc fuel next a) .bool
        let b ← convertTo (← tc fuel next b) .bool
        let (lo, hi) := (lo.toInt!, hi.toInt!)
        return .app (if universal then .ABU lo hi else .EBU lo hi) [a, b] .bool
      | .boundedPast op _ _ _ =>
        err s!"No type checking for smv_bounded_{if op == .H then "H" else "O"}"
      | .bin .index a i => do
        let a ← tc fuel next a
        let i ← tc fuel next i
        match a.ty with
        | .array _ _ t =>
          -- DIFFERENCE: the C++ does not check the type of the index (KNOWNBUG
          -- typecheck-errors/array_index_type1)
          match i.ty with
          | .range .. | .word .. => return .app .index [a, i] t
          | _ => err "array index must be an integer"
        | t => err s!"Operand to index select operator must be an array, but got {t}"
      | .bin .setin a b => do
        let a ← tc fuel next a
        let b ← tc fuel next b
        -- the lowering of `smv_setin`; `setin` remembers the text
        let shown := (binaryPrinted precIn "in" a.pp b.pp).2
        return .app (.setin shown) [← setToPredicate a b] .bool
      | .un .neg a => do
        let a ← tc fuel next a
        let t ← match a.ty with
          | .range lo hi => let r := Range.neg ⟨lo, hi⟩; pure (Ty.range r.lo r.hi)
          | .word s w => pure (Ty.word s w)
          | t => err s!"Operand to unary minus must be integer or word type, but got {t}"
        -- constant folding
        match a, t with
        | .const (.int v) _, .range .. => return .const (.int (-v)) t
        | .const (.word s w b) _, _ =>
          return .const (Value.ofInt s w (-(Value.wordToInt s w b))) t
        | _, _ => return .app .neg [a] t
      | .bin .swconst a b => tcWordConst fuel next .swconst a b
      | .bin .uwconst a b => tcWordConst fuel next .uwconst a b
      | .un .abs a => do
        let a ← tc fuel next a
        match a.ty with
        | .range lo hi =>
          -- as in the C++ since https://github.com/diffblue/hw-cbmc/pull/2745;
          -- before, it used `Range.cppAbs` (expressions/abs_negative_range1)
          let r := Range.abs ⟨lo, hi⟩
          return .app .abs [a] (.range r.lo r.hi)
        | _ => err "abs expects integer"
      | .bitsel a hi lo => do
        let a ← tc fuel next a
        let hi ← tc fuel next hi
        let lo ← tc fuel next lo
        let w ← match a.ty with
          | .word _ w => pure w
          | _ => err "bit selection expects word"
        if !isIntegerTy hi.ty then
          err s!"bit-select high must be integer, but got {hi.ty}"
        let some h := constInt hi | err "bit-select high must be constant"
        if !isIntegerTy lo.ty then
          err s!"bit-select low must be integer, but got {lo.ty}"
        let some l := constInt lo | err "bit-select low must be constant"
        if l > h then err "bit-select high must not be smaller than low"
        -- DIFFERENCE: the C++ does not check against the width (KNOWNBUG
        -- typecheck-errors/bit_select_out_of_range1)
        if l < 0 || h ≥ w then err "bit-select out of range"
        return .app (.extract h.toNat l.toNat) [a] (.word false (h - l + 1).toNat)
      | .un .bool a => do
        let a ← tc fuel next a
        match a.ty with
        | .bool | .word .. | .range .. => return .app .toBool [a] .bool
        | _ => err "bool expects boolean, integer or word"
      | .nary .count as => do
        let as ← as.mapM (tc fuel next)
        for a in as do
          if a.ty != .bool then err "count expects boolean arguments"
        return .app .count as (.range 0 as.length)
      | .bin .max a b => tcMinMax fuel next .max a b
      | .bin .min a b => tcMinMax fuel next .min a b
      | .un .toint a => do
        let a ← tc fuel next a
        match a.ty with
        | .bool => return .app .toint [a] (.range 0 1)
        | .word s w => return .app .toint [a] (.range (Ty.wordMin s w) (Ty.wordMax s w))
        | .range .. => return .app .toint [a] a.ty
        | _ => err "toint expects boolean, integer or word"
      | .un .word1 a => do
        let a ← tc fuel next a
        if a.ty != .bool then err "word1 expects boolean argument"
        return .app .word1 [a] (.word false 1)
      | .bin .shr a b => tcShift fuel next .shr a b
      | .bin .shl a b => tcShift fuel next .shl a b
      | .bin .concat a b => do
        let a ← tc fuel next a
        let b ← tc fuel next b
        match a.ty, b.ty with
        | .word _ wa, .word _ wb => return .app .concat [a, b] (.word false (wa + wb))
        | _, _ => err "Concatenation operand must have word type"
      | .un .sizeof a => do
        let a ← tc fuel next a
        match a.ty with
        | .word _ w => return .const (.int w) (.range w w)
        | _ => err "sizeof operand must have word type"
      | .bin .resize a b => tcResize fuel next .resize a b
      | .bin .extend a b => tcResize fuel next .extend a b
      | .un .unsigned a => do
        let a ← tc fuel next a
        match a.ty with
        | .word true w => return .app .unsignedCast [a] (.word false w)
        | _ => err "unsigned operand must have signed word type"
      | .un .signed a => do
        let a ← tc fuel next a
        match a.ty with
        | .word false w => return .app .signedCast [a] (.word true w)
        | _ => err "signed operand must have unsigned word type"
      | .nary .set as => setLiteral (← as.mapM (tc fuel next))
      | .bin .union a b => setLiteral [← tc fuel next a, ← tc fuel next b]
      | .bin .range a b => do
        let a ← tc fuel next a
        let b ← tc fuel next b
        let some lo := constInt a | err "expected constant expression"
        let some hi := constInt b | err "expected constant expression"
        if lo > hi then err "empty ranges are not allowed"
        return .app .setRange [a, b] (.set (.range lo hi))
      | .self => err "no support for self"
      | .ident _ | .member .. => err "internal: unconverted identifier"

def tcRelation (fuel : Nat) (next : Bool) (op : BinOp) (a b : Expr) : TcM TExpr :=
  match fuel with
  | 0 => err "expression nested too deeply"
  | fuel + 1 => do
      let a ← tc fuel next a
      let b ← tc fuel next b
      let u ← typeUnion a.ty b.ty
      let a ← convertTo a u
      let b ← convertTo b u
      let op' := match op with
        | .eq => Op.eq | .ne => .ne | .lt => .lt | .le => .le | .gt => .gt
        | _ => .ge
      if op' != .eq && op' != .ne then
        match a.ty with
        | .range .. | .word .. => pure ()
        | _ => err s!"Expected number type for {a.toSmv} {op'.symbol} {b.toSmv}"
      return .app op' [a, b] .bool

def tcArith (fuel : Nat) (next : Bool) (op : BinOp) (a b : Expr) : TcM TExpr :=
  match fuel with
  | 0 => err "expression nested too deeply"
  | fuel + 1 => do
      let a ← tc fuel next a
      let b ← tc fuel next b
      let op' := match op with
        | .add => Op.add | .sub => .sub | .mul => .mul | .div => .div | _ => .mod
      match a.ty with
      | .range .. | .bool =>
        let (lo0, hi0) ← rangeOf a.ty
        let (lo1, hi1) ← rangeOf b.ty
        let (r0, r1) : Range × Range := (⟨lo0, hi0⟩, ⟨lo1, hi1⟩)
        let r ← match op' with
          | .add => pure (r0.add r1)
          -- as in the C++ since https://github.com/diffblue/hw-cbmc/pull/2745;
          -- before, it used `Range.cppSub` (range-type/range_subtraction1)
          | .sub => pure (r0.sub r1)
          | .mul => pure (r0.mul r1)
          | .div => err "no support for / on integer operands"
          | _ => err "no support for % on integer operands"
        let final ← typeUnion (.range r.lo r.hi) (← typeUnion a.ty b.ty)
        return .app op' [← convertTo a final, ← convertTo b final] final
      | .word .. =>
        return .app op' [a, ← convertTo b a.ty] a.ty
      | _ => err "arithmetic operator requires integer or word type operands"

def tcTemporalUnary (fuel : Nat) (next : Bool) (op : UnOp) (a : Expr) : TcM TExpr :=
  match fuel with
  | 0 => err "expression nested too deeply"
  | fuel + 1 => do
      let a ← convertTo (← tc fuel next a) .bool
      let op' := match op with
        | .AG => Op.AG | .AX => .AX | .AF => .AF | .EG => .EG | .EX => .EX
        | .EF => .EF | .X => .X | .F => .F | .G => .G | .H => .H | .O => .O
        | .Y => .Y | _ => .Z
      return .app op' [a] .bool

def tcTemporalBinary (fuel : Nat) (next : Bool) (op : BinOp) (a b : Expr) : TcM TExpr :=
  match fuel with
  | 0 => err "expression nested too deeply"
  | fuel + 1 => do
      let a ← convertTo (← tc fuel next a) .bool
      let b ← convertTo (← tc fuel next b) .bool
      let op' := match op with
        | .AU => Op.AU | .EU => .EU | .AR => .AR | .ER => .ER | .U => .U
        | .R => .R | .S => .S | _ => .T
      return .app op' [a, b] .bool

def tcWordConst (fuel : Nat) (next : Bool) (op : BinOp) (a b : Expr) : TcM TExpr :=
  match fuel with
  | 0 => err "expression nested too deeply"
  | fuel + 1 => do
      let a ← tc fuel next a
      let b ← tc fuel next b
      -- DIFFERENCE: the C++ fails a PRECONDITION for non-constant arguments
      -- (KNOWNBUG typecheck-errors/uwconst_nonconstant1)
      let name := if op == .swconst then "swconst" else "uwconst"
      match constInt a, constInt b with
      | some v, some bits =>
        if bits < 1 then err "word width must be 1 or larger"
        let s := op == .swconst
        return .const (Value.ofInt s bits.toNat v) (.word s bits.toNat)
      | _, _ => err s!"{name} argument must be constant"

def tcMinMax (fuel : Nat) (next : Bool) (op : BinOp) (a b : Expr) : TcM TExpr :=
  match fuel with
  | 0 => err "expression nested too deeply"
  | fuel + 1 => do
      let a ← tc fuel next a
      let b ← tc fuel next b
      let t ← typeUnion a.ty b.ty
      match t with
      | .range .. =>
        return .app (if op == .max then .max else .min)
          [← convertTo a t, ← convertTo b t] t
      | _ => err "min/max expect integers"

def tcShift (fuel : Nat) (next : Bool) (op : BinOp) (a b : Expr) : TcM TExpr :=
  match fuel with
  | 0 => err "expression nested too deeply"
  | fuel + 1 => do
      let a ← tc fuel next a
      let b ← tc fuel next b
      let (s, w) ← match a.ty with
        | .word s w => pure (s, w)
        | _ => err "Shift operand must be word type"
      if !isIntegerTy b.ty then
        err s!"Shift distance must be integer, but got {b.ty}"
      let some d := constInt b | err "Shift distance must be constant"
      if d < 0 then err "Shift distance must not be negative"
      if d > w then err "Shift distance is too large"
      let op' := if op == .shl then Op.shl d.toNat
        else if s then .ashr d.toNat else .lshr d.toNat
      return .app op' [a] a.ty

def tcResize (fuel : Nat) (next : Bool) (op : BinOp) (a b : Expr) : TcM TExpr :=
  match fuel with
  | 0 => err "expression nested too deeply"
  | fuel + 1 => do
      let a ← tc fuel next a
      let b ← tc fuel next b
      let name := if op == .resize then "resize" else "extend"
      -- DIFFERENCE: the C++ fails a PRECONDITION if not constant
      let some n := constInt b | err s!"{name} argument must be constant"
      match a.ty with
      | .word s w =>
        let w' := if op == .resize then n else w + n
        if w' < 1 then err "word width must be 1 or larger"
        return .app (if op == .resize then .resize else .extend) [a] (.word s w'.toNat)
      | _ => err s!"{name} operand must have word type"

/-- `{ ... }` and `a union b`, which mean the same -/
def setLiteral (es : List TExpr) : TcM TExpr := do
  let t ← setTypeUnion (es.map (·.ty))
  let t := if t.isSet then t else .set t
  match t with
  | .set (.word ..) => err "sets of word-typed elements are not allowed"
  | _ => return .app .setLit es t

def symbol (next : Bool) (x : String) : TcM TExpr := do
  let st ← get
  match st.syms[x]? with
  | some (.var _ t) => return .var x next t
  | some .define =>
    match st.defines[x]? with
    | some { typed := some b, nextTyped, .. } =>
      if next then
        -- DIFFERENCE: the C++ accepts `next(d)` for a define `d` that uses
        -- `next`; it then denotes a value two states ahead
        if b.usesNext then err s!"next({x}) of a define that uses next"
        return .define x true (nextTyped.getD (shiftNext b))
      else return .define x false b
    | _ => err s!"internal: define `{x}' not type checked"
  | none => err s!"variable `{x}' not found"

end

def noNextAllowed (e : TExpr) : TcM Unit := do
  if e.usesNext then err "next(...) is not allowed here"

def noLTLAllowed (e : TExpr) : TcM Unit := do
  if e.hasOp Op.isLTL then err "LTL operator not permitted here"

def noCTLAllowed (e : TExpr) : TcM Unit := do
  if e.hasOp Op.isCTL then err "CTL operator not permitted here"

/-! ## Modules -/

def checkDuplicateModules (pt : ParseTree) : Except TcError Unit := do
  let mut seen : List String := []
  for m in pt do
    if seen.contains m.name then
      throw ⟨m.line, s!"duplicate module name `{m.name}'"⟩
    seen := m.name :: seen

def allEnumNames (pt : ParseTree) : List String :=
  pt.flatMap fun m => m.elements.filterMap fun e =>
    match e.elem with
    | .enumDecl x => some x
    | _ => none

/-- `variable_checks` -/
def variableChecks (m : Module) : TcM Unit := do
  let mut enums : List String := []
  let mut defines : List String := []
  let mut vars : List String := []
  for le in m.elements do
    setLine le.line
    let check (x : String) (withEnums : Bool) : TcM Unit := do
      -- DIFFERENCE: the C++ only checks the enumeration constants of the
      -- same module that come earlier; but these are global, and capture
      -- the variable elsewhere (KNOWNBUG soundness/enum_name_shadowing1)
      if withEnums && (enums.contains x || (← get).enumNames.contains x) then
        err s!"identifier {x} already used as enum"
      if m.params.contains x then
        err s!"identifier {x} already used as a parameter"
      if vars.contains x then err s!"identifier {x} already used as variable"
      if defines.contains x then err s!"identifier {x} already used as define"
    match le.elem with
    | .var _ name _ =>
      let x ← mergeComplexIdentifier name
      check x true
      vars := x :: vars
    | .define lhs _ =>
      let x ← mergeComplexIdentifier lhs
      check x true
      defines := x :: defines
    | .enumDecl x =>
      check x false
      enums := x :: enums
    | _ => pure ()

mutual
/-- `convert(exprt &)`: identifiers become variables or enumeration
constants, `a.b` and `a[2]` (for an `a` that is not an array) become
flattened names. -/
def convertExpr (e : Expr) : TcM Expr := do
  let e ← match e with
    | .member a c => pure (.member (← convertExpr a) c)
    | .un op a => pure (.un op (← convertExpr a))
    | .bin op a b => pure (.bin op (← convertExpr a) (← convertExpr b))
    | .nary op as => pure (.nary op (← convertExprList as))
    | .ite c t f => pure (.ite (← convertExpr c) (← convertExpr t) (← convertExpr f))
    | .bitsel a h l => pure (.bitsel (← convertExpr a) (← convertExpr h) (← convertExpr l))
    | .cases cs => pure (.cases (← convertExprCases cs))
    | .boundedPast op lo hi a => pure (.boundedPast op lo hi (← convertExpr a))
    | .rt op lo hi a => pure (.rt op lo hi (← convertExpr a))
    | .bu u a lo hi b => pure (.bu u (← convertExpr a) lo hi (← convertExpr b))
    | e => pure e
  match e with
  | .ident x =>
    if (← get).enumNames.contains x then return .enumLit x else return .sym x
  | .member (.sym x) c => return .sym (x ++ "." ++ c)
  -- DIFFERENCE: the C++ fails a DATA_INVARIANT
  | .member _ _ => err "unexpected complex_identifier"
  | .bin .index (.sym x) i =>
    match (← get).syms[x]? with
    | some (.var _ (.array ..)) => return e -- a proper array
    | _ =>
      let v ← match i with
        | .num n => pure n
        | .tt => pure "true"
        | .ff => pure "false"
        | .word w => pure w
        | .enumLit n => pure n
        | _ => err "non-constant index for non-array"
      return .sym (x ++ "." ++ v)
  | .self => err "no support for self"
  | e => return e
termination_by (sizeOf e, 0)

def convertExprList : List Expr → TcM (List Expr)
  | [] => return []
  | e :: es => do
    let e' ← convertExpr e
    return e' :: (← convertExprList es)
termination_by es => (sizeOf es, 0)

def convertExprCases : List (Expr × Expr) → TcM (List (Expr × Expr))
  | [] => return []
  | (c, v) :: cs => do
    let c' ← convertExpr c
    let v' ← convertExpr v
    return (c', v') :: (← convertExprCases cs)
termination_by cs => (sizeOf cs, 0)
end

mutual
/-- Rename the identifiers of an instantiated module: parameters are
replaced by the arguments, enumeration constants stay, everything else
gets the context prefix. -/
def rename (enums : List String) (params : List (String × Expr))
    (context : String) : Expr → Expr
  | .ident x =>
    match params.lookup x with
    | some a => a
    | none => if enums.contains x then .ident x else .ident (context ++ x)
  | .member a c => .member (rename enums params context a) c
  | .un op a => .un op (rename enums params context a)
  | .bin op a b => .bin op (rename enums params context a) (rename enums params context b)
  | .nary op as => .nary op (renameList enums params context as)
  | .ite c t f =>
    .ite (rename enums params context c) (rename enums params context t)
      (rename enums params context f)
  | .bitsel a h l =>
    .bitsel (rename enums params context a) (rename enums params context h)
      (rename enums params context l)
  | .cases cs => .cases (renameCases enums params context cs)
  | .boundedPast op lo hi a => .boundedPast op lo hi (rename enums params context a)
  | .rt op lo hi a => .rt op lo hi (rename enums params context a)
  | .bu u a lo hi b => .bu u (rename enums params context a) lo hi (rename enums params context b)
  | e => e
termination_by e => (sizeOf e, 0)

def renameList (enums : List String) (params : List (String × Expr))
    (context : String) : List Expr → List Expr
  | [] => []
  | e :: es => rename enums params context e :: renameList enums params context es
termination_by es => (sizeOf es, 0)

def renameCases (enums : List String) (params : List (String × Expr))
    (context : String) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: cs =>
    (rename enums params context c, rename enums params context v) ::
      renameCases enums params context cs
termination_by cs => (sizeOf cs, 0)
end

def renameElement (r : Expr → Expr) : Element → Element
  -- The arguments of a nested instance are in its type, not in
  -- `element.expr`; as in the C++, they are renamed too, and are hence
  -- resolved in the scope of the instantiating module
  -- (modules/nested_parameter_scope1 to 4).  The C++ leaves the type of a
  -- process instance alone; processes are rejected by `flatten` anyway.
  | .var i n (.inst m args) => .var i (r n) (.inst m (args.map r))
  | .var i n (.process m args) => .var i (r n) (.process m (args.map r))
  | .var i n t => .var i (r n) t
  | .enumDecl x => .enumDecl x
  | .define a b => .define (r a) (r b)
  | .assignCurrent a b => .assignCurrent (r a) (r b)
  | .assignInit a b => .assignInit (r a) (r b)
  | .assignNext a b => .assignNext (r a) (r b)
  | .init e => .init (r e)
  | .trans e => .trans (r e)
  | .invar e => .invar (r e)
  | .fairness e => .fairness (r e)
  | .ctlspec n e => .ctlspec n (r e)
  | .ltlspec n e => .ltlspec n (r e)

/-- `instantiate` -/
def instantiate (moduleName inst : String) (args : List Expr) :
    TcM (List LElement) := do
  let st ← get
  let some m := st.modules.find? (·.name == moduleName)
    | err s!"submodule `{moduleName}' not found"
  if m.params.length != args.length then
    err s!"submodule `{moduleName}' has wrong number of arguments"
  let r := rename st.enumNames (m.params.zip args) (inst ++ ".")
  return m.elements.map fun le => { le with elem := renameElement r le.elem }

/-- The most elements that `flatten` processes; a module that instantiates
itself would otherwise expand forever. -/
def flattenLimit : Nat := 100000

/-- `flatten_hierarchy`: instances are expanded by appending to the list
that is being traversed.  Every step consumes a unit of fuel. -/
def flatten (fuel : Nat) (elements : Array LElement) (i : Nat) :
    TcM (Array LElement) :=
  match fuel with
  | 0 => err "the instantiated model has too many elements"
  | fuel + 1 => do
  if h : i < elements.size then
    let le := elements[i]
    setLine le.line
    match le.elem with
    | .var _ name (.inst m args) =>
      let args ← args.mapM convertExpr
      let inst ← match name with
        | .ident x => pure x
        -- DIFFERENCE: the C++ fails a PRECONDITION
        | _ => err "instance name must be an identifier"
      let new ← instantiate m inst args
      -- the arguments as converted
      let elements := elements.set i { le with elem := .var false name (.inst m args) }
      flatten fuel (elements ++ new.toArray) (i + 1)
    | .var _ _ (.process ..) => err "no support for asynchronous processes"
    | _ => flatten fuel elements (i + 1)
  else return elements

/-- `create_var_symbols` -/
def createVarSymbols (elements : Array LElement) : TcM Unit := do
  for le in elements do
    setLine le.line
    match le.elem with
    | .var input name t =>
      let x ← mergeComplexIdentifier name
      if (← get).syms.contains x then err s!"variable {x} already declared"
      let t ← checkType t
      modify fun s => { s with
        syms := s.syms.insert x (.var input t),
        varOrder := s.varOrder.push (x, t) }
    | .define lhs _ =>
      let x ← mergeComplexIdentifier lhs
      if (← get).syms.contains x then err s!"variable `{x}' already declared"
      modify fun s => { s with syms := s.syms.insert x .define }
    | .enumDecl x =>
      if (← get).syms.contains x then err s!"enum {x} already declared"
    | _ => pure ()

/-- `convert(element)`, for all elements but `VAR` and `IVAR` -/
def convertElement : Element → TcM Element
  | .define a b => do pure (.define (← convertExpr a) (← convertExpr b))
  | .assignCurrent a b => do pure (.assignCurrent (← convertExpr a) (← convertExpr b))
  | .assignInit a b => do pure (.assignInit (← convertExpr a) (← convertExpr b))
  | .assignNext a b => do pure (.assignNext (← convertExpr a) (← convertExpr b))
  | .init e => do pure (.init (← convertExpr e))
  | .trans e => do pure (.trans (← convertExpr e))
  | .invar e => do pure (.invar (← convertExpr e))
  | .fairness e => do pure (.fairness (← convertExpr e))
  | .ctlspec n e => do pure (.ctlspec n (← convertExpr e))
  | .ltlspec n e => do pure (.ltlspec n (← convertExpr e))
  | e => pure e

/-- `collect_define` -/
def collectDefines (elements : Array LElement) : TcM Unit := do
  for le in elements do
    setLine le.line
    if let .define lhs rhs := le.elem then
      let .sym x := lhs | err "collect_define expects symbol on left hand side"
      if !(← get).syms.contains x then
        err s!"collect_define failed to find symbol `{x}'"
      if (← get).defines.contains x then err s!"variable `{x}' already defined"
      modify fun s => { s with
        defines := s.defines.insert x { value := rhs, line := le.line },
        defineOrder := s.defineOrder.push x }

mutual
def definesUsed : Expr → List String
  | .sym x => [x]
  | .member a _ | .un _ a | .boundedPast _ _ _ a | .rt _ _ _ a => definesUsed a
  | .bin _ a b | .bu _ a _ _ b => definesUsed a ++ definesUsed b
  | .nary _ as => definesUsedList as
  | .ite a b c | .bitsel a b c => definesUsed a ++ definesUsed b ++ definesUsed c
  | .cases cs => definesUsedCases cs
  | _ => []
termination_by e => (sizeOf e, 0)

def definesUsedList : List Expr → List String
  | [] => []
  | e :: es => definesUsed e ++ definesUsedList es
termination_by es => (sizeOf es, 0)

def definesUsedCases : List (Expr × Expr) → List String
  | [] => []
  | (c, v) :: cs => definesUsed c ++ definesUsed v ++ definesUsedCases cs
termination_by cs => (sizeOf cs, 0)
end

/-- `typecheck_defines` and `typecheck_define`, as a depth-first search.
The search marks every define it enters as in progress, so its depth is at
most the number of defines, which `typecheckDefine` gives as fuel. -/
def typecheckDefineAux (fuel : Nat) (x : String) : TcM Unit :=
  match fuel with
  | 0 => err s!"definition of `{x}' is cyclic"
  | fuel + 1 => do
  let some d := (← get).defines[x]? | return
  if d.typed.isSome then return
  if d.inProgress then err s!"definition of `{x}' is cyclic"
  modify fun s => { s with defines := s.defines.insert x { d with inProgress := true } }
  for y in definesUsed d.value do
    if (← get).defines.contains y then typecheckDefineAux fuel y
  setLine d.line
  let b ← tc exprDepthLimit false d.value
  noCTLAllowed b
  noLTLAllowed b
  -- the defines used are type checked, so their shifted bodies are known
  let nb := shiftNextShared (← get).defines b
  modify fun s => { s with
    defines := s.defines.insert x
      { d with typed := some b, nextTyped := some nb, inProgress := false } }

def typecheckDefine (x : String) : TcM Unit := do
  typecheckDefineAux ((← get).defines.size + 1) x

/-- `assignment_lhs_checks` -/
def assignmentLhsChecks (lhs : TExpr) (kind : String) : TcM String := do
  let x ← match lhs with
    | .var x _ _ => pure x
    | .define x _ _ => err s!"variable `{x}' already defined"
    -- DIFFERENCE: the C++ fails a PRECONDITION, e.g. for an array element
    | _ => err "unsupported left-hand side of assignment"
  let a := (← get).assigned.getD x {}
  let a ← match kind with
    | "current" =>
      if a.current then err s!"variable `{x}' is already assigned"
      if a.init then err s!"init({x}) is already set"
      if a.next then err s!"next({x}) is already set "
      pure { a with current := true }
    | "init" =>
      if a.current then err s!"variable `{x}' is already assigned"
      if a.init then err s!"init({x}) is already set"
      pure { a with init := true }
    | _ =>
      if a.current then err s!"variable `{x}' is already assigned"
      if a.next then err s!"next({x}) is already set"
      pure { a with next := true }
  modify fun s => { s with assigned := s.assigned.insert x a }
  return x

/-- `typecheck_assignment` -/
def typecheckAssignment (lhs rhs : TExpr) : TcM TExpr := do
  match rhs.ty with
  | .set elementType =>
    let u ← typeUnion elementType lhs.ty
    if u != lhs.ty then typeMismatch lhs.ty rhs
    setToPredicate lhs rhs
  | _ => return .app .eq [lhs, ← convertTo rhs lhs.ty] .bool

structure Collected where
  invar : Array TExpr := #[]
  init : Array TExpr := #[]
  trans : Array TExpr := #[]
  properties : Array Property := #[]
  specCount : Nat := 0

/-- `typecheck(element)`, and the copying into the transition system -/
def typecheckElement (c : Collected) (le : LElement) : TcM Collected := do
  setLine le.line
  let formula (e : Expr) (allowNext : Bool) (ctl ltl : Bool) : TcM TExpr := do
    let e ← convertTo (← tc exprDepthLimit false e) .bool
    if !allowNext then noNextAllowed e
    if !ctl then noCTLAllowed e
    if !ltl then noLTLAllowed e
    return e
  let property (name : Option String) (e : TExpr) (ltl : Bool) : Collected :=
    let (n, count) := match name with
      | some n => (n, c.specCount)
      | none => (s!"spec{c.specCount + 1}", c.specCount + 1)
    { c with
      properties := c.properties.push { name := n, ltl, formula := e, line := le.line },
      specCount := count }
  match le.elem with
  | .init e => return { c with init := c.init.push (← formula e false false false) }
  | .trans e => return { c with trans := c.trans.push (← formula e true false false) }
  | .invar e => return { c with invar := c.invar.push (← formula e false false false) }
  | .ctlspec n e => return property n (← formula e false true false) false
  | .ltlspec n e => return property n (← formula e false false true) true
  | .fairness _ => err "fairness constraints are not supported"
  | .assignCurrent l r => do
    let l ← tc exprDepthLimit false l
    let r ← tc exprDepthLimit false r
    discard <| assignmentLhsChecks l "current"
    noNextAllowed r
    let a ← typecheckAssignment l r
    noCTLAllowed a
    noLTLAllowed a
    -- an in-state constraint, as in NuSMV
    return { c with invar := c.invar.push a }
  | .assignInit l r => do
    let l ← tc exprDepthLimit false l
    let r ← tc exprDepthLimit false r
    discard <| assignmentLhsChecks l "init"
    noNextAllowed r
    let a ← typecheckAssignment l r
    noCTLAllowed a
    noLTLAllowed a
    return { c with init := c.init.push a }
  | .assignNext l r => do
    let l ← tc exprDepthLimit true l
    let r ← tc exprDepthLimit false r
    discard <| assignmentLhsChecks l "next"
    let a ← typecheckAssignment l r
    noCTLAllowed a
    noLTLAllowed a
    return { c with trans := c.trans.push a }
  | _ => return c

end Tc

open Tc in
/-- Type check the module `top` (by default `main`) of a parse tree. -/
def typecheckModule (pt : ParseTree) (top : String := "main") :
    Except TcError Model := do
  checkDuplicateModules pt
  let st : TcState := { enumNames := allEnumNames pt, modules := pt }
  let go : TcM Model := do
    for m in pt do variableChecks m
    let some m := pt.find? (·.name == top)
      | do setLine 0; err s!"failed to find module {top}"
    let elements ← flatten flattenLimit m.elements.toArray 0
    createVarSymbols elements
    let elements ← elements.mapM fun le => do
      setLine le.line
      match le.elem with
      | .var .. => pure le
      | e => pure { le with elem := ← convertElement e }
    collectDefines elements
    for x in (← get).defineOrder do typecheckDefine x
    let mut c : Collected := {}
    for le in elements do
      match le.elem with
      | .define .. => pure ()
      | _ => c ← typecheckElement c le
    let vars := (← get).varOrder.toList.filter fun (_, t) =>
      match t with
      | .inst _ => false
      | _ => true
    let syms := (← get).syms
    let inputs := vars.filterMap fun (x, _) =>
      match syms[x]? with
      | some (.var true _) => some x
      | _ => none
    return {
      vars
      inputs
      invar := c.invar.toList
      init := c.init.toList
      trans := c.trans.toList
      properties := c.properties.toList }
  match go.run st with
  | .ok (m, _) => pure m
  | .error e => throw e

end Smv
