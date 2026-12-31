/-
  Semantic types (Clauses 6 and 7 of IEEE 1800-2023) and the type rules
  for expressions of Clause 11, as pure functions.

  The central notion is the *integral view* of a type (6.11.1): every
  integral type (integer types, packed arrays, packed structures and
  unions, enums) is equivalent to a simple bit vector with a width, a
  signedness, and a value set (2-state or 4-state).
-/
import parser.Syntax

namespace SV

/-- A packed or unpacked range `[msb:lsb]` with evaluated bounds. -/
structure Rng where
  msb : Int
  lsb : Int
  deriving DecidableEq, Repr, Inhabited

def Rng.width (r : Rng) : Nat := (r.msb - r.lsb).natAbs + 1

/-- A constant value as a part of a type: the default value of a member of
an unpacked structure (7.2.2).  The values of `Sim.Val` (`Val.toConst?`,
`ConstVal.toVal`) with decidable equality: a real by its bits, and lists as
`nil` and `cons`. -/
inductive ConstVal where
  | bv (w a b : Nat)
  | real (bits : Nat)
  | str (s : String)
  | null
  | nil
  | cons (hd tl : ConstVal)
  /-- an unpacked array, dynamic array or queue: the list of its elements -/
  | arr (es : ConstVal)
  /-- an unpacked structure: the list of its members -/
  | strct (fs : ConstVal)
  /-- an associative array: the list of its keys and values, alternating -/
  | assoc (kvs : ConstVal)
  deriving Repr, DecidableEq, Inhabited

mutual
/-- Unpacked dimensions (7.4, 7.5, 7.8, 7.10); the index type of an
associative array is `void` for a wildcard index `[*]` (7.8.1). -/
inductive UDim where
  | range (r : Rng)
  | dynamic
  | queue
  | assoc (key : Ty)
  deriving Repr, DecidableEq

/-- Semantic (elaborated) types. -/
inductive Ty where
  /-- `bit` (`fs = false`) or `logic`/`reg` (`fs = true`) with packed
  dimensions, outermost first; `[]` is a scalar (6.11, 7.4.1). -/
  | logic (fs : Bool) (signed : Bool) (dims : List Rng)
  /-- `integer_atom_type` (Table 6-8) -/
  | atom (k : AtomKind) (signed : Bool)
  | real (k : RealKind)
  | string
  | event
  | chandle
  | void
  /-- the type of `null` -/
  | null
  /-- enumerated type (6.19); `items` are the named values -/
  | enum (name : Option String) (base : Ty) (items : List (String × Int))
  /-- structure or union (7.2, 7.3) -/
  | struct (name : Option String) (kind : StructKind) (packed : Bool) (signed : Bool)
      (members : Members)
  /-- packed array of a packed structure/union or enum (7.4.1) -/
  | packedArr (elem : Ty) (dims : List Rng)
  /-- unpacked array (7.4.2), one dimension; `unpacked e d1` of
  `unpacked e' d2` is `e' [d1][d2]` -/
  | unpacked (elem : Ty) (dim : UDim)
  /-- class handle (8.4); `name` identifies the class specialization -/
  | cls (name : String)
  /-- interface instance, interface port, or virtual interface (25.3,
  25.9), with the modport -/
  | intf (name : String) (modport : Option String)
  /-- a scope that can prefix a hierarchical name (23.6): a module
  instance or a named block; `desc` names it -/
  | scope (desc : String)
  deriving Repr, DecidableEq

/-- Members of a structure or union, in declaration order, with the default
value of a member of an unpacked structure (7.2.2), if any.  The value is
part of the equality of types, but does not distinguish matching types
(6.22.1): the uses of one declaration have the same value, except in
different instances of a module, whose types do not match. -/
inductive Members where
  | nil
  | cons (name : String) (ty : Ty) (rest : Members) (dflt : Option ConstVal)
  deriving Repr, DecidableEq
end

instance : Inhabited UDim := ⟨.dynamic⟩

instance : Inhabited Ty := ⟨.void⟩

def Members.toList : Members → List (String × Ty)
  | .nil => []
  | .cons n t r _ => (n, t) :: r.toList

/-- The default values of the members (7.2.2), in order. -/
def Members.dflts : Members → List (Option ConstVal)
  | .nil => []
  | .cons _ _ r d => d :: r.dflts

/-- The members of a structure are smaller than it (for well-founded
recursion over the member types). -/
theorem Members.sizeOf_lt_of_mem_toList :
    ∀ {ms : Members} {p : String × Ty}, p ∈ ms.toList → sizeOf p.2 < sizeOf ms
  | .nil, _, h => by simp [Members.toList] at h
  | .cons n t r _, p, h => by
    simp only [Members.toList, List.mem_cons] at h
    rcases h with rfl | h
    · simp; omega
    · have := Members.sizeOf_lt_of_mem_toList h
      simp; omega

def Members.ofListD : List (String × Ty × Option ConstVal) → Members
  | [] => .nil
  | (n, t, d) :: r => .cons n t (Members.ofListD r) d

/-- Members without default values. -/
def Members.ofList (ms : List (String × Ty)) : Members :=
  Members.ofListD (ms.map fun (n, t) => (n, t, none))

/-- The elements of a list, each with the fact that it is smaller than the
list, for well-founded recursion through `map` and similar functions
(constant time: the list is not copied). -/
@[inline] def sized [SizeOf α] (xs : List α) : List {x : α // sizeOf x < sizeOf xs} :=
  xs.attachWith _ fun _ h => List.sizeOf_lt_of_mem h

/-- The termination proofs of well-founded recursion over syntax trees,
with the facts of `sized`. -/
macro "sv_decreasing" : tactic =>
  `(tactic| first | decreasing_tactic | (simp_wf; simp_all; omega) | (simp_all; omega))

/-- Integral view: width, signedness, 4-state value set. -/
structure IntInfo where
  width  : Nat
  signed : Bool
  fs     : Bool
  deriving DecidableEq, Repr, Inhabited

def AtomKind.width : AtomKind → Nat
  | .byte => 8 | .shortint => 16 | .int => 32 | .longint => 64
  | .integer => 32 | .time => 64

/-- `integer` and `time` are 4-state (6.11.2). -/
def AtomKind.fourState : AtomKind → Bool
  | .integer | .time => true
  | _ => false

/-- `time` is unsigned; the other atom types are signed (Table 6-8). -/
def AtomKind.defaultSigned : AtomKind → Bool
  | .time => false
  | _ => true

def dimsWidth (ds : List Rng) : Nat := ds.foldr (fun r w => r.width * w) 1

mutual
/-- The integral view of a type (6.11.1); `none` for non-integral types. -/
def Ty.intInfo? : Ty → Option IntInfo
  | .logic fs s ds => some ⟨dimsWidth ds, s, fs⟩
  | .atom k s => some ⟨k.width, s, k.fourState⟩
  | .enum _ b _ => b.intInfo?
  | .struct _ k true s ms =>
    (membersInfo (k == .struct) ms).map fun (w, fs) => ⟨w, s, fs⟩
  | .packedArr e ds => e.intInfo?.map fun i => ⟨i.width * dimsWidth ds, false, i.fs⟩
  | _ => none

/-- Total width (structure: sum, union: maximum) and 4-state-ness of
packed members; `none` if a member is not integral. -/
def membersInfo (isStruct : Bool) : Members → Option (Nat × Bool)
  | .nil => some (0, false)
  | .cons _ t ms _ =>
    match t.intInfo?, membersInfo isStruct ms with
    | some i, some (w, fs) =>
      some (if isStruct then i.width + w else max i.width w, i.fs || fs)
    | _, _ => none
end

mutual
/-- Is `t` a union, or an array or structure that contains one? -/
def Ty.containsUnion : Ty → Bool
  | .struct _ k _ _ ms => k != .struct || membersContainUnion ms
  | .packedArr e _ | .unpacked e _ => e.containsUnion
  | _ => false

def membersContainUnion : Members → Bool
  | .nil => false
  | .cons _ t r _ => t.containsUnion || membersContainUnion r
end

mutual
/-- Do the members of a structure in `t` have default values (7.2.2)? -/
def Ty.hasDefault : Ty → Bool
  | .struct _ _ _ _ ms => membersHaveDefault ms
  | .unpacked e _ => e.hasDefault
  | _ => false

def membersHaveDefault : Members → Bool
  | .nil => false
  | .cons _ t r d => d.isSome || t.hasDefault || membersHaveDefault r
end

def Ty.isIntegral (t : Ty) : Bool := t.intInfo?.isSome

def Ty.isReal : Ty → Bool
  | .real _ => true
  | _ => false

/-- Integral or real: the operand types of the arithmetic operators. -/
def Ty.isNumeric (t : Ty) : Bool := t.isIntegral || t.isReal

/-- Width and signedness of an integral type. -/
def Ty.ws? (t : Ty) : Option (Nat × Bool) := t.intInfo?.map fun i => (i.width, i.signed)

def Ty.width (t : Ty) : Nat := (t.intInfo?.map (·.width)).getD 0

/-- The placeholder value of the `k`-th enum name whose value has x or z
bits (6.19), below the value of any other enum name: `Ty.enum` records
integer values only. -/
def enumXZValue (k : Nat) : Int := -(2 ^ 128 : Int) - k

def isEnumXZValue (v : Int) : Bool := v ≤ -(2 ^ 128 : Int)
def Ty.signed (t : Ty) : Bool := (t.intInfo?.map (·.signed)).getD false
def Ty.fs (t : Ty) : Bool := (t.intInfo?.map (·.fs)).getD false

/-- The simple bit vector type `logic [w-1:0]` (or `bit [w-1:0]`), as
produced by operators on integral operands.  A width of 1 is a scalar. -/
def Ty.bv (w : Nat) (signed fs : Bool) : Ty :=
  if w = 1 then .logic fs signed [] else .logic fs signed [⟨(w : Int) - 1, 0⟩]

/-- 1-bit unsigned result of comparison, logical and reduction operators
(Table 11-21, 11.8.1). -/
def Ty.bit1 (fs : Bool) : Ty := .bv 1 false fs

def Ty.int : Ty := .atom .int true

/-! ## Literals (5.7, 5.9, 11.3.3, 11.10) -/

def Base.bitsPerDigit : Base → Nat
  | .bin => 1 | .oct => 3 | .hex => 4 | .dec => 0

def Base.radix : Base → Nat
  | .bin => 2 | .oct => 8 | .hex => 16 | .dec => 10

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

/-- Number of bits needed to represent `n` (at least 1). -/
def bitLength (n : Nat) : Nat := if n = 0 then 1 else Nat.log2 n + 1

/-- The value of the digits, if they contain no `x`/`z`. -/
def IntLit.digitsValue? (l : IntLit) : Option Nat :=
  if l.digits.any (fun c => c == 'x' || c == 'z') then none
  else some (l.digits.foldl (fun v c => v * l.base.radix + hexVal c) 0)

/-- Width of an integer literal (5.7.1): the given size, or for unsized
numbers at least 32 bits.  "An unsized number that requires more than 32
bits shall have at least the minimum width needed to properly represent
the value, including a sign bit if the number is signed."  A simple
decimal number denotes a positive signed integer, so its sign bit always
counts (`4294967296` has 34 bits, `2147483648` 33).  For a based number,
the `s` designator "does not affect the bit pattern specified, only its
interpretation": a pattern of at most 32 bits is a 32-bit number
(`'sh80000000` is 32 bits and negative); a longer pattern gets the sign
bit in addition (`'h7_0000_0000` has 35 bits, `'sh7_0000_0000` 36). -/
def IntLit.width (l : IntLit) : Nat :=
  match l.size with
  | some n => n
  | none =>
    let needed := match l.digitsValue? with
      | some v =>
        let n := bitLength v
        if l.signed && (!l.based || n > 32) then n + 1 else n
      | none => max 1 (l.base.bitsPerDigit * l.digits.length)
    max 32 needed

/-- Value of an integer literal as a (2-state) integer, interpreting
signed literals in two's complement at their width. -/
def IntLit.toInt? (l : IntLit) : Option Int :=
  l.digitsValue?.map fun v =>
    let w := l.width
    let v : Nat := v % 2 ^ w
    if l.signed && v ≥ 2 ^ (w - 1) then (v : Int) - 2 ^ w else v

/-- Self-determined type of a literal. Integer literals are 4-state
(they may contain `x`/`z`); decimal numbers are signed, based numbers are
unsigned unless the `s` designator is used (11.8.1).  A string literal is
an unsigned integral value of 8 bits per character (11.10); the empty
string `""` is `"\0"` (11.10.3).  Unbased unsized literals have width 1 in
a self-determined context (5.7.1). -/
def Literal.ty : Literal → Ty
  | .int l => .bv l.width l.signed true
  | .real _ => .real .real
  | .time _ => .real .realtime
  | .unbased _ => .bv 1 false true
  | .str s => .bv (8 * max 1 s.length) false false
  | .null => .null

/-- Is this an unsized integer literal?  These are not allowed in
concatenations (11.4.12). -/
def Literal.isUnsized : Literal → Bool
  | .int l => l.size.isNone
  | .unbased _ => true
  | _ => false

/-! ## Operator classes -/

namespace BinOp

/-- `+ - * / % & | ^ ^~ ~^`: context-determined operands, result width
`max(L(i),L(j))` (Table 11-21). -/
def isArith : BinOp → Bool
  | .add | .sub | .mul | .div | .mod | .band | .bor | .bxor | .bxnor => true
  | _ => false

/-- `== != === !== ==? !=? < <= > >=`: 1-bit result, operands sized to
`max(L(i),L(j))` (Table 11-21, 11.8.2). -/
def isCompare : BinOp → Bool
  | .eq | .neq | .caseEq | .caseNeq | .wildEq | .wildNeq
  | .lt | .le | .gt | .ge => true
  | _ => false

/-- `&& || -> <->`: 1-bit result, self-determined operands. -/
def isLogical : BinOp → Bool
  | .land | .lor | .implies | .equiv => true
  | _ => false

/-- `>> << >>> <<< **`: result width `L(i)`, `j` self-determined. -/
def isShiftPow : BinOp → Bool
  | .shl | .shr | .ashl | .ashr | .pow => true
  | _ => false

/-- Bitwise operators are not defined for real operands (Table 11-1). -/
def isBitwise : BinOp → Bool
  | .band | .bor | .bxor | .bxnor | .mod => true
  | _ => false

end BinOp

namespace UnOp

/-- `+ - ~`: context-determined operand, result width `L(i)`. -/
def isArith : UnOp → Bool
  | .plus | .minus | .bnot => true
  | _ => false

end UnOp

def AssignOp.toBinOp? : AssignOp → Option BinOp
  | .eq => none | .add => some .add | .sub => some .sub | .mul => some .mul
  | .div => some .div | .mod => some .mod | .band => some .band | .bor => some .bor
  | .bxor => some .bxor | .shl => some .shl | .shr => some .shr
  | .ashl => some .ashl | .ashr => some .ashr

/-! ## Self-determined result types (Table 11-21, 11.8.1, 11.3.1) -/

/-- Result type of an operator with real operands (11.3.1): `real` if any
operand is `real`/`realtime`, else `shortreal`. -/
def realJoin (l r : Ty) : Ty :=
  match l, r with
  | .real .shortreal, .real .shortreal => .real .shortreal
  | .real .shortreal, t => if t.isReal then .real .real else .real .shortreal
  | t, .real .shortreal => if t.isReal then .real .real else .real .shortreal
  | _, _ => .real .real

/-- Binary arithmetic/bitwise: `max(L(i),L(j))`, signed iff both
operands are signed, 4-state iff any operand is (11.3.4); real if any
operand is real. -/
def arithTy (l r : Ty) : Option Ty :=
  if l.isReal || r.isReal then
    if l.isNumeric && r.isNumeric then some (realJoin l r) else none
  else
    match l.intInfo?, r.intInfo? with
    | some li, some ri => some (.bv (max li.width ri.width) (li.signed && ri.signed) (li.fs || ri.fs))
    | _, _ => none

/-- Self-determined type of a unary operator application. -/
def unaryTy (op : UnOp) (t : Ty) : Option Ty :=
  if op.isArith then
    if t.isReal then (if op == .bnot then none else some t)
    else t.intInfo?.map fun i => .bv i.width i.signed i.fs
  else if op == .lnot then
    if t.isNumeric then some (.bit1 t.fs) else none
  else
    -- reduction operators: integral operands only
    t.intInfo?.map fun i => .bit1 i.fs

/-- Equivalent types (6.22.2), for the purpose of comparing and
assigning aggregates: unpacked arrays with the same number of elements
and equivalent element types are equivalent; `null` is equivalent to
`chandle` and `event`. -/
def Ty.equiv : Ty → Ty → Bool
  | .unpacked e (.range r), .unpacked e' (.range r') => r.width == r'.width && Ty.equiv e e'
  | .null, .chandle | .null, .event | .chandle, .null | .event, .null => true
  | a, b =>
    decide (a = b) ||
    -- (c): packed integral types of the same width, signedness and
    -- 2-/4-state-ness; enums are distinct types
    (!(a matches .enum ..) && !(b matches .enum ..) &&
      match a.intInfo?, b.intInfo? with
      | some i, some j => i.width == j.width && i.signed == j.signed && i.fs == j.fs
      | _, _ => false)

/-- Operands of a handle comparison (8.4, 11.4.5): class handles,
interface handles, chandles, and `null`.  Whether two class handles are
related by inheritance is checked by the elaborator. -/
def Ty.isHandle : Ty → Bool
  | .cls _ | .intf .. | .chandle | .null => true
  | _ => false

/-- Self-determined type of a binary operator application. -/
def binaryTy (op : BinOp) (l r : Ty) : Option Ty :=
  if op.isArith then
    if op.isBitwise && (l.isReal || r.isReal) then none else arithTy l r
  else if op.isCompare then
    if op == .wildEq || op == .wildNeq then
      if l.isIntegral && r.isIntegral then some (.bit1 (l.fs || r.fs)) else none
    else if op == .caseEq || op == .caseNeq then
      -- The value of `===`/`!==` is never x (11.4.5), but like every
      -- operator on 4-state operands the result is a 4-state value
      -- (11.3.4: "the result is the same as if all values were treated as
      -- 4-state values"; 11.8.1 and 11.8.2 only make it 1 bit unsigned).
      -- Typing it as `bit` would coerce an x computed from it later
      -- (e.g. `(a === b) / 1'b0`) to 0.
      -- Operands of any type except real/shortreal (Table 11-1).
      if l.isReal || r.isReal then none
      else if (l.isIntegral && r.isIntegral) || l.equiv r || (l.isHandle && r.isHandle) then
        some (.bit1 (l.fs || r.fs))
      else match l, r with
        | .string, t | t, .string => if t.isIntegral then some (.bit1 t.fs) else none
        | _, _ => none
    else if l.isNumeric && r.isNumeric then some (.bit1 (l.fs || r.fs))
    else match l, r with
      | .string, .string => some (.bit1 false)
      | .string, t | t, .string => if t.isIntegral then some (.bit1 false) else none
      | _, _ =>
        if l.equiv r || (l.isHandle && r.isHandle && (op == .eq || op == .neq)) then
          some (.bit1 false) else none
  else if op.isLogical then
    if l.isNumeric && r.isNumeric then some (.bit1 (l.fs || r.fs)) else none
  else -- shifts and power: width L(i), sign of i
    if op == .pow && (l.isReal || r.isReal) then
      if l.isNumeric && r.isNumeric then some (realJoin l r) else none
    else
      match l.intInfo?, r.intInfo? with
      | some li, some ri => some (.bv li.width li.signed (li.fs || ri.fs))
      | _, _ => none


def Ty.isEnumTy : Ty → Bool
  | .enum .. => true
  | _ => false

/-- Conditional operator `c ? t : e` (11.4.11): `max(L(t),L(e))` for
integral branches; otherwise both branches must have the same type.  Two
branches of the same enumerated type give that type (as common tools do,
so that `e = c ? A : B` assigns an enum variable, 6.19.3). -/
def condTy (t e : Ty) : Option Ty :=
  if t = e ∧ t.isEnumTy = true then some t
  else if t.isNumeric && e.isNumeric then arithTy t e
  else if t = e then some t
  else match t, e with
    | .string, x | x, .string => if x.isIntegral then some .string else none
    -- a class handle, chandle or virtual interface and `null` (11.4.11)
    | .cls a, .null | .null, .cls a => some (.cls a)
    | .chandle, .null | .null, .chandle => some .chandle
    | .intf i m, .null | .null, .intf i m => some (.intf i m)
    -- unpacked arrays of equivalent types (6.22.2)
    | .unpacked a d, x => if Ty.equiv (.unpacked a d) x then some (.unpacked a d) else none
    | _, _ => none

/-- The conditional operator with a condition of type `c` (11.4.11): a
condition with x or z bits combines the branches bit by bit, with x where
they differ, so a 4-state condition makes a 2-state integral result
4-state (of the same width and signedness; an enum result keeps its
type). -/
def condTyC (c t e : Ty) : Option Ty :=
  (condTy t e).map fun a =>
    if c.fs && a.isIntegral && !a.fs && !a.isEnumTy then .bv a.width a.signed true else a

/-- Concatenation (11.4.12): width is the sum of the operand widths,
unsigned; a concatenation with a `string` operand is a string (11.4.12.2). -/
def concatTy (ts : List Ty) : Option Ty :=
  if ts.any (· matches .string) then
    if ts.all (fun t => t matches .string || t.isIntegral) then some .string else none
  else
    if ts.all Ty.isIntegral then
      some (.bv (ts.foldr (fun t w => t.width + w) 0) false (ts.any Ty.fs))
    else none

/-- Replication `{n{...}}`: `n × (L(j)+...+L(k))` (Table 11-21). -/
def replTy (n : Nat) (ts : List Ty) : Option Ty :=
  match concatTy ts with
  | some .string => some .string
  | some t => some (.bv (n * t.width) false t.fs)
  | none => none

/-! ## Context propagation (11.8.2) -/

/-- Conversion of an operand to a propagated type: an operand whose
width and signedness already agree with the context keeps its own type
(the conversion is the identity); otherwise it takes the context type. -/
def Ty.coerce (ctx self : Ty) : Ty :=
  if ctx.ws? = self.ws? then self else ctx

/-- Type at which a context-determined operand is evaluated, given the
type `f` of the operator result (11.8.2): the result type, except that a
non-real operand of a real operator is evaluated self-determined and then
converted. -/
def ctxOperand (f self : Ty) : Ty :=
  if f.isReal && !self.isReal then self else Ty.coerce f self

/-- Common type of the operands of a relational/equality operator: the
operands affect each other as if context-determined with a result type
and size of the maximum of the two (11.8.2).  When one operand is not
numeric (e.g. `string`), the other is converted to its type. -/
def cmpCtx (l r : Ty) : Ty :=
  match arithTy l r with
  | some t => t
  | none => if l.isIntegral then r else l

/-- Type at which a constant pattern of type `pat` is evaluated when it is
matched against a value of type `t` (12.6): the common type of the two, as
for a label of a `case` statement (12.5). -/
def matchCtx (t pat : Ty) : Ty := ctxOperand (cmpCtx t pat) pat

/-- Type at which the right-hand side of an assignment is evaluated
(11.6, 11.8.3): an integral RHS is evaluated at the maximum of its width
and the width of the left-hand side, keeping its own signedness.  A real
or non-integral RHS is self-determined and then converted. -/
def assignCtx (lhs rhs : Ty) : Ty :=
  match lhs.intInfo?, rhs.intInfo? with
  | some li, some ri =>
    if li.width ≤ ri.width then rhs else .bv li.width ri.signed ri.fs
  | _, _ => rhs

/-- Context for the right operand of an operator assignment `l op= r`,
which behaves as `l = l op r` (11.4.1). -/
def opAssignCtx (op : AssignOp) (l r : Ty) : Ty :=
  match op.toBinOp? with
  | none => assignCtx l r
  | some b =>
    if b.isShiftPow then r
    else match arithTy l r with
      | some t => ctxOperand (assignCtx l t) r
      | none => r

/-! ## Printing types -/

def Rng.toString (r : Rng) : String := s!"[{r.msb}:{r.lsb}]"

def AtomKind.name : AtomKind → String
  | .byte => "byte" | .shortint => "shortint" | .int => "int"
  | .longint => "longint" | .integer => "integer" | .time => "time"

def RealKind.name : RealKind → String
  | .shortreal => "shortreal" | .real => "real" | .realtime => "realtime"

/-- The name of a scope id as printed: without the parameter values of a
specialization (`m#(N=8).blk` is printed `m.blk`; ids `unit:K` of units
are printed with their key). -/
def scopeName (d : String) : String := Id.run do
  if d.startsWith "unit:" then return d
  let mut out := ""
  let mut depth := 0
  let mut prev := ' '
  for c in d.toList do
    if depth > 0 then
      if c == '(' then depth := depth + 1
      else if c == ')' then depth := depth - 1
    else if c == '(' && prev == '#' then
      out := String.ofList out.toList.dropLast
      depth := 1
    else out := out.push c
    prev := c
  return out

mutual
def Ty.toString : Ty → String
  | .logic fs s ds =>
    let base := if fs then "logic" else "bit"
    let sgn := if s then " signed" else ""
    let dims := String.join (ds.map Rng.toString)
    if ds.isEmpty then base ++ sgn else s!"{base}{sgn} {dims}"
  | .atom k s =>
    if s == k.defaultSigned then k.name
    else k.name ++ (if s then " signed" else " unsigned")
  | .real k => k.name
  | .string => "string"
  | .event => "event"
  | .chandle => "chandle"
  | .void => "void"
  | .null => "null"
  | .enum (some n) _ _ => s!"enum {n}"
  | .enum none b is =>
    s!"enum {Ty.toString b} \{{String.intercalate ", " (is.map (·.1))}}"
  | .struct (some n) k _ _ _ =>
    (match k with | .struct => "struct " | _ => "union ") ++ n
  | .struct none k p s ms =>
    let kw := match k with | .struct => "struct" | .union => "union" | .taggedUnion => "union tagged"
    let pk := if p then " packed" else ""
    let sg := if p && s then " signed" else ""
    let mems := String.join (ms.toList.attach.map fun ⟨(n, t), _⟩ => s!"{Ty.toString t} {n}; ")
    s!"{kw}{pk}{sg} \{ {mems}}"
  | .packedArr e ds => s!"{Ty.toString e} {String.join (ds.map Rng.toString)}"
  | .unpacked e d => Ty.unpackedString e (UDim.dimString d)
  | .cls n => s!"class {n}"
  | .intf n none => s!"interface {n}"
  | .intf n (some m) => s!"interface {n}.{m}"
  | .scope d => s!"scope {scopeName d}"
termination_by t => (sizeOf t, 1)
decreasing_by
  all_goals first
    | decreasing_tactic
    | (apply Prod.Lex.left
       have := Members.sizeOf_lt_of_mem_toList ‹_›
       simp_all; omega)

/-- The base type of the unpacked array `t` of an unpacked array type with
the dimension strings `dims` so far (outermost first), and its unpacked
dimensions. -/
def Ty.unpackedString (t : Ty) (dims : String) : String :=
  match t with
  | .unpacked e d => Ty.unpackedString e (dims ++ UDim.dimString d)
  | t => s!"{Ty.toString t} unpacked{dims}"
termination_by (sizeOf t, 2)

def UDim.dimString : UDim → String
  | .range r => r.toString | .dynamic => "[]" | .queue => "[$]" | .assoc .void => "[*]"
  | .assoc k => s!"[{Ty.toString k}]"
termination_by d => (sizeOf d, 0)
end

instance : ToString Ty := ⟨Ty.toString⟩

/-- Like `toString`, but expands a named enum or structure type. -/
def Ty.describe : Ty → String
  | .enum _ b is =>
    s!"enum {b} \{{String.intercalate ", " (is.map fun (n, v) => s!"{n}={v}")}}"
  | .struct _ k p sg ms => Ty.toString (.struct none k p sg ms)
  | t => t.toString

end SV

namespace SV

/-! ## Selects and members (7.2, 7.4, 11.5.1, 11.8.1) -/

def Members.lookup (n : String) : Members → Option Ty
  | .nil => none
  | .cons m t r _ => if m = n then some t else r.lookup n

def Members.nth : Members → Nat → Option Ty
  | .nil, _ => none
  | .cons _ t _ _, 0 => some t
  | .cons _ _ r _, i + 1 => r.nth i

/-- Type of `e[i]` for `e : t`: the element type of an array; a bit of
an integral type.  Bit-select results are unsigned (11.8.1). -/
def Ty.selectTy? : Ty → Option Ty
  | .logic _ _ [] => none
  | .logic fs _ [_] => some (.logic fs false [])
  | .logic fs _ (_ :: ds) => some (.logic fs false ds)
  | .packedArr e [_] => some e
  | .packedArr e (_ :: ds) => some (.packedArr e ds)
  | .unpacked e _ => some e
  | .string => some (.atom .byte true)
  | t => t.intInfo?.map fun i => .logic i.fs false []

/-- Type of a part-select of width `w` (bounds `r` for unpacked arrays).
Part-select results are unsigned (11.8.1). -/
def Ty.sliceTy? (t : Ty) (w : Nat) (r : Rng) : Option Ty :=
  match t with
  | .logic _ _ [] => none
  | .logic fs _ (_ :: ds) => some (.logic fs false (⟨(w : Int) - 1, 0⟩ :: ds))
  | .packedArr e (_ :: ds) => some (.packedArr e (⟨(w : Int) - 1, 0⟩ :: ds))
  | .unpacked e (.range _) => some (.unpacked e (.range r))
  | .unpacked e d => some (.unpacked e d)
  | t => t.intInfo?.map fun i => .logic i.fs false [⟨(w : Int) - 1, 0⟩]

def Ty.memberTy? : Ty → String → Option Ty
  | .struct _ _ _ _ ms, n => ms.lookup n
  | _, _ => none

/-- Expected type of the `i`-th positional item of an assignment pattern
of type `t` (10.9). -/
def Ty.patternItemTy? (t : Ty) (i : Nat) : Option Ty :=
  match t with
  | .struct _ _ _ _ ms => ms.nth i
  | t => t.selectTy?

/-- Expected type of a keyed/default/replicated item (array element). -/
def Ty.patternElemTy? (t : Ty) : Option Ty :=
  match t with
  | .struct _ _ _ _ _ => none
  | t => t.selectTy?

/-! ## Annotations -/

/-- The annotation of a node in the typed tree.

* `self`: the self-determined type of the expression (11.6.1, 11.8.1);
* `final`: the type at which the expression is evaluated after the
  context-determined type and size have been propagated down (11.8.2).

For declared items both are the declared type. -/
structure Ann where
  self  : Ty
  final : Ty
  deriving DecidableEq, Repr, Inhabited

def Ann.same (t : Ty) : Ann := ⟨t, t⟩

/-- Types of the formal arguments of the function called by
`call _ scope name _`.  For method calls `o.m(...)` and constructors, the
scope is `Ty.memberScope` of the object type. -/
abbrev Formals := Option String → String → List Ty

/-- The scope in which the methods of an object of type `t` are looked
up (classes, interfaces, instances, and the built-in methods of strings,
arrays and enums). -/
def Ty.memberScope : Ty → Option String
  | .cls n => some ("class " ++ n)
  | .intf n _ => some ("interface " ++ n)
  | .scope d => some ("scope " ++ scopeName d)
  | .string => some "string"
  | .unpacked .. => some "array"
  | .enum .. => some "enum"
  | _ => none

/-! ## Propagation (11.8.2) -/

/-- Type at which the `i`-th item of an assignment pattern of type `t` is
evaluated: a keyed item handles its own context. -/
def patternCtx (t : Ty) (i : Nat) (e : Expr Ty) : Ty :=
  match e with
  | .keyMember .. | .keyDefault .. | .keyIndex .. | .repl .. => e.ann
  | e => assignCtx ((t.patternItemTy? i).getD e.ann) e.ann

/-- Common type of the left operand and the elements of an `inside`
set, which are compared pairwise using `==`/`==?` (11.4.13).  A value
range `[lo:hi]` is annotated with the common type of its bounds. -/
def insideCtx (x : Ty) (es : List (Expr Ty)) : Ty := es.foldl (fun c e => cmpCtx c e.ann) x

mutual
/-- `propagate fm f e`: annotate the self-typed expression `e` with final
types, where `f` is the type at which `e` itself is evaluated.  The type
is pushed down into context-determined operands; self-determined
operands are evaluated at their own type. -/
def propagate (fm : Formals) (f : Ty) : Expr Ty → Expr Ann
  | .lit a l => .lit ⟨a, f⟩ l
  | .ident a s n => .ident ⟨a, f⟩ s n
  | .select a b i => .select ⟨a, f⟩ (propagate fm b.ann b) (propagate fm i.ann i)
  | .range a b m l =>
    .range ⟨a, f⟩ (propagate fm b.ann b) (propagate fm m.ann m) (propagate fm l.ann l)
  | .indexed a b s u w =>
    .indexed ⟨a, f⟩ (propagate fm b.ann b) (propagate fm s.ann s) u (propagate fm w.ann w)
  | .member a b n => .member ⟨a, f⟩ (propagate fm b.ann b) n
  | .unary a op x =>
    if op.isArith then .unary ⟨a, f⟩ op (propagate fm (ctxOperand f x.ann) x)
    else .unary ⟨a, f⟩ op (propagate fm x.ann x)
  | .binary a op l r =>
    if op.isArith then
      .binary ⟨a, f⟩ op (propagate fm (ctxOperand f l.ann) l) (propagate fm (ctxOperand f r.ann) r)
    else if op.isCompare then
      let c := cmpCtx l.ann r.ann
      .binary ⟨a, f⟩ op (propagate fm (ctxOperand c l.ann) l) (propagate fm (ctxOperand c r.ann) r)
    else if op.isShiftPow then
      .binary ⟨a, f⟩ op (propagate fm (ctxOperand f l.ann) l) (propagate fm r.ann r)
    else
      .binary ⟨a, f⟩ op (propagate fm l.ann l) (propagate fm r.ann r)
  | .cond a c t e =>
    .cond ⟨a, f⟩ (propagate fm c.ann c) (propagate fm (ctxOperand f t.ann) t)
      (propagate fm (ctxOperand f e.ann) e)
  | .inside a x set =>
    let c := insideCtx x.ann set
    .inside ⟨a, f⟩ (propagate fm (ctxOperand c x.ann) x) (propInside fm c set)
  | .concat a es => .concat ⟨a, f⟩ (propSelfList fm es)
  | .repl a n es => .repl ⟨a, f⟩ (propagate fm n.ann n) (propSelfList fm es)
  | .call a s n es => .call ⟨a, f⟩ s n (propArgs fm (fm s n) es)
  | .sysCall a n es => .sysCall ⟨a, f⟩ n (propSelfList fm es)
  | .castSimple a t x => .castSimple ⟨a, f⟩ t (propagate fm (assignCtx a x.ann) x)
  | .castPrimary a t x =>
    .castPrimary ⟨a, f⟩ (propagate fm t.ann t) (propagate fm (assignCtx a x.ann) x)
  | .castSign a s x => .castSign ⟨a, f⟩ s (propagate fm x.ann x)
  | .castConst a x => .castConst ⟨a, f⟩ (propagate fm x.ann x)
  | .newCopy a x => .newCopy ⟨a, f⟩ (propagate fm x.ann x)
  | .pattern a items => .pattern ⟨a, f⟩ (propPattern fm a 0 items)
  -- the annotation of a key is the type of the member/element it sets
  | .keyMember a n x => .keyMember ⟨a, f⟩ n (propagate fm (assignCtx a x.ann) x)
  | .keyDefault a x => .keyDefault ⟨a, f⟩ (propagate fm (assignCtx a x.ann) x)
  | .keyIndex a k x =>
    .keyIndex ⟨a, f⟩ (propagate fm k.ann k) (propagate fm (assignCtx a x.ann) x)
  | .incDec a op x => .incDec ⟨a, f⟩ op (propagate fm x.ann x)
  | .assign a op l r =>
    .assign ⟨a, f⟩ op (propagate fm l.ann l) (propagate fm (opAssignCtx op l.ann r.ann) r)
  -- a value range `[lo:hi]` of an `inside` set: both bounds take the context
  | .rangeItem a lo hi =>
    .rangeItem ⟨a, f⟩ (propagate fm (ctxOperand f lo.ann) lo) (propagate fm (ctxOperand f hi.ann) hi)
  | .dollar a => .dollar ⟨a, f⟩
  | .typeArg a t => .typeArg ⟨a, f⟩ t
  | .empty a => .empty ⟨a, f⟩
  -- methods and constructors: arguments as for function calls (13.5)
  | .methodCall a o n es =>
    .methodCall ⟨a, f⟩ (propagate fm o.ann o) n (propArgs fm (fm o.ann.memberScope n) es)
  | .newObj a c es => .newObj ⟨a, f⟩ c (propArgs fm (fm a.memberScope "new") es)
  -- `new[n](init)`: the initializer is assigned to the array (7.5.1)
  | .newArray a n i => .newArray ⟨a, f⟩ (propagate fm n.ann n) (propArgs fm [a] i)
  -- unpacked array concatenation: an item is evaluated as in an assignment
  -- to an element; an array item at its own type (10.10)
  | .uconcat a es => .uconcat ⟨a, f⟩ (propPattern fm a 0 es)
  -- streaming concatenation: the slice size and the items are
  -- self-determined (11.4.14)
  | .stream a l s es => .stream ⟨a, f⟩ l (propagate fm s.ann s) (propSelfList fm es)
  -- tagged union expression: the value is assigned to the member (11.9)
  | .tagged a m x => .tagged ⟨a, f⟩ m (propagate fm (assignCtx ((a.memberTy? m).getD x.ann) x.ann) x)
  -- array method with a `with` clause: the array and the `with`
  -- expression are self-determined (7.12)
  | .withCall a o n i w => .withCall ⟨a, f⟩ (propagate fm o.ann o) n i (propagate fm w.ann w)
  -- pattern matching: the expression and the operands of `&&&` are
  -- self-determined; a constant pattern takes the common type (12.6)
  | .patVar a n => .patVar ⟨a, f⟩ n
  | .patWild a => .patWild ⟨a, f⟩
  | .matchPat a e p => .matchPat ⟨a, f⟩ (propagate fm e.ann e) (propagate fm (matchCtx e.ann p.ann) p)
  | .guarded a l r => .guarded ⟨a, f⟩ (propagate fm l.ann l) (propagate fm r.ann r)

/-- Self-determined list elements (concatenation operands, system
function arguments). -/
def propSelfList (fm : Formals) : List (Expr Ty) → List (Expr Ann)
  | [] => []
  | e :: es => propagate fm e.ann e :: propSelfList fm es

/-- Function arguments: each actual is evaluated as in an assignment to
its formal (13.5). -/
def propArgs (fm : Formals) : List Ty → List (Expr Ty) → List (Expr Ann)
  | _, [] => []
  | t :: ts, e :: es => propagate fm (assignCtx t e.ann) e :: propArgs fm ts es
  | [], e :: es => propagate fm e.ann e :: propArgs fm [] es

/-- Elements of an `inside` set, all evaluated at the common type `c`. -/
def propInside (fm : Formals) (c : Ty) : List (Expr Ty) → List (Expr Ann)
  | [] => []
  | e :: es => propagate fm (ctxOperand c e.ann) e :: propInside fm c es

/-- Items of an assignment pattern of type `t`; each item is evaluated
as in an assignment to the corresponding member or element (10.9). -/
def propPattern (fm : Formals) (t : Ty) (i : Nat) : List (Expr Ty) → List (Expr Ann)
  | [] => []
  | e :: es => propagate fm (patternCtx t i e) e :: propPattern fm t (i + 1) es
end

/-- Annotate a self-determined expression (e.g. an `if` condition). -/
def propagateSelf (fm : Formals) (e : Expr Ty) : Expr Ann := propagate fm e.ann e

end SV
