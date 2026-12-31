/-
  Abstract syntax for a subset of IEEE 1800-2023 SystemVerilog.

  The tree follows the productions of Annex A (formal syntax).  Every
  syntax tree is parameterized by an annotation type `α` that is attached
  to each expression node and to each declarator:

  * the parser produces `SourceText Pos`: a parse tree whose annotations
    are source positions;
  * elaboration produces `SourceText Ann` (see `elaboration/Typecheck.lean`),
    i.e., the *same* tree with a type annotation on every expression and
    declared item.

  Nodes that need a position after elaboration (assertions, instances,
  design units) carry an explicit `pos` field.

  Section references (e.g. "A.8.3") refer to IEEE 1800-2023.
-/

import lexer.Token

namespace SV

/-! ## Operators (A.8.6) -/

/-- `unary_operator` (A.8.6). -/
inductive UnOp where
  | plus | minus | lnot | bnot
  | redAnd | redNand | redOr | redNor | redXor | redXnor
  deriving DecidableEq, Repr, Inhabited

/-- `binary_operator` (A.8.6). -/
inductive BinOp where
  | add | sub | mul | div | mod | pow
  | eq | neq | caseEq | caseNeq | wildEq | wildNeq
  | land | lor | implies | equiv
  | lt | le | gt | ge
  | band | bor | bxor | bxnor
  | shl | shr | ashl | ashr
  deriving DecidableEq, Repr, Inhabited

/-- `inc_or_dec_expression` (A.8.3): operator and placement. -/
inductive IncDec where
  | preInc | preDec | postInc | postDec
  deriving DecidableEq, Repr, Inhabited

/-- `assignment_operator` (A.6.2). -/
inductive AssignOp where
  | eq | add | sub | mul | div | mod | band | bor | bxor
  | shl | shr | ashl | ashr
  deriving DecidableEq, Repr, Inhabited

/-! ## Literals (A.8.4) -/

/-- `primary_literal` (A.8.4). -/
inductive Literal where
  | int (l : IntLit)
  | real (text : String)
  | time (text : String)
  /-- `unbased_unsized_literal`: `'0`, `'1`, `'x`, `'z` -/
  | unbased (c : Char)
  | str (s : String)
  | null
  deriving DecidableEq, Repr, Inhabited

/-! ## Types appearing inside expressions -/

/-- `signing` (A.2.2.1). -/
inductive Signing where
  | signed | unsigned
  deriving DecidableEq, Repr, Inhabited

/-- `integer_vector_type` (A.2.2.1).  `reg` and `logic` denote the same
type (6.11.2) but are kept apart in the parse tree. -/
inductive VecKind where
  | bit | logic | reg
  deriving DecidableEq, Repr, Inhabited

/-- `integer_atom_type` (A.2.2.1), Table 6-8. -/
inductive AtomKind where
  | byte | shortint | int | longint | integer | time
  deriving DecidableEq, Repr, Inhabited

/-- `non_integer_type` (A.2.2.1). -/
inductive RealKind where
  | shortreal | real | realtime
  deriving DecidableEq, Repr, Inhabited

/-- `simple_type` (A.2.2.1), used as a `casting_type` (6.24.1). -/
inductive SimpleType where
  | vec (k : VecKind)
  | atom (k : AtomKind)
  | real (k : RealKind)
  | string
  deriving DecidableEq, Repr, Inhabited

/-! ## Expressions (A.8) -/

/-- Expressions (`expression`, `primary`, A.8.3/A.8.4).

Hierarchical names and selects are represented by nesting `member` and
`select` nodes over an `ident`, following `select` (A.8.4).  Some
constructors are only meaningful in particular positions:
`rangeItem`/`dollar` inside `inside` (A.6.7 `value_range`), and the
`key*` items inside an assignment pattern (A.6.7.1). -/
inductive Expr (α : Type) where
  | lit (a : α) (l : Literal)
  /-- `[package_scope] identifier` -/
  | ident (a : α) (scope : Option String) (name : String)
  /-- bit-select / element select `e[i]` -/
  | select (a : α) (base : Expr α) (index : Expr α)
  /-- part-select `e[m:l]` -/
  | range (a : α) (base : Expr α) (msb lsb : Expr α)
  /-- indexed part-select `e[s+:w]` (`up = true`) or `e[s-:w]` -/
  | indexed (a : α) (base : Expr α) (start : Expr α) (up : Bool) (width : Expr α)
  /-- member select `e.f` -/
  | member (a : α) (base : Expr α) (field : String)
  | unary (a : α) (op : UnOp) (e : Expr α)
  | binary (a : α) (op : BinOp) (l r : Expr α)
  /-- `conditional_expression` `c ? t : e` -/
  | cond (a : α) (c t e : Expr α)
  /-- `inside_expression` (11.4.13) -/
  | inside (a : α) (e : Expr α) (set : List (Expr α))
  /-- `concatenation` (11.4.12) -/
  | concat (a : α) (es : List (Expr α))
  /-- `multiple_concatenation` `{n{...}}` (11.4.12.1) -/
  | repl (a : α) (n : Expr α) (es : List (Expr α))
  /-- `tf_call`: function call with positional arguments.  With the scope
  `#`, the class scope `C #(args) ::` of a member
  `member (call _ (some "#") C args) m` or a method call (8.25.1): a type
  parameter value is a `typeArg` or a type name (with a signing as a
  `castSign` of it, and packed dimensions as part-selects of it; a virtual
  interface `I.mp` as `$virtual(I.mp)`), a named parameter value
  `.n(v)` a `keyMember`; the scope `#::T` stands for the class scope
  `C #(args)::T::` (a class type `T` of the specialization) -/
  | call (a : α) (scope : Option String) (name : String) (args : List (Expr α))
  /-- `system_tf_call` -/
  | sysCall (a : α) (name : String) (args : List (Expr α))
  /-- `cast` with a `simple_type` keyword: `int'(e)` -/
  | castSimple (a : α) (t : SimpleType) (e : Expr α)
  /-- `cast` with `constant_primary` or type identifier: `17'(e)`,
  `W'(e)`, `my_t'(e)`.  Disambiguated by the type checker. -/
  | castPrimary (a : α) (t : Expr α) (e : Expr α)
  /-- `signed'(e)` / `unsigned'(e)` -/
  | castSign (a : α) (s : Signing) (e : Expr α)
  /-- `const'(e)` -/
  | castConst (a : α) (e : Expr α)
  /-- `assignment_pattern` `'{ ... }` (10.9) -/
  | pattern (a : α) (items : List (Expr α))
  /-- `member: e` key in an assignment pattern -/
  | keyMember (a : α) (name : String) (e : Expr α)
  /-- `default: e` key in an assignment pattern -/
  | keyDefault (a : α) (e : Expr α)
  /-- `k: e` index key in an array assignment pattern -/
  | keyIndex (a : α) (k : Expr α) (e : Expr α)
  /-- `inc_or_dec_expression` -/
  | incDec (a : α) (op : IncDec) (e : Expr α)
  /-- `( operator_assignment )` -/
  | assign (a : α) (op : AssignOp) (lhs rhs : Expr α)
  /-- `[lo : hi]` in a `value_range` (A.6.7) -/
  | rangeItem (a : α) (lo hi : Expr α)
  /-- `$` (unbounded range bound) -/
  | dollar (a : α)
  /-- `simple_type` used as an argument, as in `$bits(int)` -/
  | typeArg (a : α) (t : SimpleType)
  /-- method call `e.name(args)` (8.3, 7.12, 6.16, 6.19.5), including
  calls of subroutines through hierarchical names (23.6) -/
  | methodCall (a : α) (obj : Expr α) (name : String) (args : List (Expr α))
  /-- class constructor call `new(args)` or `C::new(args)` (8.7, 8.8) -/
  | newObj (a : α) (cls : Option String) (args : List (Expr α))
  /-- dynamic array constructor `new[size]` or `new[size](init)` (7.5.1);
  `init` has at most one element -/
  | newArray (a : α) (size : Expr α) (init : List (Expr α))
  /-- an omitted argument in a `list_of_arguments`, as in `f(a, , c)`
  (A.6.9, 13.5.3), or an omitted delay value -/
  | empty (a : α)
  /-- unpacked array concatenation `{a, b}` or `{}` (10.10): a braced list
  in an assignment-like context with an unpacked array target; produced by
  elaboration (the parser produces `concat`) -/
  | uconcat (a : α) (es : List (Expr α))
  /-- streaming concatenation `{<< slice {es}}` (`left = true`) or
  `{>> slice {es}}` (11.4.14); `slice` is `empty` if absent, a `typeArg` or
  type name for a type, or a constant expression.  An item `e with [r]`
  (11.4.14.4) is the select or part-select `e[r]` -/
  | stream (a : α) (left : Bool) (slice : Expr α) (es : List (Expr α))
  /-- tagged union expression `tagged m e` (11.9); `e` is `empty` for a
  `void` member -/
  | tagged (a : α) (member : String) (e : Expr α)
  /-- array manipulation method call with a `with` clause,
  `obj.name(iter) with (w)` (7.12): `w` is evaluated for each element,
  with the iterator `iter` (default `item`) naming the element -/
  | withCall (a : α) (obj : Expr α) (name : String) (iter : String) (w : Expr α)
  /-- pattern identifier `.v` (12.6) -/
  | patVar (a : α) (name : String)
  /-- wildcard pattern `.*` (12.6) -/
  | patWild (a : α)
  /-- `e matches pattern` (12.6); in a pattern-matching case item the
  expression is `empty`.  A pattern is a `patVar`, `patWild`, constant
  expression, `tagged m p` (with `p` empty for a void member), or an
  assignment pattern of patterns (`keyMember m p` for `m : p`); the type
  checker turns a constant nested in a pattern into `matchPat empty c` -/
  | matchPat (a : α) (e : Expr α) (pat : Expr α)
  /-- `l &&& r` of a conditional predicate (12.6) -/
  | guarded (a : α) (l r : Expr α)
  /-- shallow copy `new e` of a class object (8.12) -/
  | newCopy (a : α) (e : Expr α)
  deriving Inhabited

/-! ## Data types and declarations (A.2) -/

/-- Kind of `struct_union` (A.2.2.1). -/
inductive StructKind where
  | struct | union | taggedUnion
  deriving DecidableEq, Repr, Inhabited

mutual
/-- Range of a packed or unpacked dimension (A.2.5). -/
inductive Dim (α : Type) where
  /-- `[msb : lsb]` -/
  | range (msb lsb : Expr α)
  /-- `[size]` (unpacked only, C-style) -/
  | size (n : Expr α)
  /-- `[]` -/
  | unsized
  /-- `[$]` or `[$:n]` -/
  | queue (bound : Option (Expr α))
  /-- `[*]` or `[data_type]` with a simple type or a type name -/
  | assoc (key : Option (Expr α))
  /-- `[data_type]` with another data type, such as `int unsigned` -/
  | assocType (key : DataType α)

/-- `data_type` / `data_type_or_implicit` (A.2.2.1). -/
inductive DataType (α : Type) where
  | vec (k : VecKind) (s : Option Signing) (dims : List (Dim α))
  | atom (k : AtomKind) (s : Option Signing)
  | real (k : RealKind)
  | string
  | event
  | chandle
  | void
  /-- `implicit_data_type`: `[signing] {packed_dimension}` -/
  | implicit (s : Option Signing) (dims : List (Dim α))
  | enum (base : Option (DataType α)) (items : List (EnumItem α)) (dims : List (Dim α))
  | struct (kind : StructKind) (packed : Bool) (s : Option Signing)
      (members : List (StructMember α)) (dims : List (Dim α))
  /-- `[package_scope | class_scope] type_identifier
  [parameter_value_assignment] {packed_dimension}`; the parameter values
  are those of a class specialization `C#(...)` (8.25) -/
  | named (scope : Option String) (name : String) (params : List (ParamConn α))
      (dims : List (Dim α))
  /-- `type_reference`: `type(expression)` -/
  | typeOf (e : Expr α)
  /-- `virtual [interface] I [#(...)] [.modport]` (25.9): the parameter
  values are part of the type -/
  | virtualIntf (intf : String) (params : List (ParamConn α)) (modport : Option String)

/-- `enum_name_declaration` (A.2.2.1). -/
inductive EnumItem (α : Type) where
  | mk (name : String) (value : Option (Expr α))

/-- `struct_union_member` (A.2.2.1) with one declarator. -/
inductive StructMember (α : Type) where
  | mk (ty : DataType α) (name : String) (udims : List (Dim α))

/-- Parameter value assignment `#( ... )` (A.4.1.1). -/
inductive ParamConn (α : Type) where
  | ordered (e : Expr α)
  | orderedType (t : DataType α)
  | named (name : String) (e : Option (Expr α))
  | namedType (name : String) (t : DataType α)
end

instance : Inhabited (ParamConn α) := ⟨.named "" none⟩

instance : Inhabited (DataType α) := ⟨.void⟩

instance : Inhabited (Dim α) := ⟨.unsized⟩

/-- A declared item: `variable_decl_assignment`, `net_decl_assignment`,
`param_assignment`, port identifier (A.2.3, A.2.4).  `ann` is the
annotation (the resolved type, after type checking). -/
structure Declarator (α : Type) where
  name  : String
  udims : List (Dim α)
  init  : Option (Expr α)
  ann   : α
  deriving Inhabited

/-- `net_type` (A.2.2.1); also a user-defined nettype `[scope::]name`
(6.6.7, a `nettype_identifier` in a net declaration or a `net_port_type`)
and `interconnect` (6.6.8). -/
inductive NetType where
  | supply0 | supply1 | tri | triand | trior | trireg | tri0 | tri1
  | uwire | wire | wand | wor
  | user (scope : Option String) (name : String)
  | interconnect
  deriving DecidableEq, Repr, Inhabited

/-- A strength level of `strength0` / `strength1` (A.2.2.2), `highz0`,
`highz1`. -/
inductive StrengthLevel where
  | supply | strong | pull | weak | highz
  deriving DecidableEq, Repr, Inhabited

def StrengthLevel.text : StrengthLevel → String
  | .supply => "supply" | .strong => "strong" | .pull => "pull" | .weak => "weak"
  | .highz => "highz"

/-- `drive_strength` (`s0` for a value 0, `s1` for a value 1) and
`charge_strength` (A.2.2.2, 6.3.2, 10.3.4); the default is
`(strong0, strong1)` and no charge strength. -/
structure Strength where
  s0 : StrengthLevel := .strong
  s1 : StrengthLevel := .strong
  charge : Option String := none
  deriving DecidableEq, Repr, Inhabited

def Strength.isDefault (s : Strength) : Bool :=
  s.s0 == .strong && s.s1 == .strong && s.charge.isNone

def Strength.text (s : Strength) : String :=
  match s.charge with
  | some c => s!"({c})"
  | none => s!"({s.s0.text}0, {s.s1.text}1)"

/-- `lifetime` (A.2.1.3). -/
inductive Lifetime where
  | static | automatic
  deriving DecidableEq, Repr, Inhabited

/-- `port_direction` (A.1.3). -/
inductive Dir where
  | input | output | inout | ref
  deriving DecidableEq, Repr, Inhabited

/-- A clockvar of a clocking block (14.3): direction (`input`, `output`
or `inout`), name, the expression `= e` it stands for, and the delay
values of its skews. -/
structure ClockingSig (α : Type) where
  pos   : Pos
  dir   : Dir
  name  : String
  e     : Option (Expr α)
  skews : List (Expr α)
  deriving Inhabited

/-- `let_port_item` (A.2.12): `dt = none` for an untyped formal. -/
structure LetPort (α : Type) where
  dt   : Option (DataType α)
  name : String
  dflt : Option (Expr Pos)
  deriving Inhabited

/-- Declarations: `data_declaration`, `net_declaration`,
`parameter_declaration`, `local_parameter_declaration`,
`type_declaration`, `package_import_declaration`,
`genvar_declaration` (A.2.1), `let_declaration` (A.2.12). -/
inductive Decl (α : Type) where
  | var (const : Bool) (lifetime : Option Lifetime) (dt : DataType α)
      (items : List (Declarator α))
  /-- `delay` lists the values of the `delay3` (rise, fall, turn-off; at
  most three, 28.16); `[]` when there is no delay -/
  | net (nt : NetType) (strength : Strength) (dt : DataType α) (delay : List (Expr α))
      (items : List (Declarator α))
  | param (isLocal : Bool) (dt : DataType α) (items : List (Declarator α))
  | typeParam (isLocal : Bool) (name : String) (dflt : Option (DataType α)) (ann : α)
  | typedef (dt : DataType α) (name : String) (udims : List (Dim α)) (ann : α)
  | import (pkg : String) (item : Option String)
  | genvar (names : List String)
  /-- forward type declaration `typedef [class] name;` (6.18, 8.27) -/
  | forwardType (name : String) (ann : α)
  /-- `nettype data_type name [with [scope::]f];` (6.6.7); the alias form
  `nettype [scope::]other name;` has the data type `named scope other` -/
  | nettype (dt : DataType α) (name : String) (resolve : Option (Option String × String))
      (ann : α)
  /-- `let` declaration (11.12): a template expression, expanded at each
  use; the body and the default values are kept unelaborated -/
  | letDecl (pos : Pos) (name : String) (ports : List (LetPort α)) (body : Expr Pos)
  deriving Inhabited

/-! ## Statements (A.6) -/

/-- `edge_identifier` (A.7.4). -/
inductive Edge where
  | posedge | negedge | edge
  deriving DecidableEq, Repr, Inhabited

/-- One `event_expression` alternative (A.6.5). -/
structure EventExpr (α : Type) where
  edge : Option Edge
  e    : Expr α
  iff  : Option (Expr α)
  deriving Inhabited

/-- `delay_or_event_control` / `procedural_timing_control` (A.6.5). -/
inductive Timing (α : Type) where
  | delay (e : Expr α)
  | event (evs : List (EventExpr α))
  /-- `@*` or `@(*)` -/
  | star
  /-- `repeat (n) event_control` (intra-assignment only, 9.4.5) -/
  | repeat_ (n : Expr α) (ev : Timing α)
  deriving Inhabited

/-- Kind of a `procedural_continuous_assignment` (A.6.2, 10.6). -/
inductive ProcAssignKind where
  | assign | deassign | force | release
  deriving DecidableEq, Repr, Inhabited

/-- `unique_priority` (A.6.6). -/
inductive Qualifier where
  | unique | unique0 | priority
  deriving DecidableEq, Repr, Inhabited

/-- `case_keyword` (A.6.7). -/
inductive CaseKind where
  | case | casez | casex
  deriving DecidableEq, Repr, Inhabited

/-- `always_keyword` (A.6.2). -/
inductive AlwaysKind where
  | always | always_comb | always_latch | always_ff
  deriving DecidableEq, Repr, Inhabited

/-- `join_keyword` (A.6.3). -/
inductive JoinKind where
  | join | join_any | join_none
  deriving DecidableEq, Repr, Inhabited

/-- Kind of assertion (16.3, 16.14): `cover sequence` is `coverSeq`. -/
inductive AssertKind where
  | assert | assume | cover | coverSeq | restrict
  /-- `expect` statement (16.17) -/
  | expect
  deriving DecidableEq, Repr, Inhabited

/-- When an immediate assertion reports (16.3, 16.4): a simple immediate
assertion at once, `#0` in the Observed region, `final` in the
Postponed region. -/
inductive Deferral where
  | immediate | observed | final
  deriving DecidableEq, Repr, Inhabited

def Deferral.isDeferred : Deferral → Bool
  | .immediate => false
  | _ => true

/-! ## Sequences and properties (16.6–16.13, A.2.10) -/

/-- A cycle delay or repetition range (A.2.10): `lo` alone
(`hi = none`), `lo:$` (`hi = some none`) or `lo:hi`. -/
structure SRange (α : Type) where
  lo : Expr α
  hi : Option (Option (Expr α))
  deriving Inhabited

/-- Repetition operators (16.9.2). -/
inductive RepKind where
  /-- consecutive repetition `[*n]` -/
  | consecutive
  /-- goto repetition `[->n]` -/
  | goto
  /-- nonconsecutive repetition `[=n]` -/
  | nonconsecutive
  deriving DecidableEq, Repr, Inhabited

/-- Sequence and property expressions (`sequence_expr`, `property_expr`,
A.2.10).  The two grammars overlap (a sequence is a property, and `and`/`or`
apply to both), so they share one tree; elaboration classifies each node
(16.12). -/
inductive Sva (α : Type) where
  /-- `expression_or_dist`: a Boolean expression (16.6) -/
  | bool (e : Expr α)
  /-- instance of a named sequence or property whose actual arguments are
  not all expressions (16.8, 16.12.1); removed by elaboration -/
  | inst (pos : Pos) (name : String) (args : List (Sva α))
  /-- cycle delay `[l] ##r rhs` (16.7) -/
  | delay (lhs : Option (Sva α)) (r : SRange α) (rhs : Sva α)
  /-- repetition `s [*r]`, `s [->r]`, `s [=r]` (16.9.2) -/
  | rep (k : RepKind) (s : Sva α) (r : SRange α)
  /-- `and` (16.9.5, 16.12.5) -/
  | and_ (l r : Sva α)
  /-- `or` (16.9.7, 16.12.4) -/
  | or_ (l r : Sva α)
  | intersect (l r : Sva α)
  | within (l r : Sva α)
  /-- `e throughout s` (16.9.9) -/
  | throughout (c : Sva α) (s : Sva α)
  | firstMatch (s : Sva α)
  /-- clocking event `@(ev) s` (16.13) -/
  | clocked (ev : Timing α) (s : Sva α)
  | strong (s : Sva α)
  | weak (s : Sva α)
  | not_ (p : Sva α)
  /-- `|->` (`overlap = true`) and `|=>` (16.12.7) -/
  | implication (overlap : Bool) (l r : Sva α)
  /-- `#-#` (`overlap = true`) and `#=#` (16.12.9) -/
  | followedBy (overlap : Bool) (l r : Sva α)
  | implies (l r : Sva α)
  | iff (l r : Sva α)
  | ifElse (c : Expr α) (t : Sva α) (e : Option (Sva α))
  /-- `[s_]nexttime [n] p` (16.12.10) -/
  | nexttime (strong : Bool) (n : Option (Expr α)) (p : Sva α)
  /-- `[s_]always [r] p` (16.12.11) -/
  | always (strong : Bool) (r : Option (SRange α)) (p : Sva α)
  /-- `[s_]eventually [r] p` (16.12.13) -/
  | eventually (strong : Bool) (r : Option (SRange α)) (p : Sva α)
  /-- `until`, `s_until`, `until_with`, `s_until_with` (16.12.12) -/
  | until (strong : Bool) (overlap : Bool) (l r : Sva α)
  /-- `[sync_]accept_on` (`accept = true`) / `[sync_]reject_on` (16.12.14) -/
  | abort (accept : Bool) (sync : Bool) (c : Expr α) (p : Sva α)
  /-- `( s, item, ... )`: sequence match items (16.10, 16.11), each an
  operator assignment, an increment or decrement, or a subroutine call -/
  | matchItems (s : Sva α) (items : List (Expr α))
  /-- the local variables (`assertion_variable_declaration`, 16.10) of a
  named sequence or property, around its body; elaboration keeps them at
  each instance -/
  | locals (ds : List (Decl α)) (s : Sva α)
  deriving Inhabited

/-- Kind of a formal argument of a sequence or property (16.8). -/
inductive SvaPortKind (α : Type) where
  | untyped
  | sequence
  | property
  | data (dt : DataType α)
  deriving Inhabited

/-- `sequence_port_item` / `property_port_item` (A.2.10). -/
structure SvaPort (α : Type) where
  kind : SvaPortKind α
  name : String
  dflt : Option (Sva α)
  /-- the type of the formal in the body of the declaration (`none` in a
  parse tree, and if the body is elaborated per instance only) -/
  ann  : Option α := none
  /-- `local input` (or `local` without a direction) with a data type:
  the formal is a local variable initialized with the actual (16.8.2,
  16.10) -/
  localIn : Bool := false
  deriving Inhabited

/-- `sequence_declaration` / `property_declaration` (16.8, 16.12). -/
structure SvaDecl (α : Type) where
  pos        : Pos
  isProperty : Bool
  name       : String
  ports      : List (SvaPort α)
  disableIff : Option (Expr α)
  body       : Sva α
  deriving Inhabited

/-- `tf_port_item` (A.2.7). -/
structure TfPort (α : Type) where
  dir : Dir
  dt  : DataType α
  d   : Declarator α
  /-- `const ref` (13.5.2) -/
  isConst : Bool := false
  deriving Inhabited

mutual
/-- `statement_or_null` / `statement_item` (A.6.4). -/
inductive Stmt (α : Type) where
  | null
  /-- `blocking_assignment` / `operator_assignment` -/
  | blocking (lhs : Expr α) (op : AssignOp) (ctl : Option (Timing α)) (rhs : Expr α)
  /-- `nonblocking_assignment` -/
  | nonblocking (lhs : Expr α) (ctl : Option (Timing α)) (rhs : Expr α)
  /-- inc/dec expression or subroutine call used as a statement;
  `voidCast` is `void'(f(...))` -/
  | expr (e : Expr α) (voidCast : Bool)
  | ifStmt (q : Option Qualifier) (c : Expr α) (t : Stmt α) (e : Option (Stmt α))
  | caseStmt (q : Option Qualifier) (k : CaseKind) (inside : Bool) (e : Expr α)
      (items : List (CaseItem α))
  /-- `seq_block` (`par = none`) or `par_block` -/
  | block (name : Option String) (par : Option JoinKind) (decls : List (Decl α))
      (body : List (Stmt α))
  | forLoop (init : List (ForInit α)) (c : Option (Expr α)) (step : List (Expr α))
      (body : Stmt α)
  | whileLoop (c : Expr α) (body : Stmt α)
  | doWhile (body : Stmt α) (c : Expr α)
  | repeatLoop (n : Expr α) (body : Stmt α)
  | forever (body : Stmt α)
  /-- `procedural_timing_control_statement` -/
  | timed (ctl : Timing α) (body : Stmt α)
  | wait (c : Expr α) (body : Stmt α)
  | ret (pos : Pos) (e : Option (Expr α))
  | brk
  | cont
  | disable (name : String)
  /-- `wait fork;` (9.6.1) and `disable fork;` (9.6.3) -/
  | waitFork
  | disableFork
  /-- `-> event` -/
  | trigger (e : Expr α)
  /-- nonblocking event trigger `->> [delay_or_event_control] event`
  (15.5.1) -/
  | ntrigger (ctl : Option (Timing α)) (e : Expr α)
  /-- immediate assertion (simple, or deferred: `assert #0`/`assert
  final`, 16.4) with optional action block -/
  | assertion (pos : Pos) (k : AssertKind) (deferred : Deferral) (c : Expr α)
      (pass : Option (Stmt α)) (fail : Option (Stmt α))
  /-- concurrent assertion in procedural code (16.14.6) -/
  | concurrent (c : ConcAssert α)
  /-- `foreach (a[i, j]) s` (12.7.3); `none` for a skipped dimension -/
  | foreach (arr : Expr α) (vars : List (Option String)) (body : Stmt α)
  /-- `procedural_continuous_assignment` (10.6): `assign`/`force` with a
  right-hand side, `deassign`/`release` without -/
  | procAssign (k : ProcAssignKind) (lhs : Expr α) (rhs : Option (Expr α))
  /-- `randcase` (18.16): each item has one label, its weight -/
  | randcase (items : List (CaseItem α))
  /-- `randsequence ( [top] ) productions endsequence` (18.17) -/
  | randsequence (top : Option String) (prods : List (RsProduction α))

/-- `case_item` (A.6.7); `labels = []` is `default`. -/
inductive CaseItem (α : Type) where
  | mk (labels : List (Expr α)) (body : Stmt α)

/-- `rs_production` (A.6.12): result type (`void` if none), name, ports
and alternative rules. -/
inductive RsProduction (α : Type) where
  | mk (pos : Pos) (ret : DataType α) (name : String) (ports : List (TfPort α))
      (rules : List (RsRule α))

/-- `rs_rule` (A.6.12): a production list with an optional weight and
the code block of the weight; or `rand join [(e)]` of production items
(18.17.5). -/
inductive RsRule (α : Type) where
  | mk (prods : List (RsProd α)) (weight : Option (Expr α)) (code : Option (Stmt α))
  | randJoin (bias : Option (Expr α)) (items : List (RsProd α))

/-- `rs_prod` (A.6.12); a production item `name(args)`, a code block
(a `block` statement), `if`, `repeat`, `case` (labels `[]` is `default`). -/
inductive RsProd (α : Type) where
  | item (pos : Pos) (name : String) (args : List (Expr α))
  | code (s : Stmt α)
  | ifElse (c : Expr α) (t : RsProd α) (e : Option (RsProd α))
  | rep (n : Expr α) (p : RsProd α)
  | case (e : Expr α) (items : List (List (Expr α) × RsProd α))

/-- `for_initialization` (A.6.8). -/
inductive ForInit (α : Type) where
  /-- `for_variable_declaration` -/
  | decl (dt : DataType α) (d : Declarator α)
  /-- `variable_assignment` -/
  | assign (lhs rhs : Expr α)

/-- `concurrent_assertion_statement` (16.14, A.2.10) with its
`property_spec`: optional clocking event and `disable iff`. -/
inductive ConcAssert (α : Type) where
  | mk (pos : Pos) (k : AssertKind) (label : Option String) (clock : Option (Timing α))
      (disableIff : Option (Expr α)) (prop : Sva α) (pass fail : Option (Stmt α))
end

instance : Inhabited (Stmt α) := ⟨.null⟩

/-! ## Subroutines (A.2.6, A.2.7) -/

/-- `function_declaration` (`isTask = false`, `ret` is the return type)
or `task_declaration` (A.2.6, A.2.7). -/
structure Subroutine (α : Type) where
  isTask   : Bool
  lifetime : Option Lifetime
  ret      : DataType α
  name     : String
  ports    : List (TfPort α)
  decls    : List (Decl α)
  body     : List (Stmt α)
  /-- annotation of the subroutine itself (the return type) -/
  ann      : α
  deriving Inhabited

/-! ## Classes (Clause 8) -/

/-- Qualifiers of a class property or method (8.3, 8.10, 8.18, 8.20). -/
structure Quals where
  isStatic    : Bool := false
  isVirtual   : Bool := false
  isPure      : Bool := false
  isLocal     : Bool := false
  isProtected : Bool := false
  isRand      : Bool := false
  /-- `randc` (18.4.2); `isRand` is also set -/
  isRandc     : Bool := false
  /-- an `extern` method prototype whose body is an out-of-block
  declaration (8.24); merged into the class by the parser -/
  isExtern    : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- `dist_item` (A.1.10, 18.5.3): a `value_range` with an optional weight
(`perValue` for `:=`, otherwise `:/`), or `default :/ e` (`range = none`). -/
structure DistItem (α : Type) where
  range  : Option (Expr α)
  weight : Option (Bool × Expr α)
  deriving Inhabited

/-- `constraint_block_item` and `constraint_expression` (A.1.10, 18.5).
A `constraint_set` is a list of items. -/
inductive ConstraintItem (α : Type) where
  /-- `[soft] expression_or_dist ;` (18.5.3, 18.5.13); `dist` is the
  `dist_list` -/
  | expr (soft : Bool) (e : Expr α) (dist : Option (List (DistItem α)))
  /-- `unique { range_list } ;` (18.5.4) -/
  | unique (es : List (Expr α))
  /-- `expression -> constraint_set` (18.5.5) -/
  | implies (c : Expr α) (body : List (ConstraintItem α))
  /-- `if (c) constraint_set [else constraint_set]` (18.5.6) -/
  | ifElse (c : Expr α) (t : List (ConstraintItem α)) (e : Option (List (ConstraintItem α)))
  /-- `foreach (arr [loop_variables]) constraint_set` (18.5.7.1) -/
  | foreach (arr : Expr α) (vars : List (Option String)) (body : List (ConstraintItem α))
  /-- `disable soft constraint_primary ;` (18.5.13.2) -/
  | disableSoft (e : Expr α)
  /-- `solve before_list before after_list ;` (18.5.9) -/
  | solve (before after : List (Expr α))
  deriving Inhabited

/-! The constraint block of an inline constraint `randomize(...) with
[(ids)] { ... }` (18.7) is kept in the expression tree, as the `w`
operand of `Expr.withCall _ _ "randomize" "{}" w`, encoded with `call`
nodes whose names contain a space (so that they cannot be written in
source text): `ConstraintItem.encodeBlock` and `decodeBlock?`. -/

namespace ConstraintItem

def list (a : α) (es : List (Expr α)) : Expr α := .call a none "constraint list" es

def encodeDist (a : α) (d : DistItem α) : Expr α :=
  match d.range, d.weight with
  | some r, none => .call a none "dist item" [r]
  | some r, some (pv, w) => .call a none (if pv then "dist :=" else "dist :/") [r, w]
  | none, some (_, w) => .call a none "dist default" [w]
  | none, none => .call a none "dist default" []

mutual
def encode (a : α) : ConstraintItem α → Expr α
  | .expr s e d =>
    .call a none (if s then "constraint soft" else "constraint expr")
      (e :: (d.map fun is => [list a (is.map (encodeDist a))]).getD [])
  | .unique es => .call a none "constraint unique" es
  | .implies c b => .call a none "constraint implies" (c :: encodeList a b)
  | .ifElse c t none => .call a none "constraint if" [c, list a (encodeList a t)]
  | .ifElse c t (some e) =>
    .call a none "constraint if" [c, list a (encodeList a t), list a (encodeList a e)]
  | .foreach arr vs b =>
    .call a none "constraint foreach" (arr :: list a (vs.map fun
      | some v => Expr.ident a none v
      | none => .empty a) :: encodeList a b)
  | .disableSoft e => .call a none "constraint disable soft" [e]
  | .solve b f => .call a none "constraint solve" [list a b, list a f]

def encodeList (a : α) : List (ConstraintItem α) → List (Expr α)
  | [] => []
  | c :: cs => encode a c :: encodeList a cs
end

/-- The encoding of an inline constraint block with the identifier list
of a restricted block (`some ids`, 18.7). -/
def encodeBlock (a : α) (ids : Option (List String)) (cs : List (ConstraintItem α)) : Expr α :=
  .call a none "constraint block"
    ((match ids with
      | some ids => list a (ids.map (Expr.ident a none ·))
      | none => .empty a) :: encodeList a cs)

def decodeDist? : Expr α → Option (DistItem α)
  | .call _ none "dist item" [r] => some { range := some r, weight := none }
  | .call _ none "dist :=" [r, w] => some { range := some r, weight := some (true, w) }
  | .call _ none "dist :/" [r, w] => some { range := some r, weight := some (false, w) }
  | .call _ none "dist default" [w] => some { range := none, weight := some (false, w) }
  | _ => none

def decode? : Expr α → Option (ConstraintItem α)
  | .call _ none "constraint soft" (e :: d) => mk true e d
  | .call _ none "constraint expr" (e :: d) => mk false e d
  | .call _ none "constraint unique" es => some (.unique es)
  | .call _ none "constraint implies" (c :: b) => do return .implies c (← b.mapM decode?)
  | .call _ none "constraint if" [c, .call _ none "constraint list" t] => do return .ifElse c (← t.mapM decode?) none
  | .call _ none "constraint if" [c, .call _ none "constraint list" t, .call _ none "constraint list" e] => do
    return .ifElse c (← t.mapM decode?) (some (← e.mapM decode?))
  | .call _ none "constraint foreach" (arr :: .call _ none "constraint list" vs :: b) => do
    let vs ← vs.mapM fun
      | .ident _ none v => some (some v)
      | .empty _ => some none
      | _ => none
    return .foreach arr vs (← b.mapM decode?)
  | .call _ none "constraint disable soft" [e] => some (.disableSoft e)
  | .call _ none "constraint solve" [.call _ none "constraint list" b, .call _ none "constraint list" f] => some (.solve b f)
  | _ => none
where
  mk (s : Bool) (e : Expr α) : List (Expr α) → Option (ConstraintItem α)
    | [] => some (.expr s e none)
    | [.call _ none "constraint list" is] => do return .expr s e (some (← is.mapM decodeDist?))
    | _ => none

/-- The encoding of an annotated inline constraint block, as it is kept
in the annotated tree.  The expression and the values of a distribution
are one `inside` expression, so that they keep their common type
(18.5.3) when the types are propagated; `b1` is its annotation. -/
def mergeDist (a : α) (b1 : List (Expr α) → α) : ConstraintItem α → ConstraintItem α
  | .expr s e (some ds) =>
    .expr s (.inside (b1 (e :: ds.filterMap (·.range))) e (ds.filterMap (·.range)))
      (some (ds.map fun d => { d with range := d.range.map fun _ => .empty a }))
  | .implies c b => .implies c (mergeList a b1 b)
  | .ifElse c t none => .ifElse c (mergeList a b1 t) none
  | .ifElse c t (some e) => .ifElse c (mergeList a b1 t) (some (mergeList a b1 e))
  | .foreach x vs b => .foreach x vs (mergeList a b1 b)
  | c => c
where
  mergeList (a : α) (b1 : List (Expr α) → α) : List (ConstraintItem α) → List (ConstraintItem α)
    | [] => []
    | c :: cs => mergeDist a b1 c :: mergeList a b1 cs

/-- The inverse of `mergeDist`. -/
def splitDist : ConstraintItem α → ConstraintItem α
  | .expr s (.inside _ e rs) (some ds) =>
    .expr s e (some (ds.foldl (fun (out, rs) d => match d.range, rs with
      | some _, r :: rs => (out ++ [{ d with range := some r }], rs)
      | _, rs => (out ++ [d], rs)) ([], rs)).1)
  | .implies c b => .implies c (splitList b)
  | .ifElse c t none => .ifElse c (splitList t) none
  | .ifElse c t (some e) => .ifElse c (splitList t) (some (splitList e))
  | .foreach x vs b => .foreach x vs (splitList b)
  | c => c
where
  splitList : List (ConstraintItem α) → List (ConstraintItem α)
    | [] => []
    | c :: cs => splitDist c :: splitList cs

/-- Decode an inline constraint block (see `encodeBlock`). -/
def decodeBlock? : Expr α → Option (Option (List String) × List (ConstraintItem α))
  | .call _ none "constraint block" (ids :: cs) => do
    let ids ← match ids with
      | .empty _ => some none
      | .call _ none "constraint list" xs => some (some (← xs.mapM fun | .ident _ none n => some n | _ => none))
      | _ => none
    return (ids, ← cs.mapM decode?)
  | _ => none

end ConstraintItem

/-! ## Covergroups (Clause 19, A.2.11) -/

/-- `coverage_option` (A.2.11, 19.7): `option.name = value` or
(`isType`) `type_option.name = value`. -/
structure CovOption (α : Type) where
  pos    : Pos
  isType : Bool
  name   : String
  value  : Expr α
  deriving Inhabited

/-- `bins_keyword` (A.2.11). -/
inductive BinsKind where
  | bins | illegal | ignore
  deriving DecidableEq, Repr, Inhabited

def BinsKind.text : BinsKind → String
  | .bins => "bins" | .illegal => "illegal_bins" | .ignore => "ignore_bins"

/-- `trans_range_list` (A.2.11, 19.5.2): a `covergroup_range_list` with an
optional repetition `[* n]`, `[* n:m]`, `[-> n]`, `[-> n:m]`, `[= n]` or
`[= n:m]`. -/
structure TransItem (α : Type) where
  items : List (Expr α)
  rep   : Option (RepKind × Expr α × Option (Expr α))
  deriving Inhabited

/-- The right-hand side of a bins declaration of a coverpoint (A.2.11
`bins_or_options`). -/
inductive BinsRhs (α : Type) where
  /-- `{ covergroup_range_list } [ with ( e ) ]`; the items are
  expressions or `rangeItem`s -/
  | ranges (items : List (Expr α)) (filter : Option (Expr α))
  /-- `cover_point_identifier with ( e )` -/
  | cpWith (cp : String) (filter : Expr α)
  /-- `set_covergroup_expression` -/
  | setExpr (e : Expr α)
  /-- `trans_list`: `( trans_set ) {, ( trans_set )}`, each set a list of
  `trans_range_list`s joined by `=>` -/
  | trans (sets : List (List (TransItem α)))
  /-- `default` -/
  | default
  /-- `default sequence` -/
  | defaultSeq
  deriving Inhabited

/-- A bins declaration of a coverpoint (A.2.11 `bins_or_options`, 19.5):
`[wildcard] bins_keyword name [ [ [size] ] ] = rhs [iff ( e )]`.  `array`
is `none` without brackets, `some none` for `[]` and `some (some n)` for
`[n]`. -/
structure CovBins (α : Type) where
  pos      : Pos
  wildcard : Bool
  kind     : BinsKind
  name     : String
  array    : Option (Option (Expr α))
  rhs      : BinsRhs α
  iff      : Option (Expr α)
  deriving Inhabited

/-- `bins_or_options` (A.2.11). -/
inductive CpItem (α : Type) where
  | option (o : CovOption α)
  | bins (b : CovBins α)
  deriving Inhabited

/-- `cover_point` (A.2.11, 19.5): `[ [data_type_or_implicit] label : ]
coverpoint e [ iff ( guard ) ] bins_or_empty`.  `name` is the label, or
the name the elaborator gives a coverpoint without a label (19.5: the
name of the variable, if the expression is one); `implicit` marks the
coverpoint that a cross declares for a variable (19.6). -/
structure Coverpoint (α : Type) where
  pos      : Pos
  dt       : Option (DataType α)
  label    : Option String
  e        : Expr α
  iff      : Option (Expr α)
  items    : List (CpItem α)
  /-- the annotation of the coverpoint: its type (that of `dt`, or of
  the expression) -/
  ann      : α
  name     : String := ""
  implicit : Bool := false
  deriving Inhabited

/-- `select_expression` of the bins of a cross (A.2.11, 19.6.1). -/
inductive SelectExpr (α : Type) where
  /-- `binsof ( cp [ . bin ] ) [ intersect { covergroup_range_list } ]` -/
  | binsof (pos : Pos) (cp : String) (bin : Option String) (intersect : Option (List (Expr α)))
  /-- `! select_condition` -/
  | not (s : SelectExpr α)
  | and (l r : SelectExpr α)
  | or (l r : SelectExpr α)
  /-- `select_expression with ( e ) [ matches m ]` -/
  | withE (pos : Pos) (s : SelectExpr α) (e : Expr α) (matches_ : Option (Expr α))
  /-- `cross_identifier` -/
  | name (pos : Pos) (n : String)
  /-- `cross_set_expression [ matches m ]` -/
  | setExpr (pos : Pos) (e : Expr α) (matches_ : Option (Expr α))
  deriving Inhabited

/-- `bins_selection` (A.2.11): `bins_keyword name = select_expression
[ iff ( e ) ]`. -/
structure CrossBins (α : Type) where
  pos  : Pos
  kind : BinsKind
  name : String
  sel  : SelectExpr α
  iff  : Option (Expr α)
  deriving Inhabited

/-- `cross_body_item` (A.2.11). -/
inductive CrossItem (α : Type) where
  | option (o : CovOption α)
  | bins (b : CrossBins α)
  /-- a function declaration (19.6.1.3); kept as parsed -/
  | func (f : Subroutine Pos)
  deriving Inhabited

/-- `cover_cross` (A.2.11, 19.6): `[ label : ] cross item, item {, item}
[ iff ( guard ) ] cross_body`.  `name` is the label, or the name the
elaborator gives a cross without a label. -/
structure Cross (α : Type) where
  pos   : Pos
  label : Option String
  items : List (Pos × String)
  iff   : Option (Expr α)
  body  : List (CrossItem α)
  name  : String := ""
  deriving Inhabited

/-- `coverage_spec_or_option` (A.2.11). -/
inductive CovItem (α : Type) where
  | option (o : CovOption α)
  | point (c : Coverpoint α)
  | cross (c : Cross α)
  deriving Inhabited

/-- What the `hierarchical_btf_identifier` of a block event expression
(A.2.11, 19.3) denotes, as the elaborator resolves it (`unresolved` in
the parse tree).  The names are those of the scope of the covergroup
declaration: the simulator resolves them in each instance of the scope,
so that a covergroup of one instance of a module samples the blocks and
subroutines of that instance. -/
inductive BlockTarget (α : Type) where
  | unresolved
  /-- a named block (9.3.4): its hierarchical name, with annotated
  selects -/
  | block (name : Expr α)
  /-- a task or function (Clause 13), not a method: its hierarchical
  name, with annotated selects -/
  | subr (isTask : Bool) (name : Expr α)
  /-- the method `name` of a class (Clause 8).  Without `obj`, the method
  declared by the class `cls` (`C::m`, or a static method), on any
  object.  With `obj`, the method that a call `obj.name()` executes, on
  the object that `obj` refers to: `cls` is the class type of `obj` (for
  a method of the class of an embedded covergroup, `obj` is `this`) -/
  | method (cls : String) (name : String) (obj : Option (Expr α))
  deriving Inhabited

/-- `begin X` (`isBegin`) or `end X` of a block event expression
(A.2.11, 19.3): the name `X` as written, at `pos`, and what it denotes. -/
structure BlockEvent (α : Type) where
  pos     : Pos
  isBegin : Bool
  name    : Expr Pos
  target  : BlockTarget α := .unresolved
  deriving Inhabited

/-- `coverage_event` (A.2.11, 19.3). -/
inductive CovEvent (α : Type) where
  /-- no event: the covergroup is sampled by calls of `sample()` -/
  | none
  /-- `clocking_event` -/
  | clocking (ev : Timing α)
  /-- `with function sample ( [ tf_port_list ] )` -/
  | sample (ports : List (TfPort α))
  /-- `@@( block_event_expression )`: the `begin` and `end` events joined
  by `or` -/
  | block (evs : List (BlockEvent α))
  deriving Inhabited

/-- `covergroup_declaration` (A.2.11, 19.3).  `ports` is `none` without a
port list.  `ann` is the annotation of the covergroup type (the type of
its handles). -/
structure Covergroup (α : Type) where
  pos   : Pos
  name  : String
  ports : Option (List (TfPort α))
  event : CovEvent α
  items : List (CovItem α)
  ann   : α
  deriving Inhabited

mutual
/-- `class_item` (A.1.9). -/
inductive ClassItem (α : Type) where
  /-- class property, or a typedef/parameter declared in the class -/
  | prop (q : Quals) (d : Decl α)
  /-- method with a body -/
  | method (q : Quals) (f : Subroutine α)
  /-- `pure virtual` method prototype (8.21) -/
  | proto (q : Quals) (f : Subroutine α)
  /-- `constraint` block (18.5) with its items.  `proto` is `some
  explicit` for a constraint prototype `[extern] constraint c;` (18.5.1)
  that has no out-of-block declaration; `q.isPure` for a `pure`
  constraint (18.5.2) -/
  | constraint (q : Quals) (name : String) (proto : Option Bool) (body : List (ConstraintItem α))
  /-- a nested class declaration (8.23) -/
  | cls (c : ClassDecl α)
  /-- an embedded covergroup (19.4): an anonymous covergroup type and a
  property of its name -/
  | covergroup (c : Covergroup α)

/-- `class_declaration` (A.1.2). -/
structure ClassDecl (α : Type) where
  pos      : Pos
  isVirtual : Bool
  name     : String
  params   : List (Decl α)
  /-- `extends B #(...)`, with constructor arguments `extends B(args)` (8.17) -/
  base     : Option (String × List (ParamConn α))
  baseArgs : List (Expr α)
  items    : List (ClassItem α)
  /-- an interface class (8.26) -/
  isInterface : Bool := false
  /-- `implements I1, I2` of a class, or `extends I1, I2` of an
  interface class (8.26) -/
  implements : List (String × List (ParamConn α)) := []
  /-- the elaborator, in an annotated declaration: `some names` if methods
  may keep only their signatures (8.25), with the names of those whose
  bodies could not be checked; in a declaration to be checked, `some _`
  asks for this tolerance (for the bodies of specializations,
  `specializationBody`) -/
  stubs : Option (List String) := none
end

instance : Inhabited (ClassItem α) := ⟨.constraint {} "" none []⟩
instance : Inhabited (ClassDecl α) where
  default := ClassDecl.mk default false "" [] none [] [] false [] none

/-! ## Module items (A.1.4, A.4, A.6.1) -/

/-- `named_port_connection` / `ordered_port_connection` (A.4.1.1). -/
inductive PortConn (α : Type) where
  | ordered (e : Option (Expr α))
  | named (port : String) (e : Option (Expr α))
  /-- `.name` (implicit named connection) -/
  | namedImplicit (port : String)
  /-- `.*` -/
  | wildcard
  deriving Inhabited

/-- `hierarchical_instance` (A.4.1.1). -/
structure Instance (α : Type) where
  name  : String
  udims : List (Dim α)
  conns : List (PortConn α)
  deriving Inhabited

/-- `net_assignment` / `variable_assignment` (A.6.1). -/
structure Assignment (α : Type) where
  lhs : Expr α
  rhs : Expr α
  deriving Inhabited

/-- The classes of gate and switch types (A.3.4, Table 28-1), which
determine the terminals, delays and strengths (28.3). -/
inductive GateClass where
  /-- `and nand or nor xor xnor`: an output and one or more inputs -/
  | nInput
  /-- `buf not`: one or more outputs and an input -/
  | nOutput
  /-- `bufif0 bufif1 notif0 notif1`: output, data input, control -/
  | enable
  /-- `nmos pmos rnmos rpmos`: output, data input, control -/
  | mos
  /-- `cmos rcmos`: output, data input, n-control, p-control -/
  | cmos
  /-- `tran rtran`: two inout terminals -/
  | pass
  /-- `tranif0 tranif1 rtranif0 rtranif1`: two inout terminals, control -/
  | passEn
  /-- `pullup pulldown`: one or more outputs -/
  | pull
  deriving DecidableEq, Repr, Inhabited

def gateClass? : String → Option GateClass
  | "and" | "nand" | "or" | "nor" | "xor" | "xnor" => some .nInput
  | "buf" | "not" => some .nOutput
  | "bufif0" | "bufif1" | "notif0" | "notif1" => some .enable
  | "nmos" | "pmos" | "rnmos" | "rpmos" => some .mos
  | "cmos" | "rcmos" => some .cmos
  | "tran" | "rtran" => some .pass
  | "tranif0" | "tranif1" | "rtranif0" | "rtranif1" => some .passEn
  | "pullup" | "pulldown" => some .pull
  | _ => none

/-- The maximum number of delays (A.3.1, 28.3.3, 28.16). -/
def GateClass.delays : GateClass → Nat
  | .nInput | .nOutput | .passEn => 2
  | .enable | .mos | .cmos => 3
  | .pass | .pull => 0

/-- Can instances have a drive strength (Table 28-2)? -/
def GateClass.strength : GateClass → Bool
  | .nInput | .nOutput | .enable | .pull => true
  | _ => false

/-- A gate or switch instance (A.3.1) or a UDP instance (A.5.4): the
optional name, the range of an array of instances (28.3.5), and the
terminals, outputs first. -/
structure GateInst (α : Type) where
  pos   : Pos
  name  : Option String
  range : Option (Expr α × Expr α)
  terms : List (Expr α)
  deriving Inhabited

/-- A user-defined primitive (Clause 29, A.5): the port names (the output
first), whether it is sequential (`output reg`), the initial value of a
sequential UDP, and the table rows as the symbols of the inputs, the
current state (sequential UDPs) and the output or next state. -/
structure Udp where
  pos   : Pos
  name  : String
  ports : List String
  sequential : Bool
  init  : Option String
  rows  : List (Pos × List String × Option String × String)
  deriving Inhabited

mutual
/-- `module_item` (A.1.4), including generate constructs (A.4.2). -/
inductive Item (α : Type) where
  | decl (d : Decl α)
  /-- `port_declaration` in a non-ANSI module body -/
  | portDecl (dir : Dir) (nt : Option NetType) (isVar : Bool) (dt : DataType α)
      (items : List (Declarator α))
  /-- `I.mp x, y;`: `interface_port_declaration` in a non-ANSI module body
  (A.2.1.2, 25.5); the form `I x;` is a data declaration of type `I`,
  resolved by elaboration -/
  | intfPortDecl (pos : Pos) (intf : String) (modport : String) (items : List (Declarator α))
  /-- `delay` as for `Decl.net` -/
  | contAssign (strength : Strength) (delay : List (Expr α)) (assigns : List (Assignment α))
  | initial (s : Stmt α)
  | final (s : Stmt α)
  | always (k : AlwaysKind) (s : Stmt α)
  | subroutine (f : Subroutine α)
  /-- `module_instantiation`, `interface_instantiation` (A.4.1) -/
  | inst (pos : Pos) (module : String) (params : List (ParamConn α)) (insts : List (Instance α))
  | genRegion (items : List (Item α))
  /-- `loop_generate_construct` -/
  | genFor (declGenvar : Bool) (var : String) (init : Expr α) (c : Expr α)
      (step : Expr α) (body : GenBlock α)
  /-- `if_generate_construct` -/
  | genIf (c : Expr α) (t : GenBlock α) (e : Option (GenBlock α))
  /-- `case_generate_construct` -/
  | genCase (e : Expr α) (items : List (GenCaseItem α))
  | genBlock (b : GenBlock α)
  /-- elaboration system task `$error(...)` etc. -/
  | elabTask (name : String) (args : List (Expr α))
  /-- deferred immediate assertion as a module item (16.4) -/
  | assertion (label : Option String) (s : Stmt α)
  /-- concurrent assertion (16.14) -/
  | concurrent (c : ConcAssert α)
  /-- `sequence` or `property` declaration (16.8, 16.12) -/
  | svaDecl (d : SvaDecl α)
  /-- `default clocking [name] @(ev); endclocking` (14.12); a clocking
  block declared with `default`, or named by `default clocking name;`, also
  gives this item (with the event `@(name)` for the latter) -/
  | defaultClocking (ev : Timing α)
  /-- clocking block (14.3): name, `global` (14.14), clocking event, the
  skews of `default input/output` (delay values) and the clockvars -/
  | clocking (pos : Pos) (name : Option String) (isGlobal : Bool) (ev : Timing α)
      (skews : List (Expr α)) (sigs : List (ClockingSig α))
  /-- `default disable iff e;` (16.15) -/
  | defaultDisable (e : Expr α)
  /-- `modport` declaration (25.5): directions of the listed signals and
  imported subroutines -/
  | modport (name : String) (ports : List (Dir × String)) (imports : List String)
  /-- class declaration (Clause 8) -/
  | classDecl (c : ClassDecl α)
  /-- DPI import (35.5.4): the spec string (`DPI-C` or `DPI`), the
  property `context` or `pure`, the C name (`c_name = ...`), and the
  prototype of the imported subroutine (a body-less subroutine) -/
  | dpiImport (pos : Pos) (spec : String) (prop : Option String) (cname : Option String)
      (f : Subroutine α)
  /-- DPI export (35.5.4) of the function or task `name` -/
  | dpiExport (pos : Pos) (spec : String) (cname : Option String) (isTask : Bool) (name : String)
  /-- package export (26.6): `export p::x` is `pkgExport _ (some p)
  (some x)`, `export p::*` is `pkgExport _ (some p) none`, and `export
  *::*` is `pkgExport _ none none` -/
  | pkgExport (pos : Pos) (pkg : Option String) (item : Option String)
  /-- `defparam` (23.10.1): hierarchical parameter names and values -/
  | defparam (pos : Pos) (assigns : List (Expr Pos × Expr α))
  /-- `bind_directive` (23.11, A.1.4): `bind target [: targets]
  instantiation;`.  With `targets` (the `bind_target_instance_list`),
  `target` is the `bind_target_scope`, a module or interface identifier;
  without them, it is the target scope or a `bind_target_instance`, a
  hierarchical identifier with constant selects.  The
  `bind_instantiation` (`module`, `params`, `insts`) is kept as parsed,
  also in the annotated tree: it is elaborated in its target scopes,
  where it gives an `inst` item. -/
  | bind (pos : Pos) (target : Expr Pos) (targets : Option (List (Expr Pos)))
      (module : String) (params : List (ParamConn Pos)) (insts : List (Instance Pos))
  /-- gate or switch instances (Clause 28): the gate type keyword, the
  drive strength (pullup and pulldown: `pull` for the strengths that are
  not given, 28.10), the delays, and the instances -/
  | gate (pos : Pos) (kind : String) (strength : Strength) (delay : List (Expr α))
      (insts : List (GateInst α))
  /-- UDP instances (29.3, A.5.4): the UDP, its drive strength, delays and
  instances -/
  | udpInst (pos : Pos) (udp : String) (strength : Strength) (delay : List (Expr α))
      (insts : List (GateInst α))
  /-- `timeunit` and `timeprecision` (3.14.2.2): the time literals -/
  | timeunits (pos : Pos) (unit : Option String) (prec : Option String)
  /-- a user-defined primitive (29), in the compilation-unit scope -/
  | udp (u : Udp)
  /-- a covergroup declaration (19.3) -/
  | covergroup (c : Covergroup α)

/-- `generate_block` (A.4.2). -/
inductive GenBlock (α : Type) where
  | mk (name : Option String) (items : List (Item α))

/-- `case_generate_item` (A.4.2); `labels = []` is `default`. -/
inductive GenCaseItem (α : Type) where
  | mk (labels : List (Expr α)) (body : GenBlock α)
end

instance : Inhabited (Item α) := ⟨.genRegion []⟩
instance : Inhabited (GenBlock α) := ⟨.mk none []⟩

/-! ## Source text (A.1.2, A.1.3) -/

/-- `ansi_port_declaration` (A.1.3) or, for non-ANSI headers, a bare
port name (`dir = none`, `dt = none`). -/
structure Port (α : Type) where
  dir   : Option Dir
  nt    : Option NetType
  isVar : Bool
  dt    : Option (DataType α)
  d     : Declarator α
  /-- interface port `I.mp x` or `interface[.mp] x` (25.3): the interface
  name (`none` for a generic interface port) and the modport.  A port
  `I x` with an interface name `I` is parsed as a port with data type
  `I` and resolved by elaboration. -/
  intf  : Option (Option String × Option String) := none
  /-- non-ANSI header only (23.2.2.1): `none` for a port `x` that is a
  port identifier, otherwise the `port_expression` of `.x(e)`, `{a, b}`
  or `a[i]`: `some none` if it is empty (`.x()` or an empty port).  The
  port name `d.name` is empty if the port has no name. -/
  pexpr : Option (Option (Expr α)) := none
  deriving Inhabited

/-- Kind of design unit with a module-like body. -/
inductive UnitKind where
  | module | interface | program
  deriving DecidableEq, Repr, Inhabited

def UnitKind.name : UnitKind → String
  | .module => "module" | .interface => "interface" | .program => "program"

/-- `module_declaration`, `interface_declaration`, `program_declaration`
(A.1.2). `ansi = false` for a non-ANSI header. -/
structure Module (α : Type) where
  pos      : Pos
  kind     : UnitKind
  name     : String
  imports  : List (Decl α)
  params   : List (Decl α)
  ansi     : Bool
  ports    : List (Port α)
  items    : List (Item α)
  /-- the default lifetime of the subroutines and blocks of the unit
  (`module automatic m`, 6.21, 23.2.1); `none` is static -/
  lifetime : Option Lifetime := none
  /-- the net type of implicit nets and of ports without a net type
  (`` `default_nettype ``, 22.8, 6.10, 23.2.2); `none` for
  `` `default_nettype none `` -/
  implicitNet : Option NetType := some .wire
  /-- the time unit and precision of the `` `timescale `` in effect at
  the declaration (22.7, 3.14.2.3), as powers of ten in seconds -/
  timescale : Option (Int × Int) := none
  deriving Inhabited

/-- `package_declaration` (A.1.2). -/
structure Package (α : Type) where
  pos   : Pos
  name  : String
  items : List (Item α)
  /-- the default lifetime (`package automatic p`, 6.21) -/
  lifetime : Option Lifetime := none
  /-- the `` `timescale `` in effect at the declaration (22.7) -/
  timescale : Option (Int × Int) := none
  deriving Inhabited

/-- `description` (A.1.2). -/
inductive Description (α : Type) where
  | module (m : Module α)
  | package (p : Package α)
  /-- `package_item` in the compilation-unit scope -/
  | item (i : Item α)
  deriving Inhabited

/-- `source_text` (A.1.2). -/
abbrev SourceText (α : Type) := List (Description α)

/-! ## Annotation access and erasure (expressions) -/

namespace Expr

/-- The annotation at the root of an expression. -/
def ann : Expr α → α
  | lit a _ | ident a _ _ | select a _ _ | range a _ _ _ | indexed a _ _ _ _
  | member a _ _ | unary a _ _ | binary a _ _ _ | cond a _ _ _ | inside a _ _
  | concat a _ | repl a _ _ | call a _ _ _ | sysCall a _ _ | castSimple a _ _
  | castPrimary a _ _ | castSign a _ _ | castConst a _ | pattern a _
  | keyMember a _ _ | keyDefault a _ | keyIndex a _ _ | incDec a _ _
  | assign a _ _ _ | rangeItem a _ _ | dollar a | typeArg a _ | methodCall a _ _ _
  | newObj a _ _ | newArray a _ _ | empty a | uconcat a _ | stream a _ _ _ | tagged a _ _
  | withCall a _ _ _ _ | patVar a _ | patWild a | matchPat a _ _ | guarded a _ _ | newCopy a _ => a

mutual
/-- Map a function over all annotations of an expression. -/
def map (f : α → β) : Expr α → Expr β
  | lit a l => lit (f a) l
  | ident a s n => ident (f a) s n
  | select a b i => select (f a) (map f b) (map f i)
  | range a b m l => range (f a) (map f b) (map f m) (map f l)
  | indexed a b s u w => indexed (f a) (map f b) (map f s) u (map f w)
  | member a b n => member (f a) (map f b) n
  | unary a o e => unary (f a) o (map f e)
  | binary a o l r => binary (f a) o (map f l) (map f r)
  | cond a c t e => cond (f a) (map f c) (map f t) (map f e)
  | inside a e s => inside (f a) (map f e) (mapList f s)
  | concat a es => concat (f a) (mapList f es)
  | repl a n es => repl (f a) (map f n) (mapList f es)
  | call a s n es => call (f a) s n (mapList f es)
  | sysCall a n es => sysCall (f a) n (mapList f es)
  | castSimple a t e => castSimple (f a) t (map f e)
  | castPrimary a t e => castPrimary (f a) (map f t) (map f e)
  | castSign a s e => castSign (f a) s (map f e)
  | castConst a e => castConst (f a) (map f e)
  | newCopy a e => newCopy (f a) (map f e)
  | pattern a es => pattern (f a) (mapList f es)
  | keyMember a n e => keyMember (f a) n (map f e)
  | keyDefault a e => keyDefault (f a) (map f e)
  | keyIndex a k e => keyIndex (f a) (map f k) (map f e)
  | incDec a o e => incDec (f a) o (map f e)
  | assign a o l r => assign (f a) o (map f l) (map f r)
  | rangeItem a l h => rangeItem (f a) (map f l) (map f h)
  | dollar a => dollar (f a)
  | typeArg a t => typeArg (f a) t
  | methodCall a o n es => methodCall (f a) (map f o) n (mapList f es)
  | newObj a c es => newObj (f a) c (mapList f es)
  | newArray a n i => newArray (f a) (map f n) (mapList f i)
  | empty a => empty (f a)
  | uconcat a es => uconcat (f a) (mapList f es)
  | stream a l s es => stream (f a) l (map f s) (mapList f es)
  | tagged a m x => tagged (f a) m (map f x)
  | withCall a o n i w => withCall (f a) (map f o) n i (map f w)
  | patVar a n => patVar (f a) n
  | patWild a => patWild (f a)
  | matchPat a e p => matchPat (f a) (map f e) (map f p)
  | guarded a l r => guarded (f a) (map f l) (map f r)

/-- `map` on a list of expressions. -/
def mapList (f : α → β) : List (Expr α) → List (Expr β)
  | [] => []
  | e :: es => map f e :: mapList f es
end

/-- The immediate subexpressions of an expression. -/
def children : Expr α → List (Expr α)
  | lit .. | ident .. | dollar _ | typeArg .. | empty _ | patVar .. | patWild _ => []
  | select _ b i => [b, i]
  | range _ b m l => [b, m, l]
  | indexed _ b s _ w => [b, s, w]
  | member _ b _ | unary _ _ b | castSimple _ _ b | castSign _ _ b | castConst _ b
  | newCopy _ b | keyMember _ _ b | keyDefault _ b | incDec _ _ b | tagged _ _ b => [b]
  | binary _ _ l r | keyIndex _ l r | assign _ _ l r | rangeItem _ l r | castPrimary _ l r
  | matchPat _ l r | guarded _ l r => [l, r]
  | cond _ c t e => [c, t, e]
  | inside _ e es | repl _ e es | methodCall _ e _ es | newArray _ e es | stream _ _ e es => e :: es
  | concat _ es | call _ _ _ es | sysCall _ _ es | pattern _ es | newObj _ _ es | uconcat _ es => es
  | withCall _ o _ _ w => [o, w]

/-- Forget all annotations: the underlying parse tree. -/
def erase (e : Expr α) : Expr Unit := e.map (fun _ => ())

/-- Is this expression the identifier `n` (without a scope)? -/
def isIdent (n : String) : Expr α → Bool
  | ident _ none m => m == n
  | _ => false

end Expr

end SV
