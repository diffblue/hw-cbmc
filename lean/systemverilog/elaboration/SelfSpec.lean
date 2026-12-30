/-
  An independent specification of the self-determined types of
  expressions (IEEE 1800-2023, Table 11-21 in 11.6.1, 11.8.1, 11.3.1,
  11.3.4, 11.4, 11.5.1, 11.7, 6.24.1, 20.6, 20.7), and proofs that the
  operator typing functions of `Types.lean` agree with it.

  The specification is written directly in terms of the integral view
  (6.11.1) of the operand types: width, signedness and 2- or 4-state value
  set.  It does not call `unaryTy`, `binaryTy`, `condTy`, `condTyC`,
  `concatTy`, `replTy`, `arithTy`, `cmpCtx`, `Literal.ty`,
  `SimpleType.ty`, `Ty.selectTy?`, `Ty.sliceTy?` or `sysFunTy`.

  * `SelfRule e`: the self-determined type at the root of `e` follows from
    the operand types as the standard prescribes.  Nodes whose type comes
    from a declaration (identifiers, calls, method calls, members of
    classes and instances, casts to named types) are constrained only as
    far as the operands allow; their types are checked at run time
    against the declarations (`Check.lean`, `DeclRule`).
  * `*_spec` theorems: the implementation functions satisfy the
    specification for all inputs (soundness).
  * `*_complete` theorems: on the integral domain (integral operands of
    positive width) the implementation functions are defined, so together
    with soundness, the integral view of their result is the one of the
    standard (`IsInt` determines it).
-/
import elaboration.Builtins

set_option linter.unusedSimpArgs false

namespace SV

/-! ## The integral view of a type -/

/-- `t` is integral of width `w`, signedness `s` and 4-state-ness `f`
(6.11.1). -/
def IsInt (t : Ty) (w : Nat) (s f : Bool) : Prop := t.intInfo? = some ⟨w, s, f⟩

/-- `dimsWidth` without the intermediate array of `List.foldr`. -/
def dimsWidthFast : List Rng → Nat
  | [] => 1
  | [r] => r.width
  | r :: ds => r.width * dimsWidthFast ds

theorem dimsWidthFast_eq : ∀ ds, dimsWidthFast ds = dimsWidth ds
  | [] => rfl
  | [r] => by simp [dimsWidthFast, dimsWidth]
  | r :: r' :: ds => by
    have ih := dimsWidthFast_eq (r' :: ds)
    simp only [dimsWidth, List.foldr_cons] at ih ⊢
    rw [← ih]; rfl

/-- `Ty.intInfo?` of the common types, computed faster. -/
def intInfoFast : Ty → Option IntInfo
  | .logic fs s ds => some ⟨dimsWidthFast ds, s, fs⟩
  | .atom k s => some ⟨k.width, s, k.fourState⟩
  | t => t.intInfo?

theorem intInfoFast_eq (t : Ty) : intInfoFast t = t.intInfo? := by
  cases t <;> simp [intInfoFast, Ty.intInfo?, dimsWidthFast_eq]

instance (t : Ty) (w : Nat) (s f : Bool) : Decidable (IsInt t w s f) :=
  decidable_of_iff (intInfoFast t = some ⟨w, s, f⟩) (by rw [intInfoFast_eq]; rfl)

/-- Double precision real types: `real` and `realtime` (6.12). -/
def Ty.isDouble : Ty → Bool
  | .real .real | .real .realtime => true
  | _ => false

/-- 11.3.1: "if any operand ... is real, the result is real.  Otherwise,
if any operand ... is shortreal, the result is shortreal." (used when an
operand is real or shortreal). -/
def RealResult (l r a : Ty) : Prop :=
  a = if l.isDouble || r.isDouble then .real .real else .real .shortreal

instance (l r a : Ty) : Decidable (RealResult l r a) := by
  unfold RealResult; infer_instance

/-- Both operands integral. -/
abbrev BothInt (l r : Ty) : Prop := l.isIntegral = true ∧ r.isIntegral = true

/-- Both operands integral or real (Table 11-1: the operators that apply
to real operands also apply to integral ones). -/
abbrev BothNum (l r : Ty) : Prop :=
  (l.isIntegral = true ∨ l.isReal = true) ∧ (r.isIntegral = true ∨ r.isReal = true)

/-! ## Literals (5.7, 5.8, 5.9, 11.8.1, Table 11-21) -/

/-- Table 11-21: a sized constant number has the given size, an unsized
one at least 32 bits (and enough bits for its value, 5.7.1); 11.8.1:
decimal numbers are signed, based numbers unsigned unless `s` is used;
integer literals may have x and z bits, so they are 4-state (5.7.1).
Real literals are `real` (5.7.2), time literals `realtime` (5.8).  An
unbased unsized literal is 1 bit in a self-determined context (5.7.1).
A string literal is an unsigned integral value of 8 bits per character
(5.9, 11.10), `""` being one character (11.10.3). -/
def LitSpec : Literal → Ty → Prop
  | .int l, a =>
    match l.size with
    | some n => IsInt a n l.signed true
    | none => 32 ≤ a.width ∧ IsInt a a.width l.signed true ∧
        ∀ v, l.digitsValue? = some v → v < 2 ^ a.width
  | .real _, a => a = .real .real
  | .time _, a => a = .real .realtime
  | .unbased _, a => IsInt a 1 false true
  | .str s, a => IsInt a (8 * max 1 s.length) false false
  | .null, a => a = .null

/-- `LitSpec` of an unsized integer literal, with the integral view of
the type computed once (and `v < 2 ^ w` as a shift). -/
def litUnsized (l : IntLit) (i : IntInfo) : Bool :=
  32 ≤ i.width && i.signed == l.signed && i.fs &&
    match l.digitsValue? with
    | some v => v >>> i.width == 0
    | none => true

theorem litUnsized_iff (l : IntLit) (a : Ty) (i : IntInfo) (hi : a.intInfo? = some i) :
    litUnsized l i = true ↔
      (32 ≤ a.width ∧ IsInt a a.width l.signed true ∧
        ∀ v, l.digitsValue? = some v → v < 2 ^ a.width) := by
  have hw : a.width = i.width := by simp [Ty.width, hi]
  rw [hw]
  obtain ⟨w, s, f⟩ := i
  simp only [litUnsized, IsInt, hi, Option.some.injEq, IntInfo.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, true_and]
  cases hd : l.digitsValue? with
  | none => simp [and_assoc]
  | some v => simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff, and_assoc]

instance (l : Literal) (a : Ty) : Decidable (LitSpec l a) :=
  match l with
  | .int l =>
    match hs : l.size with
    | some n => decidable_of_iff (IsInt a n l.signed true) (by simp only [LitSpec, hs])
    | none =>
      match hi : intInfoFast a with
      | none => isFalse (by rw [intInfoFast_eq] at hi; simp [LitSpec, hs, IsInt, hi])
      | some i => decidable_of_iff (litUnsized l i = true)
          (by rw [intInfoFast_eq] at hi; simp only [LitSpec, hs]; exact litUnsized_iff l a i hi)
  | .real _ | .time _ | .unbased _ | .str _ | .null => by unfold LitSpec; infer_instance

/-! ## Operators (Table 11-21, 11.8.1, 11.3.1, 11.3.4) -/

/-- `op i`.  `+ - ~`: L(i), the sign of i; `+`, `-` also apply to real
operands (Table 11-1) and keep their type.  Reduction operators and `!`:
1 bit, unsigned (11.8.1: "reduction operator results are unsigned");
`!` also applies to real operands.  4-state iff the operand is (11.3.4). -/
def UnarySpec (op : UnOp) (x a : Ty) : Prop :=
  match op with
  | .plus | .minus =>
    if x.isIntegral then IsInt a x.width x.signed x.fs
    else x.isReal = true ∧ a = x
  | .bnot => x.isIntegral = true ∧ IsInt a x.width x.signed x.fs
  | .lnot => (x.isIntegral = true ∨ x.isReal = true) ∧ IsInt a 1 false x.fs
  | .redAnd | .redNand | .redOr | .redNor | .redXor | .redXnor =>
    x.isIntegral = true ∧ IsInt a 1 false x.fs

instance (op : UnOp) (x a : Ty) : Decidable (UnarySpec op x a) := by
  unfold UnarySpec; split <;> infer_instance

/-- `i op j`.
* `+ - * / % & | ^ ^~ ~^`: max(L(i),L(j)); signed iff both operands are
  (11.8.1); real by 11.3.1 if an operand is real (`+ - * /` only,
  Table 11-1);
* `== != === !== ==? !=? < <= > >=`: 1 bit, unsigned (11.8.1); `===`,
  `!==` and the wildcard operators do not apply to real operands, the
  wildcard operators only to integral ones (Table 11-1, 11.4.6); for
  integral and real operands 4-state iff an operand is;
* `&& || -> <->`: 1 bit, unsigned;
* `<< >> <<< >>>`: L(i), the sign of i; integral operands;
* `**`: L(i), the sign of i; real by 11.3.1 if an operand is real.

The value set is 4-state iff an operand is (11.3.4). -/
def BinarySpec (op : BinOp) (l r a : Ty) : Prop :=
  match op with
  | .add | .sub | .mul | .div =>
    if l.isIntegral ∧ r.isIntegral then
      IsInt a (max l.width r.width) (l.signed && r.signed) (l.fs || r.fs)
    else BothNum l r ∧ RealResult l r a
  | .mod | .band | .bor | .bxor | .bxnor =>
    BothInt l r ∧ IsInt a (max l.width r.width) (l.signed && r.signed) (l.fs || r.fs)
  | .eq | .neq | .lt | .le | .gt | .ge =>
    if BothNum l r then IsInt a 1 false (l.fs || r.fs)
    else IsInt a 1 false a.fs
  | .caseEq | .caseNeq =>
    l.isReal = false ∧ r.isReal = false ∧
    (if BothInt l r then IsInt a 1 false (l.fs || r.fs) else IsInt a 1 false a.fs)
  | .wildEq | .wildNeq => BothInt l r ∧ IsInt a 1 false (l.fs || r.fs)
  | .land | .lor | .implies | .equiv => BothNum l r ∧ IsInt a 1 false (l.fs || r.fs)
  | .shl | .shr | .ashl | .ashr => BothInt l r ∧ IsInt a l.width l.signed (l.fs || r.fs)
  | .pow =>
    if l.isIntegral ∧ r.isIntegral then IsInt a l.width l.signed (l.fs || r.fs)
    else BothNum l r ∧ RealResult l r a

instance (op : BinOp) (l r a : Ty) : Decidable (BinarySpec op l r a) := by
  unfold BinarySpec; split <;> infer_instance

/-- The common type of two operands that are "sized to max(L(i),L(j))"
(Table 11-21) and whose sign follows 11.8.1, or the type of the real
operator (11.3.1).  Operands that are neither integral nor real (strings,
aggregates, handles) are compared or selected at the non-integral type of
one of them. -/
def CommonSpec (l r a : Ty) : Prop :=
  if l.isIntegral ∧ r.isIntegral then
    IsInt a (max l.width r.width) (l.signed && r.signed) (l.fs || r.fs)
  else if BothNum l r then RealResult l r a
  else a.isIntegral = false ∧ (a = l ∨ a = r)

instance (l r a : Ty) : Decidable (CommonSpec l r a) := by
  unfold CommonSpec; infer_instance

/-- `c ? t : e` (11.4.11, Table 11-21): max(L(t),L(e)), signed iff both
branches are; with a condition that may be x or z, the branches are
combined bit by bit, so the result is 4-state if the condition is
(11.3.4).  Real by 11.3.1 if a branch is real.  Other branch types: the
type of a branch (equal types, a string and an integral value, a handle
and `null`).  The condition is integral or real.  Deviation (as common
tools do, so that `e = c ? A : B` assigns an enum variable): branches of
the same enum type give that type. -/
def CondSpec (c t e a : Ty) : Prop :=
  (c.isIntegral = true ∨ c.isReal = true) ∧
  if t = e ∧ t.isEnumTy = true then a = t
  else if t.isIntegral ∧ e.isIntegral then
    IsInt a (max t.width e.width) (t.signed && e.signed) (t.fs || e.fs || c.fs)
  else if BothNum t e then RealResult t e a
  else a.isIntegral = false ∧ (a = t ∨ a = e)

instance (c t e a : Ty) : Decidable (CondSpec c t e a) := by
  unfold CondSpec; infer_instance

/-- Sum of the widths of a list of types. -/
def sumWidth : List Ty → Nat
  | [] => 0
  | t :: ts => t.width + sumWidth ts

/-- Is any of the types 4-state? -/
def anyFs : List Ty → Bool
  | [] => false
  | t :: ts => t.fs || anyFs ts

/-- `{i,...,j}` (11.4.12, Table 11-21): L(i)+...+L(j), unsigned
(11.8.1: "concatenation results are unsigned"), 4-state if an operand is.
A concatenation with a `string` operand (and otherwise integral ones) is
a string (11.4.12.2). -/
def ConcatSpec (ts : List Ty) (a : Ty) : Prop :=
  if ts.all Ty.isIntegral then IsInt a (sumWidth ts) false (anyFs ts)
  else ts.all (fun t => t.isIntegral || t matches .string) = true ∧ a = .string

instance (ts : List Ty) (a : Ty) : Decidable (ConcatSpec ts a) := by
  unfold ConcatSpec; infer_instance

/-- The value of an integer literal without x/z bits. -/
def litValue? : Expr Ty → Option Int
  | .lit _ (.int l) => l.toInt?
  | _ => none

/-- `{n{i,...,j}}` (11.4.12.1, Table 11-21): n × (L(i)+...+L(j)),
unsigned; `n` is a positive constant (a replication with a zero
multiplier is not an operand of the typed tree), so the width is a
positive multiple of the width of the operands, `n` times it if `n` is a
literal.  A string replication (11.4.12.2) is a string. -/
def ReplSpec (n : Expr Ty) (ts : List Ty) (a : Ty) : Prop :=
  if a = .string then ts.all (fun t => t.isIntegral || t matches .string) = true
  else
    ts.all Ty.isIntegral = true ∧ IsInt a a.width false (anyFs ts) ∧
    sumWidth ts ≤ a.width ∧ sumWidth ts ∣ a.width ∧
    ∀ k, litValue? n = some k → a.width = k.toNat * sumWidth ts

instance (n : Expr Ty) (ts : List Ty) (a : Ty) : Decidable (ReplSpec n ts a) := by
  unfold ReplSpec; infer_instance

/-! ## Selects (7.4, 11.5.1, 11.8.1) -/

/-- Width of an element of the outermost packed dimension of an integral
type: a bit for a vector of one dimension, an atom, a packed structure or
an enum (7.4.1, 7.4.5). -/
def elemWidth : Ty → Nat
  | .logic _ _ (_ :: ds) => dimsWidth ds
  | .packedArr e (_ :: ds) => e.width * dimsWidth ds
  | _ => 1

/-- Does selecting from `t` give an element of a packed array of
structures or enums, which keeps the signedness of the element type? -/
def Ty.isPackedArr : Ty → Bool
  | .packedArr .. => true
  | _ => false

/-- A select or part-select of an integral value of type `b` with `n`
elements: unsigned (11.8.1: "bit-select results are unsigned",
"part-select results are unsigned"), except for the elements of a packed
array of a signed structure or enum type; the value set of the base. -/
def IntSelSpec (b a : Ty) (n : Option Nat) : Prop :=
  a.isIntegral = true ∧ (a.signed = false ∨ b.isPackedArr = true) ∧ a.fs = b.fs ∧
  match n with
  | some k => a.width = k * elemWidth b
  | none => elemWidth b ≤ a.width ∧ elemWidth b ∣ a.width

instance (b a : Ty) (n : Option Nat) : Decidable (IntSelSpec b a n) := by
  unfold IntSelSpec; split <;> infer_instance

/-- An unpacked array type with element type `e` (any dimension). -/
def IsUnpackedOf (e a : Ty) : Prop :=
  match a with
  | .unpacked e' _ => e' = e
  | _ => False

instance (e a : Ty) : Decidable (IsUnpackedOf e a) := by
  unfold IsUnpackedOf; split <;> infer_instance

/-- Is `t` an interface (25.3)? -/
def Ty.isIntf : Ty → Bool
  | .intf .. => true
  | _ => false

/-- `b[i]` (7.4, 11.5.1): an element of the outermost dimension; a
character of a string is a `byte` (6.16); an element of an unpacked
array has the element type; an element of an array of interface instances
(25.3) is an interface, whose parameterization may be its own (a defparam
of the element, 23.10.1); an element of an array of module instances
(23.3.2) is not checked. -/
def SelectSpec (b a : Ty) : Prop :=
  match b with
  | .unpacked e _ => a = e ∨ (e.isIntf = true ∧ a.isIntf = true)
  | .string => a = .atom .byte true
  | .scope _ => True
  | b => b.isIntegral = true ∧ IntSelSpec b a (some 1)

instance (b a : Ty) : Decidable (SelectSpec b a) := by
  unfold SelectSpec; split <;> infer_instance

/-- The number of elements of a part-select `[m:l]` with literal bounds. -/
def rangeCount? (m l : Expr Ty) : Option Nat :=
  match m, l with
  | .lit _ (.int lm), .lit _ (.int ll) =>
    match lm.toInt?, ll.toInt? with
    | some vm, some vl => some ((vm - vl).natAbs + 1)
    | _, _ => none
  | _, _ => none

/-- `b[m:l]` and `b[s+:w]` (11.5.1): `n` elements (|m-l|+1 or `w`, if
these are literals); a slice of an unpacked array (7.4.6) or a queue
(7.10.1) has the element type of the array. -/
def SliceSpec (b a : Ty) (n : Option Nat) : Prop :=
  match b with
  | .unpacked e _ => IsUnpackedOf e a
  | .scope _ => True
  | b => b.isIntegral = true ∧ IntSelSpec b a n

instance (b a : Ty) (n : Option Nat) : Decidable (SliceSpec b a n) := by
  unfold SliceSpec; split <;> infer_instance

/-- `b.m` of a structure or union `b` (7.2, 7.3): the type of the
member; members of classes, interfaces and instances come from their
declarations. -/
def MemberSpec (b : Ty) (m : String) (a : Ty) : Prop :=
  match b with
  | .struct _ _ _ _ ms => ms.lookup m = some a
  | _ => True

instance (b : Ty) (m : String) (a : Ty) : Decidable (MemberSpec b m a) := by
  unfold MemberSpec; split <;> infer_instance

/-! ## Casts and system functions (6.24.1, 11.7, Clause 20) -/

/-- Table 6-8 and 6.11: width, signedness and value set of the integer
atom types. -/
def atomInfo : AtomKind → Nat × Bool × Bool
  | .byte => (8, true, false)
  | .shortint => (16, true, false)
  | .int => (32, true, false)
  | .longint => (64, true, false)
  | .integer => (32, true, true)
  | .time => (64, false, true)

/-- The type named by a `simple_type` keyword of a cast `t'(e)`
(6.24.1): `bit` and `logic`/`reg` are 1 bit unsigned (6.11, Table 6-8). -/
def SimpleSpec (st : SimpleType) (a : Ty) : Prop :=
  match st with
  | .vec .bit => IsInt a 1 false false
  | .vec .logic | .vec .reg => IsInt a 1 false true
  | .atom k => IsInt a (atomInfo k).1 (atomInfo k).2.1 (atomInfo k).2.2
  | .real k => a = .real k
  | .string => a = .string

instance (st : SimpleType) (a : Ty) : Decidable (SimpleSpec st a) := by
  unfold SimpleSpec; split <;> infer_instance

/-- `integer` (Table 6-8). -/
abbrev IsInteger (a : Ty) : Prop := IsInt a 32 true true

/-- Result types of system functions given the argument types:
`$signed`/`$unsigned` (11.7: the width of the argument, the given
signedness), `$bits` (20.6.2: "the return type is integer"), the array
query functions (20.7: "the return type is integer"), `$typename`
(20.6.1: a string), `$realtime` (20.3.3: realtime), `$itor`,
`$bitstoreal` (20.5: real), `$rtoi` (20.5: integer), `$realtobits` (64
bits), `$shortrealtobits` (32 bits), `$bitstoshortreal` (shortreal), the
real math functions (20.8.2: real), `$sampled` and `$past` (16.9.3: the
type of the expression).  Other system functions are not constrained. -/
def SysSpec (n : String) (ts : List Ty) (a : Ty) : Prop :=
  match n, ts with
  | "$signed", [t] => IsInt a t.width true t.fs ∧ t.isIntegral = true
  | "$unsigned", [t] => IsInt a t.width false t.fs ∧ t.isIntegral = true
  | "$bits", [_] => IsInteger a
  | "$size", _ :: _ | "$left", _ :: _ | "$right", _ :: _ | "$low", _ :: _
  | "$high", _ :: _ | "$increment", _ :: _ | "$dimensions", _ :: _
  | "$unpacked_dimensions", _ :: _ => IsInteger a
  | "$typename", _ => a = .string
  | "$realtime", [] => a = .real .realtime
  | "$itor", [_] | "$bitstoreal", [_] => a = .real .real
  | "$rtoi", [_] => IsInteger a
  | "$realtobits", [_] => IsInt a 64 false false
  | "$shortrealtobits", [_] => IsInt a 32 false false
  | "$bitstoshortreal", [_] => a = .real .shortreal
  | "$ln", _ | "$log10", _ | "$exp", _ | "$sqrt", _ | "$pow", _ | "$floor", _
  | "$ceil", _ | "$sin", _ | "$cos", _ | "$tan", _ | "$asin", _ | "$acos", _
  | "$atan", _ | "$atan2", _ | "$hypot", _ | "$sinh", _ | "$cosh", _
  | "$tanh", _ | "$asinh", _ | "$acosh", _ | "$atanh", _ => a = .real .real
  | "$sampled", [t] => a = t
  | "$past", t :: _ => a = t
  | _, _ => True

instance (n : String) (ts : List Ty) (a : Ty) : Decidable (SysSpec n ts a) := by
  unfold SysSpec; split <;> infer_instance

/-! ## The rule at a node -/

/-- The self-determined type at the root of an expression follows from
the self-determined types of its operands as specified by the standard.
Identifiers and calls are constrained by `DeclRule` (run time).  A
replication is checked by `ReplRule` at its parent: the replication of an
assignment pattern (10.9.1) has the type of the pattern. -/
def SelfRule : Expr Ty → Prop
  | .lit a l => LitSpec l a
  | .select a b _ => SelectSpec b.ann a
  | .range a b m l => SliceSpec b.ann a (rangeCount? m l)
  | .indexed a b _ _ w => SliceSpec b.ann a ((litValue? w).map Int.toNat)
  | .member a b m => MemberSpec b.ann m a
  | .unary a op x => UnarySpec op x.ann a
  | .binary a op l r => BinarySpec op l.ann r.ann a
  | .cond a c t e => CondSpec c.ann t.ann e.ann a
  | .inside a x s => IsInt a 1 false (x.ann.fs || anyFs (s.map Expr.ann))
  | .concat a es => ConcatSpec (es.map Expr.ann) a
  | .sysCall a n es => SysSpec n (es.map Expr.ann) a
  | .castSimple a st _ => SimpleSpec st a
  | .castPrimary a t x =>
    a = t.ann ∨
    (x.ann.isIntegral = true ∧ 1 ≤ a.width ∧ IsInt a a.width x.ann.signed x.ann.fs ∧
      ∀ k, litValue? t = some k → (a.width : Int) = k)
  | .castSign a s x =>
    x.ann.isIntegral = true ∧ IsInt a x.ann.width (s == .signed) x.ann.fs
  | .castConst a x | .incDec a _ x => a = x.ann
  | .newCopy a x => a = x.ann ∧ (a matches .cls _)
  | .assign a _ l _ => a = l.ann
  | .rangeItem a lo hi => CommonSpec lo.ann hi.ann a
  | _ => True

instance (e : Expr Ty) : Decidable (SelfRule e) := by
  cases e <;> unfold SelfRule <;> infer_instance

theorem ite_pos' {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

theorem ite_neg' {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-- A replication `{n{...}}` follows `ReplSpec`. -/
def ReplOK : Expr Ty → Prop
  | .repl a n es => ReplSpec n (es.map Expr.ann) a
  | _ => True

instance (e : Expr Ty) : Decidable (ReplOK e) := by
  cases e <;> unfold ReplOK <;> infer_instance

/-- The replications among the operands of a node that is not an
assignment pattern follow `ReplSpec` (those of an assignment pattern are
pattern items, 10.9.1). -/
def ReplRule : Expr Ty → Prop
  | .pattern .. | .uconcat .. => True
  | e => ∀ c ∈ e.children, ReplOK c

instance (e : Expr Ty) : Decidable (ReplRule e) := by
  unfold ReplRule; split <;> infer_instance

/-! ## Facts about the integral view -/

theorem IsInt.isIntegral {t : Ty} {w : Nat} {s f : Bool} (h : IsInt t w s f) :
    t.isIntegral = true := by simp [IsInt, Ty.isIntegral] at *; simp [h]

theorem IsInt.width {t : Ty} {w : Nat} {s f : Bool} (h : IsInt t w s f) : t.width = w := by
  simp [IsInt] at h; simp [Ty.width, h]

theorem IsInt.signed {t : Ty} {w : Nat} {s f : Bool} (h : IsInt t w s f) : t.signed = s := by
  simp [IsInt] at h; simp [Ty.signed, h]

theorem IsInt.fs {t : Ty} {w : Nat} {s f : Bool} (h : IsInt t w s f) : t.fs = f := by
  simp [IsInt] at h; simp [Ty.fs, h]

/-- The specification determines the integral view. -/
theorem IsInt.unique {t u : Ty} {w : Nat} {s f : Bool} (h1 : IsInt t w s f)
    (h2 : IsInt u w s f) : t.intInfo? = u.intInfo? := by
  rw [h1, h2]

theorem isInt_of_intInfo {t : Ty} {i : IntInfo} (h : t.intInfo? = some i) :
    IsInt t t.width t.signed t.fs := by
  simp [IsInt, Ty.width, Ty.signed, Ty.fs, h]

theorem isIntegral_of_intInfo' {t : Ty} {i : IntInfo} (h : t.intInfo? = some i) :
    t.isIntegral = true := by simp [Ty.isIntegral, h]

theorem intInfo_none' {t : Ty} (h : ¬ t.isIntegral = true) : t.intInfo? = none := by
  cases hi : t.intInfo? <;> simp_all [Ty.isIntegral]

theorem intInfo_of_isIntegral {t : Ty} (h : t.isIntegral = true) :
    t.intInfo? = some ⟨t.width, t.signed, t.fs⟩ := by
  cases hi : t.intInfo? with
  | none => simp [Ty.isIntegral, hi] at h
  | some i => simp [Ty.width, Ty.signed, Ty.fs, hi]

/-- `Ty.bv` is a vector of the given width, for a positive width. -/
theorem bv_isInt {w : Nat} (hw : 1 ≤ w) (s f : Bool) : IsInt (Ty.bv w s f) w s f := by
  unfold Ty.bv IsInt
  split
  · subst_vars; simp [Ty.intInfo?, dimsWidth]
  · simp only [Ty.intInfo?, dimsWidth, Rng.width, List.foldr, Option.some.injEq,
      IntInfo.mk.injEq, and_true]
    omega

theorem bit1_isInt (f : Bool) : IsInt (Ty.bit1 f) 1 false f := bv_isInt (Nat.le_refl 1) _ _

theorem isInt_bit1_fs {f : Bool} : IsInt (Ty.bit1 f) 1 false (Ty.bit1 f).fs := by
  have := bit1_isInt f; rwa [← this.fs] at this

theorem not_isReal_of_isIntegral {t : Ty} (h : t.isIntegral = true) : t.isReal = false := by
  cases t <;> simp_all [Ty.isReal, Ty.isIntegral, Ty.intInfo?]

theorem not_isIntegral_of_isReal {t : Ty} (h : t.isReal = true) : t.isIntegral = false := by
  cases t <;> simp_all [Ty.isReal, Ty.isIntegral, Ty.intInfo?]

theorem string_not_isIntegral : Ty.string.isIntegral = false := by
  simp [Ty.isIntegral, Ty.intInfo?]

theorem real_not_isIntegral (k : RealKind) : (Ty.real k).isIntegral = false := by
  simp [Ty.isIntegral, Ty.intInfo?]

/-! ## Agreement of the implementation with the specification -/

theorem realJoin_spec {l r : Ty} (h : l.isReal = true ∨ r.isReal = true) :
    RealResult l r (realJoin l r) := by
  unfold RealResult
  cases l with
  | real k1 =>
    cases r with
    | real k2 => cases k1 <;> cases k2 <;> rfl
    | _ => cases k1 <;> rfl
  | _ =>
    cases r with
    | real k2 => cases k2 <;> rfl
    | _ => simp [Ty.isReal] at h

/-- The operand types have positive widths (as all integral types in the
elaborator do; a packed structure has at least one member, A.2.2.1). -/
abbrev PosWidth (t : Ty) : Prop := t.isIntegral = true → 1 ≤ t.width

theorem arithTy_int {l r : Ty} (hl : l.isIntegral = true) (hr : r.isIntegral = true)
    (pl : PosWidth l) :
    arithTy l r = some (.bv (max l.width r.width) (l.signed && r.signed) (l.fs || r.fs)) ∧
    IsInt (.bv (max l.width r.width) (l.signed && r.signed) (l.fs || r.fs))
      (max l.width r.width) (l.signed && r.signed) (l.fs || r.fs) := by
  refine ⟨?_, bv_isInt (by have := pl hl; omega) _ _⟩
  unfold arithTy
  simp only [not_isReal_of_isIntegral hl, not_isReal_of_isIntegral hr, Bool.or_false,
    Bool.false_eq_true, ite_false, intInfo_of_isIntegral hl, intInfo_of_isIntegral hr]

theorem arithTy_real {l r a : Ty} (h : arithTy l r = some a)
    (hn : ¬ (l.isIntegral = true ∧ r.isIntegral = true)) : BothNum l r ∧ RealResult l r a := by
  unfold arithTy at h
  split at h
  · split at h
    · cases h
      rename_i _ hn'
      simp only [Ty.isNumeric, Bool.and_eq_true, Bool.or_eq_true] at hn'
      rename_i hre
      exact ⟨hn', realJoin_spec (by simpa using hre)⟩
    · contradiction
  · split at h
    · rename_i li ri hli hri
      exact absurd ⟨isIntegral_of_intInfo' hli, isIntegral_of_intInfo' hri⟩ hn
    · contradiction

theorem arithTy_spec {l r a : Ty} (pl : PosWidth l) (h : arithTy l r = some a) :
    CommonSpec l r a := by
  unfold CommonSpec
  by_cases hi : l.isIntegral = true ∧ r.isIntegral = true
  · rw [ite_pos' hi]
    have := arithTy_int hi.1 hi.2 pl
    rw [this.1] at h; cases h; exact this.2
  · rw [ite_neg' hi]
    have := arithTy_real h hi
    rw [ite_pos' this.1]; exact this.2

theorem cmpCtx_spec (l r : Ty) (pl : PosWidth l) : CommonSpec l r (cmpCtx l r) := by
  unfold cmpCtx
  split
  · rename_i t h; exact arithTy_spec pl h
  · rename_i h
    unfold CommonSpec
    have hn : ¬ (l.isIntegral = true ∧ r.isIntegral = true) := fun hi => by
      have := (arithTy_int hi.1 hi.2 pl).1; rw [this] at h; contradiction
    have hnn : ¬ BothNum l r := fun hb => by
      unfold arithTy at h
      have : (l.isNumeric && r.isNumeric) = true := by
        simp only [Ty.isNumeric, Bool.and_eq_true, Bool.or_eq_true]; exact hb
      split at h
      · simp_all
      · rename_i hr
        split at h
        · contradiction
        · rename_i hx
          rcases hb with ⟨hl | hl, hr' | hr'⟩
          · exact hx _ _ (intInfo_of_isIntegral hl) (intInfo_of_isIntegral hr')
          all_goals simp_all
    rw [ite_neg' hn, ite_neg' hnn]
    split
    · rename_i hl
      have : r.isIntegral = false := by simpa [hl] using hn
      exact ⟨this, Or.inr rfl⟩
    · rename_i hl; exact ⟨by simpa using hl, Or.inl rfl⟩

theorem cmpCtx_complete {l r : Ty} (hl : l.isIntegral = true) (hr : r.isIntegral = true)
    (pl : PosWidth l) :
    IsInt (cmpCtx l r) (max l.width r.width) (l.signed && r.signed) (l.fs || r.fs) := by
  have := cmpCtx_spec l r pl
  unfold CommonSpec at this
  rwa [ite_pos' ⟨hl, hr⟩] at this

theorem unaryTy_spec {op : UnOp} {x a : Ty} (px : PosWidth x) (h : unaryTy op x = some a) :
    UnarySpec op x a := by
  by_cases hi : x.isIntegral = true
  · have hx := intInfo_of_isIntegral hi
    have hr := not_isReal_of_isIntegral hi
    have hw := px hi
    cases op <;> simp [unaryTy, UnOp.isArith, hx, hr, Ty.isNumeric, hi] at h <;> subst h <;>
      simp only [UnarySpec, hi, ite_true, true_and, true_or] <;> exact bv_isInt (by omega) _ _
  · have hx := intInfo_none' hi
    have hi' : x.isIntegral = false := by simpa using hi
    cases op <;> simp [unaryTy, UnOp.isArith, hx, Ty.isNumeric, hi'] at h <;>
      simp only [UnarySpec, hi', Bool.false_eq_true, ite_false, false_or, false_and]
    all_goals first
      | exact ⟨h.1, h.2.symm⟩
      | (obtain ⟨hr, rfl⟩ := h; exact ⟨hr, bit1_isInt _⟩)

theorem unaryTy_complete {x : Ty} (op : UnOp) (hx : x.isIntegral = true) :
    (unaryTy op x).isSome = true := by
  unfold unaryTy
  have := intInfo_of_isIntegral hx
  cases op <;> simp [UnOp.isArith, not_isReal_of_isIntegral hx, this, Ty.isNumeric, hx]

theorem arithTy_cases {l r a : Ty} (pl : PosWidth l) (h : arithTy l r = some a) :
    (BothInt l r ∧ IsInt a (max l.width r.width) (l.signed && r.signed) (l.fs || r.fs)) ∨
    (¬ BothInt l r ∧ BothNum l r ∧ RealResult l r a) := by
  by_cases hi : BothInt l r
  · have := arithTy_int hi.1 hi.2 pl
    rw [this.1] at h; cases h; exact Or.inl ⟨hi, this.2⟩
  · exact Or.inr ⟨hi, arithTy_real h hi⟩

theorem isReal_of_not_bothInt {l r : Ty} (hb : BothNum l r) (hi : ¬ BothInt l r) :
    (l.isReal || r.isReal) = true := by
  rcases hb with ⟨hl | hl, hr | hr⟩ <;> simp_all

/-- Comparison results are 1 bit unsigned. -/
theorem bit1_spec (f : Bool) : IsInt (Ty.bit1 f) 1 false (Ty.bit1 f).fs := isInt_bit1_fs

theorem bothNum_iff {l r : Ty} : BothNum l r ↔ (l.isNumeric && r.isNumeric) = true := by
  simp [BothNum, Ty.isNumeric]

theorem binaryTy_spec {op : BinOp} {l r a : Ty} (pl : PosWidth l)
    (h : binaryTy op l r = some a) : BinarySpec op l r a := by
  cases op
  case add | sub | mul | div =>
    unfold binaryTy at h
    simp (config := { decide := true }) only [Bool.beq_eq_decide_eq, reduceCtorEq, decide_false, decide_true, BinOp.isArith, BinOp.isBitwise, ite_true, Bool.false_and,
      Bool.false_eq_true, ite_false] at h
    simp only [BinarySpec]
    rcases arithTy_cases pl h with ⟨hi, ha⟩ | ⟨hi, hb, ha⟩
    · rw [ite_pos' hi]; exact ha
    · rw [ite_neg' hi]; exact ⟨hb, ha⟩
  case mod | band | bor | bxor | bxnor =>
    unfold binaryTy at h
    simp (config := { decide := true }) only [Bool.beq_eq_decide_eq, reduceCtorEq, decide_false, decide_true, BinOp.isArith, BinOp.isBitwise, ite_true, Bool.true_and] at h
    simp only [BinarySpec]
    split at h
    · contradiction
    · rename_i hre
      rcases arithTy_cases pl h with ⟨hi, ha⟩ | ⟨hi, hb, ha⟩
      · exact ⟨hi, ha⟩
      · exact absurd (isReal_of_not_bothInt hb hi) hre
  case eq | neq | lt | le | gt | ge =>
    unfold binaryTy at h
    simp (config := { decide := true }) only [Bool.beq_eq_decide_eq, reduceCtorEq, decide_false, decide_true, BinOp.isArith, BinOp.isCompare, ite_true, Bool.false_eq_true,
      ite_false, reduceCtorEq, beq_iff_eq, Bool.or_self, Bool.or_false] at h
    simp only [BinarySpec]
    split at h
    · cases h; rename_i hn
      rw [ite_pos' (bothNum_iff.2 hn)]; exact bit1_isInt _
    · rename_i hn
      rw [ite_neg' (fun hb => hn (bothNum_iff.1 hb))]
      split at h <;> (try split at h) <;> (try split at h) <;>
        first | contradiction | (cases h; exact bit1_spec _)
  case caseEq | caseNeq =>
    unfold binaryTy at h
    simp (config := { decide := true }) only [Bool.beq_eq_decide_eq, reduceCtorEq, decide_false, decide_true, BinOp.isArith, BinOp.isCompare, ite_true, Bool.false_eq_true,
      ite_false, reduceCtorEq, beq_iff_eq, Bool.or_self, Bool.or_false, Bool.false_or,
      Bool.or_true] at h
    simp only [BinarySpec]
    split at h
    · contradiction
    · rename_i hre
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hre
      refine ⟨hre.1, hre.2, ?_⟩
      split at h
      · cases h
        split
        · exact bit1_isInt _
        · exact bit1_spec _
      · rename_i hx
        have hn : ¬ BothInt l r := fun hi => hx (by simp [hi.1, hi.2])
        rw [ite_neg' hn]
        split at h <;> (try split at h) <;> first | contradiction | (cases h; exact bit1_spec _)
  case wildEq | wildNeq =>
    unfold binaryTy at h
    simp (config := { decide := true }) only [Bool.beq_eq_decide_eq, reduceCtorEq, decide_false, decide_true, BinOp.isArith, BinOp.isCompare, ite_true, Bool.false_eq_true,
      ite_false, reduceCtorEq, beq_iff_eq, Bool.or_self, Bool.or_false, Bool.true_or,
      Bool.or_true] at h
    simp only [BinarySpec]
    split at h
    · cases h; rename_i hi
      simp only [Bool.and_eq_true] at hi
      exact ⟨hi, bit1_isInt _⟩
    · contradiction
  case land | lor | implies | equiv =>
    unfold binaryTy at h
    simp (config := { decide := true }) only [Bool.beq_eq_decide_eq, reduceCtorEq, decide_false, decide_true, BinOp.isArith, BinOp.isCompare, BinOp.isLogical, ite_true,
      Bool.false_eq_true, ite_false] at h
    simp only [BinarySpec]
    split at h
    · cases h; rename_i hn; exact ⟨bothNum_iff.2 hn, bit1_isInt _⟩
    · contradiction
  case shl | shr | ashl | ashr =>
    unfold binaryTy at h
    simp (config := { decide := true }) only [Bool.beq_eq_decide_eq, reduceCtorEq, decide_false, decide_true, BinOp.isArith, BinOp.isCompare, BinOp.isLogical, ite_true,
      Bool.false_eq_true, ite_false, reduceCtorEq, beq_iff_eq, Bool.false_and] at h
    simp only [BinarySpec]
    split at h
    · rename_i li ri hli hri
      cases h
      have hl := isIntegral_of_intInfo' hli
      have hr := isIntegral_of_intInfo' hri
      have := intInfo_of_isIntegral hl
      rw [hli] at this; cases this
      have := intInfo_of_isIntegral hr
      rw [hri] at this; cases this
      exact ⟨⟨hl, hr⟩, bv_isInt (pl hl) _ _⟩
    · contradiction
  case pow =>
    unfold binaryTy at h
    simp (config := { decide := true }) only [Bool.beq_eq_decide_eq, reduceCtorEq, decide_false, decide_true, BinOp.isArith, BinOp.isCompare, BinOp.isLogical, ite_true,
      Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.true_and] at h
    simp only [BinarySpec]
    split at h
    · rename_i hre
      split at h
      · cases h; rename_i hn
        have hn' : ¬ BothInt l r := fun hi => by
          simp [not_isReal_of_isIntegral hi.1, not_isReal_of_isIntegral hi.2] at hre
        rw [ite_neg' hn']
        exact ⟨bothNum_iff.2 hn, realJoin_spec (by simpa using hre)⟩
      · contradiction
    · split at h
      · rename_i li ri hli hri
        cases h
        have hl := isIntegral_of_intInfo' hli
        have hr := isIntegral_of_intInfo' hri
        have := intInfo_of_isIntegral hl
        rw [hli] at this; cases this
        have := intInfo_of_isIntegral hr
        rw [hri] at this; cases this
        rw [ite_pos' ⟨hl, hr⟩]
        exact bv_isInt (pl hl) _ _
      · contradiction

theorem binaryTy_complete (op : BinOp) {l r : Ty} (hl : l.isIntegral = true)
    (hr : r.isIntegral = true) : (binaryTy op l r).isSome = true := by
  have hxl := intInfo_of_isIntegral hl
  have hxr := intInfo_of_isIntegral hr
  have hrl := not_isReal_of_isIntegral hl
  have hrr := not_isReal_of_isIntegral hr
  unfold binaryTy
  cases op <;>
    simp (config := { decide := true }) [Bool.beq_eq_decide_eq, BinOp.isArith, BinOp.isBitwise,
      BinOp.isCompare, BinOp.isLogical, arithTy, hxl, hxr, hrl, hrr, hl, hr, Ty.isNumeric]

theorem isEnumTy_of_isInt_bv {w : Nat} {s f : Bool} : (Ty.bv w s f).isEnumTy = false := by
  unfold Ty.bv; split <;> rfl

theorem condTy_cases {t e a : Ty} (pt : PosWidth t) (h : condTy t e = some a) :
    (t = e ∧ t.isEnumTy = true ∧ a = t) ∨
    (¬ (t = e ∧ t.isEnumTy = true) ∧ BothInt t e ∧
      IsInt a (max t.width e.width) (t.signed && e.signed) (t.fs || e.fs) ∧
      a.isEnumTy = false) ∨
    (¬ (t = e ∧ t.isEnumTy = true) ∧ ¬ BothInt t e ∧ BothNum t e ∧ RealResult t e a) ∨
    (¬ (t = e ∧ t.isEnumTy = true) ∧ ¬ BothNum t e ∧ a.isIntegral = false ∧ (a = t ∨ a = e)) := by
  unfold condTy at h
  by_cases h1 : t = e ∧ t.isEnumTy = true
  · rw [ite_pos' h1] at h; cases h; exact Or.inl ⟨h1.1, h1.2, rfl⟩
  · rw [ite_neg' h1] at h
    by_cases h2 : (t.isNumeric && e.isNumeric) = true
    · rw [ite_pos' h2] at h
      rcases arithTy_cases pt h with ⟨hi, ha⟩ | ⟨hi, hb, ha⟩
      · have := (arithTy_int hi.1 hi.2 pt).1
        rw [this] at h; cases h
        exact Or.inr (Or.inl ⟨h1, hi, ha, isEnumTy_of_isInt_bv⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, hi, hb, ha⟩))
    · rw [ite_neg' h2] at h
      have hnb : ¬ BothNum t e := fun hb => h2 (bothNum_iff.1 hb)
      refine Or.inr (Or.inr (Or.inr ⟨h1, hnb, ?_⟩))
      by_cases h3 : t = e
      · rw [ite_pos' h3] at h; cases h; subst h3
        refine ⟨?_, Or.inl rfl⟩
        cases hti : t.isIntegral
        · rfl
        · exact absurd ⟨Or.inl hti, Or.inl hti⟩ hnb
      · rw [ite_neg' h3] at h
        split at h <;> (try split at h) <;> first
          | contradiction
          | (cases h; exact ⟨string_not_isIntegral, by simp⟩)
          | (cases h; exact ⟨by simp [Ty.isIntegral, Ty.intInfo?], by simp⟩)

theorem condTyC_spec {c t e a : Ty} (hc : c.isIntegral = true ∨ c.isReal = true)
    (pt : PosWidth t) (h : condTyC c t e = some a) : CondSpec c t e a := by
  unfold condTyC at h
  cases hb : condTy t e with
  | none => simp [hb] at h
  | some b =>
    simp only [hb, Option.map_some, Option.some.injEq] at h
    subst h
    unfold CondSpec
    refine ⟨hc, ?_⟩
    rcases condTy_cases pt hb with ⟨h1, h2, rfl⟩ | ⟨h1, hi, hbi, hen⟩ | ⟨h1, hi, hn, hr⟩ | ⟨h1, hn, hbi, hbe⟩
    · rw [ite_pos' ⟨h1, h2⟩]; simp [h2]
    · rw [ite_neg' h1, ite_pos' hi]
      have hw := hbi.width; have hs := hbi.signed; have hf := hbi.fs
      by_cases hcf : (c.fs && b.isIntegral && !b.fs && !b.isEnumTy) = true
      · rw [ite_pos' hcf]
        have hcfs : c.fs = true := by revert hcf; cases c.fs <;> simp
        rw [hw, hs]
        have := bv_isInt (w := max t.width e.width) (by have := pt hi.1; omega)
          (t.signed && e.signed) true
        simpa [hcfs] using this
      · rw [ite_neg' hcf]
        have : (t.fs || e.fs || c.fs) = (t.fs || e.fs) := by
          cases hct : c.fs
          · simp
          · simp [hct, hen, hbi.isIntegral] at hcf; simp [← hf, hcf]
        rw [this]; exact hbi
    · have hbr : b.isIntegral = false := by
        unfold RealResult at hr; split at hr <;> subst hr <;> rfl
      rw [ite_neg' h1, ite_neg' hi, ite_pos' hn]
      simp only [hbr, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
      exact hr
    · rw [ite_neg' h1, ite_neg' (fun hi => hn ⟨Or.inl hi.1, Or.inl hi.2⟩), ite_neg' hn]
      simp only [hbi, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
      exact ⟨trivial, hbe⟩

theorem condTyC_complete (c : Ty) {t e : Ty} (ht : t.isIntegral = true)
    (he : e.isIntegral = true) (pt : PosWidth t) : (condTyC c t e).isSome = true := by
  unfold condTyC condTy
  by_cases h1 : t = e ∧ t.isEnumTy = true
  · simp [ite_pos' h1]
  · rw [ite_neg' h1]
    have hn : (t.isNumeric && e.isNumeric) = true := by simp [Ty.isNumeric, ht, he]
    rw [ite_pos' hn, (arithTy_int ht he pt).1]
    simp

theorem foldr_width (ts : List Ty) : ts.foldr (fun t w => t.width + w) 0 = sumWidth ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [List.foldr, sumWidth, ih]

theorem any_fs (ts : List Ty) : ts.any Ty.fs = anyFs ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [List.any, anyFs, ih]

/-- A list of integral operands of positive width, not empty. -/
def PosList (ts : List Ty) : Prop := ts ≠ [] ∧ ∀ t ∈ ts, PosWidth t

theorem sumWidth_pos {ts : List Ty} (hp : PosList ts) (hi : ts.all Ty.isIntegral = true) :
    1 ≤ sumWidth ts := by
  match ts, hp with
  | t :: _, ⟨_, hp⟩ =>
    simp only [sumWidth]
    have : t.isIntegral = true := by simp at hi; exact hi.1
    have := hp t (.head _) this
    omega

theorem concatTy_spec {ts : List Ty} {a : Ty} (hp : PosList ts) (h : concatTy ts = some a) :
    ConcatSpec ts a := by
  unfold concatTy at h
  unfold ConcatSpec
  split at h
  · rename_i hs
    split at h
    · cases h; rename_i hall
      have hni : ¬ (ts.all Ty.isIntegral = true) := by
        intro hi
        obtain ⟨t, ht, hts⟩ := List.any_eq_true.1 hs
        have := List.all_eq_true.1 hi t ht
        revert hts this; cases t <;> simp [Ty.isIntegral, Ty.intInfo?]
      rw [ite_neg' hni]
      refine ⟨List.all_eq_true.2 fun t ht => ?_, rfl⟩
      have := List.all_eq_true.1 hall t ht
      revert this; cases t <;> simp [Ty.isIntegral, Ty.intInfo?]
    · contradiction
  · split at h
    · cases h; rename_i hi
      rw [ite_pos' hi, foldr_width, any_fs]
      exact bv_isInt (sumWidth_pos hp hi) _ _
    · contradiction

theorem concatTy_complete {ts : List Ty} (hi : ts.all Ty.isIntegral = true) :
    (concatTy ts).isSome = true := by
  unfold concatTy
  split
  · rename_i hs
    exfalso
    obtain ⟨t, ht, hts⟩ := List.any_eq_true.1 hs
    have := List.all_eq_true.1 hi t ht
    revert hts this; cases t <;> simp [Ty.isIntegral, Ty.intInfo?]
  · simp

theorem bitLength_lt (v : Nat) : v < 2 ^ bitLength v := by
  unfold bitLength
  split
  · subst_vars; decide
  · exact Nat.lt_log2_self

theorem lit_spec (l : Literal) (hl : ∀ i, l = .int i → i.size ≠ some 0) : LitSpec l l.ty := by
  cases l with
  | int i =>
    have h0 := hl i rfl
    simp only [LitSpec, Literal.ty]
    cases hs : i.size with
    | some n =>
      have : IntLit.width i = n := by simp [IntLit.width, hs]
      rw [this]
      exact bv_isInt (by rw [hs] at h0; simp at h0; omega) _ _
    | none =>
      have hw : 32 ≤ i.width := by simp only [IntLit.width, hs]; exact Nat.le_max_left _ _
      have hb := bv_isInt (w := i.width) (by omega) i.signed true
      rw [hb.width]
      refine ⟨hw, hb, fun v hv => ?_⟩
      have : bitLength v ≤ i.width := by
        simp only [IntLit.width, hs, hv]
        split <;> omega
      exact Nat.lt_of_lt_of_le (bitLength_lt v) (Nat.pow_le_pow_right (by decide) this)
  | real _ => rfl
  | time _ => rfl
  | unbased _ => exact bv_isInt (Nat.le_refl 1) _ _
  | str s => exact bv_isInt (by omega) _ _
  | null => rfl

theorem simpleType_spec (st : SimpleType) : SimpleSpec st st.ty := by
  cases st with
  | vec k => cases k <;> rfl
  | atom k => cases k <;> rfl
  | real k => rfl
  | string => rfl

theorem replTy_spec {k : Nat} {n : Expr Ty} {ts : List Ty} {a : Ty} (hk : 1 ≤ k)
    (hp : PosList ts) (hn : ∀ v, litValue? n = some v → v.toNat = k)
    (h : replTy k ts = some a) : ReplSpec n ts a := by
  unfold replTy at h
  unfold ReplSpec
  cases hc : concatTy ts with
  | none => simp [hc] at h
  | some t =>
    have hcs := concatTy_spec hp hc
    by_cases hts : t = .string
    · subst hts; simp [hc] at h; subst h
      rw [ite_pos' rfl]
      unfold ConcatSpec at hcs
      split at hcs
      · have := hcs.isIntegral; simp [Ty.isIntegral, Ty.intInfo?] at this
      · exact hcs.1
    · have h' : a = .bv (k * t.width) false t.fs := by
        revert h; cases t <;> simp_all
      subst h'
      unfold ConcatSpec at hcs
      split at hcs
      · rename_i hi
        have hsw := sumWidth_pos hp hi
        have hb := bv_isInt (w := k * t.width) (by rw [hcs.width]; exact Nat.mul_pos hk hsw)
          false t.fs
        have hne : Ty.bv (k * t.width) false t.fs ≠ .string := by
          intro he; have := hb.isIntegral; rw [he] at this; simp [Ty.isIntegral, Ty.intInfo?] at this
        rw [ite_neg' hne, hb.width, hcs.width, hcs.fs]
        rw [hcs.width, hcs.fs] at hb
        refine ⟨hi, hb, ?_, ⟨k, by rw [Nat.mul_comm]⟩, fun v hv => by rw [hn v hv]⟩
        exact Nat.le_mul_of_pos_left _ hk
      · exact absurd hcs.2 hts

/-- `Ty.bv` is not a packed array of structures. -/
theorem bv_isPackedArr {w : Nat} {s f : Bool} : (Ty.bv w s f).isPackedArr = false := by
  unfold Ty.bv; split <;> rfl

theorem intSel_of {b a : Ty} {i : IntInfo} (hb : b.intInfo? = some i)
    (ha : a.intInfo? = some ⟨elemWidth b, false, i.fs⟩) : SelectSpec b a := by
  have hbi := isIntegral_of_intInfo' hb
  have hai := isIntegral_of_intInfo' ha
  have key : b.isIntegral = true ∧ IntSelSpec b a (some 1) := by
    refine ⟨hbi, hai, Or.inl (by simp [Ty.signed, ha]), by simp [Ty.fs, ha, hb], by simp [Ty.width, ha]⟩
  unfold SelectSpec
  split
  all_goals first | exact key | simp [Ty.isIntegral, Ty.intInfo?] at hbi

theorem sel_fallback {b a : Ty} (h : (b.intInfo?.map fun i => Ty.logic i.fs false []) = some a)
    (he : elemWidth b = 1) : SelectSpec b a := by
  cases hb : b.intInfo? with
  | none => simp [hb] at h
  | some i =>
    simp [hb] at h; subst h
    exact intSel_of hb (by simp [Ty.intInfo?, he, dimsWidth])

theorem selectTy_spec {b a : Ty} (hp : b.isPackedArr = true → b.isIntegral = true)
    (h : b.selectTy? = some a) : SelectSpec b a := by
  cases b with
  | logic fs s ds =>
    match ds, h with
    | [], h => simp [Ty.selectTy?] at h
    | [d], h =>
      simp [Ty.selectTy?] at h; subst h
      exact intSel_of (i := ⟨_, s, fs⟩) rfl (by simp [Ty.intInfo?, elemWidth, dimsWidth])
    | d :: d' :: ds, h =>
      simp [Ty.selectTy?] at h; subst h
      exact intSel_of (i := ⟨_, s, fs⟩) rfl (by simp [Ty.intInfo?, elemWidth, dimsWidth])
  | packedArr e ds =>
    have hbi := hp rfl
    have hei : e.isIntegral = true := by
      revert hbi; simp only [Ty.isIntegral, Ty.intInfo?]; cases e.intInfo? <;> simp
    obtain ⟨i, hx⟩ : ∃ i, e.intInfo? = some i := by
      cases hc : e.intInfo? with
      | none => simp [Ty.isIntegral, hc] at hei
      | some i => exact ⟨i, rfl⟩
    match ds, h with
    | [], h =>
      simp only [Ty.selectTy?] at h
      exact sel_fallback h rfl
    | [d], h =>
      simp [Ty.selectTy?] at h; subst h
      have key : IntSelSpec (.packedArr e [d]) e (some 1) :=
        ⟨hei, Or.inr rfl, by simp [Ty.fs, Ty.intInfo?, hx],
          by simp [elemWidth, dimsWidth]⟩
      exact ⟨hbi, key⟩
    | d :: d' :: ds, h =>
      simp [Ty.selectTy?] at h; subst h
      have key : IntSelSpec (.packedArr e (d :: d' :: ds)) (.packedArr e (d' :: ds)) (some 1) :=
        ⟨by simp [Ty.isIntegral, Ty.intInfo?, hx], Or.inr rfl,
          by simp [Ty.fs, Ty.intInfo?, hx],
          by simp [elemWidth, Ty.width, Ty.intInfo?, hx, Nat.mul_comm, Nat.mul_assoc]⟩
      exact ⟨hbi, key⟩
  | unpacked e d => simp [Ty.selectTy?] at h; subst h; exact Or.inl rfl
  | string => simp [Ty.selectTy?] at h; subst h; rfl
  | scope _ => trivial
  | atom | real | event | chandle | void | null | enum | struct | cls | intf =>
    simp only [Ty.selectTy?] at h
    exact sel_fallback h rfl

theorem rng_width {w : Nat} (hw : 1 ≤ w) : Rng.width ⟨(w : Int) - 1, 0⟩ = w := by
  simp only [Rng.width]; omega

theorem slice_fallback {b a : Ty} {w : Nat} (hw : 1 ≤ w)
    (h : (b.intInfo?.map fun i => Ty.logic i.fs false [⟨(w : Int) - 1, 0⟩]) = some a)
    (he : elemWidth b = 1) : SliceSpec b a (some w) := by
  cases hb : b.intInfo? with
  | none => simp [hb] at h
  | some i =>
    simp [hb] at h; subst h
    have hbi := isIntegral_of_intInfo' hb
    have key : b.isIntegral = true ∧ IntSelSpec b (Ty.logic i.fs false [⟨(w : Int) - 1, 0⟩]) (some w) :=
      ⟨hbi, by simp [Ty.isIntegral, Ty.intInfo?], Or.inl (by simp [Ty.signed, Ty.intInfo?]),
        by simp [Ty.fs, Ty.intInfo?, hb],
        by simp [Ty.width, Ty.intInfo?, dimsWidth, he, rng_width hw]⟩
    unfold SliceSpec
    split
    · simp [Ty.isIntegral, Ty.intInfo?] at hbi
    · simp [Ty.isIntegral, Ty.intInfo?] at hbi
    · exact key

theorem sliceTy_spec {b a : Ty} {w : Nat} {r : Rng} (hw : 1 ≤ w)
    (hp : b.isPackedArr = true → b.isIntegral = true)
    (h : b.sliceTy? w r = some a) : SliceSpec b a (some w) := by
  cases b with
  | logic fs s ds =>
    match ds, h with
    | [], h => simp [Ty.sliceTy?] at h
    | d :: ds, h =>
      simp [Ty.sliceTy?] at h; subst h
      exact ⟨by simp [Ty.isIntegral, Ty.intInfo?], by simp [Ty.isIntegral, Ty.intInfo?],
        Or.inl (by simp [Ty.signed, Ty.intInfo?]), by simp [Ty.fs, Ty.intInfo?],
        by simp [Ty.width, Ty.intInfo?, dimsWidth, elemWidth, rng_width hw]⟩
  | packedArr e ds =>
    have hbi := hp rfl
    obtain ⟨i, hx⟩ : ∃ i, e.intInfo? = some i := by
      cases hc : e.intInfo? with
      | none => simp [Ty.isIntegral, Ty.intInfo?, hc] at hbi
      | some i => exact ⟨i, rfl⟩
    match ds, h with
    | [], h =>
      simp only [Ty.sliceTy?] at h
      simp [hx, Ty.intInfo?] at h; subst h
      exact ⟨hbi, by simp [Ty.isIntegral, Ty.intInfo?], Or.inl (by simp [Ty.signed, Ty.intInfo?]),
        by simp [Ty.fs, Ty.intInfo?, hx],
        by simp [Ty.width, Ty.intInfo?, dimsWidth, elemWidth, rng_width hw]⟩
    | d :: ds, h =>
      simp [Ty.sliceTy?] at h; subst h
      exact ⟨hbi, by simp [Ty.isIntegral, Ty.intInfo?, hx], Or.inr rfl,
        by simp [Ty.fs, Ty.intInfo?, hx],
        by simp [Ty.width, Ty.intInfo?, hx, dimsWidth, elemWidth, rng_width hw, Nat.mul_comm,
          Nat.mul_left_comm]⟩
  | unpacked e d =>
    simp only [SliceSpec]
    unfold Ty.sliceTy? at h
    split at h <;> simp_all <;> subst h <;> rfl
  | scope _ => trivial
  | atom | real | event | chandle | void | null | enum | struct | cls | intf | string =>
    simp only [Ty.sliceTy?] at h
    exact slice_fallback hw h rfl

end SV
