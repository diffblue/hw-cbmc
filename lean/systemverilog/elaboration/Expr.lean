/-
  Elaboration of expressions and data types.

  Expressions are typed in the two steps of 11.8.2:

  1. `infer` computes the self-determined type of every node
     (Table 11-21, 11.8.1), using the environment for identifiers,
     hierarchical names (23.6), selects, members, method and function calls,
     and constant widths;
  2. `propagate` (see `Types.lean`) pushes the context-determined type and
     size down the tree; it is a pure function and is the subject of the
     theorems in `Spec.lean`.

  Class specializations (8.25) are elaborated on demand, when a data type
  `C#(...)` is first used.
-/
import elaboration.Env
import elaboration.ConstEval
import elaboration.Builtins
import elaboration.Cover
import elaboration.Check
import parser.Show

namespace SV

open TC

/-! ## Constant expressions (11.2.1) -/

def clog2 (n : Nat) : Nat := Id.run do
  -- the least `k` with `n ≤ 2 ^ k`, which is at most `n`
  for k in [0:n + 1] do
    if n ≤ 2 ^ k then return k
  return n

/-- Two's complement bit pattern of an integer in 64 bits. -/
private def toBits64 (v : Int) : Nat := (v % (2 ^ 64 : Int)).toNat
private def ofBits64 (v : Nat) : Int :=
  if v ≥ 2 ^ 63 then (v : Int) - 2 ^ 64 else v

private def bitwise (f : Nat → Nat → Nat) (a b : Int) : Int :=
  ofBits64 (f (toBits64 a) (toBits64 b) % 2 ^ 64)

private def boolInt (b : Bool) : Int := if b then 1 else 0

def describe (t : Ty) : String :=
  -- the key `M#()` of a unit elaborated with its default parameter values
  -- (`Env.select`) is shown as `M`
  s!"'{(toString t).replace "#()" ""}'"

/-- Syntactic lvalues (A.8.5). -/
def isLv : Expr Pos → Bool
  | .ident .. => true
  | .select _ b _ | .range _ b _ _ | .indexed _ b _ _ _ | .member _ b _ => isLv b
  | .concat _ es | .pattern _ es | .stream _ _ _ es => es.all isLv
  | _ => false

/-- The identifiers an lvalue assigns to. -/
def lvRoots : Expr Pos → List (Option String × String)
  | .ident _ s n => [(s, n)]
  | .select _ b _ | .range _ b _ _ | .indexed _ b _ _ _ | .member _ b _ => lvRoots b
  | .concat _ es | .pattern _ es | .stream _ _ _ es => es.flatMap lvRoots
  | _ => []

/-- The members of the scope `id` of a `Ty.scope` (23.6). -/
def scopeMembers (env : Env) (id : String) : Option Scope :=
  if id.startsWith "unit:" then
    let u := (id.drop 5).toString
    match (env.units.get? u).bind (·.scope), env.curUnit with
    | _, some (cu, base) =>
      -- a reference to the unit being elaborated: its body scope so far
      if cu == u then env.scopes[env.scopes.length - base - 1]?
      else (env.units.get? u).bind (·.scope)
    | sc, none => sc
  else env.blockScopes.get? id

/-- The class that a scope prefix `p::` of a name denotes if `p` is a type
name of a class type (8.25.1): the key of the class, so that the
annotated tree names the class itself (for the simulator). -/
def canonScope (scope : Option String) : TC (Option String) := do
  let env ← get
  match scope with
  | some p =>
    -- inside a class, its name denotes the current specialization (8.25)
    if let some c := env.curClass then
      if c != p && (c.splitOn "#(").headD c == p then return some c
    if p == "$unit" || p == "local" || (env.packages.lookup p).isSome then return scope
    -- a covergroup type visible here (19.3), by its key
    if let some k := coverOfName? env p then return some k
    if (env.classes.get? p).isSome then return scope
    return (resolveScope? env p).orElse fun _ => scope
  | none => return none

/-- Look up the callee of a subroutine call: inside a function, the
function name denotes the implicit result variable (13.4.1), except in a
call, where it denotes the function itself (recursion, 13.4.2). -/
def lookupSubr (scope : Option String) (n : String) : TC (Option Sym) := do
  let sym ← lookup scope n
  match sym, scope with
  | some (.var ..), none =>
    let outer := (← get).scopes.findSome? fun sc =>
      match sc.get? n with
      | some x@(.subr ..) => some x
      | _ => none
    return outer.orElse fun _ => sym
  | _, _ => return sym

/-- The name that a chain of element selects starts with. -/
def selectRoot : Expr α → Option (Option String × String)
  | .ident _ s n => some (s, n)
  | .select _ b _ => selectRoot b
  | _ => none

/-- The type of a symbol used as an expression. -/
def symTy (n : String) : Sym → TC Ty
  | .var t _ | .constVar t | .param t _ | .enumConst t _ => pure t
  | .genvar _ => pure Ty.int
  | .subr false t _ _ _ => pure t
  | .subr true _ _ _ _ => error s!"task '{n}' used in an expression"
  | .typedef _ | .classT _ => error s!"type '{n}' used as an expression"
  | .inst m => pure (.scope ("unit:" ++ m))
  | .intfInst i mp => pure (.intf i mp)
  | .intfArr t => pure t
  | .block id _ => pure (.scope id)
  | .svaDecl _ => error s!"sequence or property '{n}' used in an expression"
  | .nettype .. => error s!"nettype '{n}' used in an expression"
  | .interconnect t => do
    unless (← get).inConn do
      error s!"interconnect net '{n}' used in an expression: it can only be connected to ports (6.6.8)"
    pure t
  | .letDecl _ => error s!"let '{n}' used as a prefix (11.12)"
  | .letActual e => pure e.ann
  | .funBody _ => error s!"'{n}' is not a value"

/-- Bit-stream types (6.24.3): integral, packed and string types, and
unpacked arrays, structures and classes of them, including dynamically
sized arrays. -/
def Ty.isBitStream : Ty → Bool
  | .string | .cls _ => true
  | .unpacked e _ => e.isBitStream
  | .struct _ _ false _ ms => ms.toList.attach.all fun ⟨m, _⟩ => m.2.isBitStream
  | t => t.isIntegral
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have := Members.sizeOf_lt_of_mem_toList ‹_›; simp_all; omega)

/-- The number of bits of a value of a bit-stream type, if it is the same
for all values (no dynamically sized parts, strings or classes). -/
def Ty.streamBits? : Ty → Option Nat
  | .unpacked e (.range r) => e.streamBits?.map (r.width * ·)
  | .unpacked .. | .string | .cls _ => none
  | .struct _ .struct false _ ms =>
    ms.toList.attach.foldl (fun acc ⟨(_, t), _⟩ => do pure ((← acc) + (← t.streamBits?))) (some 0)
  | .struct _ _ false _ ms =>
    -- an unpacked union streams its first member (11.4.14.1)
    match ms with
    | .cons _ t _ => t.streamBits?
    | .nil => some 0
  | t => if t.isIntegral then some t.width else none
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have := Members.sizeOf_lt_of_mem_toList ‹_›; simp_all; omega)

/-- Does a value of a bit-stream type have 4-state parts? -/
def Ty.streamFs : Ty → Bool
  | .unpacked e _ => e.streamFs
  | .struct _ _ false _ ms => ms.toList.attach.any fun ⟨m, _⟩ => m.2.streamFs
  | .string | .cls _ => false
  | t => t.fs
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have := Members.sizeOf_lt_of_mem_toList ‹_›; simp_all; omega)

/-- The type of the stream produced by a streaming concatenation whose
items have the types `ts` (11.4.14): a bit vector if its width is known
statically, otherwise a queue of bits. -/
def streamTy (ts : List Ty) : Ty :=
  let fs := ts.any Ty.streamFs
  match ts.foldl (fun acc t => do pure ((← acc) + (← t.streamBits?))) (some 0) with
  | some w => .bv w false fs
  | none => .unpacked (.logic fs false []) .queue

/-- Is `e` a streaming concatenation? -/
def Expr.isStream : Expr α → Bool
  | .stream .. => true
  | _ => false

/-- Whether a constant expression has a literal with x or z digits (as
the value of an enum name, 6.19). -/
def hasXZ : Expr α → Bool
  | .lit _ (.int l) => l.digits.any fun c => c == 'x' || c == 'X' || c == 'z' || c == 'Z' || c == '?'
  | .lit _ (.unbased c) => c == 'x' || c == 'X' || c == 'z' || c == 'Z'
  | .concat _ es => es.any hasXZ
  | .repl _ _ es => es.any hasXZ
  | _ => false

/-- Whether a predicate contains a pattern match `e matches p` (12.6). -/
def Expr.hasMatch : Expr α → Bool
  | .matchPat .. => true
  | .guarded _ l r => l.hasMatch || r.hasMatch
  | _ => false

/-- The pattern identifiers of a pattern (12.6), in textual order. -/
def patternVars : Expr α → List String
  | .patVar _ n => [n]
  | .tagged _ _ x => patternVars x
  | .pattern _ items => items.flatMap patternVars
  | .keyMember _ _ x => patternVars x
  | _ => []

/-- Index types of the dimensions of an array, slowest varying first, for
`foreach` (12.7.3). -/
def foreachDims : Ty → List Ty
  -- the loop variable of an associative dimension has the index type (12.7.3)
  | .unpacked e (.assoc k) => (if k matches .void then Ty.int else k) :: foreachDims e
  | .unpacked e _ => Ty.int :: foreachDims e
  | .logic _ _ ds => ds.map fun _ => Ty.int
  | .packedArr _ ds => ds.map fun _ => Ty.int
  | .string => [Ty.int]
  | _ => []

/-! ## Constraints (18.5) -/

/-- A name for a variable of a constraint in error messages. -/
def consName : Expr α → String
  | .ident _ none n => n
  | .ident _ (some s) n => s ++ "::" ++ n
  | .member _ b f => consName b ++ "." ++ f
  | .select _ b i => consName b ++ "[" ++ Show.expr i ++ "]"
  | .methodCall _ b n [] => consName b ++ "." ++ n ++ "()"
  | e => Show.expr e

/-- Is `e` a `constraint_primary` (A.1.10): a variable with selects and
members, or the `size()` of an array (18.5.9)? -/
def isConsPrimary : Expr Pos → Bool
  | .ident .. => true
  | .select _ b _ | .range _ b _ _ | .indexed _ b _ _ _ | .member _ b _ => isConsPrimary b
  | .methodCall _ b "size" [] => isConsPrimary b
  | _ => false

/-- The immediate subexpressions of an expression are smaller than it. -/
theorem Expr.sizeOf_lt_of_mem_children [SizeOf α] {e c : Expr α} (h : c ∈ e.children) :
    sizeOf c < sizeOf e := by
  cases e <;> simp only [Expr.children, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    first
    | (rcases h with rfl | rfl | rfl <;> simp <;> omega)
    | (rcases h with rfl | h
       · simp; omega
       · have := List.sizeOf_lt_of_mem h; simp; omega)
    | (have := List.sizeOf_lt_of_mem h; simp; omega)
    | (subst h; simp; omega)
    | exact absurd h (by simp)

/-- An operator with side effects (`++`, `--`, an assignment operator) in
a constraint expression (18.5). -/
def sideEffect? (e : Expr α) : Option (Expr α) :=
  match e with
  | .incDec .. | .assign .. => some e
  | .withCall .. => none
  | e' => e'.children.attach.findSome? fun ⟨c, _⟩ => sideEffect? c
decreasing_by exact Expr.sizeOf_lt_of_mem_children ‹_›

/-- A cycle in the variable ordering given by the `solve ... before`
items (18.5.9): the edges are pairs of names; returns the pair whose
addition closes a cycle. -/
def solveCycle? (edges : List (String × String)) : Option (String × String) := Id.run do
  let mut seen : List (String × String) := []
  for (x, y) in edges do
    -- does `y` reach `x` already?
    let rec reach (fuel : Nat) (frontier visited : List String) : Bool :=
      match fuel with
      | 0 => false
      | f + 1 =>
        if frontier.contains x then true
        else
          let next := (seen.filter fun (a, b) => frontier.contains a && !visited.contains b).map (·.2)
          if next.isEmpty then false else reach f next (visited ++ next)
    if x == y || reach (edges.length + 1) [y] [y] then return some (x, y)
    seen := seen ++ [(x, y)]
  return none

/-- Run `m` in a new scope if `b` holds: the scope of the pattern
identifiers of a predicate (12.6.2, 12.6.3). -/
def scopedIf (b : Bool) (m : TC α) : TC α := if b then withScope m else m

/-! ### Type references (6.23) -/

/-- Is `e` a type reference `type(...)` as an operand (see the parser's
`typeRefPrimary`)? -/
def Expr.isTypeRef : Expr α → Bool
  | .sysCall _ "$type" [_] | .sysCall _ "$typeof" [_] => true
  | _ => false

/-- The data type encoded by the parser's `classScopeType` /
`typeRefPrimary`: simple types, integral vector types with signing and
packed ranges, type names with packed ranges, virtual interfaces. -/
def typeRefData? : Expr Pos → Option (DataType Pos)
  | .typeArg _ (.vec k) => some (.vec k none [])
  | .typeArg _ (.atom k) => some (.atom k none)
  | .typeArg _ (.real k) => some (.real k)
  | .typeArg _ .string => some .string
  | .castSign _ sg (.typeArg _ (.vec k)) => some (.vec k (some sg) [])
  | .castSign _ sg (.typeArg _ (.atom k)) => some (.atom k (some sg))
  | .ident _ s n => some (.named s n [] [])
  | .range _ b m l => match typeRefData? b with
    | some (.vec k sg ds) => some (.vec k sg (ds ++ [.range m l]))
    | some (.named s n [] ds) => some (.named s n [] (ds ++ [.range m l]))
    | _ => none
  | .sysCall _ "$virtual" [.ident _ none i] => some (.virtualIntf i [] none)
  | .sysCall _ "$virtual" [.member _ (.ident _ none i) m] => some (.virtualIntf i [] (some m))
  | _ => none

/-- Matching types (6.22.1), for comparisons of type references (6.23):
identical types, and an integer atom type and a vector type `[w-1:0]` of
the same width, signedness and state values (6.22.1 d). -/
def Ty.matching (a b : Ty) : Bool :=
  let atomVec : Ty → Ty → Bool
    | .atom k s, .logic fs s' [r] =>
      s == s' && fs == k.fourState && r.msb == k.width - 1 && r.lsb == 0
    | _, _ => false
  decide (a = b) || atomVec a b || atomVec b a

/-- Does a typed expression contain a hierarchical reference (23.6), a
member select of a scope? -/
def hasHierRef : Expr Ty → Bool
  | .member _ b _ => (b.ann matches .scope _) || hasHierRef b
  | .select _ b i => hasHierRef b || hasHierRef i
  | .range _ b m l => hasHierRef b || hasHierRef m || hasHierRef l
  | .indexed _ b s _ w => hasHierRef b || hasHierRef s || hasHierRef w
  | .unary _ _ x => hasHierRef x
  | .binary _ _ l r => hasHierRef l || hasHierRef r
  | .cond _ c t f => hasHierRef c || hasHierRef t || hasHierRef f
  | .concat _ es | .call _ _ _ es | .sysCall _ _ es => es.any hasHierRef
  | .methodCall _ o _ es => hasHierRef o || es.any hasHierRef
  | _ => false

/-- The literal `1'b1` or `1'b0`. -/
def bitLitExpr (p : Pos) (b : Bool) : Expr Pos :=
  .lit p (.int { size := some 1, based := true, signed := false, base := .bin,
                 digits := if b then "1" else "0" })
/-! ## Constant functions (13.4.3) -/

/-- The constant function call being interpreted. -/
structure FCtx where
  depth : Nat
  ret   : Ty
  name  : String
  deriving Inhabited

/-- The integer value of a constant of type `t` (an integral value
without x/z bits, interpreted with the signedness of `t`; a real value
rounded, 6.12.2). -/
def constInt (v : Sim.Val) (t : Ty) : TC Int :=
  match v with
  | .bv x =>
    if x.b != 0 then error "a constant expression with x or z bits where a known value is needed"
    else return x.toIntS t.signed
  | .real r => return Sim.floatToInt r
  | .str s => return (Sim.BV.ofStr s).a
  | _ => error s!"a constant expression of type {describe t} where an integral value is needed"

/-- Record the declaration of function `f` of the current scope, for
constant function calls (13.4.3); and of task `f`, for the check of the
task calls of `always_comb`, `always_latch` and `always_ff` procedures
(9.2.2.2.2, 9.2.2.4). -/
def registerFunBody (f : Subroutine Pos) : TC Unit := do
  let n := funBodyName f.name
  if (← currentScope).contains n then return
  let k ← freshUid
  let env ← get
  let fd : FunDecl := { f, scopeId := env.scopeIds.headD 0, pkg := env.curPackage.map (·.1) }
  modify fun e => { e with funDecls := e.funDecls.insert k fd }
  declare n (.funBody k)

/-- Record the declaration of the static function `f` of the class
specialization `key`, declared in the scopes `declScopes`, in the
current scope (the members of the class), for constant function calls
(13.4.3, 13.8). -/
def registerMethodBody (f : Subroutine Pos) (key : String) (declScopes : List Scope) :
    TC Unit := do
  if f.isTask then return
  let n := funBodyName f.name
  if (← currentScope).contains n then return
  let k ← freshUid
  let fd : FunDecl := { f, scopeId := 0, pkg := none, cls := some key, clsScopes := declScopes }
  modify fun e => { e with funDecls := e.funDecls.insert k fd }
  declare n (.funBody k)

/-! ## Substitution of actual arguments (F.4.1) -/

mutual
/-- Replace the identifiers `n` with `σ n`. -/
def substExpr (σ : String → Option (Expr Pos)) : Expr Pos → Expr Pos
  | e@(.ident _ none n) => (σ n).getD e
  | e@(.lit ..) | e@(.ident ..) | e@(.dollar _) | e@(.typeArg ..) | e@(.empty _) => e
  | .select a b i => .select a (substExpr σ b) (substExpr σ i)
  | .range a b m l => .range a (substExpr σ b) (substExpr σ m) (substExpr σ l)
  | .indexed a b s u w => .indexed a (substExpr σ b) (substExpr σ s) u (substExpr σ w)
  | .member a b f => .member a (substExpr σ b) f
  | .unary a o x => .unary a o (substExpr σ x)
  | .binary a o l r => .binary a o (substExpr σ l) (substExpr σ r)
  | .cond a c t e => .cond a (substExpr σ c) (substExpr σ t) (substExpr σ e)
  | .inside a x s => .inside a (substExpr σ x) (s.map (substExpr σ))
  | .concat a es => .concat a (es.map (substExpr σ))
  | .repl a n es => .repl a (substExpr σ n) (es.map (substExpr σ))
  | .call a s n es => .call a s n (es.map (substExpr σ))
  | .sysCall a n es => .sysCall a n (es.map (substExpr σ))
  | .castSimple a t x => .castSimple a t (substExpr σ x)
  | .castPrimary a t x => .castPrimary a (substExpr σ t) (substExpr σ x)
  | .castSign a s x => .castSign a s (substExpr σ x)
  | .castConst a x => .castConst a (substExpr σ x)
  | .newCopy a x => .newCopy a (substExpr σ x)
  | .pattern a es => .pattern a (es.map (substExpr σ))
  | .keyMember a n x => .keyMember a n (substExpr σ x)
  | .keyDefault a x => .keyDefault a (substExpr σ x)
  | .keyIndex a k x => .keyIndex a (substExpr σ k) (substExpr σ x)
  | .incDec a o x => .incDec a o (substExpr σ x)
  | .assign a o l r => .assign a o (substExpr σ l) (substExpr σ r)
  | .rangeItem a l h => .rangeItem a (substExpr σ l) (substExpr σ h)
  | .methodCall a o n es => .methodCall a (substExpr σ o) n (es.map (substExpr σ))
  | .newObj a c es => .newObj a c (es.map (substExpr σ))
  | .newArray a n es => .newArray a (substExpr σ n) (es.map (substExpr σ))
  | .uconcat a es => .uconcat a (es.map (substExpr σ))
  | .stream a l sl es => .stream a l (substExpr σ sl) (es.map (substExpr σ))
  | .tagged a m x => .tagged a m (substExpr σ x)
  | .withCall a o n i w => .withCall a (substExpr σ o) n i (substExpr σ w)
  | e@(.patVar ..) | e@(.patWild _) => e
  | .matchPat a e p => .matchPat a (substExpr σ e) (substExpr σ p)
  | .guarded a l r => .guarded a (substExpr σ l) (substExpr σ r)
end


/-- The identifiers `[scope::]n` of an expression, with their annotations
(outside the `with` clauses of array methods, whose iterator is bound). -/
def Expr.idents : Expr α → List (α × Option String × String)
  | .ident a s n => [(a, s, n)]
  | .lit .. | .dollar _ | .typeArg .. | .empty _ | .patVar .. | .patWild _ => []
  | .select _ b i => b.idents ++ i.idents
  | .range _ b m l => b.idents ++ m.idents ++ l.idents
  | .indexed _ b s _ w => b.idents ++ s.idents ++ w.idents
  | .member _ b _ => b.idents
  | .unary _ _ x | .castSimple _ _ x | .castSign _ _ x | .castConst _ x | .newCopy _ x
  | .keyMember _ _ x | .keyDefault _ x | .incDec _ _ x | .tagged _ _ x => x.idents
  | .binary _ _ l r | .castPrimary _ l r | .keyIndex _ l r | .assign _ _ l r
  | .rangeItem _ l r | .matchPat _ l r | .guarded _ l r => l.idents ++ r.idents
  | .cond _ c t e => c.idents ++ t.idents ++ e.idents
  | .inside _ x xs => x.idents ++ xs.flatMap Expr.idents
  | .repl _ n xs => n.idents ++ xs.flatMap Expr.idents
  | .newArray _ n xs => n.idents ++ xs.flatMap Expr.idents
  | .stream _ _ n xs => n.idents ++ xs.flatMap Expr.idents
  | .concat _ xs | .call _ _ _ xs | .sysCall _ _ xs | .pattern _ xs | .newObj _ _ xs
  | .uconcat _ xs => xs.flatMap Expr.idents
  | .methodCall _ o _ xs => o.idents ++ xs.flatMap Expr.idents
  | .withCall _ o _ _ _ => o.idents

/-- A data type whose meaning does not depend on the scope (no names). -/
def DataType.closed : DataType Pos → Bool
  | .atom .. | .real _ | .string => true
  | .vec _ _ ds | .implicit _ ds => ds.all fun
    | .range m l => m.idents.isEmpty && l.idents.isEmpty
    | _ => false
  | _ => false

/-- The function called by `[s::]n` in a constant expression, if it is
a constant function (13.4.3): its return type and declaration. -/
def constCallCheck' (s : Option String) (n : String) : TC (Ty × Nat × FunDecl) := do
  let env ← get
  -- a class scope `C::` (also the default specialization `C#()::`) was
  -- checked when the call was typed (8.25.1)
  let inClass := s.any fun p => (env.classes.get? p).isSome || (resolveScope? env p).any (env.classes.contains ·)
  let look {α} (m : TC α) : TC α := if inClass then adorned m else m
  let ret ← match ← look (lookupSubr s n) with
    | some (.subr false ret _ _ _) => pure ret
    | some (.subr true ..) => error s!"task '{n}' called in a constant expression (13.4.3)"
    | _ => error s!"'{n}' is not a function"
  let some (.funBody k) ← look (lookup s (funBodyName n)) | do
    -- a method of a class that is not static (8.10)
    let cls? : Option String := match s with
      | some p => if (env.classes.get? p).isSome then some p else
          (resolveScope? env p).filter (env.classes.contains ·)
      | none => env.curClass.filter fun c => (memberDecl? env c n).isSome
    if let some c := cls? then
      if let some (d, _) := memberDecl? env c n then
        error s!"the method '{n}' of class '{d}' is not static: only static methods of classes are constant functions (13.4.3, 8.10)"
    error s!"the function '{n}' cannot be called in a constant expression: only functions of the calling design element, a package or the compilation unit are constant functions (13.4.3)"
  let some fd := (← get).funDecls.get? k | error s!"unknown function '{n}'"
  for p in fd.f.ports do
    unless p.dir == .input do
      let d := match p.dir with
        | .output => "output" | .inout => "inout" | _ => "ref"
      error s!"the function '{n}' has the {d} argument '{p.d.name}': it cannot be called in a constant expression (13.4.3)"
  return (ret, k, fd)

def constCallCheck (s : Option String) (n : String) : TC Unit := do
  let _ ← constCallCheck' s n

/-- The names `f` of the unscoped function calls `f(...)` of an
expression (in its operators, selects and arguments). -/
def callNames : Expr Pos → List String
  | .call _ none n es => n :: es.flatMap callNames
  | .call _ _ _ es | .sysCall _ _ es | .concat _ es => es.flatMap callNames
  | .unary _ _ x | .castSimple _ _ x | .castSign _ _ x | .castConst _ x
  | .member _ x _ => callNames x
  | .binary _ _ l r | .castPrimary _ l r | .select _ l r => callNames l ++ callNames r
  | .cond _ c t f | .range _ c t f => callNames c ++ callNames t ++ callNames f
  | .repl _ n es => callNames n ++ es.flatMap callNames
  | .methodCall _ o _ es => callNames o ++ es.flatMap callNames
  | _ => []

/-- Whether `e` contains a call of a user function. -/
def hasCall : Expr Pos → Bool
  | .call .. => true
  | .unary _ _ x => hasCall x
  | .binary _ _ l r => hasCall l || hasCall r
  | .cond _ c t f => hasCall c || hasCall t || hasCall f
  | _ => false

/-- The actual arguments of a `let` instance (11.12), positional or by
name `.x(e)`, for each formal; `none` for an omitted one. -/
def letArgs (li : LetInfo) (as : List (Expr Pos)) : TC (List (Option (Expr Pos))) := do
  let what := s!"let '{li.name}'"
  let (pos, named) := as.partition (!· matches .keyMember ..)
  if pos.length > li.ports.length then error s!"too many arguments to {what} (11.12)"
  let mut slots : Array (Option (Expr Pos)) := (pos.map fun
    | .empty _ => none
    | a => some a).toArray ++ (List.replicate (li.ports.length - pos.length) none).toArray
  for a in named do
    let .keyMember p n x := a | pure ()
    match li.ports.findIdx? (·.1 == n) with
    | none => withPos p (error s!"{what} has no formal argument '{n}' (11.12)")
    | some j =>
      if j < pos.length || slots[j]!.isSome then
        withPos p (error s!"argument '{n}' of {what} is bound twice (11.12)")
      slots := slots.set! j (if x matches .empty _ then none else some x)
  for ((n, _, d), a) in li.ports.zip slots.toList do
    if a.isNone && d.isNone then
      error s!"missing argument '{n}' of {what}, which has no default (11.12)"
  return slots.toList

/-- A `let` instance with its arguments substituted into the body, for
constant evaluation. -/
def letSubst (k : Nat) (as : List (Expr Pos)) : TC (Expr Pos) := do
  let some li := (← get).lets.get? k | error "unknown let declaration"
  let slots ← letArgs li as
  let binds := (li.ports.zip slots).map fun ((n, _, d), a) => (n, (a <|> d).getD (.empty {}))
  return substExpr (fun n => binds.lookup n) li.body

/-- Does `e` have no self-determined type, so that it takes its type from
the context (10.8, 10.9, 11.9): an assignment pattern, a tagged union
expression, or a conditional with such an operand? -/
def needsTarget : Expr Pos → Bool
  | .pattern .. | .tagged .. => true
  | .cond _ _ t f => needsTarget t || needsTarget f
  | _ => false

def checkIntegral (what : String) (e : Expr Ty) : TC Unit := do
  unless e.ann.isIntegral do error s!"{what} has non-integral type {describe e.ann}"

/-- The arguments of `get_coverage` and `get_inst_coverage` of a
covergroup, coverpoint or cross (19.8): none, or the two arguments
`covered_bins` and `total_bins`, variables of type `int` that are passed
by reference. -/
def coverageArgs (n : String) (ts : List (Expr Ty)) : TC Unit := do
  let given := ts.filter (!· matches .empty _)
  unless given.isEmpty || given.length == 2 do
    error s!"method '{n}' takes no arguments, or the two arguments 'covered_bins' and 'total_bins' (19.8)"
  for t in given do
    let isVar := match t with
      | .ident .. | .select .. | .member .. => true
      | _ => false
    unless isVar && t.ann == Ty.int do
      error s!"the arguments of '{n}' are passed by reference: a variable of type int is expected, not an expression of type {describe t.ann} (19.8)"

/-- A call `k::n(...)` with a class scope `k` that is a covergroup type
(or one of its coverpoints or crosses): only `get_coverage` is a method
of the type (19.8); `ts` are its typed arguments. -/
def coverScopeCall (sc : Option String) (n : String) (ts : List (Expr Ty)) : TC Unit := do
  let some k := sc | return
  let some l := ((← get).classes.get? k).bind (·.cover) | return
  unless n == "get_coverage" do
    error s!"'{n}' is a method of the instances of the {l.text} '{k}': only 'get_coverage' can be called on the type (19.8)"
  coverageArgs n ts

/-- The scope of a subroutine for hierarchical references to its
variables (23.6), as registered by the elaborator of the subroutine: the
subroutine `n` of the scope `sc` (`unit:M` or a block id), or for
`sc = none` the innermost one visible by name. -/
def subrScopeId? (sc : Option String) (n : String) : TC (Option String) := do
  let env ← get
  let cands := match sc with
    | some id =>
      if id.startsWith "unit:" then [unitBase (id.drop 5).toString ++ "." ++ n] else [id ++ "." ++ n]
    | none =>
      let path := env.path.reverse
      (List.range (path.length + 1)).reverse.map fun k =>
        String.intercalate "." (path.take k ++ [n])
  return cands.find? env.blockScopes.contains

/-- Look up a member `f` of a scope, interface, or class. -/
def memberSym (t : Ty) (f : String) : TC (Option Sym) := do
  let env ← get
  match t with
  | .scope "$root" =>
    if (env.units.get? f).isSome then return some (.inst f) else return none
  | .scope id =>
    match scopeMembers env id with
    | some sc => return sc.get? f
    | none => error s!"hierarchical reference into '{id}', which is not elaborated yet (23.6)"
  | .intf i mp =>
    match env.units.get? i with
    | some u =>
      match u.scope with
      | some sc =>
        -- `bus.mp` selects a modport of an interface instance (25.5)
        if mp.isNone && (u.modports.lookup f).isSome then
          return some (.intfInst i (some f))
        if let some m := mp then
          let some ports := u.modports.lookup m | error s!"interface '{unitBase i}' has no modport '{m}'"
          -- a subroutine of the interface only if the modport imports it
          -- (25.5, 25.7)
          -- parameters, types and enum constants of the interface are not
          -- restricted by a modport (25.5 lists the ports and subroutines)
          let restricted := match sc.get? f with
            | some (.param ..) | some (.typedef _) | some (.enumConst ..) | some (.constVar _) => false
            | _ => true
          if restricted && !(ports.any (·.2 == f)) then
            error s!"'{f}' is not in modport '{unitBase i}.{m}' (25.5)"
        return sc.get? f
      | none => error s!"interface '{unitBase i}' is not elaborated yet"
    | none => error s!"unknown interface '{i}'"
  | .cls c => return classMember? env c f
  | _ => return none

/-- The qualifiers of the class property `n` that a name in a constraint
denotes: `cc` is the class whose properties are the random variables and
the length of the scope stack whose innermost scope is the class scope;
names declared in inner scopes (loop variables) are not properties. -/
def consMember? (cc : Option (String × Nat)) (n : String) : TC (Option Quals) := do
  let some (k, depth) := cc | return none
  let env ← get
  let i := env.scopes.length - depth
  if (env.scopes.take i).any (·.contains n) then return none
  unless env.scopes[i]?.any (·.contains n) do return none
  return (memberDecl? env k n).map (·.2)

/-- The name and qualifiers of the class property that the variable
reference `e` of a constraint denotes (an element, slice or the size of a
property denotes the property). -/
def consVar? (cc : Option (String × Nat)) (e : Expr Ty) : TC (Option (String × Quals)) := do
  match e with
  | .ident _ none n => return (← consMember? cc n).map (n, ·)
  | .member _ b f =>
    match b.ann with
    | .cls k => return (memberDecl? (← get) k f).map fun (_, q) => (f, q)
    | _ => return none
  | .select _ b _ | .range _ b _ _ | .indexed _ b _ _ _ => consVar? cc b
  | .methodCall _ b "size" [] => consVar? cc b
  | _ => return none

/-- The `solve ... before` items of constraint blocks have no circular
dependencies (18.5.9). -/
def checkSolveOrder (cs : List (ConstraintItem Pos)) : TC Unit := do
  let mut edges := []
  for c in cs do
    if let .solve b f := c then
      for x in b do
        for y in f do
          edges := edges ++ [(consName x, consName y)]
          if let some (x', y') := solveCycle? edges then
            withPos y.ann <| error (if x' == y' then
                s!"circular variable ordering: '{x'}' is solved before itself (18.5.9)"
              else s!"circular variable ordering: '{x'}' is solved before '{y'}', which is solved before '{x'}' (18.5.9)")


/-- A variable or net that the would-be constant expression `e` refers
to, outside the arguments of system functions (whose arguments, such as
that of `$bits`, need not be constant, 20.6), if any (11.2.1). -/
def nonConstRef? (e : Expr Pos) : TC (Option String) := do
  match _he : e with
  | .ident _ s n =>
    match ← lookup s n with
    | some (.var ..) | some (.constVar _) => return some n
    | _ => return none
  | .unary _ _ x => nonConstRef? x
  | .binary .. | .cond .. | .concat .. | .repl .. | .select .. | .range .. | .indexed ..
  | .call _ none _ _ =>
    -- the first of the operands (`e.children` lists them in order)
    for _h : x in e.children do
      if let some n ← nonConstRef? x then return some n
    return none
  | .castSimple _ _ x | .castSign _ _ x | .castConst _ x => nonConstRef? x
  | _ => return none
termination_by sizeOf e
decreasing_by
  all_goals first
    | (subst_vars; exact Expr.sizeOf_lt_of_mem_children ‹_›)
    | decreasing_tactic

/-- The first parameter without a value (a parameter port without a
default, 6.20.1) that `e` refers to, with its position. -/
def noValueRef? (e : Expr Pos) : TC (Option (Pos × String)) := do
  match _he : e with
  | .ident p s n =>
    match ← lookup s n with
    | some (.param _ none) => return some (p, n)
    | _ => return none
  | .unary _ _ x => noValueRef? x
  | .binary .. | .cond .. | .concat .. | .repl .. | .select .. | .range .. | .indexed ..
  | .call _ none _ _ | .sysCall .. =>
    -- the first of the operands (`e.children` lists them in order)
    for _h : x in e.children do
      if let some r ← noValueRef? x then return some r
    return none
  | .castSimple _ _ x | .castSign _ _ x | .castConst _ x => noValueRef? x
  | _ => return none
termination_by sizeOf e
decreasing_by
  all_goals first
    | (subst_vars; exact Expr.sizeOf_lt_of_mem_children ‹_›)
    | decreasing_tactic

/-- Run the evaluation `m` of `e`; the error that a parameter without a
value is not a constant is reported at the parameter in `e`. -/
def atNoValue (e : Expr Pos) (m : TC α) : TC α :=
  tryCatch m fun msg => do
    if let some (p, n) ← noValueRef? e then
      if msg.endsWith s!"'{n}' is not a constant" then
        withPos p (error s!"'{n}' is not a constant")
    throw msg

/-- A `randc` variable referenced in `e`. -/
def randcRef? (cc : Option (String × Nat)) (e : Expr Ty) : TC (Option String) := do
  match e with
  | .ident _ none n =>
    if let some q ← consMember? cc n then if q.isRandc then return some n
  | .member _ b f =>
    if let .cls k := b.ann then
      if let some (_, q) := memberDecl? (← get) k f then if q.isRandc then return some f
  | _ => pure ()
  for _h : c in e.children do
    if let some r ← randcRef? cc c then return some r
  return none
termination_by sizeOf e
decreasing_by exact Expr.sizeOf_lt_of_mem_children ‹_›

/-! ## The elaboration functions

Constant evaluation, constant function calls, data types, class
specializations and expressions are mutually recursive, and their
recursion follows the design rather than the syntax tree (a constant
function call types and runs the body of the function, a class
specialization elaborates the class).  They are defined in `F` with a
fuel argument: each call passes one less, and a call without fuel is an
error.  The fuel `elabFuel` bounds the depth of the nesting of these calls;
it is far beyond what the stack allows, so the bound is never reached.  The
functions with the original names and signatures follow the block. -/

/-- The bound of the nesting of the elaboration functions (an
implementation limit that is never reached: the stack is exhausted much
earlier). -/
def elabFuel : Nat := 1 <<< 40

/-- The error of an elaboration function without fuel. -/
def elabOutOfFuel : TC α :=
  error s!"the elaboration nests deeper than {elabFuel} calls (an implementation limit)"

/-- The annotated expressions of a typed statement of a constant function,
for the run-time check (`exprCheck`): the expression and the labels of a
`case` are checked together (`caseRoot`, 12.5). -/
def cstmtExprs (s : CEval.CStmt) : List (Expr Ann) :=
  match s with
  | .skip | .fail _ | .brk | .cont | .ret none => []
  | .at _ s => cstmtExprs s
  | .assign l _ r => [l, r]
  | .incDec _ x => [x]
  | .eval x => [x]
  | .ret (some x) => [x]
  | .ifs c t e => c :: cstmtExprs t ++ cstmtExprs e
  | .case _ _ e items d =>
    caseRoot e (items.flatMap (·.1)) ++
      (items.attach.flatMap fun ⟨p, _⟩ => cstmtExprs p.2) ++ cstmtExprs d
  | .block ds b => ds.filterMap (·.init) ++ b.attach.flatMap fun ⟨x, _⟩ => cstmtExprs x
  | .forLoop ds i c st b =>
    ds.filterMap (·.init) ++ (i.attach.flatMap fun ⟨x, _⟩ => cstmtExprs x) ++ c.toList ++
      (st.attach.flatMap fun ⟨x, _⟩ => cstmtExprs x) ++ cstmtExprs b
  | .whileLoop c b => c :: cstmtExprs b
  | .doWhile b c => c :: cstmtExprs b
  | .repeatLoop c b => c :: cstmtExprs b
  | .foreach c _ b => c :: cstmtExprs b
  | .forever b => cstmtExprs b
termination_by sizeOf s
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (rename_i h; have := List.sizeOf_lt_of_mem h; omega)
    | (rename_i p h; have := List.sizeOf_lt_of_mem h; cases p; simp_all; omega)

/-- Record the first violation of the run-time check among the
expressions `es` of the constant function `f` (`Env.invalid`). -/
def checkConstExprs (f : String) (es : List (Expr Ann)) : TC Unit := do
  if (← get).invalid.isSome then return
  for x in es do
    if let some r := exprCheck .none x then
      modify fun env => { env with
        invalid := some s!"in constant function '{f}', an annotated expression violates {r}" }
      return

/-! ## Parameters of instances created by bind directives (23.11) -/

/-- The instance created by a bind directive (23.11) that the
hierarchical name `e` goes through: its key in
`DefparamState.boundNames`, and its name. -/
def boundLink? (env : Env) : Expr Ann → Option (String × String)
  | .member _ b n =>
    let u? : Option String := match b.ann.self with
      | .scope id => if id.startsWith "unit:" then some (unitBase (id.drop 5).toString) else none
      | .intf i _ => some (unitBase i)
      | _ => none
    match u? with
    | some u =>
      if env.dp.boundNames.contains s!"{u}.{n}" then some (s!"{u}.{n}", n) else boundLink? env b
    | none => boundLink? env b
  | .select _ b _ => boundLink? env b
  | .ident a none n =>
    match env.curUnit with
    | some (u, base) =>
      -- an instance of the unit being elaborated (not a local name)
      if (a.self matches .scope _ || a.self.intfArr?.isSome) && env.dp.boundNames.contains s!"{u}.{n}" &&
          env.scopes.findIdx? (·.contains n) == some (env.scopes.length - base - 1) then
        some (s!"{u}.{n}", n)
      else none
    | none => none
  | _ => none

/-- A hierarchical reference to a parameter of an instance created by a
bind directive is not used outside of that instance where a constant
expression is required (23.11).  `e` is a constant expression that is
evaluated in the elaboration of the design.  A reference inside of the
instance (`DefparamState.bindSelf`) is counted (`bindRefs`), for the
other instances of its specialization (`Items.instSpecF`). -/
def boundParamRefs (e : Expr Ann) : TC Unit := do
  if let .member _ b f := e then
    if b.ann.self matches .scope _ | .intf .. then
      let env ← get
      if let some (key, name) := boundLink? env b then
        let isParam ← try pure ((← memberSym b.ann.self f) matches some (.param ..)) catch _ => pure false
        if isParam then
          let msg := s!"'{consName e}': a hierarchical reference to a parameter of the instance '{name}' created by a bind directive cannot be used outside of that instance where a constant expression is required (23.11)"
          unless env.dp.underBind && env.dp.bindSelf == key do error msg
          modify fun x => { x with dp := { x.dp with bindRefs := x.dp.bindRefs + 1,
                                                     bindRefLast := (x.pos, key, msg) } }
  for _h : c in e.children do
    boundParamRefs c
termination_by sizeOf e
decreasing_by exact Expr.sizeOf_lt_of_mem_children ‹_›

namespace F

mutual

/-- Evaluate an annotated constant expression (11.2.1) at its final type
(11.6, 11.8.2); see `ConstEval.lean`. -/
def evalAnn (fuel : Nat) (ea : Expr Ann) : TC Sim.Val :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  -- in the elaboration of the design: no parameters of the instances
  -- that bind directives create (23.11)
  let env ← get
  if (env.select || env.fallback) && !env.unroll && !env.dp.boundNames.isEmpty then
    boundParamRefs ea
  CEval.evalA { call := constCall fuel 0, precheck := constCallCheck } ea
termination_by structural fuel

/-- Evaluate a self-determined constant expression: its value and its
self-determined type. -/
def evalConstV (fuel : Nat) (e : Expr Pos) : TC (Sim.Val × Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withPos e.ann do
  atNoValue e do
    let ea ← annSelf fuel e
    return (← evalAnn fuel ea, ea.ann.self)
termination_by structural fuel

/-- Evaluate a constant expression as in an assignment to type `t`
(10.7, 11.8.2): a value of type `t`. -/
def evalConstAt (fuel : Nat) (t : Ty) (e : Expr Pos) : TC Sim.Val :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withPos e.ann do
  atNoValue e do
    let ea ← annAssign fuel t e
    return Sim.convert (← evalAnn fuel ea) ea.ann.final t
termination_by structural fuel

/-- Evaluate a self-determined constant expression (11.2.1) whose value
is needed as an integer (ranges, sizes, replication counts, ...): at the
bit lengths of 11.6, then interpreted with the signedness of its type;
a real value is rounded (6.12.2). -/
def evalConst (fuel : Nat) (e : Expr Pos) : TC Int :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withPos e.ann do
  let (v, t) ← evalConstV fuel e
  constInt v t
termination_by structural fuel

/-- A call of a constant function (13.4.3) at nesting depth `depth`, with
the values of the actual arguments (`none` for an omitted one): the
function's body is interpreted in the scope of its declaration, with
its formal arguments and variables as local variables. -/
def constCall (fuel : Nat) (depth : Nat) (s : Option String) (n : String)
    (args : List (Option (Sim.Val × Ty))) : TC Sim.Val :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  if depth ≥ CEval.constDepthLimit then
    error s!"the recursion of constant function calls is deeper than {CEval.constDepthLimit} calls (13.4.3)"
  let (ret, k, fd) ← constCallCheck' s n
  let f := fd.f
  let memoKey := s!"{k}(" ++ String.intercalate "," (args.map fun
    | some (v, t) => valKey v t
    | none => "_") ++ ")"
  if let some v := (← get).constMemo.get? memoKey then return v
  let env ← get
  -- the scopes of the declaration: the enclosing scopes of the call down
  -- to the declaring scope, or the package of the function
  let (scs, ids, cp) ← match fd.cls, env.scopeIds.findIdx? (· == fd.scopeId), fd.pkg with
    | some key, _, _ =>
      -- a static method (13.8): the scope of its class specialization,
      -- in the scopes of the class declaration; while the declarations of
      -- the class are being elaborated, their scopes
      if (env.classes.get? key).any (·.members.contains (funBodyName n)) then
        let scs := classScope env key :: fd.clsScopes
        -- the ids of the enclosing scopes of the call that are those of
        -- the class declaration
        let ids := if env.scopeIds.length == env.scopes.length && env.scopes.length ≥ fd.clsScopes.length
          then env.scopeIds.drop (env.scopeIds.length - fd.clsScopes.length)
          else fd.clsScopes.map fun _ => 0
        pure (scs, 0 :: ids, env.curPackage)
      else pure (env.scopes, env.scopeIds, env.curPackage)
    | none, some i, _ => pure (env.scopes.drop i, env.scopeIds.drop i, env.curPackage)
    | none, none, some p =>
      match env.packages.lookup p with
      | some sc => pure ([sc] ++ env.scopes.getLast?.toList, [fd.scopeId] ++ env.scopeIds.getLast?.toList,
                         some (p, 1 + env.scopes.getLast?.toList.length))
      | none => error s!"the function '{n}' cannot be called in a constant expression here (13.4.3)"
    | none, none, none => error s!"the function '{n}' cannot be called in a constant expression here (13.4.3)"
  let w := s!"constant function '{n}'"
  -- the state restored after the call, without the memo, which the call
  -- updates in place (a memo also kept here would be copied)
  let memo := env.constMemo
  let env := { env with constMemo := {} }
  set { env with scopes := scs, scopeIds := ids, curPackage := cp, curClass := fd.cls,
                 constMemo := memo,
                 -- (not those that the instantiation of a bind directive
                 -- sees, 23.11)
                 dp := { env.dp with inBind := none },
                 localScope := none, redeclarable := {}, retTy := some ret,
                 where_ := if env.where_.contains w then env.where_ else w :: env.where_,
                 constSteps := if depth == 0 then 0 else env.constSteps }
  CEval.tick
  let r ← constRun fuel { depth, ret, name := n } f args
  let st ← get
  set { env with constSteps := if depth == 0 then env.constSteps else st.constSteps,
                 constMemo := st.constMemo.insert memoKey r }
  return r
termination_by structural fuel

/-- The hooks of the constant evaluator for the local variables `fr` of
a constant function. -/
def constHooks (fuel : Nat) (c : FCtx) (fr : CEval.Frame) : CEval.Hooks :=
  match fuel with
  | 0 =>
    { local? := fr.get?, inFun := true, call := (fun _ _ _ => elabOutOfFuel),
      precheck := (fun _ _ => elabOutOfFuel) }
  | fuel + 1 =>
  { local? := fr.get?, inFun := true, call := constCall fuel (c.depth + 1),
    precheck := constCallCheck }
termination_by structural fuel

def constCtx (fuel : Nat) (c : FCtx) : CEval.Ctx :=
  match fuel with
  | 0 =>
    { hooks := fun fr =>
        { local? := fr.get?, inFun := true, call := (fun _ _ _ => elabOutOfFuel),
          precheck := (fun _ _ => elabOutOfFuel) },
      ret := c.ret }
  | fuel + 1 => { hooks := constHooks fuel c, ret := c.ret }
termination_by structural fuel

/-- The body of a constant function, in a new scope for its formal
arguments and variables: the statements are typed once, then
interpreted. -/
def constRun (fuel : Nat) (c : FCtx) (f : Subroutine Pos) (args : List (Option (Sim.Val × Ty))) :
    TC Sim.Val :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withScope do
  let redecl (n : String) : Option (DataType Pos) := f.decls.findSome? fun
    | .var _ _ dt ds => if ds.any (·.name == n) then some dt else none
    | _ => none
  let mut fr : CEval.Frame := [{}]
  let mut i := 0
  for p in f.ports do
    let (_, t) ← elabType fuel ((redecl p.d.name).getD p.dt)
    let (_, us) ← unpackedDims fuel p.d.udims
    let t := us.foldr (fun d t => Ty.unpacked t d) t
    declare p.d.name (.var t false)
    let v ← match args[i]?, p.d.init with
      | some (some (v, vt)), _ => pure (Sim.convert v vt t)
      | _, some d => do
        let da ← annAssign fuel t d
        pure (Sim.convert (← withPos d.ann (CEval.evalA (constHooks fuel c fr) da)) da.ann.final t)
      | _, none => error s!"constant function '{c.name}': no value for the argument '{p.d.name}' (13.5.3)"
    fr := fr.decl p.d.name v
    i := i + 1
  if !(c.ret matches .void) then
    -- the implicit result variable (13.4.1)
    declare f.name (.var c.ret false)
    fr := fr.decl f.name (Sim.defaultVal c.ret)
  let ports := f.ports.map (·.d.name)
  for d in f.decls do
    let lds ← constDecl fuel d ports
    checkConstExprs f.name (lds.filterMap (·.init))
    fr ← CEval.declLocals (constCtx fuel c) fr lds
  let body ← f.body.mapM (constType fuel)
  checkConstExprs f.name (body.flatMap cstmtExprs)
  let (flow, fr1) ← CEval.execList (constCtx fuel c) fr body
  match flow with
  | .ret (some v) => return v
  | _ => return (fr1.get? f.name).getD (Sim.defaultVal c.ret)
termination_by structural fuel

/-- Type a declaration of a constant function or of a block in it, and
declare its names. -/
def constDecl (fuel : Nat) (d : Decl Pos) (skip : List String := []) : TC (List CEval.LocalDecl) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  match d with
  | .var isConst _ dt ds =>
    let (_, bt) ← elabType fuel dt
    let mut out := []
    for x in ds do
      if skip.contains x.name then continue
      let (_, us) ← unpackedDims fuel x.udims
      let t := us.foldr (fun d t => Ty.unpacked t d) bt
      let init ← match x.init with
        | some i => pure (some (← annAssign fuel t i))
        | none => pure none
      declare x.name (if isConst then .constVar t else .var t false)
      out := out ++ [{ name := x.name, ty := t, init }]
    return out
  | .param _ dt ds =>
    let mut out := []
    for x in ds do
      let some i := x.init | error s!"parameter '{x.name}' has no value"
      let (v, vt) ← evalConstV fuel i
      let (t, v) ← paramTyVal fuel dt v vt
      declare x.name (.param t (some v))
      out := out ++ [{ name := x.name, ty := t, init := none, val := some v }]
    return out
  | .typedef dt n ud _ =>
    let (_, t) ← elabType fuel dt (some n)
    let (_, us) ← unpackedDims fuel ud
    declare n (.typedef (us.foldr (fun d t => Ty.unpacked t d) t))
    return []
  | .import p item =>
    match (← get).packages.lookup p with
    | none => error s!"unknown package '{p}'"
    | some syms =>
      for (n, s) in syms.toList do
        if item.all (fun i => i == n || funBodyName i == n) && !(← currentScope).contains n then
          declare n s
      return []
  | _ => error "this declaration is not supported in a constant function (13.4.3)"
termination_by structural fuel

/-- An assignment `l op= r` in a constant function, typed. -/
def constAssignT (fuel : Nat) (l : Expr Pos) (op : AssignOp) (r : Expr Pos) : TC CEval.CStmt :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 =>
  withPos r.ann do
  let lt ← inferLvalue fuel l
  let rt ← inferWith fuel lt.ann r
  if op == .eq then
    if l.isStream then error "a streaming concatenation in a constant function is not supported"
    checkAssignE lt.ann rt
  if let some b := op.toBinOp? then
    if (binaryTy b lt.ann rt.ann).isNone then error "invalid operand types for an operator assignment"
  let fm ← formals
  return .at r.ann (.assign (propagateSelf fm lt) op (propagate fm (opAssignCtx op lt.ann rt.ann) rt))
termination_by structural fuel

/-- An expression used as a statement in a constant function: an
assignment, an increment or decrement, a function call, or a system
task (ignored, except for the elaboration severity tasks, 13.4.3). -/
def constExprT (fuel : Nat) (e : Expr Pos) : TC CEval.CStmt :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withPos e.ann do
  match e with
  | .assign _ op l r => constAssignT fuel l op r
  | .incDec _ op x =>
    let xt ← inferLvalue fuel x
    unless xt.ann.isNumeric do error s!"increment/decrement of type {describe xt.ann}"
    return .at e.ann (.incDec op (propagateSelf (← formals) xt))
  | .sysCall _ n as =>
    if n == "$fatal" || n == "$error" then
      let msg := match as.reverse.head? with
        | some (.lit _ (.str s)) => s!": {s}"
        | _ => ""
      return .at e.ann (.fail s!"{n} in a constant function{msg} (20.10.1)")
    if isSysTask n then return .skip
    return .at e.ann (.eval (← annSelf fuel e))
  | _ => return .at e.ann (.eval (← annSelf fuel e))
termination_by structural fuel

/-- Type a statement of a constant function (13.4.3). -/
def constType (fuel : Nat) (s : Stmt Pos) : TC CEval.CStmt :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  match s with
  | .null => return .skip
  | .blocking l op none r => constAssignT fuel l op r
  | .expr e _ => constExprT fuel e
  | .ifStmt _ cnd t e =>
    if cnd.hasMatch then return .fail "pattern matching in a constant function is not supported"
    let ca ← annSelf fuel cnd
    let e' ← match e with
      | some e => constType fuel e
      | none => pure .skip
    return .at cnd.ann (.ifs ca (← constType fuel t) e')
  | .caseStmt _ k ins e items =>
    if items.any (fun | .mk ls _ => ls.any (·.hasMatch)) then
      return .fail "pattern matching in a constant function is not supported"
    -- the expression and the labels at their common type (12.5)
    let et ← infer fuel e
    let lts ← items.mapM fun | .mk ls _ => ls.mapM fun l =>
      match l with
      | .rangeItem _ lo hi => do
        let lot ← infer fuel lo
        let hit ← infer fuel hi
        pure (Expr.rangeItem (cmpCtx lot.ann hit.ann) lot hit)
      | l => infer fuel l
    let fm ← formals
    let ct := lts.foldl (fun c ls => insideCtx c ls) et.ann
    let mut out := []
    let mut dflt := CEval.CStmt.skip
    for (it, ls) in items.zip lts do
      let .mk labels body := it
      let b ← constType fuel body
      if labels.isEmpty then dflt := b
      else out := out ++ [(propInside fm ct ls, b)]
    return .at e.ann (.case k ins (propagate fm (ctxOperand ct et.ann) et) out dflt)
  | .block _ none ds body =>
    withScope do
      let mut lds := []
      for d in ds do lds := lds ++ (← constDecl fuel d)
      return .block lds (← body.mapM (constType fuel))
  | .forLoop init cnd step body =>
    withScope do
      let mut lds := []
      let mut inits := []
      for it in init do
        match it with
        | .decl dt d =>
          let (_, t) ← elabType fuel dt
          let ia ← match d.init with
            | some i => pure (some (← annAssign fuel t i))
            | none => pure none
          declare d.name (.var t false)
          lds := lds ++ [{ name := d.name, ty := t, init := ia : CEval.LocalDecl }]
        | .assign l r => inits := inits ++ [← constAssignT fuel l .eq r]
      let ca ← match cnd with
        | some c => pure (some (← annSelf fuel c))
        | none => pure none
      let sa ← step.mapM (constExprT fuel)
      return .forLoop lds inits ca sa (← constType fuel body)
  | .whileLoop cnd body => return .at cnd.ann (.whileLoop (← annSelf fuel cnd) (← constType fuel body))
  | .doWhile body cnd => return .at cnd.ann (.doWhile (← constType fuel body) (← annSelf fuel cnd))
  | .repeatLoop n body => return .at n.ann (.repeatLoop (← annSelf fuel n) (← constType fuel body))
  | .forever body => return .forever (← constType fuel body)
  | .foreach arr vars body =>
    let aa ← annSelf fuel arr
    let dims := CEval.queryDims aa.ann.self
    if vars.length > dims.length then
      withPos arr.ann (error s!"foreach over {describe aa.ann.self} with {vars.length} loop variables (12.7.3)")
    withScope do
      for v in vars do
        if let some n := v then declare n (.var Ty.int false)
      return .at arr.ann (.foreach aa vars (← constType fuel body))
  | .ret _ none => return .ret none
  | .ret _ (some e) =>
    match (← get).retTy with
    | some t => return .at e.ann (.ret (some (← annAssign fuel t e)))
    | none => withPos e.ann (error "return with a value outside of a function")
  | .brk => return .brk
  | .cont => return .cont
  | .assertion .. => return .skip
  | .nonblocking .. => return .fail "a nonblocking assignment in a constant function (13.4.3)"
  | .block _ (some _) .. => return .fail "a fork in a constant function (13.4.3)"
  | .trigger _ | .ntrigger .. => return .fail "an event trigger in a constant function (13.4.3)"
  | _ => return .fail "this statement is not supported in a constant function (13.4.3)"
termination_by structural fuel

/-- The type and value of a value parameter declared with the data type
`dt` and given the value `v` of type `vt` (6.20.2): with an implicit type,
the type of the value (with the given signedness); otherwise the value
converted to the declared type. -/
def paramTyVal (fuel : Nat) (dt : DataType Pos) (v : Sim.Val) (vt : Ty) : TC (Ty × Sim.Val) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  match dt with
  | .implicit none [] => return (vt, v)
  | .implicit (some s) [] =>
    let t := Ty.bv vt.width (s == .signed) vt.fs
    return (t, Sim.convert v vt t)
  | _ =>
    let (_, t) ← elabType fuel dt
    return (t, Sim.convert v vt t)
termination_by structural fuel

/-- If `e` names a type (typedef, type parameter, class), return it. -/
def typeName? (fuel : Nat) (e : Expr Pos) : TC (Option Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  match e with
  | .ident _ s n =>
    match ← lookup s n with
    | some (.typedef t) => return some t
    | some (.classT c) => return some (.cls c)
    | _ => return none
  | .typeArg _ st => return some st.ty
  | .sysCall .. => if e.isTypeRef then return some (← typeRef fuel e) else return none
  | _ => return none
termination_by structural fuel

/-- The type of a type reference (6.23): `type(data_type)`, or the
self-determined type of the expression of `type(e)`, which is not
evaluated. -/
def typeRef (fuel : Nat) (e : Expr Pos) : TC Ty :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withPos e.ann do
  match e with
  | .sysCall _ "$type" [x] =>
    match typeRefData? x with
    | some dt => return (← elabType fuel dt).2
    | none => error "unsupported data type in a type reference (6.23)"
  | .sysCall _ "$typeof" [x] =>
    let xt ← infer fuel x
    if hasHierRef xt then
      error "the expression of a type reference shall not contain hierarchical references (6.23)"
    return xt.ann
  | _ => error "expected a type reference (6.23)"
termination_by structural fuel

/-- `type(a) == type(b)` and `!=`, `===`, `!==` (6.23): a constant, `none`
if neither operand is a type reference. -/
def typeCompare? (fuel : Nat) (e : Expr Pos) : TC (Option Bool) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  match e with
  | .binary _ op l r =>
    unless l.isTypeRef || r.isTypeRef do return none
    unless op == .eq || op == .neq || op == .caseEq || op == .caseNeq do
      withPos e.ann (error "a type reference can only be an operand of ==, !=, === or !== (6.23)")
    unless l.isTypeRef && r.isTypeRef do
      withPos e.ann (error "a type reference can only be compared with another type reference (6.23)")
    let m := (← typeRef fuel l).matching (← typeRef fuel r)
    return some (if op == .eq || op == .caseEq then m else !m)
  | _ => return none
termination_by structural fuel

/-- Evaluate a range `[msb:lsb]`. -/
def evalRange (fuel : Nat) (m l : Expr Pos) : TC (Expr Ann × Expr Ann × Rng) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let ma ← annSelf fuel m
  let la ← annSelf fuel l
  return (ma, la, ⟨← evalConst fuel m, ← evalConst fuel l⟩)
termination_by structural fuel

/-- Annotate a self-determined expression. -/
def annSelf (fuel : Nat) (e : Expr Pos) : TC (Expr Ann) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let t ← infer fuel e
  let r := propagateSelf (← formals) t
  noteTypes e r
  return r
termination_by structural fuel

/-- Annotate an expression evaluated as in an assignment to type `t`. -/
def annAssign (fuel : Nat) (t : Ty) (e : Expr Pos) : TC (Expr Ann) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let et ← inferWith fuel t e
  withPos e.ann (checkAssignE t et)
  let r := propagate (← formals) (assignCtx t et.ann) et
  noteTypes e r
  return r
termination_by structural fuel

-- Data types (6, 7)

def packedDims (fuel : Nat) (ds : List (Dim Pos)) : TC (List (Dim Ann) × List Rng) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let mut out := []
  let mut rs := []
  for d in ds do
    match d with
    | .range m l =>
      let (ma, la, r) ← evalRange fuel m l
      out := out ++ [.range ma la]; rs := rs ++ [r]
    | _ => error "only [msb:lsb] packed dimensions are supported"
  return (out, rs)
termination_by structural fuel

def unpackedDims (fuel : Nat) (ds : List (Dim Pos)) : TC (List (Dim Ann) × List UDim) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let mut out := []
  let mut us := []
  for d in ds do
    match d with
    | .range m l =>
      let (ma, la, r) ← evalRange fuel m l
      out := out ++ [.range ma la]; us := us ++ [UDim.range r]
    | .size n =>
      let na ← annSelf fuel n
      let v ← evalConst fuel n
      if v ≤ 0 then error "unpacked dimension size must be positive"
      out := out ++ [.size na]; us := us ++ [UDim.range ⟨0, v - 1⟩]
    | .unsized => out := out ++ [.unsized]; us := us ++ [UDim.dynamic]
    | .queue b =>
      let ba ← match b with
        | some b => pure (some (← annSelf fuel b))
        | none => pure none
      out := out ++ [.queue ba]; us := us ++ [UDim.queue]
    | .assoc k =>
      let (ka, kty) ← match k with
        | some k => do
          let kt ← inferArg fuel k
          pure (some (propagateSelf (← formals) kt), kt.ann)
        | none => pure (none, Ty.void)
      out := out ++ [.assoc ka]; us := us ++ [UDim.assoc kty]
    | .assocType t =>
      let (ta, kty) ← elabType fuel t
      out := out ++ [.assocType ta]; us := us ++ [UDim.assoc kty]
  return (out, us)
termination_by structural fuel

/-- Elaborate a data type; `name` is the typedef name, if any. -/
def elabType (fuel : Nat) (dt : DataType Pos) (name : Option String := none) :
    TC (DataType Ann × Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  match dt with
  | .vec k s ds =>
    let (da, rs) ← packedDims fuel ds
    return (.vec k s da, .logic (k != .bit) (s == some .signed) rs)
  | .atom k s =>
    let sg := match s with
      | some .signed => true | some .unsigned => false | none => k.defaultSigned
    return (.atom k s, .atom k sg)
  | .real k => return (.real k, .real k)
  | .string => return (.string, .string)
  | .event => return (.event, .event)
  | .chandle => return (.chandle, .chandle)
  | .void => return (.void, .void)
  | .implicit s ds =>
    let (da, rs) ← packedDims fuel ds
    return (.implicit s da, .logic true (s == some .signed) rs)
  | .enum base items ds =>
    let (baseA, baseTy) ← match base with
      | some b => do
        let (ba, bt) ← elabType fuel b
        pure (some ba, bt)
      | none => pure (none, Ty.int)
    unless baseTy.isIntegral do error s!"enum base type {describe baseTy} is not integral"
    -- values: explicit, or the previous value plus one (6.19)
    let mut v : Int := 0
    let mut vals : Array (String × Int) := #[]
    let mut itemsA : Array (EnumItem Ann) := #[]
    let mut afterXZ := false
    let mut nXZ := 0
    -- the names of the values without x or z bits so far
    let mut named : Std.HashMap Int String := {}
    for it in items do
      match it with
      | .mk n val =>
        match val with
        | some x =>
          -- a sized literal must have the size of the base type (6.19)
          if let .lit _ (.int l) := x then
            if let some w := l.size then
              if w != baseTy.width then
                withPos x.ann (error s!"the value of enum name '{n}' is a {w}-bit literal, the base type {describe baseTy} has {baseTy.width} bits (6.19)")
          let xa ← annAssign fuel baseTy x
          itemsA := itemsA.push (EnumItem.mk n (some xa))
          if hasXZ x then
            unless baseTy.fs do
              withPos x.ann (error s!"enum name '{n}' has a value with x or z bits, but the base type {describe baseTy} is 2-state (6.19)")
            v := enumXZValue nXZ
            nXZ := nXZ + 1
            afterXZ := true
          else
            -- the value as in an assignment to the base type (6.19)
            v ← withPos x.ann (constInt (Sim.convert (← evalAnn fuel xa) xa.ann.final baseTy) baseTy)
            afterXZ := false
        | none =>
          if afterXZ then
            error s!"enum name '{n}' follows a name with an x or z value and needs an explicit value (6.19)"
          itemsA := itemsA.push (EnumItem.mk n none)
        -- the values are unique (6.19)
        let isXZ := match val with
          | some x => hasXZ x
          | none => false
        if !isXZ then
          if let some m := named.get? v then
            let p0 := (← get).pos
            let p := match val with
              | some x => x.ann
              | none => p0
            withPos p (error s!"enum name '{n}' has the same value {v} as '{m}' (6.19)")
          named := named.insert v n
        vals := vals.push (n, v)
        -- usable in later initializers of the same enum, as a constant of
        -- the base type, since the enum type is not yet complete (6.19)
        declare n (.param baseTy (some (.bv (Sim.BV.ofInt baseTy.width v))))
        allowRedeclaration n
        v := v + 1
    let ety := Ty.enum name baseTy vals.toList
    for (n, val) in vals do declare n (.enumConst ety val)
    let (da, rs) ← packedDims fuel ds
    return (.enum baseA itemsA.toList da, if rs.isEmpty then ety else .packedArr ety rs)
  | .struct kind packed s members ds =>
    let mut ms : Array (String × Ty) := #[]
    let mut msA : Array (StructMember Ann) := #[]
    for m in members do
      match m with
      | .mk mdt n ud =>
        let (mda, mty) ← elabType fuel mdt
        let (uda, us) ← unpackedDims fuel ud
        let full := us.foldr (fun d t => Ty.unpacked t d) mty
        if packed && !full.isIntegral then
          error s!"member '{n}' of a packed structure has non-integral type {describe full}"
        ms := ms.push (n, full)
        msA := msA.push (StructMember.mk mda n uda)
    let sty := Ty.struct name kind packed (s == some .signed) (Members.ofList ms.toList)
    let (da, rs) ← packedDims fuel ds
    unless rs.isEmpty || packed do error "packed dimensions on an unpacked structure"
    return (.struct kind packed s msA.toList da, if rs.isEmpty then sty else .packedArr sty rs)
  | .named scope n ps ds =>
    let psA ← ps.mapM (paramConnAnn fuel)
    -- a type of a class specialization `C #(...)::T` or `P::C #(...)::T`
    -- (8.25.1)
    if let some s := scope then
      if !ps.isEmpty then
        let (sc, cn) := match s.splitOn "::" with
          | [a, b] => (some a, b)
          | _ => (none, s)
        -- (`C::D #(...)` of a nested class `D` of a class `C` without
        -- parameters is a specialization of `D`, 8.23)
        let paramScope := fun (c : String) (env : Env) =>
          (env.classDecls.get? (genericClass c)).all (!·.1.params.isEmpty)
        if let some (.classT c) ← lookup sc cn then
          if paramScope c (← get) then
            let key ← specialize fuel c ps
            let (da, ty) ← adorned (elabType fuel (.named (some key) n [] ds))
            let da := match da with
              | .named _ _ _ d => d
              | _ => []
            return (.named scope n psA da, ty)
    -- an interface-based typedef `port.T` (6.18): the type `T` declared
    -- in the interface of the interface port `port`
    if let some s := scope then
      if s.endsWith "." then
        let ip := (s.take (s.length - 1)).toString
        let some (.intfInst i _) ← lookup none ip |
          error s!"'{ip}' is not an interface port (6.18)"
        let env ← get
        let some u := env.units.get? i | error s!"unknown interface '{i}'"
        let some sc := u.scope | error s!"interface '{unitBase i}' is not elaborated yet"
        match sc.get? n with
        | some (.typedef t) => return (.named scope n psA [], t)
        | some (.classT c) => return (.named scope n psA [], .cls c)
        | some _ => error s!"'{ip}.{n}' is not a type (6.18)"
        | none => error s!"interface '{unitBase i}' has no type '{n}' (6.18)"
    match ← lookup scope n with
    | some (.typedef t) =>
      unless ps.isEmpty do error s!"'{n}' is not a parameterized class"
      let (da, rs) ← packedDims fuel ds
      let ty := if rs.isEmpty then t else match t with
        | .logic fs _ ds' => .logic fs false (rs ++ ds')
        | .packedArr e ds' => .packedArr e (rs ++ ds')
        | t => .packedArr t rs
      return (.named scope n psA da, ty)
    | some (.classT c) =>
      unless ds.isEmpty do error "packed dimensions on a class type"
      let key ← if ps.isEmpty then pure c else (specialize fuel) c ps
      return (.named scope n psA [], .cls key)
    | some (.nettype ..) => error s!"'{n}' is a nettype: it can only be used to declare a net (6.6.7)"
    | some _ => error s!"'{n}' is not a type"
    | none =>
      -- an interface name used as the type of a port (25.3)
      match (← get).units.get? n with
      | some u =>
        if u.kind == .interface && scope.isNone && ds.isEmpty then
          return (.named scope n psA [], .intf n none)
        error s!"'{n}' is not a type"
      | none => error s!"unknown type '{n}'"
  | .typeOf e =>
    let et ← infer fuel e
    if hasHierRef et then
      withPos e.ann (error "the expression of a type reference shall not contain hierarchical references (6.23)")
    let ea := propagateSelf (← formals) et
    return (.typeOf ea, ea.ann.self)
  | .virtualIntf i ps mp =>
    match (← get).units.get? i with
    | some u =>
      unless u.kind == .interface do error s!"'{i}' is not an interface"
      if let some m := mp then
        unless (u.modports.lookup m).isSome do error s!"interface '{i}' has no modport '{m}'"
      if ps.isEmpty then return (.virtualIntf i [] mp, .intf i mp)
      -- the parameter values are part of the type (25.9): the type is the
      -- specialization of the interface with these values
      let psA ← ps.mapM (paramConnAnn fuel)
      return (.virtualIntf i psA mp, .intf (← intfSpecKey fuel i ps) mp)
    | none => error s!"unknown interface '{i}'"
termination_by structural fuel

def paramConnAnn (fuel : Nat) (c : ParamConn Pos) : TC (ParamConn Ann) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  match c with
  | .ordered e => return .ordered (← annSelf fuel e)
  | .orderedType t => return .orderedType (← elabType fuel t).1
  | .named n (some e) => return .named n (some (← annSelf fuel e))
  | .named n none => return .named n none
  | .namedType n t => return .namedType n (← elabType fuel t).1
termination_by structural fuel

/-- The key of the specialization of interface `i` with the parameter
values `ps` of a virtual interface type (25.9), as for an instance
(23.10): elaborated on first use. -/
def intfSpecKey (fuel : Nat) (i : String) (ps : List (ParamConn Pos)) : TC String :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let some md := (← get).unitDecls.get? i | return i
  let decls := if !md.params.isEmpty then md.params else
    md.items.filterMap fun | .decl d@(.param false ..) | .decl d@(.typeParam false ..) => some d | _ => none
  if let some k := (if md.params.isEmpty then none else some decls.length) then
    if (ps.filter (fun | .ordered .. | .orderedType .. => true | _ => false)).length > k then
      error s!"too many parameter assignments: '{i}' has {k} parameter(s)"
  let vals ← paramVals fuel decls ps
  if vals.isEmpty then return i
  let key := s!"{i}#({String.intercalate "," (vals.map fun (n, v) => s!"{n}={v.key}")})"
  if ((← get).units.get? key).isNone then
    match intfSpecialize md vals (← get) with
    | .ok (info, env') =>
      set env'
      if let some info := info then
        modify fun e => { e with units := e.units.insert key info }
    | .error e => throw e
  return key
termination_by structural fuel

/-- Values of the parameters of a class specialization or instance, from
a parameter value assignment, given the parameter declarations
(23.10, 8.25).  Expressions are evaluated in the current scope. -/
def paramVals (fuel : Nat) (decls : List (Decl Pos)) (ps : List (ParamConn Pos))
    (lenient : Bool := false) : TC (List (String × ParamVal)) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  -- the value as in an assignment to the parameter (23.10) if its data
  -- type does not depend on the scope (no names); otherwise
  -- self-determined.  With `lenient`, a value that cannot be evaluated
  -- leaves the parameter at its default
  let dts : List (String × DataType Pos × List (Dim Pos)) := decls.flatMap fun
    | .param false dt ds => ds.map fun d => (d.name, dt, d.udims)
    | _ => []
  let value1 (n : String) (e : Expr Pos) : TC ParamVal := do
    match dts.lookup n with
    | some (dt, ud) =>
      -- an assignment pattern also takes a named type (a structure
      -- type), as far as it is visible here
      let isPat := e matches .pattern ..
      if (dt.closed && !(dt matches .implicit _ [])) || (isPat && dt matches .named _ _ [] _) then
        let t0? ← if dt.closed then pure (some (← elabType fuel dt).2) else
          try pure (some (← elabType fuel dt).2) catch _ => pure none
        let some t := t0? | do
          let (v, t) ← evalConstV fuel e
          return .value v t
        -- with the unpacked dimensions of the parameter, if they are
        -- constants that do not depend on the scope
        let udClosed := ud.all fun
          | .range m l => m.idents.isEmpty && l.idents.isEmpty
          | .size m => m.idents.isEmpty
          | .unsized | .queue none => true
          | .queue (some b) => b.idents.isEmpty
          | _ => false
        let t? ← if ud.isEmpty then pure (some t) else if !udClosed then pure none else
          try pure (some ((← unpackedDims fuel ud).2.foldr (fun d t => Ty.unpacked t d) t))
          catch _ => pure none
        match t? with
        | some t =>
          if dt.closed then return .value (← evalConstAt fuel t e) t
          -- a named type that is not visible here: self-determined
          try return .value (← evalConstAt fuel t e) t catch _ =>
            let (v, t) ← evalConstV fuel e
            return .value v t
        | none =>
          let (v, t) ← evalConstV fuel e
          return .value v t
      else
        let (v, t) ← evalConstV fuel e
        return .value v t
    | none =>
      let (v, t) ← evalConstV fuel e
      return .value v t
  let value (n : String) (e : Expr Pos) : TC (Option ParamVal) := do
    if lenient then
      try pure (some (← value1 n e)) catch _ => pure none
    else pure (some (← value1 n e))
  let names : List (String × Bool) := decls.flatMap fun
    | .param false _ ds => ds.map (·.name, false)
    | .typeParam false n _ _ => [(n, true)]
    | _ => []
  let mut out := []
  let mut i := 0
  for c in ps do
    let (n, v) ← match c with
      | .ordered e => do
        let some (n, isType) := names[i]? | error "too many parameter assignments"
        if isType then
          match ← typeName? fuel e with
          | some t => pure (n, some (ParamVal.type t))
          | none => error s!"type parameter '{n}' needs a type"
        else pure (n, ← value n e)
      | .orderedType t => do
        let some (n, _) := names[i]? | error "too many parameter assignments"
        pure (n, some (.type (← elabType fuel t).2))
      | .named n (some e) => do
        unless names.any (·.1 == n) do error s!"no parameter '{n}'"
        match (names.lookup n), ← typeName? fuel e with
        | some true, some t => pure (n, some (.type t))
        | _, _ => pure (n, ← value n e)
      | .named n none => do pure (n, some (.value (.bv (Sim.BV.ofInt 32 0)) Ty.int))
      | .namedType n t => do
        unless names.any (·.1 == n) do error s!"no parameter '{n}'"
        pure (n, some (.type (← elabType fuel t).2))
    if let some v := v then out := out ++ [(n, v)]
    i := i + 1
  return out
termination_by structural fuel

/-- The specialization named by a class scope `C #(args) ::` (8.25.1),
whose parameter values are encoded as expressions (see `Expr.call`). -/
def classScopeKey (fuel : Nat) (c : String) (as : List (Expr Pos)) : TC String :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let simple : SimpleType → DataType Pos
    | .vec k => .vec k none []
    | .atom k => .atom k none
    | .real k => .real k
    | .string => .string
  -- the encoding of integral types of `classScopeType` (parser)
  let rec intType : Expr Pos → Option (DataType Pos)
    | .typeArg _ st => some (simple st)
    | .castSign _ sg (.typeArg _ (.vec k)) => some (.vec k (some sg) [])
    | .castSign _ sg (.typeArg _ (.atom k)) => some (.atom k (some sg))
    | .range _ b m l => match intType b with
      | some (.vec k sg ds) => some (.vec k sg (ds ++ [.range m l]))
      | _ => none
    | _ => none
  let conn (named : Option String) (e : Expr Pos) : TC (ParamConn Pos) := do
    let ty? : Option (DataType Pos) ← match e with
      | .typeArg _ st => pure (some (simple st))
      | .castSign .. | .range _ (.typeArg ..) _ _ | .range _ (.castSign ..) _ _ | .range _ (.range ..) _ _ =>
        pure (intType e)
      | .sysCall _ "$virtual" [.ident _ none i] => pure (some (.virtualIntf i [] none))
      | .sysCall _ "$virtual" [.member _ (.ident _ none i) m] => pure (some (.virtualIntf i [] (some m)))
      | .ident _ s n =>
        match ← lookup s n with
        | some (.typedef _) | some (.classT _) => pure (some (.named s n [] []))
        | _ => pure none
      | _ => pure none
    match named, ty?, e with
    | none, some t, _ => return .orderedType t
    | none, none, _ => return .ordered e
    | some n, some t, _ => return .namedType n t
    | some n, none, .empty _ => return .named n none
    | some n, none, _ => return .named n (some e)
  let ps ← as.mapM fun
    | .keyMember _ n x => conn (some n) x
    | x => conn none x
  -- a class of a package `P::C` (8.25.1)
  let c ← match c.splitOn "::" with
    | [pk, cn] => do
      match ← lookup (some pk) cn with
      | some (.classT k) => pure k
      | _ => error s!"'{c}' is not a class"
    | _ => pure c
  specialize fuel c ps
termination_by structural fuel

/-- A member or method of a scope chain `C #(...)::T::m` (8.23, 8.25.1),
as a reference with the scope `key::T`. -/
def scopeChain? (fuel : Nat) (e : Expr Pos) : TC (Option (Expr Pos)) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let scopeOf (s c : String) (cs : List (Expr Pos)) : TC String := do
    return (← classScopeKey fuel c cs) ++ (s.drop 1).toString
  match e with
  | .member p (.call _ (some s) c cs) f =>
    if s.startsWith "#::" then
      return some (.ident p (some (← scopeOf s c cs)) f)
    return none
  | .methodCall p (.call _ (some s) c cs) n as =>
    if s.startsWith "#::" then
      let sc ← scopeOf s c cs
      if n == "new" then
        match resolveScope? (← get) sc with
        | some k => return some (.newObj p (some k) as)
        | none => error s!"'{sc}' is not a class (8.23)"
      return some (.call p (some sc) n as)
    return none
  | _ => return none
termination_by structural fuel

/-- The specialization of class `c` with the given parameter values
(8.25); elaborated on first use. -/
def specialize (fuel : Nat) (c : String) (ps : List (ParamConn Pos)) : TC String :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  -- inside a class, its name denotes the current specialization (8.25)
  let c := (c.splitOn "#(").headD c
  -- a nested class (8.23) by its name
  let c ← if ((← get).classDecls.get? c).isSome then pure c else
    match ← lookup none c with
    | some (.classT k) => pure (if ((← get).classDecls.get? k).isSome then k else c)
    | _ => pure c
  let some (cd, _) := (← get).classDecls.get? c | do
    -- a class that is only forward declared so far (6.18): the
    -- specialization is elaborated with the class declaration
    let some (.classT _) ← lookup none c | error s!"'{c}' is not a parameterized class"
    let vals ← ps.mapM fun
      | .ordered e => do
        match ← typeName? fuel e with
        | some t => pure (none, ParamVal.type t)
        | none => do let (v, t) ← evalConstV fuel e; pure (none, .value v t)
      | .orderedType t => do pure (none, .type (← elabType fuel t).2)
      | .named n (some e) => do
        match ← typeName? fuel e with
        | some t => pure (some n, ParamVal.type t)
        | none => do let (v, t) ← evalConstV fuel e; pure (some n, .value v t)
      | .named n none => pure (some n, .value (.bv (Sim.BV.ofInt 32 0)) Ty.int)
      | .namedType n t => do pure (some n, .type (← elabType fuel t).2)
    let key := c ++ "#(" ++ String.intercalate "," (vals.map (·.2.key)) ++ ")"
    unless (← get).pendingSpecs.any (·.2.1 == key) do
      modify fun e => { e with pendingSpecs := e.pendingSpecs ++ [(c, key, vals)] }
    return key
  let vals ← paramVals fuel cd.params ps
  let key ← canonicalKey fuel cd vals
  if ((← get).classes.get? key).isNone then (classSig fuel) cd key (← fullParamVals fuel cd vals)
  return key
termination_by structural fuel

/-- The values of all parameters of a specialization of class `cd`: the
given ones, and the defaults of the others (8.25), evaluated in the scope
of the class declaration. -/
def fullParamVals (fuel : Nat) (cd : ClassDecl Pos) (vals : List (String × ParamVal)) :
    TC (List (String × ParamVal)) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let env ← get
  let some (_, declScopes) := env.classDecls.get? cd.name | return vals
  modify fun e => { e with scopes := {} :: declScopes, scopeIds := [], redeclarable := {} }
  let mut out := []
  for d in cd.params do
    match d with
    | .param isLocal dt ds =>
      for x in ds do
        let (_, t) ← elabType fuel dt
        let v? ← match vals.lookup x.name, x.init with
          | some v, _ => pure (some v)
          | none, some i => do
            if dt matches .implicit _ [] then
              let (v, vt) ← evalConstV fuel i
              pure (some (ParamVal.value v vt))
            else pure (some (ParamVal.value (← evalConstAt fuel t i) t))
          | none, none => pure none
        match v? with
        | some (.value v vt) =>
          let (t', v') ← paramTyVal fuel dt v vt
          declare x.name (.param t' (some v'))
          unless isLocal do out := out ++ [(x.name, ParamVal.value v' t')]
        | some v => unless isLocal do out := out ++ [(x.name, v)]
        | none => declare x.name (.param t none)
    | .typeParam isLocal n dflt _ =>
      let t? ← match vals.lookup n, dflt with
        | some (.type t), _ => pure (some t)
        | _, some dt => pure (some (← elabType fuel dt).2)
        | _, none => pure none
      if let some t := t? then
        declare n (.typedef t)
        unless isLocal do out := out ++ [(n, ParamVal.type t)]
    | _ => pure ()
  modify fun e => { e with scopes := env.scopes, scopeIds := env.scopeIds,
                           redeclarable := env.redeclarable }
  return out
termination_by structural fuel

/-- The key of the specialization of class `cd` with the given parameter
values: the class name with all parameter values (8.25); a key already in
use for the same specialization (`classAlias`) takes precedence. -/
def canonicalKey (fuel : Nat) (cd : ClassDecl Pos) (vals : List (String × ParamVal)) : TC String :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let full ← fullParamVals fuel cd vals
  -- (no default values for a parameter without a default whose value
  -- another default needs: no specialization is the generic class)
  let dflt ← tryCatch (fullParamVals fuel cd []) fun _ => pure []
  let keys (vs : List (String × ParamVal)) := vs.map (·.2.key)
  -- the default specialization is the generic class (8.25)
  let k := if keys full == keys dflt && full.length == cd.params.length &&
      ((← get).classes.get? cd.name).isSome then cd.name
    else cd.name ++ "#(" ++ String.intercalate "," (keys full) ++ ")"
  return ((← get).classAlias.get? k).getD k
termination_by structural fuel

/-- Elaborate the declarations of a class specialization: parameters,
properties, typedefs, and method signatures (8.3–8.5, 8.25).  Method bodies
are checked with the class declaration item. -/
def classSig (fuel : Nat) (cd : ClassDecl Pos) (key : String) (vals : List (String × ParamVal)) :
    TC Unit :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withPos cd.pos do
  let env ← get
  let some (_, declScopes) := env.classDecls.get? cd.name | error s!"unknown class '{cd.name}'"
  let savedScopes := env.scopes
  let savedRedecl := env.redeclarable
  -- the scopes have no ids here: no writes are recorded (6.5)
  modify fun e => { e with scopes := {} :: declScopes, scopeIds := [], redeclarable := {} }
  -- the class may refer to itself (8.4); a nested class by its own name
  -- (8.23)
  let self := (cd.name.splitOn "::").getLast!
  declare self (.classT key)
  allowRedeclaration self
  for d in cd.params do
    match d with
    | .param _ dt ds =>
      for x in ds do
        match vals.lookup x.name with
        | some (.value v vt) =>
          -- a value for an implicitly typed parameter is an `int`, if it fits
          let (t, v) ← if dt matches .implicit none [] && vt.isIntegral && vt.width ≤ 32 then
              pure (Ty.int, Sim.convert v vt Ty.int)
            else (paramTyVal fuel) dt v vt
          declare x.name (.param t (some v))
        | _ =>
          match x.init with
          | some i =>
            let (v, vt) ← evalConstV fuel i
            let (t, v) ← paramTyVal fuel dt v vt
            declare x.name (.param t (some v))
          | none =>
            -- the generic class (checked with its declaration): a parameter
            -- without a default has no known value (8.25)
            if key == cd.name then
              let (_, t) ← elabType fuel dt
              declare x.name (.param t none)
            else error s!"parameter '{x.name}' of class '{cd.name}' has no value"
    | .typeParam _ n dflt _ =>
      match vals.lookup n, dflt with
      | some (.type t), _ => declare n (.typedef t)
      | _, some dt => declare n (.typedef (← elabType fuel dt).2)
      | _, none => error s!"type parameter '{n}' of class '{cd.name}' has no type"
    | _ => pure ()
  let base ← match cd.base with
    | some (b, bps) =>
      let (sc, bn) := match b.splitOn "::" with
        | [p, n] => (some p, n)
        | _ => (none, b)
      match ← lookup sc bn with
      | some (.classT bk) =>
        if bps.isEmpty then pure (some bk) else pure (some (← specialize fuel bn bps))
      -- a type parameter or typedef of a class type (8.13, 8.25)
      | some (.typedef (.cls bk)) =>
        if bps.isEmpty then pure (some bk)
        else error s!"base class '{b}' is a type name: it takes no parameter values"
      | some (.typedef t) => error s!"base class '{b}' is the type {describe t}, not a class (8.13)"
      | _ => error s!"unknown base class '{b}'"
    | none => pure none
  let ifaces ← cd.implements.mapM fun (i, ips) => do
    let (sc, i) := match i.splitOn "::" with
      | [p, n] => (some p, n)
      | _ => (none, i)
    match ← lookup sc i with
    | some (.classT ik) =>
      let ik ← if ips.isEmpty then pure ik else (specialize fuel) i ips
      unless ((← get).classes.get? ik).any (·.isInterface) do
        error s!"'{i}' is not an interface class (8.26)"
      pure ik
    | _ => error s!"unknown interface class '{i}'"
  if let some b := base then
    if ((← get).classes.get? b).any (·.isInterface) then
      error s!"class '{cd.name}' extends the interface class '{b}': a class implements interface classes (8.26)"
  modify fun e => { e with
    classes := e.classes.insert key { name := key, base, isVirtual := cd.isVirtual, members := {},
                                      isInterface := cd.isInterface, ifaces },
    curClass := some key }
  -- the inherited members are visible in the declarations (8.13, 8.26.3)
  let inherited := classScope (← get) key
  modify fun e => { e with scopes := match e.scopes with
    | sc :: rest => sc :: inherited :: rest
    | [] => [{}, inherited] }
  let mut quals : Std.HashMap String Quals := {}
  -- static functions called by the parameters of the class before their
  -- declaration, declared with the first such parameter (13.4.3)
  let mut early : List String := []
  for it in cd.items do
    if let .prop _ (.param _ _ ds) := it then
      let called := ds.flatMap fun x => (x.init.map callNames).getD []
      for it' in cd.items do
        if let .method q f := it' then
          if q.isStatic && !f.isTask && called.contains f.name && !early.contains f.name &&
              !(← currentScope).contains f.name then
            let ok ← tryCatch (do
                let (ret, fs, nreq, nms) ← subroutineSig fuel f
                declare f.name (.subr f.isTask ret fs nreq nms)
                registerMethodBody f key declScopes
                pure true) fun _ => pure false
            if ok then
              early := f.name :: early
              quals := quals.insert f.name q
    if let .method _ f := it then
      if early.contains f.name then continue
    match it with
    | .prop q (.var c _ dt ds) =>
      let (_, t) ← elabType fuel dt
      for x in ds do
        let (_, us) ← unpackedDims fuel x.udims
        let full := us.foldr (fun d t => Ty.unpacked t d) t
        declare x.name (if c then .constVar full else .var full false)
        quals := quals.insert x.name q
    | .prop _ (.typedef dt n ud _) =>
      let (_, t) ← elabType fuel dt (some n)
      let (_, us) ← unpackedDims fuel ud
      declare n (.typedef (us.foldr (fun d t => Ty.unpacked t d) t))
    | .prop _ (.param _ dt ds) =>
      for x in ds do
        match x.init with
        | some i =>
          let it ← infer fuel i
          let (_, t) ← elabType fuel dt
          let t := if dt matches .implicit none [] then it.ann else t
          if let some r ← nonConstRef? i then
            withPos x.ann <| error s!"parameter '{x.name}': '{r}' is not a constant (11.2.1)"
          -- a call of a function that is not a constant function (such as
          -- a static method, 13.4.3) leaves the parameter without a value;
          -- it is then not usable as a constant
          let v ← tryCatch (some <$> evalConstAt fuel t i) fun msg =>
            if hasCall i then pure none else throw msg
          declare x.name (.param t v)
        | none => error s!"parameter '{x.name}' has no value"
    | .prop _ (.typeParam _ n (some dt) _) =>
      -- a type parameter declared in the class body (8.25)
      declare n (.typedef (← elabType fuel dt).2)
    | .prop _ (.forwardType n _) =>
      -- a forward declaration of a nested class (6.18, 8.23)
      if cd.items.any (fun | .cls c => c.name == n | _ => false) then
        declare n (.classT (key ++ "::" ++ n))
        allowRedeclaration n
    | .prop _ _ => pure ()
    | .method q f | .proto q f =>
      let (ret, fs, nreq, nms) ← subroutineSig fuel f
      declare f.name (.subr f.isTask ret fs nreq nms)
      quals := quals.insert f.name q
      -- a static function with a body is a constant function of each
      -- specialization (13.4.3, 13.8)
      if q.isStatic && it matches .method .. then registerMethodBody f key declScopes
    | .constraint q n _ _ =>
      -- constraints share the name space of the class members (18.5.2)
      quals := quals.insert n q
    | .cls icd =>
      -- a nested class (8.23): a member of the class, declared in its
      -- scope, with the key `key::name`
      let ik := key ++ "::" ++ icd.name
      let icd' := { icd with name := ik }
      modify fun e => { e with classDecls := e.classDecls.insert ik (icd', e.scopes) }
      declare icd.name (.classT ik)
      classSig fuel icd' ik []
    | .covergroup cg =>
      -- an embedded covergroup (19.4): an anonymous covergroup type with
      -- the key `key::name`, and a property of its name
      let ck := key ++ "::" ++ cg.name
      let sigOf (ps : List (TfPort Pos)) : TC Cover.Formals := do
        let (_, fs, nreq, nms) ← subroutineSig fuel
          { isTask := false, lifetime := none, ret := .void, name := "new", ports := ps,
            decls := [], body := [], ann := cg.pos }
        pure (fs, nreq, nms)
      let newSig ← sigOf (cg.ports.getD [])
      let sampleSig ← sigOf (match cg.event with | .sample ps => ps | _ => [])
      modify fun e => { e with classes := Cover.register e.classes ck cg newSig sampleSig (some key) }
      declare cg.name (.var (.cls ck) false)
  let members ← currentScope
  -- a type or parameter inherited from two interface classes is declared
  -- again in the interface class (8.26.6.2)
  if cd.isInterface then
    let inh := ifaces.flatMap (ifaceTypeOrigins (← get))
    for (n, d) in inh do
      if let some (_, d') := inh.find? fun (n', d') => n' == n && d' != d then
        unless members.contains n do
          error s!"interface class '{cd.name}' inherits '{n}' from both '{d}' and '{d'}'; it must declare '{n}' to resolve the conflict (8.26.6.2)"
  modify fun e => { e with
    classes := e.classes.insert key { name := key, base, isVirtual := cd.isVirtual, members, quals,
                                      isInterface := cd.isInterface, ifaces },
    scopes := savedScopes, scopeIds := env.scopeIds, redeclarable := savedRedecl,
    curClass := env.curClass }
termination_by structural fuel

/-- Return type, formal types, and the number of required arguments of a
subroutine (13.3, 13.5.3). -/
def subroutineSig (fuel : Nat) (f : Subroutine Pos) : TC (Ty × List Ty × Nat × List (String × Bool)) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let (_, ret) ← elabType fuel f.ret
  let redecl (n : String) : Option (DataType Pos) := f.decls.findSome? fun
    | .var _ _ dt ds => if ds.any (·.name == n) then some dt else none
    | _ => none
  let fs ← f.ports.mapM fun p => do
    let (_, t) ← elabType fuel ((redecl p.d.name).getD p.dt)
    let (_, us) ← unpackedDims fuel p.d.udims
    pure (us.foldr (fun d t => Ty.unpacked t d) t)
  let nreq := (f.ports.takeWhile (·.d.init.isNone)).length
  return (ret, fs, nreq, f.ports.map fun p => (p.d.name, p.d.init.isSome))
termination_by structural fuel

-- Expressions: self-determined types

/-- An argument of a system function: may be a type. -/
def inferArg (fuel : Nat) (e : Expr Pos) : TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  match e with
  | .typeArg _ st => return .typeArg st.ty st
  -- a data type (20.6.2, 20.7) or a type reference (6.23): `$type()`
  -- annotated with the type, the elaborated form of a type operand
  | .sysCall _ "$type" [_] | .sysCall _ "$typeof" [_] =>
    return .sysCall (← typeRef fuel e) "$type" []
  | .ident _ s n =>
    match ← typeName? fuel e with
    | some t => return .ident t s n
    -- a module name, as in `$dumpvars(0, top)` (21.7.1.2)
    | none => inferPrefix fuel e
  | _ => infer fuel e
termination_by structural fuel

def inferList (fuel : Nat) (es : List (Expr Pos)) : TC (List (Expr Ty)) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => es.mapM (infer fuel)
termination_by structural fuel

/-- A replication `{n{es}}` (11.4.12.1), and whether its multiplier is
zero.  The multiplier is a constant expression without x or z bits that
is not negative, except for a string replication (11.4.12.2). -/
def inferRepl (fuel : Nat) (e : Expr Pos) : TC (Expr Ty × Bool) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let .repl _ n es := e | return (← infer fuel e, false)
  let nt ← infer fuel n
  -- a string replication may have a non-constant multiplier (11.4.12.2)
  if (← tryCatch (some <$> evalConst fuel n) fun _ => pure none).isNone then
    let ts ← inferList fuel es
    if nt.ann.isIntegral && (es.zip ts).all (fun (e, t) =>
        t.ann matches .string || e matches .lit _ (.str _)) then
      return (.repl .string nt ts, false)
  if hasXZ n then
    withPos n.ann (error "the multiplier of a replication has x or z bits (11.4.12.1)")
  let v ← evalConst fuel n
  if v < 0 then withPos n.ann (error s!"the multiplier of a replication is negative ({v}) (11.4.12.1)")
  -- the operands are checked (and evaluated) also for a zero multiplier
  let ts ← concatOperands fuel es
  match replTy v.toNat (ts.map Expr.ann) with
  | some t => return (.repl t nt ts, v == 0 && !(t matches .string))
  | none => error "invalid operand types in a replication"
termination_by structural fuel

/-- The operands of a concatenation, or of the concatenation of a
replication (11.4.12): no unsized constants; a replication with a zero
multiplier has size zero and is ignored, and it is only allowed if
another operand has a positive size (11.4.12.1).  Such a replication is
checked, but it is not among the typed operands (a type of width zero
does not exist). -/
def concatOperands (fuel : Nat) (es : List (Expr Pos)) : TC (List (Expr Ty)) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  for x in es do
    if let .lit p l := x then
      if l.isUnsized then withPos p (error "unsized constant in a concatenation (11.4.12)")
  let mut ts : Array (Expr Ty) := #[]
  let mut zero : Option Pos := none
  for x in es do
    let (t, z) ← inferRepl fuel x
    if z then
      if zero.isNone then zero := some x.ann
    else ts := ts.push t
  -- every other operand has a positive size
  if let some p := zero then
    if ts.isEmpty then
      withPos p (error "a replication with a zero multiplier is only allowed within a concatenation that has an operand of positive size (11.4.12.1)")
  return ts.toList
termination_by structural fuel

/-- Arguments of a subroutine call: each is typed as in an assignment to
its formal (13.5); arguments beyond the formals are self-determined. -/
def callArgs (fuel : Nat) (what : String) (fs : List Ty) (nreq : Nat) (strict : Bool)
    (as : List (Expr Pos)) (names : List (String × Bool) := []) : TC (List (Expr Ty)) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  -- arguments bound by name (13.5.4) take the positions of their formals;
  -- a formal bound by neither takes its default
  let (pos, named) := as.partition (!· matches .keyMember ..)
  let as ← if named.isEmpty then pure as else do
    if names.isEmpty then
      error s!"{what} does not take arguments by name (13.5.4)"
    if pos.length > names.length then error s!"too many arguments to {what}"
    let mut slots : Array (Option (Expr Pos)) := (pos.map some).toArray ++
      (List.replicate (names.length - pos.length) none).toArray
    for a in named do
      let .keyMember p n e := a | pure ()
      match names.findIdx? (·.1 == n) with
      | none => withPos p (error s!"{what} has no argument '{n}' (13.5.4)")
      | some j =>
        if slots[j]!.isSome then
          withPos p (error s!"argument '{n}' of {what} is bound twice (13.5.4)")
        slots := slots.set! j (some e)
    let mut out := []
    for (j, sl) in slots.toList.zipIdx.map (fun (x, j) => (j, x)) do
      match sl with
      | some e => out := out ++ [e]
      | none =>
        let (n, hasDflt) := names[j]!
        unless hasDflt do
          error s!"argument '{n}' of {what} is not bound and has no default value (13.5.4)"
        out := out ++ [Expr.empty (← get).pos]
    pure out
  -- with names, omitted arguments are checked per formal (13.5.3)
  let required (i : Nat) : Bool := match names[i]? with
    | some (_, d) => !d
    | none => i < nreq
  if strict && as.length > fs.length then error s!"too many arguments to {what}"
  if names.isEmpty && as.length < nreq then error s!"too few arguments to {what}"
  if let some j := (List.range fs.length).find? fun j => j ≥ as.length && required j then
    error s!"too few arguments to {what}: argument {j + 1} has no default value (13.5.3)"
  let mut out := []
  let mut i := 0
  for a in as do
    match fs[i]?, a with
    | some f, .empty p =>
      -- an omitted argument takes the default value of its formal (13.5.3)
      if required i then
        withPos p (error s!"argument {i + 1} of {what} is omitted but has no default value (13.5.3)")
      out := out ++ [.empty f]
    | some f, _ =>
      let argT ← inferWith fuel f a
      withPos a.ann (checkAssignE f argT)
      out := out ++ [argT]
    | none, _ => out := out ++ [← inferArg fuel a]
    i := i + 1
  return out
termination_by structural fuel

/-- Type of a prefix of a hierarchical name: an expression, or a design
unit name used for an upward or absolute reference (23.6, 23.8). -/
def inferPrefix (fuel : Nat) (e : Expr Pos) : TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  if let .ident p none n := e then
    if n != "this" && n != "super" && n != "$root" && (← lookup none n).isNone then
      if ((← get).units.get? n).isSome then return .ident (.scope ("unit:" ++ n)) none n
      withPos p (error s!"undeclared identifier '{n}'")
  infer fuel e
termination_by structural fuel

/-- The prefix `b` of a member access `b.f`: a name of a subroutine
denotes the scope of the subroutine (23.6). -/
def inferMemberPrefix (fuel : Nat) (b : Expr Pos) : TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  match b with
  | .ident _ none n =>
    if let some (.subr ..) ← lookup none n then
      if let some id ← subrScopeId? none n then return .ident (.scope id) none n
    inferPrefix fuel b
  | .member p b' g => withPos p do
    let bt ← inferMemberPrefix fuel b'
    if let .scope sc := bt.ann then
      if let some (.subr ..) ← memberSym bt.ann g then
        if let some id ← subrScopeId? (some sc) g then return .member (.scope id) bt g
    memberOf fuel bt g
  | _ => inferPrefix fuel b
termination_by structural fuel

/-- The arguments of `randomize` (18.6, 18.11, 18.12): variables, or
`null` (for a class handle `randomize(null)` checks the constraints). -/
def randomizeArgs (fuel : Nat) (as : List (Expr Pos)) (cls : Option String := none) :
    TC (List (Expr Ty)) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 =>
  as.mapM fun a => withPos a.ann do
    if let .lit _ .null := a then return ← infer fuel a
    -- the arguments of `obj.randomize(...)` are properties of the class
    -- of `obj` (18.11)
    if let (some k, Expr.ident _ none n) := (cls, a) then
      match classMember? (← get) k n with
      | some (.var t _) =>
        unless t.isIntegral || t matches .unpacked .. | .cls _ | .real _ do
          error s!"randomize of a variable of type {describe t} (18.4)"
        return .ident t none n
      | _ => error s!"'{n}' is not a property of class '{k}' (18.11)"
    unless isLv a do error "the arguments of randomize must be variables (18.11)"
    let xt ← infer fuel a
    unless xt.ann.isIntegral || xt.ann matches .unpacked .. | .cls _ | .real _ do
      error s!"randomize of a variable of type {describe xt.ann} (18.4)"
    return xt
termination_by structural fuel

/-- The built-in methods of every class (18.6, 18.8, 18.9, 18.13):
`randomize`, `pre_randomize`, `post_randomize`, `rand_mode`,
`constraint_mode`, `srandom`, `get_randstate`, `set_randstate`. -/
def classBuiltin (fuel : Nat) (ot : Expr Ty) (n : String) (as : List (Expr Pos)) (asStmt : Bool) :
    TC (Option (Expr Ty)) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let fixed (ret : Ty) (fs : List Ty) : TC (Option (Expr Ty)) := do
    if ret matches .void && !asStmt then error s!"method '{n}' returns no value"
    return some (.methodCall ret ot n (← callArgs fuel s!"method '{n}'" fs fs.length true as))
  match n with
  | "randomize" =>
    let k := match ot.ann with | .cls k => some k | _ => none
    return some (.methodCall .int ot n (← randomizeArgs fuel as k))
  | "pre_randomize" | "post_randomize" => fixed .void []
  | "srandom" => fixed .void [.int]
  | "get_randstate" => fixed .string []
  | "set_randstate" => fixed .void [.string]
  -- `obj.rand_mode(on)` is a task-like call, `obj.rand_mode()` a query
  -- (18.8, 18.9)
  | "rand_mode" | "constraint_mode" =>
    if as.isEmpty then fixed .int [] else fixed .void [Ty.bit1 false]
  | _ => return none
termination_by structural fuel

/-- A call of a built-in method without a prefix in a class
(`randomize()` for `this.randomize()`), or a scope randomization
`std::randomize(...)` / `randomize(...)` outside of a class (18.12). -/
def builtinCall? (fuel : Nat) (e : Expr Pos) (asStmt : Bool) : TC (Option (Expr Ty)) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  -- a scope randomize takes no `null` (18.12, A.8.2)
  let noNull (as : List (Expr Pos)) : TC Unit := do
    if let some a := as.find? (· matches .lit _ .null) then
      withPos a.ann <| error "'null' is not allowed in a scope randomize (18.12, A.8.2)"
  match e with
  | .call p none n as =>
    if (← get).curClass.isSome then
      classBuiltin fuel (← infer fuel (.ident p none "this")) n as asStmt
    else if n == "randomize" then
      noNull as
      return some (.call .int (some "std") n (← randomizeArgs fuel as))
    else return none
  | .call _ (some "std") "randomize" as =>
    noNull as
    return some (.call .int (some "std") "randomize" (← randomizeArgs fuel as))
  | _ => return none
termination_by structural fuel

/-- `o.c.constraint_mode(...)` of a constraint `c`, or `o.v.rand_mode(...)`
of a random variable `v` (18.8, 18.9). -/
def memberModeCall? (fuel : Nat) (_p : Pos) (o : Expr Pos) (c n : String) (as : List (Expr Pos))
    (asStmt : Bool) : TC (Option (Expr Ty)) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let ot ← inferPrefix fuel o
  let .cls k := ot.ann | return none
  let mut cur := some k
  let mut q? : Option Quals := none
  for _ in [0:64] do
    let some ck := cur | break
    let some ci := (← get).classes.get? ck | break
    if let some q := ci.quals.get? c then q? := some q; break
    cur := ci.base
  let some q := q? | return none
  -- `h.rand_mode(...)` of a class handle `h` is the method of its object
  if let some (.var (.cls _) _) := classMember? (← get) k c then return none
  let isConstraint := (classMember? (← get) k c).isNone
  if n == "constraint_mode" && !isConstraint then
    error s!"'{c}' is not a constraint: constraint_mode applies to constraints (18.9)"
  if n == "rand_mode" && !q.isRand then
    error s!"'{c}' is not a random variable: rand_mode applies to rand and randc properties (18.8)"
  let mt : Ty := match classMember? (← get) k c with
    | some (.var t _) => t
    | _ => .void
  if as.isEmpty then
    return some (.methodCall .int (.member mt ot c) n [])
  if !asStmt then error s!"method '{n}' with an argument returns no value (18.8, 18.9)"
  return some (.methodCall .void (.member mt ot c) n (← callArgs fuel s!"method '{n}'" [Ty.bit1 false] 1 true as))
termination_by structural fuel

/-- The member `f` of an annotated expression (23.6, 7.2, 8.5). -/
def memberOf (fuel : Nat) (bt : Expr Ty) (f : String) : TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  match bt.ann with
  | .scope _ | .intf .. | .cls _ =>
    if let .cls c := bt.ann then
      if let some msg := memberVisible (← get) c f then error msg
    match ← memberSym bt.ann f with
    -- a function called without parentheses (13.5.5)
    | some (.subr false _ _ 0 _) =>
      if bt.ann matches .cls _ then (methodCallTy fuel) bt f [] false
      else error s!"function '{f}' called without parentheses: only class methods and void functions may omit them (13.5.5)"
    | some sym => return .member (← symTy f sym) bt f
    | none =>
      if let .cls c := bt.ann then
        if let some l := ((← get).classes.get? c).bind (·.cover) then
          error s!"the {l.text} '{c}' has no member '{f}' (19.7, 19.8)"
      error s!"{describe bt.ann} has no member '{f}'"
  | t =>
    match t.memberTy? f with
    | some mt => return .member mt bt f
    | none =>
      -- a built-in method called without parentheses (13.5.5)
      if (builtinMethod t f).isSome then (methodCallTy fuel) bt f [] false
      else if t matches .unpacked .. && f.startsWith "find" then
        error s!"the locator method '{f}' requires a 'with' clause (7.12.1)"
      else error s!"type {describe t} has no member '{f}'"
termination_by structural fuel

/-- The type of the element `n[i]...[j]suffix` of an array of instances
(23.3.2) that the select chain `b` with the indices `suffix` denotes, if
the element is declared: in unroll mode, each element of an array of
module or interface instances is an instance of its own, and the
elements of an array of interface instances are declared in every mode
(25.3). -/
def instElemTy? (fuel : Nat) (b : Expr Pos) (suffix : String) : TC (Option Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let ofSym : Option Sym → Option Ty
    | some (.inst k) => some (.scope ("unit:" ++ k))
    | some (.intfInst k mp) => some (.intf k mp)
    | _ => none
  match b with
  | .ident _ s n => return ofSym (← lookup s (n ++ suffix))
  | .member _ bb f => return ofSym (← memberSym (← infer fuel bb).ann (f ++ suffix))
  | .select _ bb j => instElemTy? fuel bb (s!"[{← evalConst fuel j}]" ++ suffix)
  | _ => return none
termination_by structural fuel

/-- Self-determined type of an expression (Table 11-21, 11.8.1). -/
def infer (fuel : Nat) (e : Expr Pos) : TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withPos e.ann do
  if let some e' ← scopeChain? fuel e then return ← infer fuel e'
  match e with
  | .lit _ l => return .lit l.ty l
  | .ident _ none "this" =>
    match (← get).curClass with
    | some c => return .ident (.cls c) none "this"
    | none => error "'this' outside of a class (8.11)"
  | .ident _ none "super" =>
    match (← get).curClass with
    | some c =>
      match ((← get).classes.get? c).bind (·.base) with
      | some b => return .ident (.cls b) none "super"
      | none => error "'super' in a class without a base class (8.15)"
    | none => error "'super' outside of a class (8.15)"
  | .ident _ (some "local") "this" =>
    match (← get).localScope with
    | some (_, some c) => return .ident (.cls c) none "this"
    | some (_, none) => error "'local::this' outside of a class (8.11, 18.7.1)"
    | none => error "'local::this' outside of an inline constraint (18.7.1)"
  | .ident _ none "$root" => return .ident (.scope "$root") none "$root"
  | .ident _ s n =>
    match ← lookup s n with
    | some (.letActual x) => return x
    | some (.letDecl k) => letExpand fuel k []
    | some sym =>
      let sc ← canonScope s
      -- `cg::type_option` of a covergroup type (19.7.1); its other
      -- members are those of its instances
      if let some k := sc then
        if let some l := ((← get).classes.get? k).bind (·.cover) then
          unless n == "type_option" || sym matches .subr .. do
            error s!"'{n}' is a member of the instances of the {l.text} '{k}': only 'type_option' and 'get_coverage' are members of the type (19.7.1, 19.8)"
      return .ident (← symTy n sym) sc n
    | none =>
      -- a non-static member of the class containing a nested class (8.23)
      if let (none, some k) := (s, (← get).curClass) then
        let parts := k.splitOn "::"
        if parts.length > 1 then
          let outer := String.intercalate "::" parts.dropLast
          if (classMember? (← get) outer n).isSome then
            error s!"'{n}' is a non-static member of the containing class '{outer}': a nested class accesses it through a handle (8.23)"
      error s!"undeclared identifier '{n}'"
  | .select _ b i =>
    let bt ← infer fuel b
    let it ← infer fuel i
    match bt.ann with
    | .unpacked _ (.assoc _) => pure ()
    | _ => checkIntegral "index" it
    if let .scope id := bt.ann then
      -- an element of a generate-loop block or instance array (23.6); with
      -- unrolled generate loops, the element has its own scope `id[v]`,
      -- and in unroll mode an element of an instance array is an
      -- instance of its own (23.3.2)
      let elem ← try
          let v ← evalConst fuel i
          let eid := s!"{id}[{v}]"
          if ((← get).blockScopes.get? eid).isSome then pure (Ty.scope eid)
          else if (← get).unroll then
            pure ((← instElemTy? fuel b s!"[{v}]").getD (.scope id))
          else pure (.scope id)
        catch _ => pure (.scope id)
      return .select elem bt it
    if let .unpacked (.intf ..) (.range r) := bt.ann then
      -- an element of an array of interface instances (25.3, 23.3.2),
      -- with its own parameterization
      let v? ← try some <$> evalConst fuel i catch _ => pure none
      let elem ← try
          match v? with
          | some v => instElemTy? fuel b s!"[{v}]"
          | none => pure none
        catch _ => pure none
      if let some t := elem then return .select t bt it
      -- the index is a constant (23.6), in the range of the array; not
      -- so in the default mode, which also checks the generate blocks
      -- that are not instantiated
      if (← get).unroll then
        if let some (s, n) := selectRoot b then
          if let some (.intfArr _) ← lookup s n then
            match v? with
            | some v =>
              if v < min r.msb r.lsb || v > max r.msb r.lsb then
                error s!"index {v} is out of the range {r.toString} of the array of interfaces '{n}'"
            | none => error s!"the index of an element of the array of interfaces '{n}' is not a constant expression (23.6)"
    match bt.ann.selectTy? with
    | some t => return .select t bt it
    | none =>
      if bt.ann matches .intf .. then
        error s!"cannot select an element of {describe bt.ann}: it is not an array"
      error s!"cannot select from an expression of type {describe bt.ann}"
  | .range _ b m l =>
    let bt ← infer fuel b
    if let .unpacked _ .queue := bt.ann then
      -- a slice of a queue (7.10.1): the bounds need not be constant, and
      -- `$` is the last element
      let mt ← infer fuel m
      let lt ← infer fuel l
      checkIntegral "queue slice bound" mt
      checkIntegral "queue slice bound" lt
      return .range bt.ann bt mt lt
    let mt ← infer fuel m
    let lt ← infer fuel l
    let vm ← evalConst fuel m
    let vl ← evalConst fuel l
    let w := (vm - vl).natAbs + 1
    match bt.ann.sliceTy? w ⟨vm, vl⟩ with
    | some t => return .range t bt mt lt
    | none => error s!"cannot take a part-select of type {describe bt.ann}"
  | .indexed _ b st up wd =>
    let bt ← infer fuel b
    let stt ← infer fuel st
    checkIntegral "part-select index" stt
    let wt ← infer fuel wd
    let w ← evalConst fuel wd
    if w ≤ 0 then error "width of an indexed part-select must be positive"
    match bt.ann.sliceTy? w.toNat ⟨w - 1, 0⟩ with
    | some t => return .indexed t bt stt up wt
    | none => error s!"cannot take a part-select of type {describe bt.ann}"
  | .member _ (.ident _ none it) "index" =>
    -- `item.index`: the index of the current element in a `with` clause
    -- (7.12.4)
    match ← lookup none (it ++ ".index") with
    | some sym => return .ident (← symTy it sym) none (it ++ ".index")
    | none => memberOf fuel (← inferMemberPrefix fuel (.ident e.ann none it)) "index"
  | .member p (.call _ (some "#") c cs) f =>
    -- a member of a class specialization `C #(...) :: f` (8.25.1)
    adorned (infer fuel (.ident p (some (← classScopeKey fuel c cs)) f))
  | .methodCall p (.call _ (some "#") c cs) n as =>
    if n == "new" then error s!"'{c} #(...)::new' without a target class handle (8.8)"
    adorned (infer fuel (.call p (some (← classScopeKey fuel c cs)) n as))
  | .call _ (some "#") c _ => error s!"class scope '{c} #(...)' used as an expression"
  | .member _ b f => memberOf fuel (← inferMemberPrefix fuel b) f
  | .withCall _ o n "{}" w =>
    -- `randomize(...) with { ... }` (18.7): the constraints are checked,
    -- and not kept in the annotated tree
    let ot ← infer fuel o
    if let some (ids, cs) := ConstraintItem.decodeBlock? w then
      -- the class of the object, or a scope randomize (18.12.1)
      let k? := match ot with
        | .methodCall _ obj _ _ => match obj.ann with
          | .cls k => some k
          | _ => none
        | _ => none
      if k?.isNone then
        if ids.isSome then
          error "a scope randomize 'randomize(...) with' takes no identifier list (18.7, A.8.2)"
      inlineConstraints fuel k? ids cs
    return .withCall ot.ann ot n "{}" (.empty .void)
  | .withCall _ o n it w =>
    let ot ← inferPrefix fuel o
    let .unpacked et d := ot.ann |
      error s!"'with' clause on method '{n}' of type {describe ot.ann}: only the array manipulation methods take one (7.12)"
    let idxT := match d with
      | .assoc k => if k matches .void then Ty.int else k
      | _ => Ty.int
    let wt ← withScope do
      declare it (.var et false)
      declare (it ++ ".index") (.var idxT false)
      infer fuel w
    let wty := wt.ann
    let ordered := wty.isNumeric || wty matches .string
    let needOrdered (what : String) : TC Unit := do
      unless ordered do
        withPos w.ann (error s!"the 'with' expression of '{what}' has type {describe wty}, which is not integral, real or string (7.12)")
    let rty ← match n with
      | "find" | "find_first" | "find_last" =>
        unless wty.isNumeric do withPos w.ann (error s!"the 'with' expression of '{n}' must be a condition, not of type {describe wty} (7.12.1)")
        pure (Ty.unpacked et .queue)
      | "find_index" | "find_first_index" | "find_last_index" =>
        unless wty.isNumeric do withPos w.ann (error s!"the 'with' expression of '{n}' must be a condition, not of type {describe wty} (7.12.1)")
        pure (Ty.unpacked idxT .queue)
      | "min" | "max" | "unique" => needOrdered n; pure (Ty.unpacked et .queue)
      | "unique_index" => needOrdered n; pure (Ty.unpacked idxT .queue)
      | "sum" | "product" | "and" | "or" | "xor" =>
        unless wty.isIntegral do
          withPos w.ann (error s!"the 'with' expression of the reduction method '{n}' has non-integral type {describe wty} (7.12.3)")
        pure wty
      | "sort" | "rsort" =>
        if d matches .assoc _ then error s!"'{n}' cannot be applied to an associative array (7.12.2)"
        needOrdered n; pure Ty.void
      | "map" => pure (Ty.unpacked wty d)
      | "reverse" | "shuffle" => error s!"'{n}' does not take a 'with' clause (7.12.2)"
      | _ => error s!"method '{n}' of type {describe ot.ann} does not take a 'with' clause (7.12)"
    return .withCall rty ot n it wt
  | .unary _ op x =>
    let xt ← infer fuel x
    match unaryTy op xt.ann with
    | some t => return .unary t op xt
    | none => error s!"invalid operand type {describe xt.ann} for a unary operator"
  | .binary p op l r =>
    if let some b ← typeCompare? fuel e then return ← infer fuel (bitLitExpr p b)
    let lt ← infer fuel l
    let rt ← infer fuel r
    -- class handles compare with handles and null (8.4)
    if op == .eq || op == .neq || op == .caseEq || op == .caseNeq then
      match lt.ann, rt.ann with
      | .cls _, .cls _ | .cls _, .null | .null, .cls _ | .null, .null
      | .intf .., .intf .. | .intf .., .null | .null, .intf .. =>
        return .binary (.bit1 false) op lt rt
      | _, _ => pure ()
    match binaryTy op lt.ann rt.ann with
    | some t => return .binary t op lt rt
    | none => error s!"invalid operand types {describe lt.ann} and {describe rt.ann} for a binary operator"
  | .cond _ c t f =>
    -- an operand without a self-determined type (an assignment pattern)
    -- gets the type of the other operand (10.8, 10.9)
    let fFirst := needsTarget t && !needsTarget f
    let ft0 ← if fFirst then some <$> infer fuel f else pure none
    -- the scope of the pattern identifiers of the predicate extends to `t`
    -- (12.6.3)
    let (ct, tt) ← scopedIf c.hasMatch do
      let ct ← predicate fuel c
      unless ct.ann.isNumeric do error s!"condition has type {describe ct.ann}"
      match ft0 with
      | some x => return (ct, ← inferWith fuel x.ann t)
      | none => return (ct, ← infer fuel t)
    let ft ← match ft0 with
      | some x => pure x
      | none => if needsTarget f then (inferWith fuel) tt.ann f else (infer fuel) f
    let ty? := match tt.ann, ft.ann with
      -- handles of classes derived from each other: the base class (11.4.11)
      | .cls a, .cls b =>
        if a == b then some (Ty.cls a)
        else none
      | a, b => condTyC ct.ann a b
    match ty? with
    | some ty => return .cond ty ct tt ft
    | none => error s!"incompatible branch types {describe tt.ann} and {describe ft.ann}"
  | .inside _ x set =>
    let xt ← infer fuel x
    let st ← set.mapM fun
      | .rangeItem _ lo hi => do
        let lt ← if lo matches .dollar _ then pure (.dollar xt.ann) else (infer fuel) lo
        let ht ← if hi matches .dollar _ then pure (.dollar xt.ann) else (infer fuel) hi
        pure (Expr.rangeItem (cmpCtx lt.ann ht.ann) lt ht)
      | i => infer fuel i
    return .inside (.bit1 (xt.ann.fs || st.any (·.ann.fs))) xt st
  | .concat _ [] =>
    error "an empty concatenation '{}' is only allowed as an unpacked array concatenation with a dynamic array or queue target (10.10)"
  | .concat _ es =>
    let ts ← concatOperands fuel es
    match concatTy (ts.map Expr.ann) with
    | some t => return .concat t ts
    | none => error "invalid operand types in a concatenation"
  | .repl .. =>
    let (r, zero) ← inferRepl fuel e
    if zero then
      error "a replication with a zero multiplier is only allowed within a concatenation (11.4.12.1)"
    return r
  | .call _ s n as =>
    match ← lookupSubr s n with
    | some (.letDecl k) => letExpand fuel k as
    | some (.subr false ret fs nreq nms) =>
      let sc ← canonScope s
      let ts ← callArgs fuel s!"function '{n}'" fs nreq true as nms
      -- `cg::get_coverage()` of a covergroup type (19.8)
      coverScopeCall sc n ts
      return .call ret sc n ts
    | some (.subr true _ _ _ _) => error s!"task '{n}' called as a function"
    | some (.svaDecl _) => error s!"sequence or property '{n}' used in an expression"
    | some _ => error s!"'{n}' is not a function"
    | none =>
      match ← builtinCall? fuel e false with
      | some r => return r
      | none => error s!"undeclared function '{n}'"
  | .methodCall p (.member _ o c) n as =>
    if n == "constraint_mode" || n == "rand_mode" then
      if let some r ← memberModeCall? fuel p o c n as false then return r
    let ot ← inferPrefix fuel (.member p o c)
    methodCallTy fuel ot n as false
  | .methodCall p (.ident q none c) n as =>
    -- `c.constraint_mode()` / `v.rand_mode()` of the class itself (18.8, 18.9)
    if (n == "constraint_mode" || n == "rand_mode") && (← get).curClass.isSome then
      if let some r ← memberModeCall? fuel p (.ident q none "this") c n as false then return r
    methodCallTy fuel (← inferPrefix fuel (.ident q none c)) n as false
  | .methodCall _ o n as =>
    let ot ← inferPrefix fuel o
    methodCallTy fuel ot n as false
  | .sysCall _ "$type" [_] | .sysCall _ "$typeof" [_] =>
    error "a type reference can only be compared with another type reference or used as a type (6.23)"
  | .sysCall _ "$cast" [d, s] =>
    -- the destination of a dynamic cast is written (6.24.2)
    unless isLv d do withPos d.ann (error "the destination of $cast must be a variable (6.24.2)")
    let dt ← infer fuel d
    let st ← infer fuel s
    if dt.ann matches .unpacked .. then
      withPos d.ann (error s!"the destination of $cast has type {describe dt.ann}; it must be singular (6.24.2)")
    return .sysCall Ty.int "$cast" [dt, st]
  | .sysCall _ "$clocking_event" _ =>
    error "a clocking event is only an argument of a sampled value function (16.9.3)"
  | .sysCall p n as =>
    -- the clocking event argument of a sampled value function (16.9.3):
    -- the second argument of `$rose`, `$fell`, `$stable` and `$changed`,
    -- the fourth of `$past`
    let isClock : Expr Pos → Bool := (· matches .sysCall _ "$clocking_event" _)
    if as.any isClock then
      let pos := if n == "$past" then 3 else 1
      unless (as.findIdx? isClock) == some pos && as.length == pos + 1 do
        withPos p (error s!"the clocking event of {n} is its {if n == "$past" then "fourth" else "second"} argument (16.9.3)")
    let ats ← as.mapM fun a => do
      match a with
      | .sysCall _ "$clocking_event" evs =>
        let es ← evs.mapM fun
          | .sysCall _ k (e :: iff) => do
            let et ← infer fuel e
            if k != "$event" && et.ann.isReal then
              withPos e.ann (error s!"edge event control on an expression of type {describe et.ann} (9.4.2)")
            return Expr.sysCall Ty.void k (et :: (← iff.mapM (infer fuel)))
          | x => withPos x.ann (error "invalid clocking event")
        return Expr.sysCall Ty.void "$clocking_event" es
      | _ => inferArg fuel a
    match sysFunTy n (ats.map Expr.ann) with
    | some t => return .sysCall t n ats
    | none =>
      if isSysTask n then return .sysCall .void n ats
      if n == "$get_coverage" then error "'$get_coverage' takes no arguments (19.9)"
      -- the array query functions (20.7)
      if !ats.isEmpty then
        if ["$size", "$left", "$right", "$low", "$high", "$increment", "$dimensions",
            "$unpacked_dimensions"].contains n then
          error s!"{n} expects an array or integral argument"
      error s!"unsupported system function '{n}' with {as.length} argument(s)"
  | .castSimple _ st x =>
    let t := st.ty
    let xt ← inferWith fuel t x
    return .castSimple t st xt
  | .castPrimary _ tp x =>
    match ← typeName? fuel tp with
    | some t =>
      let xt ← inferWith fuel t x
      let tp' : Expr Ty := match tp with
        | .ident _ s n => Expr.ident t s n
        | _ => Expr.dollar t
      return .castPrimary t tp' xt
    | none =>
      if x matches .pattern .. then
        let what := match tp with
          | .ident _ none n => s!"`{n}'"
          | .ident _ (some s) n => s!"`{s}::{n}'"
          | _ => "an expression"
        error s!"the prefix of an assignment pattern must be a type, but got {what}"
      let tt ← infer fuel tp
      let w ← evalConst fuel tp
      if w ≤ 0 then error "size of a cast must be positive (6.24.1)"
      let xt ← infer fuel x
      checkIntegral "operand of a size cast" xt
      return .castPrimary (.bv w.toNat xt.ann.signed xt.ann.fs) tt xt
  | .castSign _ s x =>
    let xt ← infer fuel x
    checkIntegral "operand of a signedness cast" xt
    return .castSign (.bv xt.ann.width (s == .signed) xt.ann.fs) s xt
  | .castConst _ x =>
    let xt ← infer fuel x
    return .castConst xt.ann xt
  | .pattern .. => error "assignment pattern without a known target type (10.9)"
  | .newObj .. => error "'new' without a known target class type (8.7)"
  | .newArray .. => error "'new[]' without a known target dynamic array type (7.5.1)"
  | .incDec _ op x =>
    let xt ← inferLvalue fuel x
    recordDriver fuel .proc x
    unless xt.ann.isNumeric do error s!"increment/decrement of type {describe xt.ann}"
    if xt.ann.isEnumTy then
      error s!"increment/decrement of a variable of enum type {describe xt.ann}: the int result needs a cast (6.19.4)"
    return .incDec xt.ann op xt
  | .assign _ op l r =>
    let lt ← inferLvalue fuel l
    recordDriver fuel .proc l
    let rt ← inferWith fuel lt.ann r
    if op == .eq then checkAssignE lt.ann rt
    if let some b := op.toBinOp? then
      if (binaryTy b lt.ann rt.ann).isNone then error "invalid operand types for an operator assignment"
      if lt.ann.isEnumTy then
        error s!"operator assignment to a variable of enum type {describe lt.ann}: the int result needs a cast (6.19.4)"
    return .assign lt.ann op lt rt
  | .dollar _ => return .dollar Ty.int
  | .typeArg .. => error "type used as an expression"
  | .empty _ => error "omitted argument (13.5.3)"
  | .rangeItem .. => error "value range outside of 'inside'"
  | .keyMember .. | .keyDefault .. | .keyIndex .. => error "pattern key outside of an assignment pattern"
  | .uconcat .. => error "unpacked array concatenation without an unpacked array target (10.10)"
  | .stream .. =>
    error "a streaming concatenation used as an operand must be cast to a bit-stream type (11.4.14)"
  | .newCopy _ x =>
    let xt ← infer fuel x
    let .cls c := xt.ann |
      error s!"a shallow copy 'new e' needs a class object, not {describe xt.ann} (8.12)"
    return .newCopy (.cls c) xt
  | .patVar _ n => error s!"pattern identifier '.{n}' outside of a pattern (12.6)"
  | .patWild _ => error "wildcard pattern '.*' outside of a pattern (12.6)"
  | .matchPat .. | .guarded .. =>
    error "a pattern match or '&&&' outside of the predicate of an if statement, a conditional expression or a case item (12.6)"
  | .tagged _ m _ => error s!"tagged union expression 'tagged {m}' without a known target type (11.9)"
termination_by structural fuel

/-- Expand an instance of a `let` (11.12): the actual arguments are typed
in the context of the instance, and cast to the types of typed formals
(6.22.4); the body is typed with the scopes of the declaration, where
the formals stand for the actuals.  Omitted actuals take the defaults,
typed in the scope of the declaration. -/
def letExpand (fuel : Nat) (k : Nat) (as : List (Expr Pos)) : TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let env ← get
  let some li := env.lets.get? k | error "unknown let declaration"
  let slots ← letArgs li as
  let castTo (t? : Option Ty) (x : Expr Ty) : TC (Expr Ty) := do
    match t? with
    | none => return x
    | some t =>
      unless (t.isNumeric && x.ann.isNumeric) || assignCompatibleIn (← get) t x.ann do
        error s!"the actual argument of type {describe x.ann} is not cast compatible with the type {describe t} of the formal (11.12, 6.22.4)"
      return .castPrimary t (.ident t none (toString t)) x
  -- actual arguments, in the scope of the instance
  let mut acts : List (Option (Expr Ty)) := []
  for ((_, t?, _), a) in li.ports.zip slots do
    match a with
    | some x => acts := acts ++ [some (← withPos x.ann (castTo t? (← inferWith fuel (t?.getD .void) x)))]
    | none => acts := acts ++ [none]
  -- names of the body that a declaration at the instance hides from the
  -- declaration of the let (11.12): `svsim` resolves names at the instance
  if env.unroll && li.scopeIds.length < env.scopeIds.length &&
      env.scopeIds.drop (env.scopeIds.length - li.scopeIds.length) == li.scopeIds then
    let inner := env.scopes.take (env.scopeIds.length - li.scopeIds.length)
    for (_, s, n) in li.body.idents do
      if s.isNone && !(li.ports.any (·.1 == n)) && inner.any (·.contains n) then
        error s!"unsupported: the name '{n}' of the body of let '{li.name}' is hidden by a declaration at its instance (11.12)"
  -- the body, in the scopes of the declaration (also in the
  -- instantiation of a bind directive, 23.11)
  let saved := (← get)
  modify fun e => { e with scopes := li.scopes, scopeIds := li.scopeIds,
                           dp := { e.dp with inBind := none } }
  let r ← withWhere s!"let '{li.name}'" <| withScope do
    for ((n, t?, d), a) in li.ports.zip acts do
      let x ← match a, d with
        | some x, _ => pure x
        | none, some d => withPos d.ann (castTo t? (← inferWith fuel (t?.getD .void) d))
        | none, none => error s!"missing argument '{n}' of let '{li.name}' (11.12)"
      declare n (.letActual x)
    infer fuel li.body
  modify fun e => { e with scopes := saved.scopes, scopeIds := saved.scopeIds,
                           redeclarable := saved.redeclarable,
                           dp := { e.dp with inBind := saved.dp.inBind } }
  return r
termination_by structural fuel

/-- A method call `o.n(as)` on an object of type `ot.ann` (8.6, 6.16,
7.12, 6.19.5), or a call of a subroutine through a hierarchical name
(23.6).  `asStmt` allows tasks. -/
def methodCallTy (fuel : Nat) (ot : Expr Ty) (n : String) (as : List (Expr Pos)) (asStmt : Bool) :
    TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  match ot.ann with
  | .scope _ | .intf .. | .cls _ =>
    if let .cls c := ot.ann then
      if let some msg := memberVisible (← get) c n then error msg
    -- `super.new(...)`: the constructor of the base class (8.15)
    let sym ← memberSym ot.ann n
    match sym, n with
    | some (.subr isTask ret fs nreq nms), _ =>
      if isTask && !asStmt then error s!"task '{n}' called as a function"
      if isTask && (← get).inFunc then
        let (w, c, _) ← funcCtx
        error s!"task '{n}' called from {w} ({c})"
      let ts ← callArgs fuel s!"method '{n}'" fs nreq true as nms
      -- the built-in methods of covergroups (19.8)
      if let .cls c := ot.ann then
        if Cover.isCover (← get) c then
          if ret matches .void && !asStmt then error s!"method '{n}' returns no value (19.8)"
          if n == "get_coverage" || n == "get_inst_coverage" then coverageArgs n ts
      return .methodCall ret ot n ts
    | none, "new" => return .methodCall .void ot n (← callArgs fuel "constructor" [] 0 true as)
    | some _, _ => error s!"'{n}' is not a method"
    | none, _ =>
      if let .cls c := ot.ann then
        -- a covergroup has only the methods of 19.8
        if let some l := ((← get).classes.get? c).bind (·.cover) then
          error s!"a {l.text} has no method '{n}' (19.8)"
        if let some r ← classBuiltin fuel ot n as asStmt then return r
      error s!"{describe ot.ann} has no method '{n}'"
  | t =>
    match builtinMethod t n with
    | some (ret, fs) =>
      if ret matches .void && !asStmt then error s!"method '{n}' returns no value"
      if t matches .unpacked _ (.assoc _) && ["first", "last", "next", "prev"].contains n then
        -- the argument is a `ref` to a variable of the index type (7.9.4)
        let [x] := as | error s!"method '{n}' of an associative array takes one argument (7.9.4)"
        unless isLv x do withPos x.ann (error s!"the argument of '{n}' must be a variable (7.9.4)")
        let xt ← infer fuel x
        let kt := fs.headD Ty.int
        unless assignCompatibleIn (← get) xt.ann kt do
          withPos x.ann (error s!"the argument of '{n}' has type {describe xt.ann}, not compatible with the index type {describe kt} (7.9.4)")
        return .methodCall ret ot n [xt]
      return .methodCall ret ot n (← callArgs fuel s!"method '{n}'" fs 0 false as)
    | none =>
      if t matches .unpacked .. && ["find", "find_index", "find_first", "find_first_index",
          "find_last", "find_last_index"].contains n then
        error s!"the locator method '{n}' requires a 'with' clause (7.12.1)"
      if t matches .unpacked _ (.assoc _) && ["sort", "rsort", "reverse", "shuffle"].contains n then
        error s!"the ordering method '{n}' cannot be applied to an associative array (7.12.2)"
      error s!"type {describe t} has no method '{n}'"
termination_by structural fuel

/-- Self-determined type, where an assignment pattern, a class
constructor, or a dynamic array constructor takes the target type `t`
from its context (10.9, 8.7, 7.5.1). -/
def inferWith (fuel : Nat) (t : Ty) (e : Expr Pos) : TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withPos e.ann do
  if let some e' ← scopeChain? fuel e then return ← inferWith fuel t e'
  match e with
  | .pattern _ items => typePattern fuel t items
  | .cond _ c a b =>
    -- the second and third operands are in the assignment-like context
    -- (10.8) when one of them needs it
    unless needsTarget a || needsTarget b do return ← infer fuel e
    let (ct, at_) ← scopedIf c.hasMatch do
      let ct ← predicate fuel c
      unless ct.ann.isNumeric do error s!"condition has type {describe ct.ann}"
      return (ct, ← inferWith fuel t a)
    let bt ← inferWith fuel t b
    match condTyC ct.ann at_.ann bt.ann with
    | some ty => return .cond ty ct at_ bt
    | none => error s!"incompatible branch types {describe at_.ann} and {describe bt.ann}"
  | .methodCall p (.call _ (some "#") c cs) "new" as =>
    -- a typed constructor call `C #(...)::new` (8.8)
    inferWith fuel t (.newObj p (some (← classScopeKey fuel c cs)) as)
  | .newObj _ c as =>
    let .cls target := t | error s!"'new' assigned to a non-class type {describe t}"
    let cls ← match c with
      | some n =>
        -- a class name, or the key of a specialization (from `C #(...)::new`)
        let sym ← if ((← get).classes.get? n).isSome && (n.splitOn "#(").length > 1 then
            pure (some (Sym.classT n))
          else lookup none n
        match sym with
        | some (.classT k) =>
          unless derivesFrom (← get) k target do
            error s!"class '{k}' is not derived from '{target}' (8.8)"
          pure k
        | _ => error s!"unknown class '{n}'"
      | none => pure target
    if let some ci := (← get).classes.get? cls then
      if ci.isInterface then error s!"cannot construct an object of interface class '{cls}' (8.26)"
      -- in the generic body of a class with type parameters, the class may
      -- be a type parameter's default (8.25)
      if ci.isVirtual && !(← get).genericTypes then
        error s!"cannot construct an object of virtual class '{cls}' (8.21)"
    let as' ← match classMember? (← get) cls "new" with
      | some (.subr _ _ fs nreq nms) => callArgs fuel "constructor" fs nreq true as nms
      | _ => callArgs fuel "constructor" [] 0 true as
    return .newObj (.cls cls) c as'
  | .newArray _ n init =>
    let .unpacked _ .dynamic := t | error s!"'new[]' assigned to a non-dynamic array {describe t}"
    let nt ← infer fuel n
    checkIntegral "size of a dynamic array" nt
    let it ← init.mapM fun x => do
      let xt ← inferWith fuel t x
      checkAssign t xt.ann
      pure xt
    return .newArray t nt it
  | .lit p (.str s) =>
    match t with
    | .unpacked et d =>
      -- a string literal assigned to an unpacked array of bytes, left
      -- justified (5.9): the unpacked array concatenation of its
      -- characters, padded with zeros for a fixed-size array
      unless et.isIntegral && et.width == 8 && !(d matches .assoc _) do return ← infer fuel e
      let hex (b : UInt8) : String :=
        let h := String.ofList (Nat.toDigits 16 b.toNat)
        if h.length < 2 then "0" ++ h else h
      let byteLit (b : UInt8) : Expr Pos :=
        .lit p (.int { size := some 8, based := true, signed := false, base := .hex, digits := hex b })
      let bytes := s.toUTF8.toList
      let bytes := match d with
        | .range r =>
          if bytes.length ≥ r.width then bytes.take r.width
          else bytes ++ List.replicate (r.width - bytes.length) 0
        | _ => bytes
      unpackedConcat fuel t et d (bytes.map byteLit)
    | _ => infer fuel e
  | .concat _ es =>
    match t with
    | .unpacked _ (.assoc _) =>
      error "an unpacked array concatenation cannot have an associative array target (10.10)"
    | .unpacked et d => unpackedConcat fuel t et d es
    | _ => infer fuel e
  | .stream .. =>
    let st ← inferStream fuel e
    unless t.isBitStream do
      error s!"the target of a streaming concatenation must have a bit-stream type, not {describe t} (11.4.14)"
    if let (some ws, some wt) := (st.ann.streamBits?, t.streamBits?) then
      if wt < ws then
        error s!"the stream ({ws} bits) is wider than the target type {describe t} ({wt} bits) (11.4.14)"
    -- the stream is cast to the target type (11.4.14): the node takes the
    -- target type
    match st with
    | .stream _ l sl items => return .stream t l sl items
    | _ => return st
  | .tagged _ m x =>
    let .struct _ .taggedUnion _ _ ms := t |
      error s!"tagged union expression 'tagged {m}' assigned to {describe t}, which is not a tagged union (11.9)"
    let some mt := ms.lookup m | error s!"tagged union {describe t} has no member '{m}' (11.9)"
    match x, mt with
    | .empty _, .void => return .tagged t m (.empty .void)
    | .empty _, _ => error s!"member '{m}' of {describe t} is not void: 'tagged {m}' needs a value (11.9)"
    | _, .void => error s!"member '{m}' of {describe t} is void: 'tagged {m}' takes no value (11.9)"
    | _, _ =>
      let xt ← inferWith fuel mt x
      withPos x.ann (checkAssignE mt xt)
      return .tagged t m xt
  | _ => infer fuel e
termination_by structural fuel

/-- Unpacked array concatenation `{...}` with target type `t`, an array
of elements of type `et` with the slowest-varying dimension `d` (10.10):
each item has a self-determined type and is either an element or an
unpacked array whose elements are assignment compatible with `et`; for a
fixed-size target, the number of elements must match. -/
def unpackedConcat (fuel : Nat) (t et : Ty) (d : UDim) (es : List (Expr Pos)) : TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let mut out := []
  let mut count : Option Nat := some 0
  for x in es do
    let xt ← withPos x.ann do
      match x with
      | .concat _ [] => error "an unpacked array concatenation cannot be an item of an unpacked array concatenation (10.10.3)"
      | .stream .. => inferStream fuel x
      | _ => infer fuel x
    let env ← get
    if assignCompatibleIn env et xt.ann then
      count := count.map (· + 1)
    else
      match xt.ann with
      | .unpacked e' d' =>
        unless assignCompatibleIn env et e' do
          withPos x.ann (error s!"an array item of type {describe xt.ann} in an unpacked array concatenation of type {describe t}: its elements are not assignment compatible with {describe et} (10.10)")
        count := match d', count with
          | .range r, some c => some (c + r.width)
          | _, _ => none
      | _ =>
        withPos x.ann (error s!"an item of type {describe xt.ann} in an unpacked array concatenation of type {describe t} (10.10)")
    out := out ++ [xt]
  if let (.range r, some c) := (d, count) then
    if c != r.width then
      error s!"unpacked array concatenation with {c} elements assigned to {describe t}, which has {r.width} (10.10)"
  return .uconcat t out
termination_by structural fuel

/-- A streaming concatenation (11.4.14): the items are expressions of
bit-stream types or streaming concatenations; an item `a with [r]` (parsed
as a select or part-select of `a`) is a slice of the unpacked array `a`
whose bounds need not be constant.  The slice size is a simple type or a
positive constant. -/
def inferStream (fuel : Nat) (e : Expr Pos) : TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withPos e.ann do
  let .stream _ l sl es := e | infer fuel e
  let slA ← withPos sl.ann do
    match sl with
    | .empty _ => pure (Expr.empty Ty.void)
    | _ =>
      match ← typeName? fuel sl with
      | some t =>
        unless t.isIntegral do error s!"slice type {describe t} is not integral (11.4.14.2)"
        pure (match sl with
          | .typeArg _ st => Expr.typeArg t st
          | .ident _ s n => Expr.ident t s n
          | _ => Expr.empty t)
      | none =>
        let st ← infer fuel sl
        checkIntegral "slice size" st
        if (← evalConst fuel sl) ≤ 0 then error "the slice size of a streaming concatenation must be positive (11.4.14.2)"
        pure st
  let items ← es.mapM fun x => withPos x.ann do
    let xt ← match x with
      | .stream .. => inferStream fuel x
      | .range _ b m l => do
        let bt ← infer fuel b
        if let .unpacked el _ := bt.ann then
          -- `b with [m:l]`
          let mt ← infer fuel m
          let lt ← infer fuel l
          checkIntegral "array range" mt
          checkIntegral "array range" lt
          pure (Expr.range (.unpacked el .dynamic) bt mt lt)
        else (infer fuel) x
      | .indexed _ b st up wd => do
        let bt ← infer fuel b
        if let .unpacked el _ := bt.ann then
          let stt ← infer fuel st
          let wt ← infer fuel wd
          checkIntegral "array range" stt
          checkIntegral "array range" wt
          pure (Expr.indexed (.unpacked el .dynamic) bt stt up wt)
        else (infer fuel) x
      | _ => infer fuel x
    unless xt.ann.isBitStream || x.isStream do
      error s!"an item of type {describe xt.ann} cannot be streamed (11.4.14.1)"
    pure xt
  return .stream (streamTy (items.map Expr.ann)) l slA items
termination_by structural fuel

def typePattern (fuel : Nat) (t : Ty) (items : List (Expr Pos)) : TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  -- a replication `'{n{a, b}}` in a structure pattern stands for `n`
  -- copies of the items, one per member (10.9.2)
  if let (.struct .., [.repl _ n xs]) := (t, items) then
    let k ← withPos n.ann (evalConst fuel n)
    if k ≤ 0 then withPos n.ann (error s!"replication count {k} in a structure pattern (10.9.2)")
    return ← typePattern fuel t (List.replicate k.toNat xs).flatten
  -- a type key sets the members or elements of that type (10.9.1,
  -- 10.9.2); the key is annotated with the type
  let typeKey (kt : Ty) (k : Expr Ty) (x : Expr Pos) : TC (Expr Ty) := do
    unless t.patternElemTy?.isSome || t matches .struct .. do
      error s!"type key in a pattern of type {describe t}"
    let xt ← inferWith fuel kt x
    pure (Expr.keyIndex kt k xt)
  let mut out := []
  let mut i := 0
  for it in items do
    let it' ← withPos it.ann <| match it with
      | .keyMember p n x => do
        if let some mt := t.memberTy? n then
          let xt ← inferWith fuel mt x
          return Expr.keyMember mt n xt
        -- a key that is not a member: a type name is a type key (a
        -- `simple_type` may be a `ps_type_identifier`, A.2.2.1, A.6.7.1,
        -- 10.9.1, 10.9.2); otherwise it is an index key in an array pattern
        if let some kt ← typeName? fuel (.ident p none n) then
          return ← typeKey kt (.sysCall kt "$type" []) x
        match t.patternElemTy? with
        | some et => do
          let kt ← infer fuel (.ident p none n)
          let xt ← inferWith fuel et x
          pure (Expr.keyIndex et kt xt)
        | none => error s!"type {describe t} has no member '{n}'"
      | .keyDefault _ x => do
        let xt ← match t.patternElemTy? with
          | some et => inferWith fuel et x
          | none => infer fuel x
        pure (Expr.keyDefault xt.ann xt)
      | .keyIndex _ (.typeArg _ st) x => typeKey st.ty (.typeArg st.ty st) x
      | .keyIndex _ k x => do
        -- a package-scoped type name `p::t` (`ps_type_identifier`)
        if k matches .ident _ (some _) _ then
          if let some kt ← typeName? fuel k then
            return ← typeKey kt (.sysCall kt "$type" []) x
        match t.patternElemTy? with
        | some et => do
          let kt ← infer fuel k
          let xt ← inferWith fuel et x
          pure (Expr.keyIndex et kt xt)
        | none => error s!"the key of an assignment pattern of type {describe t} must be a member name, a type, or default (10.9.2)"
      | .repl _ n xs =>
        match t.patternElemTy? with
        | some et => do
          let nt ← infer fuel n
          let _ ← evalConst fuel n
          let xts ← xs.mapM (inferWith fuel et)
          pure (Expr.repl t nt xts)
        | none => error s!"replication in a pattern of type {describe t}"
      | x =>
        match t.patternItemTy? i with
        | some et => inferWith fuel et x
        | none => error s!"too many items in an assignment pattern of type {describe t}"
    out := out ++ [it']
    i := i + 1
  if let .struct _ _ _ _ ms := t then
    if items.all (fun x => !(x matches .keyMember .. | .keyDefault .. | .keyIndex _ (.typeArg ..) _)) &&
       items.length != ms.toList.length then
      error s!"assignment pattern has {items.length} items, type {describe t} has {ms.toList.length} members"
  -- a positional pattern for a fixed-size array has one item per element
  -- (10.9.1)
  if let .unpacked _ (.range r) := t then
    if items.all (fun x => !(x matches .keyMember .. | .keyDefault .. | .keyIndex .. | .repl ..)) &&
       items.length != r.width then
      error s!"assignment pattern has {items.length} items, type {describe t} has {r.width} elements (10.9.1)"
  return .pattern t out
termination_by structural fuel

/-- Check the pattern `pat` against a value of type `t` (12.6), declaring
its pattern identifiers in the current scope as constants of the type of
the value they match.  The identifiers of one pattern are unique. -/
def matchPattern (fuel : Nat) (t : Ty) (pat : Expr Pos) : TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let vs := patternVars pat
  let mut seen : List String := []
  for v in vs do
    if seen.contains v then
      withPos pat.ann (error s!"pattern identifier '{v}' is used more than once in a pattern (12.6)")
    seen := v :: seen
    -- each pattern introduces a new scope (12.6): a pattern identifier
    -- may hide an earlier one
    allowRedeclaration v
  checkPattern fuel t pat
termination_by structural fuel

/-- The pattern `p` of a member of type `t` in a structure or tagged
pattern: a constant expression becomes `matchPat (.empty t) p`, the form of
a case item, so that it is evaluated at its common type with the member
(`matchCtx`) and not as an item of an assignment pattern. -/
def memberPattern (t : Ty) (p : Expr Ty) : Expr Ty :=
  match p with
  | .patVar .. | .patWild _ | .pattern .. | .tagged .. => p
  | _ => .matchPat (.bit1 false) (.empty t) p

/-- Check the pattern `pat` against a value of type `t` (12.6, A.6.7.1):
`.v` matches any value, `.*` too; a constant expression pattern is an
integral constant assignment compatible with `t`; `tagged m [p]` needs a
tagged union with member `m`, and `p` exactly when `m` is not `void`; an
assignment pattern of patterns needs a structure and has one pattern per
member, or patterns for named members. -/
def checkPattern (fuel : Nat) (t : Ty) (pat : Expr Pos) : TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withPos pat.ann do
  match pat with
  | .patVar _ n =>
    declare n (.constVar t)
    return .patVar t n
  | .patWild _ => return .patWild t
  | .tagged _ m x =>
    let .struct _ .taggedUnion _ _ ms := t |
      error s!"pattern 'tagged {m}' matched against {describe t}, which is not a tagged union (12.6)"
    let some mt := ms.lookup m | error s!"tagged union {describe t} has no member '{m}' (12.6)"
    match x, mt with
    | .empty _, .void => return .tagged t m (.empty .void)
    | .empty _, _ =>
      error s!"member '{m}' of {describe t} is not void: the pattern 'tagged {m}' needs a nested pattern (12.6)"
    | _, .void =>
      error s!"member '{m}' of {describe t} is void: the pattern 'tagged {m}' takes no nested pattern (12.6)"
    | _, _ => return .tagged t m (memberPattern mt (← checkPattern fuel mt x))
  | .pattern _ items =>
    let .struct _ k _ _ ms := t |
      error s!"structure pattern matched against {describe t}, which is not a structure (12.6)"
    if k != .struct then
      error s!"structure pattern matched against {describe t}, which is not a structure (12.6)"
    let mems := ms.toList
    if items.all (· matches .keyMember ..) then
      let mut seen : List String := []
      let mut out := []
      for it in items do
        let .keyMember _ n x := it | unreachable!
        let some mt := ms.lookup n |
          withPos it.ann (error s!"structure {describe t} has no member '{n}' (12.6)")
        if seen.contains n then
          withPos it.ann (error s!"member '{n}' is matched more than once in a structure pattern (12.6)")
        seen := n :: seen
        out := out ++ [Expr.keyMember mt n (memberPattern mt (← checkPattern fuel mt x))]
      return .pattern t out
    if items.any (· matches .keyMember ..) then
      error "the patterns of a structure pattern must be all positional or all named (12.6)"
    if items.length != mems.length then
      error s!"structure pattern has {items.length} patterns, type {describe t} has {mems.length} members (12.6)"
    let mut out := []
    for (it, (_, mt)) in items.zip mems do
      out := out ++ [memberPattern mt (← checkPattern fuel mt it)]
    return .pattern t out
  | x =>
    if let some n ← nonConstRef? x then
      error s!"a constant expression pattern refers to '{n}', which is not a constant (12.6)"
    let xt ← inferWith fuel t x
    unless xt.ann.isIntegral do
      error s!"a constant expression pattern has type {describe xt.ann}, which is not integral (12.6)"
    checkAssignE t xt
    return xt
termination_by structural fuel

/-- The predicate of an `if` statement or a conditional expression
(12.6.2, 12.6.3): clauses `e` or `e matches p` separated by `&&&`; the
pattern identifiers are declared in the current scope. -/
def predicate (fuel : Nat) (c : Expr Pos) : TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withPos c.ann do
  match c with
  | .matchPat _ x pat =>
    let xt ← infer fuel x
    return .matchPat (.bit1 false) xt (← matchPattern fuel xt.ann pat)
  | .guarded _ l r =>
    let lt ← predicate fuel l
    let rt ← predicate fuel r
    for x in [lt, rt] do
      unless x.ann.isNumeric || x.ann matches .cls _ do
        withPos (← pure c.ann) (error s!"a clause of a predicate has type {describe x.ann}")
    return .guarded (.bit1 (lt.ann.fs || rt.ann.fs)) lt rt
  | _ => infer fuel c
termination_by structural fuel

/-- The left-hand side of an item of a pattern-matching case statement
whose expression has type `t` (12.6.1): `pattern [&&& filter]`. -/
def casePattern (fuel : Nat) (t : Ty) (l : Expr Pos) : TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withPos l.ann do
  match l with
  | .matchPat _ (.empty _) pat => return .matchPat (.bit1 false) (.empty t) (← matchPattern fuel t pat)
  | .guarded _ l r =>
    let lt ← casePattern fuel t l
    let rt ← infer fuel r
    unless rt.ann.isNumeric || rt.ann matches .cls _ do
      withPos r.ann (error s!"the filter expression of a case item has type {describe rt.ann} (12.6.1)")
    return .guarded (.bit1 rt.ann.fs) lt rt
  | _ => error "an item of a pattern-matching case statement must be a pattern (12.6.1)"
termination_by structural fuel

/-- The assignments that Clause 19 does not allow, for the lvalue `e`
with the type `t`: to `option.per_instance` and
`option.get_inst_coverage`, which "can only be set in the covergroup
definition", to `option.auto_bin_max` and `option.detect_overlap`
("only ... in the covergroup or coverpoint definition", 19.7), to
`type_option.strobe` (19.7.1), and to the variable of an embedded
covergroup outside of the constructor of its class (19.4;
`Env.ctorConsts` has `covergroup NAME` in the constructor). -/
def coverLvalue (e : Expr Pos) (t : Expr Ty) : TC Unit := do
  let env ← get
  let level (k : String) : Option CoverLevel := (env.classes.get? k).bind (·.cover)
  let ofCover (x : Expr Ty) : Bool := match x.ann with
    | .cls k => (level k).isSome
    | _ => false
  match t with
  | .member _ (.member _ o "option") m =>
    if ofCover o then
      if m == "per_instance" || m == "get_inst_coverage" then
        error s!"'option.{m}' can only be set in the covergroup definition (19.7)"
      if m == "auto_bin_max" || m == "detect_overlap" then
        error s!"'option.{m}' can only be set in the covergroup or coverpoint definition (19.7)"
  | .member _ (.member _ o "type_option") "strobe" =>
    if ofCover o then error "'type_option.strobe' can only be set in the covergroup definition (19.7.1)"
  | .member _ (.ident _ (some k) "type_option") "strobe" =>
    if (level k).isSome then
      error "'type_option.strobe' can only be set in the covergroup definition (19.7.1)"
  | _ => pure ()
  if let .cls k := t.ann then
    if level k == some .group && ((env.classes.get? k).bind (·.coverOwner)).isSome then
      let (inCtor, n) := match e with
        | .ident _ none n | .member _ (.ident _ none "this") n =>
          (env.ctorConsts.contains ("covergroup " ++ n), n)
        | .member _ _ n => (false, n)
        | _ => (false, k)
      unless inCtor do
        error s!"assignment to the embedded covergroup '{n}': it may only be assigned in the constructor of its class (19.4)"

/-- Type of an lvalue (variable or net, selects of it, concatenations).
Procedural assignments may only assign to variables (10.4); no assignment
may target a constant or a `const` variable (6.20.6), or a member of an
interface that its modport declares as an input (25.5). -/
def inferLvalueAs (fuel : Nat) (procedural : Bool) (e : Expr Pos) : TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withPos e.ann do
  unless isLv e do error "invalid left-hand side of an assignment"
  if e matches .pattern .. then
    error "an assignment pattern as the left-hand side of an assignment is not supported (10.9)"
  for (s, n) in lvRoots e do
    match ← lookup s n with
    | some (.param ..) | some (.enumConst ..) => error s!"cannot assign to constant '{n}'"
    | some (.constVar _) =>
      -- the constructor may assign an instance constant once (8.19)
      unless s.isNone && (← get).ctorConsts.contains n &&
          !(← currentScope).contains n do
        error s!"assignment to const variable '{n}' (6.20.6)"
    | some (.var _ true) =>
      if procedural then error s!"procedural assignment to net '{n}' (10.4)"
    | some (.intfArr _) =>
      -- only the members of its elements are assigned
      if (selectRoot e).isSome || e matches .range .. | .indexed .. then
        error s!"assignment to '{n}', an array of interface instances"
      if let .member _ b@(.select ..) f := e then
        if (selectRoot b).isSome then
          if let .intf i (some mp) := (← infer fuel b).ann then
            let ports := (((← get).units.get? i).map (·.modports)).getD [] |>.lookup mp
            if ports.any (·.any fun (d, x) => x == f && d == .input) then
              error s!"assignment to '{f}', an input of modport '{unitBase i}.{mp}' (25.5)"
    | some (.intfInst i (some mp)) =>
      if let .member _ (.ident _ none _) f := e then
        let ports := (((← get).units.get? i).map (·.modports)).getD [] |>.lookup mp
        if ports.any (·.any fun (d, x) => x == f && d == .input) then
          error s!"assignment to '{f}', an input of modport '{unitBase i}.{mp}' (25.5)"
    | some (.block id _) =>
      -- an input clockvar, or a const variable of a named block (14.3, 6.20.6)
      if let .member _ (.ident _ none _) f := e then
        if let some (.constVar _) := ((← get).blockScopes.get? id).bind (·.get? f) then
          error s!"assignment to '{n}.{f}', an input clockvar or a const variable (14.3, 6.20.6)"
    | _ => pure ()
  let t ← if e.isStream then (inferStream fuel) e else (infer fuel) e
  coverLvalue e t
  return t
termination_by structural fuel

def inferLvalue (fuel : Nat) (e : Expr Pos) : TC (Expr Ty) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => inferLvalueAs fuel true e
termination_by structural fuel

/-- The value of a constant select expression, if it is one (11.5.3). -/
def constSel? (fuel : Nat) (e : Expr Pos) : TC (Option Int) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 =>
  try some <$> evalConst fuel e catch _ => pure none
termination_by structural fuel

/-- The root (with its position) and the longest static prefix (11.5.3)
of a written expression; `true` if it ends at a non-constant select. -/
def lspOf (fuel : Nat) (e : Expr Pos) :
    TC (Option ((Pos × Option String × String) × Array LspElem × Bool)) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 =>
  match e with
  | .ident p s n => return some ((p, s, n), #[], false)
  | .member _ b f => do
    let some (r, p, stop) ← lspOf fuel b | return none
    return some (r, if stop then p else p.push (.mem f), stop)
  | .select _ b i => do
    let some (r, p, stop) ← lspOf fuel b | return none
    if stop then return some (r, p, true)
    match ← constSel? fuel i with
    | some v => return some (r, p.push (.idx v v), false)
    | none => return some (r, p, true)
  | .range _ b m l => do
    let some (r, p, stop) ← lspOf fuel b | return none
    if stop then return some (r, p, true)
    match ← constSel? fuel m, ← constSel? fuel l with
    | some m, some l => return some (r, p.push (.idx (min m l) (max m l)), false)
    | _, _ => return some (r, p, true)
  | .indexed _ b st up wd => do
    let some (r, p, stop) ← lspOf fuel b | return none
    if stop then return some (r, p, true)
    match ← constSel? fuel st, ← constSel? fuel wd with
    | some s, some w =>
      let (lo, hi) := if up then (s, s + w - 1) else (s - w + 1, s)
      return some (r, p.push (.idx lo hi), false)
    | _, _ => return some (r, p, true)
  | _ => return none
termination_by structural fuel

/-- Record a write of the variables of the lvalue `e` for the checks of
6.5 (`checkDrivers`).  Nets, hierarchical references and package
variables are not recorded. -/
def recordDriver (fuel : Nat) (k : DriverKind) (e : Expr Pos) : TC Unit :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  match e with
  | .concat _ es | .pattern _ es | .stream _ _ _ es => es.forM (recordDriver fuel k)
  | _ =>
    let env ← get
    if env.scopes.length != env.scopeIds.length then return
    let some ((pos, none, n), path, _) ← lspOf fuel e | return
    let some j := env.scopes.findIdx? (·.contains n) | return
    let some (.var _ isNet) := env.scopes[j]!.get? n | return
    let net := isNet && env.unresolvedNets.contains (env.scopeIds[j]!, n)
    if isNet && !net then return
    let d : Driver := { scope := env.scopeIds[j]!, name := n, path := path.toList, kind := k,
                        pos, alt := env.genAlt, net }
    modify fun env => { env with drivers := d :: env.drivers }
termination_by structural fuel

-- Constraint blocks and inline constraints (18.5, 18.7)

/-- A constraint expression: integral or real (18.5.5, 18.5.6), without
operators with side effects (18.5). -/
def consExpr (fuel : Nat) (e : Expr Pos) : TC (Expr Ann) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withPos e.ann do
  if let some x := sideEffect? e then
    withPos x.ann <| error "operators with side effects (increment, decrement, assignment) are not allowed in constraints (18.5)"
  let a ← annSelf fuel e
  unless a.ann.self.isIntegral || a.ann.self.isReal do
    error s!"constraint expression of type {describe a.ann.self}: constraint expressions are integral or real (18.5)"
  return a
termination_by structural fuel

/-- `expression dist { dist_list }` (18.5.3): the expression and the
values are typed as the operands of `inside`. -/
def consDist (fuel : Nat) (cc : Option (String × Nat)) (e : Expr Pos) (ds : List (DistItem Pos)) :
    TC (Expr Ann × List (DistItem Ann)) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withPos e.ann do
  if let some x := ([e] ++ ds.filterMap (·.range) ++ ds.filterMap (·.weight.map (·.2))).findSome? sideEffect? then
    withPos x.ann <| error "operators with side effects (increment, decrement, assignment) are not allowed in constraints (18.5)"
  if (ds.filter (·.range.isNone)).length > 1 then
    error "a distribution has at most one 'default' item (18.5.3)"
  let ranges := ds.filterMap (·.range)
  let ia ← annSelf fuel (.inside e.ann e ranges)
  let .inside _ ea ras := ia | error "internal error: distribution"
  unless ea.ann.self.isIntegral || ea.ann.self.isReal do
    error s!"distribution of type {describe ea.ann.self}: the expression of 'dist' is integral or real (18.5.3)"
  let et ← infer fuel e
  if let some n ← randcRef? cc et then
    error s!"'dist' applied to the randc variable '{n}' (18.5.3)"
  let mut out := []
  let mut rs := ras
  for d in ds do
    let r ← match d.range with
      | some _ =>
        let r := rs.headD (.empty ⟨.void, .void⟩)
        rs := rs.drop 1
        -- a range of real values has a `:/` weight (18.5.3)
        if let .rangeItem _ lo hi := r then
          if (lo.ann.self.isReal || hi.ann.self.isReal) && !(d.weight matches some (false, _)) then
            withPos (d.range.map (·.ann)).get! <|
              error "a range of real values in a distribution needs a ':/' weight (18.5.3)"
        pure (some r)
      | none => pure none
    let w ← d.weight.mapM fun (pv, w) => withPos w.ann do
      let wa ← annSelf fuel w
      unless wa.ann.self.isIntegral do
        error s!"distribution weight of type {describe wa.ann.self}: weights are integral (18.5.3)"
      pure (pv, wa)
    out := out ++ [{ range := r, weight := w : DistItem Ann }]
  return (ea, out)
termination_by structural fuel

/-- A variable of `unique`, `solve ... before` or `disable soft`: the
`constraint_primary` syntax, and its type. -/
def consPrimary (fuel : Nat) (what : String) (e : Expr Pos) : TC (Expr Ann) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => withPos e.ann do
  unless isConsPrimary e do
    error s!"{what} takes variables, not the expression {Show.expr e} (18.5)"
  annSelf fuel e
termination_by structural fuel

/-- The items of a constraint block or set (18.5).  `cc` gives the class
whose properties are the random variables (see `consMember?`). -/
def consItems (fuel : Nat) (cc : Option (String × Nat)) (cs : List (ConstraintItem Pos)) :
    TC (List (ConstraintItem Ann)) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => cs.mapM (consItem fuel cc)
termination_by structural fuel

def consItem (fuel : Nat) (cc : Option (String × Nat)) (ci : ConstraintItem Pos) :
    TC (ConstraintItem Ann) :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 =>
  match ci with
  | .expr soft e d => withPos e.ann do
    let (ea, da) ← match d with
      | some ds => do let (ea, da) ← consDist fuel cc e ds; pure (ea, some da)
      | none => do pure (← consExpr fuel e, none)
    if soft then
      if let some n ← randcRef? cc (← infer fuel e) then
        error s!"soft constraint on the randc variable '{n}': soft constraints may not be specified for randc variables (18.5.13)"
    return .expr soft ea da
  | .unique es => do
    let mut out := []
    let mut leaf? : Option Ty := none
    for e in es do
      let a ← consPrimary fuel "'unique'" e
      let rec leafOf : Ty → Ty
        | .unpacked t _ => leafOf t
        | t => t
      let leaf := leafOf a.ann.self
      unless leaf.isIntegral || leaf.isReal do
        withPos e.ann <| error s!"'unique' of '{consName e}' of type {describe a.ann.self}: the members are integral or real variables or arrays of them (18.5.4)"
      if let some l := leaf? then
        unless Ty.equiv l leaf do
          withPos e.ann <| error s!"'unique' of '{consName e}' of type {describe leaf}, which is not equivalent to {describe l} (18.5.4)"
      else leaf? := some leaf
      if let some n ← randcRef? cc (← infer fuel e) then
        withPos e.ann <| error s!"the randc variable '{n}' in a 'unique' constraint (18.5.4)"
      out := out ++ [a]
    return .unique out
  | .implies c b => do
    let ca ← consExpr fuel c
    return .implies ca (← consItems fuel cc b)
  | .ifElse c t e => do
    let ca ← consExpr fuel c
    let ta ← consItems fuel cc t
    let ea ← e.mapM (consItems fuel cc)
    return .ifElse ca ta ea
  | .foreach arr vars body => withPos arr.ann do
    let aa ← annSelf fuel arr
    let dims := foreachDims aa.ann.self
    if vars.length > dims.length then
      error s!"foreach over {describe aa.ann.self} with {vars.length} loop variables (18.5.7.1)"
    let an := match arr with
      | .ident _ _ n | .member _ _ n => n
      | _ => ""
    if vars.any (· == some an) then
      error s!"the loop variable '{an}' of a foreach constraint has the name of the array (18.5.7.1)"
    withScope do
      for (v, t) in vars.zip (dims.take vars.length) do
        if let some n := v then declare n (.var t false)
      return .foreach aa vars (← consItems fuel cc body)
  | .disableSoft e => do
    let a ← consPrimary fuel "'disable soft'" e
    unless a.ann.self.isIntegral || a.ann.self.isReal do
      withPos e.ann <| error s!"'disable soft' of '{consName e}' of type {describe a.ann.self}: random variables are integral or real (18.5.13.2)"
    return .disableSoft a
  | .solve b f => do
    let one (e : Expr Pos) : TC (Expr Ann) := withPos e.ann do
      let a ← consPrimary fuel "'solve ... before'" e
      unless a.ann.self.isIntegral || a.ann.self.isReal do
        error s!"'solve ... before' of '{consName e}' of type {describe a.ann.self}: the variables are integral or real (18.5.9)"
      if let some (n, q) ← consVar? cc (← infer fuel e) then
        if q.isRandc then
          error s!"the randc variable '{n}' in 'solve ... before': randc variables are always solved first (18.5.9)"
        unless q.isRand do
          error s!"'{n}' in 'solve ... before' is not a random variable (18.5.9)"
      return a
    return .solve (← b.mapM one) (← f.mapM one)
termination_by structural fuel

/-- An inline constraint block of `randomize() with` (18.7): `k?` is the
class of the object (`none` for a scope randomize, 18.12.1), `ids` the
identifier list of a restricted block.  Unqualified names resolve in the
class first, then in the local scope; `local::` names in the local
scope (18.7.1). -/
def inlineConstraints (fuel : Nat) (k? : Option String) (ids : Option (List String))
    (cs : List (ConstraintItem Pos)) : TC Unit :=
  match fuel with
  | 0 => elabOutOfFuel
  | fuel + 1 => do
  let env ← get
  match k? with
  | none =>
    modify fun e => { e with localScope := some (e.scopes, e.curClass) }
    let _ ← consItems fuel none cs
  | some k =>
    let full := classScope env k
    let layer : Scope := match ids with
      | none => full
      | some ids => ids.foldl (fun acc n => match full.get? n with
          | some s => acc.insert n s
          | none => acc) {}
    modify fun e => { e with scopes := layer :: e.scopes, scopeIds := e.uid :: e.scopeIds,
                             uid := e.uid + 1, curClass := some k,
                             localScope := some (e.scopes, e.curClass) }
    let _ ← consItems fuel (some (k, (← get).scopes.length)) cs
  checkSolveOrder cs
  modify fun e => { e with scopes := env.scopes, scopeIds := env.scopeIds, curClass := env.curClass,
                           localScope := env.localScope }
termination_by structural fuel

end

end F

/-! The elaboration functions, with the full fuel. -/

def evalAnn (ea : Expr Ann) : TC Sim.Val :=
  F.evalAnn elabFuel ea

def evalConstV (e : Expr Pos) : TC (Sim.Val × Ty) :=
  F.evalConstV elabFuel e

def evalConstAt (t : Ty) (e : Expr Pos) : TC Sim.Val :=
  F.evalConstAt elabFuel t e

def evalConst (e : Expr Pos) : TC Int :=
  F.evalConst elabFuel e

def constCall (depth : Nat) (s : Option String) (n : String)
    (args : List (Option (Sim.Val × Ty))) : TC Sim.Val :=
  F.constCall elabFuel depth s n args

def constHooks (c : FCtx) (fr : CEval.Frame) : CEval.Hooks :=
  F.constHooks elabFuel c fr

def constCtx (c : FCtx) : CEval.Ctx :=
  F.constCtx elabFuel c

def constRun (c : FCtx) (f : Subroutine Pos) (args : List (Option (Sim.Val × Ty))) : TC Sim.Val :=
  F.constRun elabFuel c f args

def constDecl (d : Decl Pos) (skip : List String := []) : TC (List CEval.LocalDecl) :=
  F.constDecl elabFuel d skip

def constAssignT (l : Expr Pos) (op : AssignOp) (r : Expr Pos) : TC CEval.CStmt :=
  F.constAssignT elabFuel l op r

def constExprT (e : Expr Pos) : TC CEval.CStmt :=
  F.constExprT elabFuel e

def constType (s : Stmt Pos) : TC CEval.CStmt :=
  F.constType elabFuel s

def paramTyVal (dt : DataType Pos) (v : Sim.Val) (vt : Ty) : TC (Ty × Sim.Val) :=
  F.paramTyVal elabFuel dt v vt

def typeName? (e : Expr Pos) : TC (Option Ty) :=
  F.typeName? elabFuel e

def typeRef (e : Expr Pos) : TC Ty :=
  F.typeRef elabFuel e

def typeCompare? (e : Expr Pos) : TC (Option Bool) :=
  F.typeCompare? elabFuel e

def evalRange (m l : Expr Pos) : TC (Expr Ann × Expr Ann × Rng) :=
  F.evalRange elabFuel m l

def annSelf (e : Expr Pos) : TC (Expr Ann) :=
  F.annSelf elabFuel e

def annAssign (t : Ty) (e : Expr Pos) : TC (Expr Ann) :=
  F.annAssign elabFuel t e

def packedDims (ds : List (Dim Pos)) : TC (List (Dim Ann) × List Rng) :=
  F.packedDims elabFuel ds

def unpackedDims (ds : List (Dim Pos)) : TC (List (Dim Ann) × List UDim) :=
  F.unpackedDims elabFuel ds

def elabType (dt : DataType Pos) (name : Option String := none) : TC (DataType Ann × Ty) :=
  F.elabType elabFuel dt name

def paramConnAnn (c : ParamConn Pos) : TC (ParamConn Ann) :=
  F.paramConnAnn elabFuel c

def intfSpecKey (i : String) (ps : List (ParamConn Pos)) : TC String :=
  F.intfSpecKey elabFuel i ps

def paramVals (decls : List (Decl Pos)) (ps : List (ParamConn Pos))
    (lenient : Bool := false) : TC (List (String × ParamVal)) :=
  F.paramVals elabFuel decls ps lenient

def classScopeKey (c : String) (as : List (Expr Pos)) : TC String :=
  F.classScopeKey elabFuel c as

def scopeChain? (e : Expr Pos) : TC (Option (Expr Pos)) :=
  F.scopeChain? elabFuel e

def specialize (c : String) (ps : List (ParamConn Pos)) : TC String :=
  F.specialize elabFuel c ps

def fullParamVals (cd : ClassDecl Pos) (vals : List (String × ParamVal)) : TC (List (String × ParamVal)) :=
  F.fullParamVals elabFuel cd vals

def canonicalKey (cd : ClassDecl Pos) (vals : List (String × ParamVal)) : TC String :=
  F.canonicalKey elabFuel cd vals

def classSig (cd : ClassDecl Pos) (key : String) (vals : List (String × ParamVal)) : TC Unit :=
  F.classSig elabFuel cd key vals

def subroutineSig (f : Subroutine Pos) : TC (Ty × List Ty × Nat × List (String × Bool)) :=
  F.subroutineSig elabFuel f

def inferArg (e : Expr Pos) : TC (Expr Ty) :=
  F.inferArg elabFuel e

def inferList (es : List (Expr Pos)) : TC (List (Expr Ty)) :=
  F.inferList elabFuel es

def inferRepl (e : Expr Pos) : TC (Expr Ty × Bool) :=
  F.inferRepl elabFuel e

def concatOperands (es : List (Expr Pos)) : TC (List (Expr Ty)) :=
  F.concatOperands elabFuel es

def callArgs (what : String) (fs : List Ty) (nreq : Nat) (strict : Bool)
    (as : List (Expr Pos)) (names : List (String × Bool) := []) : TC (List (Expr Ty)) :=
  F.callArgs elabFuel what fs nreq strict as names

def inferPrefix (e : Expr Pos) : TC (Expr Ty) :=
  F.inferPrefix elabFuel e

def inferMemberPrefix (b : Expr Pos) : TC (Expr Ty) :=
  F.inferMemberPrefix elabFuel b

def randomizeArgs (as : List (Expr Pos)) (cls : Option String := none) : TC (List (Expr Ty)) :=
  F.randomizeArgs elabFuel as cls

def classBuiltin (ot : Expr Ty) (n : String) (as : List (Expr Pos)) (asStmt : Bool) : TC (Option (Expr Ty)) :=
  F.classBuiltin elabFuel ot n as asStmt

def builtinCall? (e : Expr Pos) (asStmt : Bool) : TC (Option (Expr Ty)) :=
  F.builtinCall? elabFuel e asStmt

def memberModeCall? (_p : Pos) (o : Expr Pos) (c n : String) (as : List (Expr Pos))
    (asStmt : Bool) : TC (Option (Expr Ty)) :=
  F.memberModeCall? elabFuel _p o c n as asStmt

def memberOf (bt : Expr Ty) (f : String) : TC (Expr Ty) :=
  F.memberOf elabFuel bt f

def infer (e : Expr Pos) : TC (Expr Ty) :=
  F.infer elabFuel e

def instElemTy? (b : Expr Pos) (suffix : String) : TC (Option Ty) :=
  F.instElemTy? elabFuel b suffix

def letExpand (k : Nat) (as : List (Expr Pos)) : TC (Expr Ty) :=
  F.letExpand elabFuel k as

def methodCallTy (ot : Expr Ty) (n : String) (as : List (Expr Pos)) (asStmt : Bool) : TC (Expr Ty) :=
  F.methodCallTy elabFuel ot n as asStmt

def inferWith (t : Ty) (e : Expr Pos) : TC (Expr Ty) :=
  F.inferWith elabFuel t e

def unpackedConcat (t et : Ty) (d : UDim) (es : List (Expr Pos)) : TC (Expr Ty) :=
  F.unpackedConcat elabFuel t et d es

def inferStream (e : Expr Pos) : TC (Expr Ty) :=
  F.inferStream elabFuel e

def typePattern (t : Ty) (items : List (Expr Pos)) : TC (Expr Ty) :=
  F.typePattern elabFuel t items

def matchPattern (t : Ty) (pat : Expr Pos) : TC (Expr Ty) :=
  F.matchPattern elabFuel t pat

def checkPattern (t : Ty) (pat : Expr Pos) : TC (Expr Ty) :=
  F.checkPattern elabFuel t pat

def predicate (c : Expr Pos) : TC (Expr Ty) :=
  F.predicate elabFuel c

def casePattern (t : Ty) (l : Expr Pos) : TC (Expr Ty) :=
  F.casePattern elabFuel t l

def inferLvalueAs (procedural : Bool) (e : Expr Pos) : TC (Expr Ty) :=
  F.inferLvalueAs elabFuel procedural e

def inferLvalue (e : Expr Pos) : TC (Expr Ty) :=
  F.inferLvalue elabFuel e

def constSel? (e : Expr Pos) : TC (Option Int) :=
  F.constSel? elabFuel e

def recordDriver (k : DriverKind) (e : Expr Pos) : TC Unit :=
  F.recordDriver elabFuel k e

def consExpr (e : Expr Pos) : TC (Expr Ann) :=
  F.consExpr elabFuel e

def consDist (cc : Option (String × Nat)) (e : Expr Pos) (ds : List (DistItem Pos)) : TC (Expr Ann × List (DistItem Ann)) :=
  F.consDist elabFuel cc e ds

def consPrimary (what : String) (e : Expr Pos) : TC (Expr Ann) :=
  F.consPrimary elabFuel what e

def consItems (cc : Option (String × Nat)) (cs : List (ConstraintItem Pos)) : TC (List (ConstraintItem Ann)) :=
  F.consItems elabFuel cc cs

def inlineConstraints (k? : Option String) (ids : Option (List String))
    (cs : List (ConstraintItem Pos)) : TC Unit :=
  F.inlineConstraints elabFuel k? ids cs


/-- Is the constant condition `c` true (x and z are not, 12.4)? -/
def constTrue (c : Expr Pos) : TC Bool := withPos c.ann do
  let (v, _) ← evalConstV c
  return CEval.truthOf v == .t

/-- Declare implicit scalar nets (6.10) for the undeclared identifiers of a
net lvalue or port connection: the identifier itself, or the members of a
concatenation.  They have the net type of `` `default_nettype ``; with
`` `default_nettype none `` the identifier is an error (22.8). -/
def declareImplicit : Expr Pos → TC Unit
  | .ident p none n => do
    if (← lookup none n).isNone && ((← get).units.get? n).isNone then
      -- in the instantiation of a bind directive, a name that is declared
      -- in the compilation-unit scope, or that a wildcard import of the
      -- target scope would import, is declared in a scope whose
      -- declarations can be referenced from the target scope, so it is no
      -- implicit net (6.10); but it is not visible to the directive
      -- (23.11, `lookupIn`; the reason is added by `Items.boundInst`)
      let env ← get
      if (bindScope? env).isSome && (env.scopes.any (·.contains n)) then
        withPos p (error s!"undeclared identifier '{n}'")
      match (← get).implicitNet with
      | none =>
        withPos p (error s!"undeclared identifier '{n}': there are no implicit nets with `default_nettype none (6.10, 22.8)")
      | some nt =>
        let t := Ty.logic true false []
        declare n (.var t true)
        unless nt == .wire do
          modify fun e => { e with implicitNets := (n, t) :: e.implicitNets }
  | .concat _ es => es.attach.forM fun ⟨x, _⟩ => declareImplicit x
  | _ => pure ()

def inferNetLvalue (e : Expr Pos) : TC (Expr Ty) := do
  declareImplicit e
  inferLvalueAs false e

end SV

namespace SV

open TC

/-- A `case` over a type reference (6.23), as in `case (type(T))`: the
case expression becomes `1'b1` and each item `type(U)` the constant
`type(T) == type(U)`.  Other case statements are unchanged. -/
def typeCase (e : Expr Pos) (labels : List (List (Expr Pos))) :
    TC (Expr Pos × List (List (Expr Pos))) := do
  unless e.isTypeRef do return (e, labels)
  let t ← typeRef e
  let ls ← labels.mapM fun ls => ls.mapM fun l => do
    unless l.isTypeRef do
      withPos l.ann (error "the items of a case statement over a type reference must be type references (6.23)")
    return bitLitExpr l.ann (t.matching (← typeRef l))
  return (bitLitExpr e.ann true, ls)

end SV
