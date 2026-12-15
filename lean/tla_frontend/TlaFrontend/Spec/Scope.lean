import TlaFrontend.Syntax.Token
import TlaFrontend.Syntax.Tree

/-!
# Specification of the scope check of the TLA+ front-end

This is a declarative specification of what `tla_check_scopes`
(`src/tlalang/tla_scope.cpp`) accepts, and of which errors it may report.
It is written in terms of *bindings*: a name is visible at a point of a
module, with a description of where it comes from, if a rule below says so.
There is no traversal order, no state and no "first error" here; which of
several errors the checker reports first, and which of several bindings of
a name an error message mentions, is outside of this specification (it is
checked by differential testing).

## The TLA+ rules (Specifying Systems, Chapter 17, and SANY)

* Section 17.3 (contexts): every symbol that occurs in an expression must be
  either a built-in operator of TLA+, or declared or defined *earlier* in the
  module, or imported, or a bound identifier whose scope contains the
  occurrence.  The scope of a bound identifier introduced by
  `\A x \in S : P`, `{x \in S : P}`, `CHOOSE x \in S : P`,
  `[x \in S |-> e]`, `{e : x \in S}`, and `LET` is the body; the bounding
  sets are outside the scope of all identifiers of the binder (SANY rejects
  `\E x \in S, y \in x : P`).  A definition `F(p) == e` makes `p` visible in
  `e`, but not `F` (only `RECURSIVE` operators may refer to themselves, and
  the parser rejects `RECURSIVE`); `f[x \in S] == e` makes `x` and `f`
  visible in `e`, since recursive function definitions are allowed, but not
  in `S`.
* Section 17.3, and SANY ("Multiply-defined symbol"): a bound identifier,
  an operator parameter and a LET definition must not have the name of a
  symbol that is visible there (also of an enclosing bound identifier or
  parameter, of an earlier identifier of the same binder, or of the
  operator whose parameter it is).
* Section 17.5.1 (EXTENDS): `EXTENDS M` imports all declarations and
  definitions of `M`, including those that `M` itself imports, but not the
  `LOCAL` ones.  Two imports may bring the same name; SANY only warns if
  they are of the same class (declarations, definitions, theorems and
  assumptions), and rejects the module if not.
* Section 17.5.5 (instantiation): `INSTANCE M` imports the non-`LOCAL`
  definitions of `M` (also those that `M` imports) from the point of the
  `INSTANCE` on; `N == INSTANCE M` defines only `N`, whose definitions are
  used as `N!Op`.  The CONSTANTs and VARIABLEs of `M` (also those of the
  modules that `M` extends) are not imported: each is substituted, either
  explicitly by `WITH`, at most once, or implicitly by the symbol of the
  same name, which must then be visible at the `INSTANCE`.  `WITH` may only
  substitute the CONSTANTs and VARIABLEs of `M`.  An imported definition
  may have the name of a visible symbol only if both are of the same kind
  and arity (SANY warns, and keeps the earlier one).
* Section 17.5, and SANY: a module-level definition (also a named instance)
  must not have the name of a visible symbol; a CONSTANT, VARIABLE or named
  assumption must not have the name of a visible symbol of another kind
  (SANY only warns about repeated declarations of the same kind).

## What the C++ implements, and where it deviates from SANY

* A context binds a name to a *description* of where it comes from (for
  messages): the module-level symbols (the exports of the EXTENDS modules,
  then the items in source order), the core names `TRUE`, `FALSE`,
  `BOOLEAN`, `STRING`, and the bound identifiers, parameters and LET
  definitions of the enclosing binders.  A name may have several bindings.
* A module-level symbol (`Sym`) has a kind (CONSTANT, VARIABLE, definition,
  named instance, named assumption), an arity, and an origin: the module
  that declares or defines it, or the standard module for an operator of a
  standard module.  `Exported ms M n s`: EXTENDS M makes the symbol `s`
  visible as `n`; INSTANCE M makes the definitions among them visible; the
  declarations among them are the CONSTANTs and VARIABLEs to substitute.
* An identifier `M!Op` is checked as `M`.
* Deviations from SANY: where a name already has several bindings (after a
  SANY warning), SANY compares a new symbol with the first of them, the C++
  with all of them, so it may reject a module that SANY accepts with two
  warnings.  Conflicts between EXTENDS modules are reported at the module
  header of the extending module (SANY: at the conflicting symbol in the
  imported module); conflicting imports by an INSTANCE at the INSTANCE.
  The core names cannot be bound (the parser rejects them as identifiers).
* A module that (transitively) uses a module that is neither a standard
  module nor loaded (a library module such as `Bags`) is not checked at all
  (`imports_known`).  We specify the set of usable modules as the least
  fixed point `Implemented`; a module on an import cycle is therefore not
  checked, as in the C++ (`imports_known` returns false for a module on the
  current path; `tla_load_modules` rejects cycles before the check).
* The module-level items are visited in source order: by line, then column,
  ties broken by the kind (constants, variables, definitions, assumptions,
  instances, named instances) and the index (`std::stable_sort`).
-/

namespace TlaFrontend.Scope

/-! ## Tables (quoted from `tla_scope.cpp`) -/

/-- The operators of `Naturals`, in the order of the `std::set` (byte order):

    static const namest naturals = {
      "Nat", "+", "-", "*", "^", "<", ">", "<=", ">=", "%", "\\div", ".."};
-/
def naturalsNames : List String :=
  ["%", "*", "+", "-", "..", "<", "<=", ">", ">=", "Nat", "\\div", "^"]

/-- `standard_modules()`, in the order of the `std::map` (byte order of the
names), which matters for `defining_module`, with the operators of each in
the order of its `std::set`:

    m["Naturals"] = naturals;
    m["Integers"] = naturals;
    m["Integers"].insert({"Int", "-."});
    m["FiniteSets"] = {"IsFiniteSet", "Cardinality"};
    m["Sequences"] = {
      "Seq", "Len", "\\circ", "Append", "Head", "Tail", "SubSeq", "SelectSeq"};
    m["TLC"] = { "Print", "PrintT", "Assert", "JavaTime", "TLCGet", "TLCSet",
      ":>", "@@", "Permutations", "SortSeq", "RandomElement", "Any",
      "ToString", "TLCEval"};
    m["TLAPS"] = {};
-/
def standardModules : List (String × List String) :=
  [("FiniteSets", ["Cardinality", "IsFiniteSet"]),
   ("Integers",
     ["%", "*", "+", "-", "-.", "..", "<", "<=", ">", ">=", "Int", "Nat", "\\div", "^"]),
   ("Naturals", naturalsNames),
   ("Sequences",
     ["Append", "Head", "Len", "SelectSeq", "Seq", "SubSeq", "Tail", "\\circ"]),
   ("TLAPS", []),
   ("TLC", [":>", "@@", "Any", "Assert", "JavaTime", "Permutations", "Print", "PrintT",
     "RandomElement", "SortSeq", "TLCEval", "TLCGet", "TLCSet", "ToString"])]

/-- Whether `M` is one of the standard modules (`standard_modules().count`). -/
def isStdModule (M : String) : Bool :=
  standardModules.any (·.1 == M)

/-- The operators that the standard module `M` exports (empty for other
names). -/
def stdExports (M : String) : List String :=
  match standardModules.find? (·.1 == M) with
  | some p => p.2
  | none => []

/-- `standard_arity`: the number of arguments of a standard operator. -/
def stdArity (n : String) : Nat :=
  if ["Nat", "Int", "JavaTime", "Any"].contains n then 0
  else if ["-.", "IsFiniteSet", "Cardinality", "Seq", "Len", "Head", "Tail", "PrintT",
      "TLCGet", "Permutations", "RandomElement", "ToString", "TLCEval"].contains n then 1
  else if n == "SubSeq" then 3
  else 2

/-- `defining_module`: the first standard module other than `Integers` that
exports `n`, else `Integers` if it does, else the empty string. -/
def definingModule (n : String) : String :=
  match standardModules.find? (fun p => p.2.contains n && p.1 != "Integers") with
  | some p => p.1
  | none =>
    match standardModules.find? (fun p => p.2.contains n) with
    | some p => p.1
    | none => ""

/-- `is_core_name`: the names that are always visible. -/
def isCoreName (n : String) : Bool :=
  n == "TRUE" || n == "FALSE" || n == "BOOLEAN" || n == "STRING"

/-- `is_core_infix`: the infix operators of TLA+ itself. -/
def isCoreInfix (op : String) : Bool :=
  ["/\\", "\\/", "=>", "<=>", "=", "#", "\\in", "\\notin", "\\subseteq",
   "\\cup", "\\cap", "\\", "\\X", "~>", "-+->", "\\cdot"].contains op

/-- `is_core_prefix`: the prefix operators of TLA+ itself. -/
def isCorePrefix (op : String) : Bool :=
  ["~", "SUBSET", "UNION", "DOMAIN", "ENABLED", "UNCHANGED", "[]", "<>"].contains op

/-! ## Module-level symbols -/

/-- What a module-level name stands for (`sym_kindt`). -/
inductive SymKind where
  /-- A CONSTANT. -/
  | const
  /-- A VARIABLE. -/
  | var
  /-- An operator or function definition. -/
  | defn
  /-- A named instance `N == INSTANCE M`. -/
  | named
  /-- A named assumption `ASSUME A == e`. -/
  | assume
  deriving DecidableEq

/-- A module-level symbol (`symt`): its kind, its number of arguments,
whether it is an operator of a standard module, the module that declares or
defines it, and its line there (0 for a standard operator). -/
structure Sym where
  /-- The kind. -/
  kind : SymKind
  /-- The number of arguments. -/
  arity : Nat
  /-- An operator of a standard module. -/
  std : Bool
  /-- The module that declares or defines it. -/
  origin : String
  /-- The line in that module. -/
  line : Nat
  deriving DecidableEq

/-- `is_declaration`: a CONSTANT or VARIABLE. -/
def SymKind.isDecl : SymKind → Bool
  | .const | .var => true
  | _ => false

/-- `sym_class`: declarations, definitions and assumptions are different
classes of symbols for EXTENDS. -/
def SymKind.cls : SymKind → Nat
  | .const | .var => 0
  | .defn | .named => 1
  | .assume => 2

/-- `clashes`: a new module-level item of kind `k` conflicts with the
visible symbol `s`: a definition with every symbol, a declaration or a named
assumption with every symbol of another kind. -/
def clash (k : SymKind) (s : Sym) : Bool :=
  match k with
  | .defn | .named => true
  | k => decide (s.kind ≠ k)

/-- The symbol of an operator of a standard module. -/
def stdSym (n : String) : Sym := ⟨.defn, stdArity n, true, definingModule n, 0⟩

/-- The symbol of a CONSTANT of module `m`. -/
def constSym (m : Module) (d : Declaration) : Sym := ⟨.const, 0, false, m.name, d.line⟩

/-- The symbol of a VARIABLE of module `m`. -/
def varSym (m : Module) (d : Declaration) : Sym := ⟨.var, 0, false, m.name, d.line⟩

/-- The symbol of a definition of module `m`. -/
def defSym (m : Module) (d : Definition) : Sym :=
  ⟨.defn, d.parameters.length, false, m.name, d.line⟩

/-- The symbol of a named instance of module `m`. -/
def namedSym (m : Module) (d : Definition) : Sym := ⟨.named, 0, false, m.name, d.line⟩

/-- The symbol of a named assumption of module `m`. -/
def assumeSym (m : Module) (a : Assumption) : Sym := ⟨.assume, 0, false, m.name, a.line⟩

/-- `describe`: where a symbol comes from, as seen from module `m`. -/
def symDesc (m : Module) (s : Sym) : String :=
  if s.std then "defined by the module " ++ s.origin
  else (if s.kind.isDecl then "declared" else "defined") ++
    (if s.origin = m.name then " in line " ++ toString s.line
     else " by the module " ++ s.origin)

/-- The description of a core name. -/
def builtinDesc : String := "a built-in operator"

/-- The description of a bound identifier or a parameter (`bound_in`). -/
def boundDesc (l : Nat) : String := "bound in line " ++ toString l

/-- The description of a LET definition or of the name of the definition
whose parameters are bound (`defined_in`). -/
def defDesc (l : Nat) : String := "defined in line " ++ toString l

/-! ## Modules and imports -/

/-- The module called `M` among the loaded modules: the C++ fills
`by_name[m.name] = &m` in order, so the last one wins. -/
def lookup (ms : List Module) (M : String) : Option Module :=
  (ms.filter (·.name == M)).getLast?

/-- The modules that `m` uses: EXTENDS, unnamed and named INSTANCEs (the list
`imports` of `imports_known`). -/
def _root_.TlaFrontend.Module.imports (m : Module) : List String :=
  m.extends_ ++ m.instances.map (·.module) ++ m.namedInstances.map (·.instanceModule)

/-- The modules that are usable: the standard modules, and the loaded modules
whose imports are all usable (least fixed point). -/
inductive Implemented (ms : List Module) : String → Prop where
  /-- A standard module. -/
  | std {M : String} : isStdModule M = true → Implemented ms M
  /-- A loaded user module whose imports are usable. -/
  | user {M : String} {m : Module} : isStdModule M = false → lookup ms M = some m →
      (∀ i ∈ m.imports, Implemented ms i) → Implemented ms M

/-- The modules that are checked: those whose imports are all usable (the
others use a library module that is not implemented, and are skipped). -/
def Checked (ms : List Module) (m : Module) : Prop :=
  ∀ i ∈ m.imports, Implemented ms i

/-- The symbols that a user module exports by itself (besides those of its
EXTENDS and non-LOCAL INSTANCE modules): its declarations, non-LOCAL
definitions and named instances, and named assumptions. -/
def OwnExport (m : Module) (n : String) (s : Sym) : Prop :=
  (∃ c ∈ m.constants, c.name = n ∧ s = constSym m c) ∨
  (∃ v ∈ m.variables, v.name = n ∧ s = varSym m v) ∨
  (∃ d ∈ m.definitions, d.isLocal = false ∧ d.name = n ∧ s = defSym m d) ∨
  (∃ d ∈ m.namedInstances, d.isLocal = false ∧ d.name = n ∧ s = namedSym m d) ∨
  (∃ a ∈ m.assumptions, a.name ≠ "" ∧ a.name = n ∧ s = assumeSym m a)

/-- `Exported ms M n s`: EXTENDS M makes the symbol `s` visible as `n`. -/
inductive Exported (ms : List Module) : String → String → Sym → Prop where
  /-- An operator of a standard module. -/
  | std {M n : String} : isStdModule M = true → n ∈ stdExports M →
      Exported ms M n (stdSym n)
  /-- A symbol of the module itself. -/
  | own {M n : String} {s : Sym} {m : Module} : isStdModule M = false →
      lookup ms M = some m → OwnExport m n s → Exported ms M n s
  /-- A symbol exported by an EXTENDS module. -/
  | ext {M n e : String} {s : Sym} {m : Module} : isStdModule M = false →
      lookup ms M = some m → e ∈ m.extends_ → Exported ms e n s → Exported ms M n s
  /-- A definition exported by a non-LOCAL unnamed INSTANCE. -/
  | inst {M n : String} {s : Sym} {m : Module} {i : Instance} : isStdModule M = false →
      lookup ms M = some m → i ∈ m.instances → i.isLocal = false →
      Exported ms i.module n s → s.kind.isDecl = false → Exported ms M n s

/-- The CONSTANTs and VARIABLEs of `M` (also those of the modules it
extends), which an INSTANCE of `M` substitutes. -/
def Decl (ms : List Module) (M n : String) (s : Sym) : Prop :=
  Exported ms M n s ∧ s.kind.isDecl = true

/-! ## Scopes in expressions -/

/-- A context: `Γ n d` if the name `n` is visible, with a binding described
by `d`. -/
abbrev Ctx := String → String → Prop

/-- A binding site: a bound identifier, a parameter or a LET definition,
with the description of its binding, and the location where a conflict is
reported. -/
structure Site where
  /-- The name. -/
  name : String
  /-- The description, for messages about later conflicts. -/
  desc : String
  /-- The line. -/
  line : Nat
  /-- The column. -/
  column : Nat

/-- The context `Γ` with the sites `ss` added. -/
def Ctx.ext (Γ : Ctx) (ss : List Site) : Ctx :=
  fun n d => Γ n d ∨ ∃ s ∈ ss, s.name = n ∧ s.desc = d

/-- The sites of a bound pattern, an identifier or a tuple of identifiers. -/
def patSites (p : Node) : List Site :=
  if p.kind = .ident then [⟨p.text, boundDesc p.line, p.line, p.column⟩]
  else p.operands.map (fun x => ⟨x.text, boundDesc x.line, x.line, x.column⟩)

/-- The identifiers that a bound (`x \in S`, `<<x, y>> \in S`, or `x` alone)
introduces: the pattern is the first operand. -/
def boundSites (b : Node) : List Site :=
  match b.operands with
  | [] => []
  | p :: _ => patSites p

/-- The bounding set of a bound (the second operand), if any. -/
def boundSet (b : Node) : List Node :=
  match b.operands with
  | _ :: s :: _ => [s]
  | _ => []

/-- The identifiers that a list of bounds introduces. -/
def boundsSites (bs : List Node) : List Site :=
  bs.flatMap boundSites

/-- All but the last, and the last element of a list. -/
def splitLast {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [x] => ([], [x])
  | x :: xs => let r := splitLast xs; (x :: r.1, r.2)

/-- The binders: the bounds of the node, and the operands in the scope of
their identifiers (the operand conventions of `tla_parse_tree.h`). -/
def binderParts (e : Node) : Option (List Node × List Node) :=
  match e.kind, e.operands with
  | .setFilter, [] => some ([], [])
  | .setFilter, b :: rest => some ([b], rest)
  | .choose, [] => some ([], [])
  | .choose, b :: rest => some ([b], rest)
  | .setMap, [] => some ([], [])
  | .setMap, x :: bs => some (bs, [x])
  | .funConstr, [] => some ([], [])
  | .funConstr, x :: bs => some (bs, [x])
  | .quant, ops => some (splitLast ops)
  | _, _ => none

/-- The name of a definition, as a site (a parameter must differ from it; a
LET definition binds it). -/
def nameSite (d : Definition) : Site := ⟨d.name, defDesc d.line, d.line, d.column⟩

/-- The parameters of a definition; a conflict is reported at the
definition. -/
def paramSites (d : Definition) : List Site :=
  d.parameters.map (fun p => ⟨p, boundDesc d.line, d.line, d.column⟩)

/-- The bound identifiers of a function definition `f[x \in S] == e`. -/
def fnSites (d : Definition) : List Site :=
  if d.kind = .function then boundsSites d.bounds else []

/-- The sites that are visible in the body of a definition: for a function
its name, the parameters, and for a function the bound identifiers. -/
def defBodySites (d : Definition) : List Site :=
  (if d.kind = .function then [nameSite d] else []) ++ paramSites d ++ fnSites d

/-- The names of LET definitions, as sites. -/
def letSites (ds : List Definition) : List Site :=
  ds.map nameSite

/-- The syntactic objects that contain expressions or binding sites. -/
inductive Syn where
  /-- An expression. -/
  | node (e : Node)
  /-- A definition. -/
  | defn (d : Definition)
  /-- The bounds of a binder: the bounding sets, and the identifiers. -/
  | bounds (bs : List Node)
  /-- Binding sites, each of which sees the earlier ones. -/
  | sites (ss : List Site)

/-- The points that the scope rules talk about: a node, which refers to the
names `refs`, and a binding site. -/
inductive Point where
  /-- An expression node. -/
  | ref (x : Node)
  /-- A binding site. -/
  | bind (s : Site)

/-- `Occ Γ s Γ' p`: the point `p` occurs in `s`, and the context at `p` is
`Γ'` when the context at `s` is `Γ`. -/
inductive Occ : Ctx → Syn → Ctx → Point → Prop where
  /-- A node occurs in itself. -/
  | self {Γ : Ctx} {e : Node} : Occ Γ (.node e) Γ (.ref e)
  /-- An operand of a node that binds nothing. -/
  | operand {Γ Γ' : Ctx} {e o : Node} {p : Point} : binderParts e = none →
      e.kind ≠ .letIn → o ∈ e.operands → Occ Γ (.node o) Γ' p → Occ Γ (.node e) Γ' p
  /-- In the bounds of a binder. -/
  | binderBounds {Γ Γ' : Ctx} {e : Node} {p : Point} {bs body : List Node} :
      binderParts e = some (bs, body) → Occ Γ (.bounds bs) Γ' p → Occ Γ (.node e) Γ' p
  /-- In the scope of a binder. -/
  | binderBody {Γ Γ' : Ctx} {e o : Node} {p : Point} {bs body : List Node} :
      binderParts e = some (bs, body) → o ∈ body →
      Occ (Γ.ext (boundsSites bs)) (.node o) Γ' p → Occ Γ (.node e) Γ' p
  /-- In a bounding set, which is outside the scope of all identifiers of the
  binder. -/
  | boundSet {Γ Γ' : Ctx} {b s : Node} {p : Point} {bs : List Node} :
      b ∈ bs → s ∈ boundSet b → Occ Γ (.node s) Γ' p → Occ Γ (.bounds bs) Γ' p
  /-- The identifiers of the bounds. -/
  | boundSites {Γ Γ' : Ctx} {p : Point} {bs : List Node} :
      Occ Γ (.sites (boundsSites bs)) Γ' p → Occ Γ (.bounds bs) Γ' p
  /-- A binding site, which sees the earlier sites of the list. -/
  | site {Γ : Ctx} {ss pre post : List Site} {s : Site} :
      ss = pre ++ s :: post → Occ Γ (.sites ss) (Γ.ext pre) (.bind s)
  /-- In a LET definition: the earlier LET definitions are visible. -/
  | letDef {Γ Γ' : Ctx} {e : Node} {p : Point} {pre post : List Definition}
      {d : Definition} : e.kind = .letIn → e.definitions = pre ++ d :: post →
      Occ (Γ.ext (letSites pre)) (.defn d) Γ' p → Occ Γ (.node e) Γ' p
  /-- The names of the LET definitions. -/
  | letSites {Γ Γ' : Ctx} {e : Node} {p : Point} : e.kind = .letIn →
      Occ Γ (.sites (letSites e.definitions)) Γ' p → Occ Γ (.node e) Γ' p
  /-- In the body of LET: all LET definitions are visible. -/
  | letBody {Γ Γ' : Ctx} {e o : Node} {p : Point} : e.kind = .letIn → o ∈ e.operands →
      Occ (Γ.ext (letSites e.definitions)) (.node o) Γ' p → Occ Γ (.node e) Γ' p
  /-- In a bounding set of a function definition `f[x \in S] == e`. -/
  | defSet {Γ Γ' : Ctx} {d : Definition} {b s : Node} {p : Point} :
      d.kind = .function → b ∈ d.bounds → s ∈ boundSet b →
      Occ Γ (.node s) Γ' p → Occ Γ (.defn d) Γ' p
  /-- The parameters, and the bound identifiers of a function definition;
  they must differ from the name of the definition. -/
  | defSites {Γ Γ' : Ctx} {d : Definition} {p : Point} : d.kind ≠ .inst →
      Occ (Γ.ext [nameSite d]) (.sites (paramSites d ++ fnSites d)) Γ' p →
      Occ Γ (.defn d) Γ' p
  /-- In the body of an operator or function definition. -/
  | defBody {Γ Γ' : Ctx} {d : Definition} {o : Node} {p : Point} : d.kind ≠ .inst →
      o ∈ d.body → Occ (Γ.ext (defBodySites d)) (.node o) Γ' p → Occ Γ (.defn d) Γ' p

/-- The part of an identifier before the first `!` (`M!Op` refers to `M`). -/
def identHead (s : String) : String :=
  String.ofList (s.toList.takeWhile (· ≠ '!'))

/-- The names that a node refers to by itself, with `true` for operators:
an identifier, and the infix, prefix and postfix operators that are not
built into TLA+. -/
def refs (x : Node) : List (String × Bool) :=
  match x.kind with
  | .ident => [(identHead x.text, false)]
  | .infix => if isCoreInfix x.text then [] else [(x.text, true)]
  | .pre => if isCorePrefix x.text then [] else [(x.text, true)]
  | .post => if x.text = "'" then [] else [(x.text, true)]
  | _ => []

/-! ## Module items in source order -/

/-- A module-level item. -/
inductive Item where
  /-- A CONSTANT. -/
  | const (d : Declaration)
  /-- A VARIABLE. -/
  | var (d : Declaration)
  /-- An operator or function definition. -/
  | defn (d : Definition)
  /-- An ASSUME. -/
  | assume (a : Assumption)
  /-- An unnamed INSTANCE. -/
  | inst (i : Instance)
  /-- A named instance `N == INSTANCE M`. -/
  | named (d : Definition)

/-- The line of an item. -/
def Item.line : Item → Nat
  | .const d | .var d => d.line
  | .defn d | .named d => d.line
  | .assume a => a.line
  | .inst i => i.line

/-- The column of an item. -/
def Item.column : Item → Nat
  | .const d | .var d => d.column
  | .defn d | .named d => d.column
  | .assume a => a.column
  | .inst i => i.column

/-- The item of kind `k` (0 constants, 1 variables, 2 definitions,
3 assumptions, 4 instances, 5 named instances) and index `i`. -/
def _root_.TlaFrontend.Module.itemAt (m : Module) : Nat → Nat → Option Item
  | 0, i => m.constants[i]?.map .const
  | 1, i => m.variables[i]?.map .var
  | 2, i => m.definitions[i]?.map .defn
  | 3, i => m.assumptions[i]?.map .assume
  | 4, i => m.instances[i]?.map .inst
  | 5, i => m.namedInstances[i]?.map .named
  | _, _ => none

/-- Lexicographic order of (line, column, kind, index). -/
def KeyLt (a b : Nat × Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧
    (a.2.2.1 < b.2.2.1 ∨ (a.2.2.1 = b.2.2.1 ∧ a.2.2.2 < b.2.2.2)))))

/-- The source position of the item `(k, i)`, with the tie breakers. -/
def Item.key (it : Item) (k i : Nat) : Nat × Nat × Nat × Nat :=
  (it.line, it.column, k, i)

/-- The symbols that an item of module `m` makes visible to the items after
it. -/
def Introduces (ms : List Module) (m : Module) : Item → String → Sym → Prop
  | .const d, n, s => d.name = n ∧ s = constSym m d
  | .var d, n, s => d.name = n ∧ s = varSym m d
  | .defn d, n, s => d.kind ≠ .inst ∧ d.name = n ∧ s = defSym m d
  | .assume a, n, s => a.name ≠ "" ∧ a.name = n ∧ s = assumeSym m a
  | .inst i, n, s => Exported ms i.module n s ∧ s.kind.isDecl = false
  | .named d, n, s => d.name = n ∧ s = namedSym m d

/-- The module-level symbols visible at item `(k, i)` of `m` (without the
core names): the exports of the EXTENDS modules and the symbols introduced
by the items before it. -/
def ModBinding (ms : List Module) (m : Module) (k i : Nat) (n : String) (s : Sym) : Prop :=
  (∃ e ∈ m.extends_, Exported ms e n s) ∨
  ∃ it it' k' i', m.itemAt k i = some it ∧ m.itemAt k' i' = some it' ∧
    KeyLt (it'.key k' i') (it.key k i) ∧ Introduces ms m it' n s

/-- The context of the expressions of item `(k, i)`. -/
def ItemCtx (ms : List Module) (m : Module) (k i : Nat) : Ctx :=
  fun n d => (isCoreName n = true ∧ d = builtinDesc) ∨
    ∃ s, ModBinding ms m k i n s ∧ d = symDesc m s

/-- The points of an item, with their context: those of the body of a
definition, of the expression of an ASSUME, and of the WITH substitutions of
an instance. -/
def ItemOcc (ms : List Module) (m : Module) (k i : Nat) (Γ' : Ctx) (p : Point) : Prop :=
  match m.itemAt k i with
  | some (.defn d) => Occ (ItemCtx ms m k i) (.defn d) Γ' p
  | some (.assume a) => Occ (ItemCtx ms m k i) (.node a.expr) Γ' p
  | some (.inst ins) => ∃ s ∈ ins.substitutions, Occ (ItemCtx ms m k i) (.node s.2) Γ' p
  | some (.named d) =>
    ∃ s ∈ d.instanceSubstitutions, Occ (ItemCtx ms m k i) (.node s.2) Γ' p
  | _ => False

/-- The operator that an item defines, whose body must not refer to it
(`self_name`). -/
def Item.self : Item → Option String
  | .defn d => if d.kind = .operator then some d.name else none
  | _ => none

/-- The name that an item declares or defines, with the kind of the new
symbol. -/
def Item.declKind : Item → Option (String × SymKind)
  | .const d => some (d.name, .const)
  | .var d => some (d.name, .var)
  | .defn d => if d.kind = .inst then none else some (d.name, .defn)
  | .assume a => if a.name = "" then none else some (a.name, .assume)
  | .inst _ => none
  | .named d => some (d.name, .named)

/-- The instantiated module and the WITH substitutions of an instance
item. -/
def Item.instOf : Item → Option (String × List (String × Node))
  | .inst i => some (i.module, i.substitutions)
  | .named d => some (d.instanceModule, d.instanceSubstitutions)
  | _ => none

/-- Item `(k, i)` declares or defines `n`, which conflicts with a visible
symbol described by `d` (or `n` is a core name). -/
def Redefines (ms : List Module) (m : Module) (k i : Nat) (n d : String) : Prop :=
  ∃ it kd, m.itemAt k i = some it ∧ it.declKind = some (n, kd) ∧
    ((isCoreName n = true ∧ d = builtinDesc) ∨
     ∃ s, ModBinding ms m k i n s ∧ clash kd s = true ∧ d = symDesc m s)

/-- A module is well scoped: every name that an expression refers to is
visible there; no binding site has the name of a visible symbol; no item
declares or defines a name that conflicts with a visible symbol; the
definitions that an unnamed INSTANCE imports agree in kind and arity with
the visible symbols of the same name; the symbols that two EXTENDS modules
export under one name are of the same class; and every INSTANCE substitutes
exactly the CONSTANTs and VARIABLEs of the instantiated module, at most once
by WITH, and otherwise by a visible symbol of the same name. -/
def ModuleWellScoped (ms : List Module) (m : Module) : Prop :=
  (∀ k i Γ' x r, ItemOcc ms m k i Γ' (.ref x) → r ∈ refs x → ∃ d, Γ' r.1 d) ∧
  (∀ k i Γ' s d, ItemOcc ms m k i Γ' (.bind s) → ¬Γ' s.name d) ∧
  (∀ k i n d, ¬Redefines ms m k i n d) ∧
  (∀ k i ins n s s', m.itemAt k i = some (.inst ins) → Exported ms ins.module n s →
    s.kind.isDecl = false → ModBinding ms m k i n s' →
    s'.kind = s.kind ∧ s'.arity = s.arity) ∧
  (∀ pre e post e' n s s', m.extends_ = pre ++ e :: post → e' ∈ pre →
    Exported ms e n s → Exported ms e' n s' → s.kind.cls = s'.kind.cls) ∧
  (∀ k i it M subs, m.itemAt k i = some it → it.instOf = some (M, subs) →
    (∀ p ∈ subs, ∃ s, Decl ms M p.1 s) ∧
    (∀ pre p post, subs = pre ++ p :: post → p.1 ∉ pre.map (·.1)) ∧
    (∀ n s, Decl ms M n s → n ∉ subs.map (·.1) → ∃ d, ItemCtx ms m k i n d))

/-- All checked modules are well scoped. -/
def WellScoped (ms : List Module) : Prop :=
  ∀ m ∈ ms, Checked ms m → ModuleWellScoped ms m

/-! ## Errors -/

/-- The line of the last declaration or definition of `n` in `m` (`later`:
definitions, then named instances, then named assumptions, then constants,
then variables, the last one wins). -/
def laterLine (m : Module) (n : String) : Option Nat :=
  match (m.variables.filter (·.name == n)).getLast? with
  | some v => some v.line
  | none =>
    match (m.constants.filter (·.name == n)).getLast? with
    | some c => some c.line
    | none =>
      match (m.assumptions.filter (fun a => a.name != "" && a.name == n)).getLast? with
      | some a => some a.line
      | none =>
        match (m.namedInstances.filter (·.name == n)).getLast? with
        | some d => some d.line
        | none => ((m.definitions.filter (·.name == n)).getLast?).map (·.line)

/-- The message of `unknown` for the name `r.1`, an operator if `r.2`, in the
body of the operator `self` (if any). -/
def unknownMessage (m : Module) (self : Option String) (r : String × Bool) : String :=
  let n := r.1
  let base := if r.2 then "unknown operator " ++ (if n = "-." then "-" else n)
    else "unknown identifier " ++ n
  if self = some n then
    base ++ " (a definition that is not RECURSIVE cannot refer to itself)"
  else
    match laterLine m n with
    | some l => base ++ " (defined or declared later, in line " ++ toString l ++ ")"
    | none =>
      let sm := definingModule n
      if sm = "" then base
      else base ++ " (defined by the module " ++ sm ++ ", which is not extended)"

/-- The error for the unknown name `r` at node `x` of module `m`. -/
def unknownError (m : Module) (self : Option String) (x : Node) (r : String × Bool) : Error :=
  { file := m.file, line := x.line, column := x.column,
    message := unknownMessage m self r, exitCode := 2 }

/-- The message for a new binding of `n` that conflicts with one described
by `d`. -/
def redefMessage (n d : String) : String :=
  "multiple definitions of " ++ n ++ " (" ++ d ++ ")"

/-- The error for a binding site `s` whose name has a binding described by
`d`. -/
def shadowError (m : Module) (s : Site) (d : String) : Error :=
  { file := m.file, line := s.line, column := s.column,
    message := redefMessage s.name d, exitCode := 2 }

/-- The error for a declaration or definition of `n` by item `it` that
conflicts with a binding described by `d`. -/
def redefError (m : Module) (it : Item) (n d : String) : Error :=
  { file := m.file, line := it.line, column := it.column,
    message := redefMessage n d, exitCode := 2 }

/-- The error for a symbol `n` imported by `how` (EXTENDS or INSTANCE) of
the module `M` at the given location, which conflicts with a binding
described by `d`. -/
def importError (m : Module) (line column : Nat) (how M n d : String) : Error :=
  { file := m.file, line := line, column := column,
    message := "multiple definitions of " ++ n ++ " by " ++ how ++ " " ++ M ++ " (" ++ d ++ ")",
    exitCode := 2 }

/-- The error for a WITH substitution for `n`, which is not a CONSTANT or
VARIABLE of `M`. -/
def illegalSubstError (m : Module) (it : Item) (n M : String) : Error :=
  { file := m.file, line := it.line, column := it.column,
    message := "INSTANCE substitution for " ++ n ++
      ", which is not a CONSTANT or VARIABLE of the module " ++ M,
    exitCode := 2 }

/-- The error for a second WITH substitution for `n`. -/
def dupSubstError (m : Module) (it : Item) (n : String) : Error :=
  { file := m.file, line := it.line, column := it.column,
    message := "multiple INSTANCE substitutions for " ++ n, exitCode := 2 }

/-- The error for the CONSTANT or VARIABLE `n` (declared by the module `o`),
which has no substitution. -/
def missingSubstError (m : Module) (it : Item) (n o : String) : Error :=
  { file := m.file, line := it.line, column := it.column,
    message := "missing INSTANCE substitution for " ++ n ++ " (declared by the module " ++
      o ++ ")",
    exitCode := 2 }

/-- The errors that the specification justifies in module `m`. -/
inductive ModViolation (ms : List Module) (m : Module) : Error → Prop where
  /-- A name that is not visible where it is used. -/
  | unknown {k i : Nat} {it : Item} {Γ' : Ctx} {x : Node} {r : String × Bool} :
      m.itemAt k i = some it → ItemOcc ms m k i Γ' (.ref x) → r ∈ refs x →
      (¬∃ d, Γ' r.1 d) → ModViolation ms m (unknownError m it.self x r)
  /-- A binding site whose name is visible there. -/
  | shadow {k i : Nat} {Γ' : Ctx} {s : Site} {d : String} :
      ItemOcc ms m k i Γ' (.bind s) → Γ' s.name d → ModViolation ms m (shadowError m s d)
  /-- A declaration or definition of a name that conflicts with a visible
  symbol. -/
  | redef {k i : Nat} {it : Item} {n d : String} :
      m.itemAt k i = some it → Redefines ms m k i n d → ModViolation ms m (redefError m it n d)
  /-- A definition imported by an unnamed INSTANCE that conflicts with a
  visible symbol. -/
  | instConflict {k i : Nat} {ins : Instance} {n : String} {s s' : Sym} :
      m.itemAt k i = some (.inst ins) → Exported ms ins.module n s → s.kind.isDecl = false →
      ModBinding ms m k i n s' → (s'.kind ≠ s.kind ∨ s'.arity ≠ s.arity) →
      ModViolation ms m
        (importError m ins.line ins.column "INSTANCE" ins.module n (symDesc m s'))
  /-- Symbols of different classes exported under one name by two EXTENDS
  modules. -/
  | extConflict {pre post : List String} {e e' n : String} {s s' : Sym} :
      m.extends_ = pre ++ e :: post → e' ∈ pre → Exported ms e n s → Exported ms e' n s' →
      s.kind.cls ≠ s'.kind.cls →
      ModViolation ms m (importError m m.line 1 "EXTENDS" e n (symDesc m s'))
  /-- A WITH substitution for a name that is not a CONSTANT or VARIABLE of
  the instantiated module. -/
  | illegalSubst {k i : Nat} {it : Item} {M : String} {subs : List (String × Node)}
      {p : String × Node} :
      m.itemAt k i = some it → it.instOf = some (M, subs) → p ∈ subs →
      (¬∃ s, Decl ms M p.1 s) → ModViolation ms m (illegalSubstError m it p.1 M)
  /-- A second WITH substitution for a name. -/
  | dupSubst {k i : Nat} {it : Item} {M : String} {subs pre post : List (String × Node)}
      {p : String × Node} :
      m.itemAt k i = some it → it.instOf = some (M, subs) → subs = pre ++ p :: post →
      p.1 ∈ pre.map (·.1) → ModViolation ms m (dupSubstError m it p.1)
  /-- A CONSTANT or VARIABLE of the instantiated module without a
  substitution. -/
  | missingSubst {k i : Nat} {it : Item} {M n : String} {subs : List (String × Node)}
      {s : Sym} :
      m.itemAt k i = some it → it.instOf = some (M, subs) → Decl ms M n s →
      n ∉ subs.map (·.1) → (¬∃ d, ItemCtx ms m k i n d) →
      ModViolation ms m (missingSubstError m it n s.origin)

/-- The errors that the specification justifies: an error of a checked
module. -/
def Violation (ms : List Module) (e : Error) : Prop :=
  ∃ m ∈ ms, Checked ms m ∧ ModViolation ms m e

end TlaFrontend.Scope
