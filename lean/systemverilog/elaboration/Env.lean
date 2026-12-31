/-
  The elaboration environment: symbols, scopes, design units, classes,
  and the type-checking monad `TC` with positioned error messages.
-/
import elaboration.Types
import simulation.Value
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeMap
import Std.Data.TreeSet

namespace SV

/-- The bits of a 4-state vector as binary digits `0`, `1`, `x`, `z`,
the most significant first. -/
def bvDigits (x : Sim.BV) : String := Id.run do
  let mut out := ""
  for k in [0:x.w] do
    let i := x.w - 1 - k
    out := out.push (match x.a.testBit i, x.b.testBit i with
      | false, false => '0' | true, false => '1' | true, true => 'x' | false, true => 'z')
  return out

/-- A key of a constant value of type `t` (for the names of
specializations): integral values without x/z as integers. -/
def valKey (v : Sim.Val) (t : Ty) : String :=
  match v with
  | .bv x => if x.b == 0 then toString (x.toIntS t.signed) else s!"{x.w}'b{bvDigits x}"
  | .real r => toString r
  | .str s => s!"\"{s}\""
  | .arr es =>
    let et := match t with
      | .unpacked e _ => e
      | t => t
    "'{" ++ String.intercalate "," (es.attach.toList.map fun ⟨x, _⟩ => valKey x et) ++ "}"
  | .strct fs =>
    let ts : List Ty := match t with
      | .struct _ _ _ _ ms => ms.toList.map (fun (p : String × Ty) => p.2)
      | _ => []
    "'{" ++ String.intercalate "," ((fs.attach.toList.zipIdx).map fun (⟨f, _⟩, i) => valKey f (ts[i]?.getD .void)) ++ "}"
  | .assoc _ => "'{assoc}"
  | .null => "null"
  | .obj i => s!"obj{i}"
termination_by v
decreasing_by
  all_goals (have := Array.sizeOf_lt_of_mem ‹_›; simp_wf; omega)

/-- A value or type given to a parameter of a class specialization or of
a module instance: a constant value with the type at which it was
evaluated, or a type. -/
inductive ParamVal where
  | value (v : Sim.Val) (t : Ty)
  | type (t : Ty)
  deriving Inhabited

def ParamVal.key : ParamVal → String
  | .value v t => valKey v t
  | .type t =>
    -- a named structure, union or enum type is printed by its name; two
    -- such types of different scopes (typedefs of different modules, or of
    -- different specializations) may have the same name, so that the key
    -- of a type with a named part also has its structure (6.22.1)
    let r := reprStr t
    if (r.splitOn "(some \"").length > 1 then s!"{t.keyText}~{r}" else t.keyText

/-- Symbols. -/
inductive Sym where
  | var (ty : Ty) (isNet : Bool)
  /-- a `const` variable (6.20.6) -/
  | constVar (ty : Ty)
  /-- a parameter with its value of type `ty`, if known -/
  | param (ty : Ty) (val : Option Sim.Val)
  | typedef (ty : Ty)
  | enumConst (ty : Ty) (val : Int)
  | genvar (val : Option Int)
  /-- function or task; `nreq` is the number of leading formals without
  a default; `names` the names of the formals, each with whether it has a
  default (for binding by name, 13.5.4) -/
  | subr (isTask : Bool) (ret : Ty) (formals : List Ty) (nreq : Nat) (names : List (String × Bool))
  /-- module or program instance (23.3) -/
  | inst (unit : String)
  /-- interface instance, or interface port, with the modport (25.3) -/
  | intfInst (intf : String) (modport : Option String)
  /-- named block, generate block, or (`isArray`) generate-loop block;
  `id` keys `Env.blockScopes` (23.6, 27.6) -/
  | block (id : String) (isArray : Bool)
  /-- named sequence or property (16.8, 16.12) -/
  | svaDecl (d : SvaDecl Pos)
  /-- class type; the name keys `Env.classes` -/
  | classT (name : String)
  /-- user-defined nettype (6.6.7) with its data type and resolution
  function `[scope::]f`, if any -/
  | nettype (ty : Ty) (resolve : Option (Option String × String))
  /-- `interconnect` net or port (6.6.8), with its dimensions as a `logic`
  type -/
  | interconnect (ty : Ty)
  /-- `let` declaration (11.12); the key keys `Env.lets` -/
  | letDecl (key : Nat)
  /-- a formal argument of a `let` being expanded, bound to its actual
  argument (typed in the context of the use, 11.12) -/
  | letActual (e : Expr Ty)
  /-- the declaration of the function of the same scope whose name is
  `funBodyName` of this name, for constant function calls (13.4.3); the
  key keys `Env.funDecls` -/
  | funBody (key : Nat)
  deriving Inhabited

/-- The name under which the declaration of the function `n` is recorded
in its scope (not an identifier). -/
def funBodyName (n : String) : String := n ++ " body"

/-- Keys `(scope id, name)` of the persistent maps of `Env`. -/
instance : Ord (Nat × String) := lexOrd

/-- The names declared in a scope.  A persistent map (a balanced tree):
the elaborator keeps earlier states of scopes (`try` restores the state
on an error; class declarations and blocks record their scopes), and an
insertion into a scope that is also kept elsewhere copies only a path of
the tree, not the whole scope as with a hash map. -/
abbrev Scope := Std.TreeMap String Sym compare

/-- A function declaration, for constant function calls (13.4.3): the
id of the scope that declares it and the package, if any.  For a static
method of a class (8.10, 13.8), the class specialization that declares it
and the scopes in which the class was declared. -/
structure FunDecl where
  f       : Subroutine Pos
  scopeId : Nat
  pkg     : Option String
  cls     : Option String := none
  clsScopes : List Scope := []
  deriving Inhabited

structure PortSig where
  /-- the port name; empty for a port without a name (23.2.2.1) -/
  name  : String
  dir   : Dir
  ty    : Ty
  /-- the port expression inside the unit, for a non-ANSI port `.x(e)`,
  `{a, b}` or `a[i]` (23.2.2.1); `none` if the port is the signal `name` -/
  inner : Option (Expr Ann) := none
  /-- an empty port (`.x()` or nothing between commas) connects nothing -/
  empty : Bool := false
  /-- an `interconnect` port (6.6.8) -/
  interconnect : Bool := false
  /-- a variable port (23.3.3.2) -/
  isVar : Bool := false
  deriving Inhabited

/-- A `let` declaration (11.12): the formals (name, type if typed,
default) and the body, with the scopes visible at the declaration, in
which the names of the body are resolved. -/
structure LetInfo where
  name     : String
  ports    : List (String × Option Ty × Option (Expr Pos))
  body     : Expr Pos
  scopes   : List Scope
  scopeIds : List Nat
  deriving Inhabited

/-! ### Drivers of variables (6.5) -/

/-- An element of a longest static prefix (11.5.3): a member, or a
constant index or range `[lo:hi]` (`lo ≤ hi`) of a dimension, as written
(the indices of the same dimension are comparable). -/
inductive LspElem where
  | mem (f : String)
  | idx (lo hi : Int)
  deriving Inhabited, BEq

def LspElem.toString : LspElem → String
  | .mem f => "." ++ f
  | .idx lo hi => if lo == hi then s!"[{lo}]" else s!"[{hi}:{lo}]"

/-- Kinds of writes of a variable (6.5): continuous ones (a continuous
assignment, the connection to an output port of an instance, being an
input port) and procedural ones (procedural assignments and procedural
`assign`, variable initializations). -/
inductive DriverKind where
  | cont | port | input | proc | init
  deriving Inhabited, BEq

def DriverKind.isCont : DriverKind → Bool
  | .cont | .port | .input => true
  | _ => false

def DriverKind.name : DriverKind → String
  | .cont => "continuous assignment" | .port => "output port connection"
  | .input => "input port" | .proc => "procedural assignment"
  | .init => "variable initialization"

/-- A write of a variable of the unit being checked: the variable (the
unique id of its scope and its name), the longest static prefix written,
and the alternatives of generate constructs it is in. -/
structure Driver where
  scope : Nat
  name  : String
  path  : List LspElem
  kind  : DriverKind
  pos   : Pos
  /-- `(construct, branch)` of the enclosing generate `if`/`case` branches
  (in the default mode, all branches are checked) -/
  alt   : List (Nat × Nat)
  /-- a net of an unresolved user-defined nettype (6.6.7) -/
  net   : Bool := false
  deriving Inhabited

/-- A module, interface or program (Clause 23, 25). -/
structure UnitInfo where
  kind     : UnitKind
  /-- number of overridable parameters when the unit has a parameter port
  list (23.2.3) -/
  nparams  : Option Nat
  /-- port signatures, once the unit has been checked -/
  ports    : Option (List PortSig) := none
  /-- the declarations of the unit body, once checked (for hierarchical
  references, 23.6) -/
  scope    : Option Scope := none
  /-- modports of an interface (25.5) -/
  modports : List (String × List (Dir × String)) := []
  deriving Inhabited

/-- The syntactic levels of coverage options (19.7): a covergroup, a
coverpoint, a cross. -/
inductive CoverLevel where
  | group | point | cross
  deriving DecidableEq, Repr, Inhabited

/-- An elaborated class specialization (8.25). -/
structure ClassInfo where
  name      : String
  base      : Option String
  isVirtual : Bool
  /-- properties, methods, parameters and typedefs of the class itself -/
  members   : Scope
  quals     : Std.HashMap String Quals := {}
  /-- an interface class (8.26) -/
  isInterface : Bool := false
  /-- the implemented interface classes of a class, or the extended
  interface classes of an interface class (8.26) -/
  ifaces    : List String := []
  /-- a covergroup type, or the type of one of its coverpoints or
  crosses (Clause 19, `elaboration/Cover.lean`): its level -/
  cover     : Option CoverLevel := none
  /-- the class of an embedded covergroup (19.4), and of its coverpoints
  and crosses -/
  coverOwner : Option String := none
  deriving Inhabited

/-- An instance that a bind directive adds to its target scopes (23.11):
one `hierarchical_instance` of the `bind_instantiation`, elaborated at
the end of each target scope like the instantiation
`module #(params) inst;` written there. -/
structure BoundInst where
  /-- the position of the bind directive -/
  pos    : Pos
  /-- the target as written, for messages -/
  target : String
  module : String
  params : List (ParamConn Pos)
  inst   : Instance Pos
  /-- the user-defined type names in the values of the type parameters
  (`[scope::]name`), with the types they denote in the scope of the
  directive: they denote matching types in the target scope (23.11) -/
  types  : List (Option String × String × Ty) := []
  deriving Inhabited

/-- The key of a bound instance in the keys of specializations and in
the comparison of the bind tables of two passes: the directive and the
instance name, and the types of `types`, which depend on the instance of
the unit of the directive. -/
def BoundInst.key (b : BoundInst) : String :=
  s!"{b.pos}:{b.inst.name}" ++
    String.join (b.types.map fun (s, n, t) => s!":{(s.map (· ++ "::")).getD ""}{n}={t}")

/-- A bind directive met while elaborating the design (23.11): the
instances it adds, and its target scope (a module or interface
identifier), if it has one.  `all`: the directive has no target instance,
so it binds into all instances of `scope`.  `orInst`: the directive is
`bind scope instantiation;` in a design unit, and `scope` is also looked
up as the name of an instance, which takes precedence (23.11, 23.9). -/
structure BindInfo where
  scope : Option String
  all   : Bool
  insts : List BoundInst
  orInst : Bool := false
  deriving Inhabited

/-- A `defparam` assignment met while elaborating the design from the
top-level units (23.10.1), with the target not yet resolved.  Paths are
absolute instance and generate block paths (`["top", "g[1]", "u"]`).

A bind directive (23.11) is recorded in the same way, once for each of
its target instances (`bind`): `comps` is the hierarchical name of the
target instance, and `param`, `value` and `refs` are not used. -/
structure DefparamRec where
  pos    : Pos
  /-- the hierarchical name as written, for messages -/
  text   : String
  /-- the scope of the defparam: its instance and generate blocks -/
  origin : List String
  /-- the instances enclosing the defparam, innermost first: the length
  of the prefix of `origin` that is the instance, and its unit -/
  chain  : List (Nat × String)
  /-- a defparam in a generate block or an array of instances changes
  only parameters below the prefix of `origin` of this length (0: no
  restriction) -/
  fence  : Nat
  /-- the number of generate blocks on `origin` (23.10.4.1) -/
  level  : Nat
  /-- the components of the name before the parameter, with indices
  (`g[1]`) -/
  comps  : List String
  param  : String
  value  : ParamVal
  /-- the simple names in the value expression -/
  refs   : List String
  /-- a bind directive (23.11) instead of a defparam -/
  bind   : Option BindInfo := none
  /-- a defparam in or below an instance created by a bind directive
  changes only parameters of the instances with the prefix of `origin` of
  this length, the path of that instance (23.11; 0: no restriction) -/
  bound  : Nat := 0
  deriving Inhabited

/-- A scope of the elaborated design (an instance, with its unit, or a
generate block), with the number of generate blocks on its path. -/
structure DefparamPath where
  path  : List String
  unit  : Option String
  level : Nat
  deriving Inhabited

/-- The state of the elaboration of `defparam` statements with general
hierarchical targets (23.10.1, 23.10.4.1; `checkSourceEnv`), and of bind
directives (23.11). -/
structure DefparamState where
  /-- there are defparams that `Rewrite` does not resolve, or bind
  directives in design units or with target instances -/
  active : Bool := false
  /-- a pass that only collects the defparams: errors in items are
  ignored -/
  probe  : Bool := false
  /-- the values set by defparams, by absolute instance path (joined
  with `.`) -/
  vals   : Std.HashMap String (List (String × ParamVal)) := {}
  /-- the absolute path of the instance being elaborated, the enclosing
  instances (as in `DefparamRec.chain`), the fence and the number of
  generate blocks -/
  inst   : List String := []
  chain  : List (Nat × String) := []
  fence  : Nat := 0
  level  : Nat := 0
  /-- the length of the path of the instance created by a bind directive
  that the instance being elaborated is, or is below (as in
  `DefparamRec.bound`) -/
  bound  : Nat := 0
  /-- defparams and scopes met in this pass -/
  found  : Array DefparamRec := #[]
  paths  : Array DefparamPath := #[]
  /-- scopes checked in the default mode (`Env.fallback`), whose
  hierarchy is not known -/
  unsure : Array (List String) := #[]
  /-- the defparams and scopes met in each specialization, relative to
  its instance, for further instances of it -/
  cache  : Std.HashMap String (Array DefparamRec × Array DefparamPath) := {}
  /-- the instances bound into all instances of a unit (23.11), by unit;
  `checkUnit` elaborates them at the end of the unit -/
  bindUnits : Std.HashMap String (Array BoundInst) := {}
  /-- the instances bound into single instances, by absolute instance
  path (joined with `.`) -/
  bindInsts : Std.HashMap String (Array BoundInst) := {}
  /-- `inst` is the path of the unit that `checkUnit` is called for (it
  is not for a unit checked in the default mode); `checkUnit` resets it -/
  atInst : Bool := false
  /-- the unit being elaborated is, or is below, an instance created by a
  bind directive, which no directive can bind into (23.11); `bindSelf`
  is that instance, as in `boundNames` -/
  underBind : Bool := false
  bindSelf  : String := ""
  /-- the instantiation of a bind directive is being elaborated in its
  target scope, the scope with this id: the declarations of the
  compilation-unit scope are not visible, and a wildcard import candidate
  is visible only if a reference of the target scope has imported it
  (23.11; `lookupIn`) -/
  inBind : Option Nat := none
  /-- the instances that bind directives create, as `unit.name` with the
  unit of the target scope: hierarchical references to their parameters
  are not constant expressions outside of them (23.11) -/
  boundNames : Std.HashSet String := {}
  /-- the number of such references inside of the instance so far, with
  the position, the instance (as `bindSelf`) and the error message of
  the last one; `bindRefHit` has the specializations with such a
  reference (in them, or below), which are in error elsewhere -/
  bindRefs    : Nat := 0
  bindRefLast : Pos × String × String := ({}, "", "")
  bindRefHit  : Std.HashMap String (Pos × String × String) := {}
  /-- the number of units elaborated so far that have bound instances,
  with the position and target of the directive of the last one;
  `bindHit` has the specializations that have such a unit (themselves,
  or below) -/
  bindCount : Nat := 0
  bindLast  : Pos × String := ({}, "")
  bindHit   : Std.HashMap String (Pos × String) := {}
  /-- the bind directives met in scopes checked in the default mode
  (`Env.fallback`), which are not recorded: an error of `checkSourceEnv` -/
  bindLost  : Array Pos := #[]
  deriving Inhabited

/-- The context of a statement for the restrictions of the procedures
(9.2.2.2.2, 9.2.2.4, 9.2.3) and of the jump statements (12.8). -/
structure StmtCtx where
  /-- the enclosing `always_comb`, `always_latch`, `always_ff` or `final`
  procedure, `""` elsewhere -/
  proc : String := ""
  /-- in the body of a loop, not across a `fork` (12.8): `break` and
  `continue` are allowed -/
  inLoop : Bool := false
  /-- in a code block of a `randsequence`, where `break` ends the
  `randsequence` (18.17.6) -/
  inRandseq : Bool := false
  /-- in the body of a task or function, where `return` is allowed (12.8) -/
  inSubr : Bool := false
  deriving Inhabited

/-- The fields of the elaboration environment `Env` (see there), in the
same order, apart from the specializer of interfaces (`Env.intfSpec`),
whose type mentions them.  `Env` repeats them instead of extending
`EnvCore`, so that its fields are not behind an indirection; the
theorems `Env.ofCore_toCore` and `Env.toCore_ofCore` check that the
fields match. -/
structure EnvCore where
  scopes   : List Scope := [{}]
  unresolvedNets : Std.TreeSet (Nat × String) compare := {}
  inConn : Bool := false
  implicitNet : Option NetType := some .wire
  implicitNets : List (String × Ty) := []
  scopeIds : List Nat := [0]
  uid      : Nat := 1
  drivers  : List Driver := []
  genAlt   : List (Nat × Nat) := []
  packages : List (String × Scope) := []
  units    : Std.HashMap String UnitInfo := {}
  unitDecls : Std.HashMap String (Module Pos) := {}
  instances : Array (String × String × List (String × ParamVal)) := #[]
  instUnits : Std.HashMap String String := {}
  blockScopes : Std.TreeMap String Scope compare := {}
  newBlocks : List (String × Scope) := []
  stmtBlocks : Std.TreeSet String compare := {}
  curUnit : Option (String × Nat) := none
  specDepth : Nat := 0
  topParams : Std.HashMap String (List (String × ParamVal)) := {}
  classDecls : Std.HashMap String (ClassDecl Pos × List Scope) := {}
  adornedScope : Bool := false
  genericTypes : Bool := false
  curPackage : Option (String × Nat) := none
  importedAt : Std.TreeMap (Nat × String) (String × String × Bool) compare := {}
  wildImported : Std.TreeSet (Nat × String) compare := {}
  pkgExports : List (Pos × Option String × Option String) := []
  exportOrigin : Std.HashMap String String := {}
  udps : Std.HashMap String Udp := {}
  pendingSpecs : List (String × String × List (Option String × ParamVal)) := []
  classAlias : Std.HashMap String String := {}
  classSame : Std.HashMap String String := {}
  classes  : Std.HashMap String ClassInfo := {}
  curClass : Option String := none
  localScope : Option (List Scope × Option String) := none
  retTy    : Option Ty := none
  inFunc : Bool := false
  inFork : Bool := false
  stmtCtx : StmtCtx := {}
  ctorConsts : List String := []
  redeclarable : Std.TreeSet String compare := {}
  defaultClock : Option (Timing Ann) := none
  clockings : Std.HashMap String (Timing Ann) := {}
  defaultDisable : Option (Expr Ann) := none
  procClock : Option (Timing Ann) := none
  lets : Std.HashMap Nat LetInfo := {}
  svaLocals : List String := []
  overrides : List (String × ParamVal) := []
  unroll   : Bool := false
  select   : Bool := false
  deferred : Nat := 0
  elaborated : List (String × Module Ann) := []
  elaboratedKeys : Std.TreeSet String compare := {}
  fallback : Bool := false
  unsure : Std.HashSet String := {}
  counter  : Nat := 0
  path     : List String := []
  /-- the names of the subroutine and the named blocks around the current
  statement, innermost first: the part of the hierarchical name of its
  scope below the design element (for the messages of 20.10) -/
  procPath : List String := []
  where_   : List String := []
  pos      : Pos := {}
  funDecls : Std.TreeMap Nat FunDecl compare := {}
  constSteps : Nat := 0
  constMemo : Std.TreeMap String Sim.Val compare := {}
  paramErrors : Std.HashMap (Nat × String) String := {}
  dp : DefparamState := {}
  typeLog : Option (List String) := none
  timeScale : Int × Int := (0, 0)
  cuTime : Option Int × Option Int := (none, none)
  invalid : Option String := none

/-- An elaborator of the specialization of an interface `md` with the
parameter values `vals` (23.10) for a virtual interface type (25.9), in
the environment `env`: the unit information of the specialization (port
signatures and scope), if it could be elaborated, and the environment
afterwards (see `intfSpecialize`). -/
abbrev IntfSpecializer :=
  (md : Module Pos) → (vals : List (String × ParamVal)) → (env : EnvCore) →
    Except String (Option UnitInfo × EnvCore)

structure Env where
  scopes   : List Scope := [{}]
  /-- nets of unresolved user-defined nettypes (6.6.7), by scope id and
  name: their drivers are checked like those of variables (6.5) -/
  unresolvedNets : Std.TreeSet (Nat × String) compare := {}
  /-- elaborating a port connection, where `interconnect` nets may be
  used (6.6.8) -/
  inConn : Bool := false
  /-- the net type of implicit nets of the unit being checked
  (`` `default_nettype ``, 22.8); `none` for `` `default_nettype none `` -/
  implicitNet : Option NetType := some .wire
  /-- the implicit nets of the current scope that get a net declaration
  in the annotated tree, because their net type is not `wire` (6.10) -/
  implicitNets : List (String × Ty) := []
  /-- unique ids of the scopes of `scopes` (the same length) -/
  scopeIds : List Nat := [0]
  /-- source of unique ids for `scopeIds` and generate alternatives -/
  uid      : Nat := 1
  /-- writes of variables in the unit being checked, for the checks of
  6.5 at the end of the unit, the latest first (a list, so that a state
  kept by `try` does not make adding one copy the others) -/
  drivers  : List Driver := []
  /-- enclosing branches of generate `if`/`case` constructs -/
  genAlt   : List (Nat × Nat) := []
  packages : List (String × Scope) := []
  units    : Std.HashMap String UnitInfo := {}
  /-- the parse trees of the design units (for elaboration of instances) -/
  unitDecls : Std.HashMap String (Module Pos) := {}
  /-- instances met while elaborating (`unroll = true`): hierarchical
  name, unit, and parameter values (23.10) -/
  instances : Array (String × String × List (String × ParamVal)) := #[]
  /-- the units of the instances to elaborate (`unroll = true`), by
  hierarchical name as recorded in `instances`: a key of `units` for the
  unit elaborated with the instance's parameter values, whose port
  signatures and scope replace those of the default parameterization
  (for port connections and hierarchical references) -/
  instUnits : Std.HashMap String String := {}
  /-- scopes of named and generate blocks, by id -/
  blockScopes : Std.TreeMap String Scope compare := {}
  /-- the entries added to `blockScopes`, the latest first (for the
  elaboration of the design hierarchy by `svsim`, which collects those of
  each instance) -/
  newBlocks : List (String × Scope) := []
  /-- the ids of the scopes of `blockScopes` that are named blocks of
  statements (9.3.4), not generate or clocking blocks: what a block
  event expression of a covergroup may name (19.3) -/
  stmtBlocks : Std.TreeSet String compare := {}
  /-- The unit being elaborated and the depth of the scope stack below its
  body scope (for references to the unit's own members by full name). -/
  curUnit : Option (String × Nat) := none
  /-- Nesting depth of on-demand unit specializations (23.10). -/
  specDepth : Nat := 0
  /-- Parameter values of top-level units given on the command line
  (23.10), by unit. -/
  topParams : Std.HashMap String (List (String × ParamVal)) := {}
  /-- class declarations with the scopes in which they were declared -/
  classDecls : Std.HashMap String (ClassDecl Pos × List Scope) := {}
  /-- a class scope given with a specialization `C #(...)::`, which may
  be the default one, the generic class `C` (8.25.1) -/
  adornedScope : Bool := false
  /-- checking the generic body of a class with type parameters (8.25) -/
  genericTypes : Bool := false
  /-- the package being checked, with the number of scopes when its scope
  was the innermost one (for `p::x` inside package `p`) -/
  curPackage : Option (String × Nat) := none
  /-- names imported into scopes (26.3), by scope id and name: the package
  imported from, the original declaration `p::x` (26.6), and whether the
  import is explicit (`import p::x`) -/
  importedAt : Std.TreeMap (Nat × String) (String × String × Bool) compare := {}
  /-- the wildcard import candidates (`importedAt`, not explicit) that a
  reference has imported into their scope (26.3), by scope id and name;
  a reference in a nested scope imports into the scope of the wildcard
  import, too.  (For the visibility of names in a bind directive, 23.11.) -/
  wildImported : Std.TreeSet (Nat × String) compare := {}
  /-- the package exports of the package being checked (26.6) -/
  pkgExports : List (Pos × Option String × Option String) := []
  /-- the original declaration `p::x` of each imported name that a package
  exports (26.6), by `package::name` -/
  exportOrigin : Std.HashMap String String := {}
  /-- the user-defined primitives (29) -/
  udps : Std.HashMap String Udp := {}
  /-- specializations of classes that were only forward declared (6.18):
  class, key, and the parameter values (named or positional) -/
  pendingSpecs : List (String × String × List (Option String × ParamVal)) := []
  /-- keys of class specializations that were elaborated under another
  key (forward declarations, 6.18), by canonical key -/
  classAlias : Std.HashMap String String := {}
  /-- pairs of keys that denote the same class specialization (a key
  handed out for a forward-declared class, and its canonical key) -/
  classSame : Std.HashMap String String := {}
  /-- elaborated class specializations -/
  classes  : Std.HashMap String ClassInfo := {}
  /-- the class whose body is being checked -/
  curClass : Option String := none
  /-- in an inline constraint `obj.randomize() with {...}` (18.7): the
  scopes and the class of the scope containing the call, where names
  qualified by `local::` resolve (18.7.1) -/
  localScope : Option (List Scope × Option String) := none
  /-- return type of the enclosing function -/
  retTy    : Option Ty := none
  /-- checking the body of a function, outside of `fork ... join_none`:
  no statement may block (13.4.4) -/
  inFunc : Bool := false
  /-- in the statements of a `fork` (9.3.2), where `return` is illegal -/
  inFork : Bool := false
  /-- the context of the statement being checked -/
  stmtCtx : StmtCtx := {}
  /-- the instance constants (`const` properties without an initializer)
  of the class whose constructor is being checked; `new` may assign
  them (8.19) -/
  ctorConsts : List String := []
  /-- names that may be declared again in the current scope: non-ANSI
  port declarations and their net/variable declarations (23.2.2.1),
  old-style subroutine ports, and predeclared module items -/
  redeclarable : Std.TreeSet String compare := {}
  /-- default clocking event and default disable condition (14.12, 16.15) -/
  defaultClock : Option (Timing Ann) := none
  /-- the clocking events of the clocking blocks, by name (14.3) -/
  clockings : Std.HashMap String (Timing Ann) := {}
  defaultDisable : Option (Expr Ann) := none
  /-- clock of the enclosing `always` block, for procedural concurrent
  assertions (16.14.6) -/
  procClock : Option (Timing Ann) := none
  /-- `let` declarations (11.12), by key -/
  lets : Std.HashMap Nat LetInfo := {}
  /-- local variables of the sequences and properties being elaborated
  (16.10), and formals that may be bound to them -/
  svaLocals : List String := []
  /-- parameter values of the instance being elaborated (23.10) -/
  overrides : List (String × ParamVal) := []
  /-- elaborate generate constructs (unroll loops, select branches) -/
  unroll   : Bool := false
  /-- elaborate the design from its top-level units (27.3, 27.5): generate
  constructs are expanded as with `unroll`, and every instance refers to
  the specialization of its unit with the instance's parameter values,
  elaborated on demand in the same mode -/
  select   : Bool := false
  /-- generate constructs whose check failed in the default mode, where
  their parameters may not have the values of any instance (27.5) -/
  deferred : Nat := 0
  /-- the specializations elaborated with `select`, by unit key, the
  latest first, and their keys -/
  elaborated : List (String × Module Ann) := []
  elaboratedKeys : Std.TreeSet String compare := {}
  /-- with `select`, checking a generate construct or a specialization in
  the default mode, because the constant evaluator cannot compute a value
  it depends on -/
  fallback : Bool := false
  /-- the units instantiated with `fallback`: it is not known whether they
  are part of the design -/
  unsure : Std.HashSet String := {}
  /-- counter for unique block ids and `genblk` numbers -/
  counter  : Nat := 0
  /-- path of the current scope, for block ids -/
  path     : List String := []
  procPath : List String := []
  /-- description of the current position, for error messages -/
  where_   : List String := []
  /-- current source position, for error messages -/
  pos      : Pos := {}
  /-- function declarations, for constant function calls (13.4.3) -/
  funDecls : Std.TreeMap Nat FunDecl compare := {}
  /-- loop iterations and calls of the constant function call being
  evaluated (13.4.3), against `constStepLimit` -/
  constSteps : Nat := 0
  /-- the results of constant function calls, by the key of the function
  declaration and the argument values (constant functions have no side
  effects, 13.4.3) -/
  constMemo : Std.TreeMap String Sim.Val compare := {}
  /-- the errors of the evaluation of parameter values that failed, by
  the id of the scope of the parameter and its name: reported when the
  parameter is used in a constant expression -/
  paramErrors : Std.HashMap (Nat × String) String := {}
  /-- `defparam` statements with hierarchical targets (23.10.1) -/
  dp : DefparamState := {}
  /-- `svtype --show-types`: if enabled (`some`), the lines that record
  the types of the annotated expressions and the parameter values, with
  their source positions (`TC.noteTypes`, `TC.noteParam`), the latest
  first -/
  typeLog : Option (List String) := none
  /-- the time unit and precision of the design element being elaborated,
  for time literals (3.14.2.3, 5.8), and the `timeunit` and
  `timeprecision` of the compilation unit -/
  timeScale : Int × Int := (0, 0)
  cuTime : Option Int × Option Int := (none, none)
  /-- the first annotated expression of a constant function that the
  run-time check (`exprCheck`) rejects, as a message (an internal error) -/
  invalid : Option String := none
  /-- the elaborator of interface specializations for virtual interface
  types: `intfSpecializeImpl` (`Items.lean`), which calls `checkUnit`,
  set by `checkSourceEnv`.  It is a field because the type elaboration
  of `Expr.lean` cannot call `checkUnit` directly.  The default
  elaborates no specialization. -/
  intfSpec : IntfSpecializer := fun _ _ env => .ok (none, env)

/-- The fields of `env` without the specializer. -/
def Env.toCore (env : Env) : EnvCore :=
  ⟨env.scopes, env.unresolvedNets, env.inConn, env.implicitNet,
   env.implicitNets, env.scopeIds, env.uid,
   env.drivers, env.genAlt, env.packages, env.units, env.unitDecls,
   env.instances, env.instUnits, env.blockScopes, env.newBlocks, env.stmtBlocks, env.curUnit,
   env.specDepth, env.topParams, env.classDecls, env.adornedScope,
   env.genericTypes, env.curPackage, env.importedAt, env.wildImported, env.pkgExports,
   env.exportOrigin, env.udps, env.pendingSpecs, env.classAlias,
   env.classSame, env.classes, env.curClass, env.localScope, env.retTy,
   env.inFunc, env.inFork, env.stmtCtx, env.ctorConsts, env.redeclarable,
   env.defaultClock, env.clockings, env.defaultDisable, env.procClock,
   env.lets, env.svaLocals, env.overrides, env.unroll, env.select,
   env.deferred, env.elaborated, env.elaboratedKeys, env.fallback, env.unsure, env.counter,
   env.path, env.procPath, env.where_, env.pos, env.funDecls, env.constSteps,
   env.constMemo, env.paramErrors, env.dp, env.typeLog, env.timeScale, env.cuTime,
   env.invalid⟩

/-- The environment with the fields of `core` and the specializer `spec`. -/
def Env.ofCore (core : EnvCore) (spec : IntfSpecializer) : Env :=
  ⟨core.scopes, core.unresolvedNets, core.inConn, core.implicitNet,
   core.implicitNets, core.scopeIds, core.uid,
   core.drivers, core.genAlt, core.packages, core.units, core.unitDecls,
   core.instances, core.instUnits, core.blockScopes, core.newBlocks, core.stmtBlocks, core.curUnit,
   core.specDepth, core.topParams, core.classDecls, core.adornedScope,
   core.genericTypes, core.curPackage, core.importedAt, core.wildImported, core.pkgExports,
   core.exportOrigin, core.udps, core.pendingSpecs, core.classAlias,
   core.classSame, core.classes, core.curClass, core.localScope, core.retTy,
   core.inFunc, core.inFork, core.stmtCtx, core.ctorConsts, core.redeclarable,
   core.defaultClock, core.clockings, core.defaultDisable, core.procClock,
   core.lets, core.svaLocals, core.overrides, core.unroll, core.select,
   core.deferred, core.elaborated, core.elaboratedKeys, core.fallback, core.unsure, core.counter,
   core.path, core.procPath, core.where_, core.pos, core.funDecls, core.constSteps,
   core.constMemo, core.paramErrors, core.dp, core.typeLog, core.timeScale, core.cuTime,
   core.invalid, spec⟩

/-- `EnvCore` has the fields of `Env` in the same order. -/
theorem Env.ofCore_toCore (env : Env) : Env.ofCore env.toCore env.intfSpec = env := rfl

theorem Env.toCore_ofCore (core : EnvCore) (spec : IntfSpecializer) :
    (Env.ofCore core spec).toCore = core := rfl

abbrev TC := StateT Env (Except String)

namespace TC

def error (msg : String) : TC α := do
  let env ← get
  let loc := String.intercalate ", " env.where_.reverse
  let at_ := toString env.pos
  throw (if loc.isEmpty then s!"{at_}: type error: {msg}" else s!"{at_}: type error in {loc}: {msg}")

/-- The path of the current scope in the design, as far as it is known: the
instance (else the unit) and the generate blocks in it. -/
def designPath : TC (List String) := do
  let e ← get
  let path := e.path.reverse
  return if e.dp.inst.isEmpty then path else e.dp.inst ++ path.drop 1

/-- Where no statement may block (`inFunc`): in a function (13.4.4) or in
a final procedure, which allows only the statements of a function
(9.2.3); the place, its clause and the subject of "cannot block". -/
def funcCtx : TC (String × String × String) := do
  if (← get).stmtCtx.proc == "final" then
    return ("a final procedure", "9.2.3", "final procedures")
  return ("a function", "13.4.4", "functions")

/-- Are generate constructs expanded (`unroll` or `select`)? -/
def expanding : TC Bool := do
  let e ← get
  return e.unroll || e.select

def withWhere (w : String) (m : TC α) : TC α := do
  modify fun e => { e with where_ := w :: e.where_ }
  let r ← m
  modify fun e => { e with where_ := e.where_.drop 1 }
  return r

/-- Run `m` with the error position `p`, restoring the position after. -/
def withPos (p : Pos) (m : TC α) : TC α := do
  let saved := (← get).pos
  if p.line != 0 then modify fun e => { e with pos := p }
  let r ← m
  modify fun e => { e with pos := saved }
  return r

def setPos (p : Pos) : TC Unit :=
  if p.line != 0 then modify fun e => { e with pos := p } else pure ()

/-- Run `m` in a new innermost scope (a block, subroutine, generate
block, ...).  The names that may be declared again (`redeclarable`) belong
to a scope: the inner scope starts with none, and the outer scope's are
restored afterwards, so that a declaration in the inner scope does not
consume the predeclaration of the same name in the outer scope (6.21: a
module-level variable may have the name of a local of a task declared
before it). -/
def withScope (m : TC α) : TC α := do
  let saved := (← get).redeclarable
  modify fun e => { e with scopes := {} :: e.scopes, scopeIds := e.uid :: e.scopeIds,
                           uid := e.uid + 1, redeclarable := {} }
  let r ← m
  modify fun e => { e with scopes := e.scopes.drop 1, scopeIds := e.scopeIds.drop 1,
                           redeclarable := saved }
  return r

/-- Check `m` as branch `k` of a generate `if`/`case` construct `c`. -/
def withAlt (c k : Nat) (m : TC α) : TC α := do
  modify fun e => { e with genAlt := (c, k) :: e.genAlt }
  let r ← m
  modify fun e => { e with genAlt := e.genAlt.drop 1 }
  return r

/-- Record the scope `sc` of the block `id`. -/
def addBlockScope (id : String) (sc : Scope) : TC Unit :=
  modify fun e => { e with blockScopes := e.blockScopes.insert id sc,
                           newBlocks := (id, sc) :: e.newBlocks }

def freshUid : TC Nat := do
  let n := (← get).uid
  modify fun e => { e with uid := n + 1 }
  return n

/-- Do the longest static prefixes `p` and `q` of a variable overlap?
Different members, and disjoint indices or ranges of a dimension, are
independent elements (6.5); a member and an index at the same position
(a packed structure selected by bits) are taken as independent. -/
def lspOverlap : List LspElem → List LspElem → Bool
  | [], _ | _, [] => true
  | .mem f :: p, .mem g :: q => f == g && lspOverlap p q
  | .idx a b :: p, .idx c d :: q =>
    if b < c || d < a then false
    else if a == c && b == d then lspOverlap p q
    else true
  | _, _ => false

/-- Mutually exclusive generate branches. -/
def altExclusive (a b : List (Nat × Nat)) : Bool :=
  a.any fun (c, k) => b.any fun (c', k') => c == c' && k != k'

/-- The checks of 6.5 on the writes recorded for a unit: a variable may
be written by one continuous assignment, by one output port of an
instance, or by procedural statements, but not by a mixture; each
element (member, element, bit) is checked separately, at the granularity
of the longest static prefixes.  The error is reported at the later
write. -/
def checkDrivers (ds : Array Driver) : TC Unit := do
  let mut all : Std.HashMap (Nat × String) (Array Nat) := {}
  let mut conts : Std.HashMap (Nat × String) (Array Nat) := {}
  for j in [0:ds.size] do
    let d := ds[j]!
    let key := (d.scope, d.name)
    let prev := if d.kind.isCont then all.getD key #[] else conts.getD key #[]
    for i in prev do
      let o := ds[i]!
      if lspOverlap o.path d.path && !altExclusive o.alt d.alt then
        let target := d.name ++ String.join (d.path.map LspElem.toString)
        let verb := if o.kind.isCont then "driven" else "written"
        if d.net then
          withPos d.pos <| error
            s!"{d.kind.name} to net '{target}' of a nettype without a resolution function, which is also driven by the {o.kind.name} at {o.pos} (6.6.7)"
        withPos d.pos <| error
          s!"{d.kind.name} to variable '{target}', which is also {verb} by the {o.kind.name} at {o.pos} (6.5)"
    -- `alter` updates the array in place
    all := all.alter key fun o => some ((o.getD #[]).push j)
    if d.kind.isCont then conts := conts.alter key fun o => some ((o.getD #[]).push j)

def fresh : TC Nat := do
  let n := (← get).counter
  modify fun e => { e with counter := n + 1 }
  return n

/-- Members of a class specialization, including inherited members (8.13). -/
def classMember? (env : Env) (c : String) (n : String) : Option Sym :=
  go (env.classes.size + 1) c
where
  /-- `fuel`: the number of classes bounds the depth of the (acyclic)
  class hierarchy -/
  go : Nat → String → Option Sym
  | 0, _ => none
  | fuel + 1, c => do
    let ci ← env.classes.get? c
    match ci.members.get? n with
    | some s => some s
    | none =>
      match ci.base.bind fun b => go fuel b with
      | some s => some s
      -- members of implemented or extended interface classes (8.26)
      | none => ci.ifaces.findSome? fun i => go fuel i

/-- Members visible in the methods of class `c`: those of its base
classes, then its own (8.13). -/
def classScope (env : Env) (c : String) : Scope :=
  go (env.classes.size + 1) c
where
  /-- `fuel`: the number of classes bounds the depth of the (acyclic)
  class hierarchy -/
  go : Nat → String → Scope
  | 0, _ => {}
  | fuel + 1, c =>
    match env.classes.get? c with
    | some ci =>
      -- the `local` members of a base class are not visible (8.18)
      let base := match ci.base with
        | some b =>
          let sc := go fuel b
          match env.classes.get? b with
          | some bi => bi.members.foldl (fun acc k _ =>
              if (bi.quals.get? k).any (·.isLocal) then acc.erase k else acc) sc
          | none => sc
        | none => {}
      -- an interface class inherits the types and parameters of the
      -- interface classes it extends (8.26.3)
      let base := if ci.isInterface then
          ci.ifaces.foldl (fun acc i => (go fuel i).foldl (fun acc k v => acc.insert k v) acc) base
        else base
      ci.members.foldl (fun acc k v => acc.insert k v) base
    | none => {}

/-- The class (specialization) among `c` and its base classes that
declares the member `n`, and the member's qualifiers. -/
def memberDecl? (env : Env) (c : String) (n : String) (fuel : Nat := 64) :
    Option (String × Quals) := do
  let ci ← env.classes.get? c
  if ci.members.contains n then return (c, (ci.quals.get? n).getD {})
  match fuel, ci.base with
  | k + 1, some b => memberDecl? env b n k
  | _, _ => none

/-- The name in its scope of the class declaration with the key `k`. -/
def classSelfName (k : String) : String :=
  let n := (k.splitOn "::").getLastD k
  (n.splitOn ".").getLastD n

/-- The source-level class name used in diagnostics.  Internal class keys
include the enclosing unit or package so that distinct declarations do not
collide, but diagnostics retain the names users wrote. -/
def classDisplayName (k : String) : String :=
  let k := genericClass k
  match k.splitOn "::" with
  | [] => k
  | first :: rest =>
    let first := (first.splitOn ".").getLastD first
    if first == "$unit" then String.intercalate "::" rest
    else String.intercalate "::" (first :: rest)

/-- Whether the member `n` of an object of class `c` may be accessed in
the current class (8.18): a `local` member only in the class that
declares it, a `protected` one also in its subclasses. -/
def memberVisible (env : Env) (c : String) (n : String) : Option String := do
  let (d, q) ← memberDecl? env c n
  unless q.isLocal || q.isProtected do none
  let g := genericClass d
  -- the current class and its base classes
  let mut chain : List String := []
  let mut cur := env.curClass
  for _ in [0:64] do
    let some k := cur | break
    chain := chain ++ [k]
    cur := (env.classes.get? k).bind (·.base)
  -- a nested class has the access rights of the methods of the classes
  -- containing it (8.23)
  let nested := env.curClass.any fun k => k.startsWith (d ++ "::") || k.startsWith (g ++ "::")
  let ok := nested || if q.isLocal then chain.head?.any (genericClass · == g)
    else chain.any (genericClass · == g)
  if ok then none
  else some s!"'{n}' is a {if q.isLocal then "local" else "protected"} member of class '{classDisplayName d}': it is not visible here (8.18)"

/-- The types and parameters visible in interface class `c`, with the
class that declares each (8.26.6.2). -/
def ifaceTypeOrigins (env : Env) (c : String) : List (String × String) :=
  go (env.classes.size + 1) c
where
  /-- `fuel`: the number of classes bounds the depth of the (acyclic)
  class hierarchy -/
  go : Nat → String → List (String × String)
  | 0, _ => []
  | fuel + 1, c =>
    match env.classes.get? c with
    | some ci =>
      let own := ci.members.toList.filterMap fun (n, s) =>
        match s with
        | .typedef _ | .param .. => some (n, c)
        | _ => none
      own ++ ci.ifaces.flatMap fun i =>
        (go fuel i).filter fun (n, _) => !(own.any (·.1 == n))
    | none => []

/-- Is class `d` the class `c`, derived from it (8.13), or an
implementation of the interface class `c` (8.26)? -/
def derivesFrom (env : Env) (d c : String) : Bool :=
  go (env.classes.size + 1) d
where
  /-- `fuel`: the number of classes bounds the depth of the (acyclic)
  class hierarchy -/
  go : Nat → String → Bool
  | 0, d => d == c || env.classSame.get? d == some c
  | fuel + 1, d =>
    d == c || env.classSame.get? d == some c || match env.classes.get? d with
      | some ci => ci.base.any (go fuel ·) || ci.ifaces.any (go fuel ·)
      | none => false

/-- The id of the target scope of the bind directive whose instantiation
is being elaborated (`DefparamState.inBind`), if the current scopes are
those of the target scope (and not, say, those of the unit that the
directive instantiates). -/
def bindScope? (env : Env) : Option Nat :=
  match env.dp.inBind with
  | some sid =>
    if env.scopes.length == env.scopeIds.length && env.scopeIds.contains sid then some sid else none
  | none => none

/-- The declaration of `n` that the instantiation of a bind directive
sees in its target scope, the scope with the id `sid` (23.11): the
declarations of the target scope, and the names imported into it.  A
wildcard import candidate is visible only if a reference of the target
scope has imported it (`Env.wildImported`): the directive does not
import it.  The scopes outside of the target scope, the compilation-unit
scope with the names imported into it, are not visible. -/
def bindLookup (env : Env) (sid : Nat) (n : String) : Option Sym :=
  go env.scopes env.scopeIds
where
  go : List Scope → List Nat → Option Sym
  | sc :: scs, id :: ids =>
    let candidate := (env.importedAt.get? (id, n)).any (!·.2.2) && !env.wildImported.contains (id, n)
    match sc.get? n with
    | some s => if !candidate then some s else if id == sid then none else go scs ids
    | none => if id == sid then none else go scs ids
  | _, _ => none

def lookupIn (env : Env) (scope : Option String) (n : String) : Option Sym :=
  match scope with
  | some p =>
    match env.packages.lookup p with
    | some sc => sc.get? n
    | none => classMember? env p n
  | none =>
    match bindScope? env with
    | some sid => bindLookup env sid n
    | none => env.scopes.findSome? (·.get? n)

/-- The class (key) that a class scope `C::` denotes when `C` is not a
package or class name: a type name of a class type, such as a typedef of
a class specialization (8.23). -/
def classOfName? (env : Env) (scope : Option String) (n : String) : Option String :=
  let sym := match lookupIn env scope n with
    | some s => some s
    | none => if scope.isNone then (env.packages.lookup "std").bind (·.get? n) else none
  match sym with
  | some (.typedef (.cls k)) | some (.classT k) =>
    if (env.classes.get? k).isSome then some k else none
  | _ => none

/-- The covergroup type (its key) that the name `n` denotes in the
current scopes (19.3).  The key of a covergroup is qualified by its
scope (`coverKeyHere`), and the name is visible where the scoping rules
make it visible (3.13, 23.9), so it is looked up there, before the
classes, whose keys are their names. -/
def coverOfName? (env : Env) (n : String) : Option String :=
  match (env.scopes.findSome? (·.get? n) : Option Sym) with
  | some (.classT k) => if ((env.classes.get? k).bind (·.cover)).isSome then some k else none
  | _ => none

/-- Resolve a scope prefix: a package or class name, a type name of a
class type, or a chain `A::B` of those (8.23); `none` if it is not one. -/
def resolveScope? (env : Env) (p : String) : Option String :=
  let parts := p.splitOn "::"
  -- the longest prefix that is the key of a class: a key has the package of
  -- the class, and parameter values with keys (`p::C#(p::D)::T`)
  let isKey (i : Nat) : Bool :=
    env.classes.contains (String.intercalate "::" (parts.take i))
  let parts := match (List.range (parts.length + 1)).reverse.find? isKey with
    | some i => String.intercalate "::" (parts.take i) :: parts.drop i
    | none => parts
  match parts with
  | [] => none
  | first :: rest =>
    let start : Option String :=
      if (env.packages.lookup first).isSome then some first
      else if let some k := coverOfName? env first then some k
      else if (env.classes.get? first).isSome then some first
      else classOfName? env none first
    rest.foldl (fun cur m => cur.bind fun c =>
      (classOfName? env (some c) m).orElse fun _ =>
        -- a coverpoint or cross of a covergroup type (19.7.1, 19.8)
        let k := c ++ "::" ++ m
        if ((env.classes.get? k).bind (·.cover)).isSome then some k else none) start

def lookup (scope : Option String) (n : String) : TC (Option Sym) := do
  let env ← get
  if let some p := scope then
    if p == "$unit" then
      if (bindScope? env).isSome then
        error s!"'$unit::{n}': the declarations of the compilation-unit scope are not visible in a bind directive (23.11)"
      return env.scopes.getLast?.bind (·.get? n)
    -- `local::x` in an inline constraint (18.7.1)
    if p == "local" then
      let some (scs, _) := env.localScope |
        error s!"'local::{n}' outside of an inline constraint (18.7.1)"
      return (scs.findSome? (·.get? n)).orElse fun _ =>
        (env.packages.lookup "std").bind (·.get? n)
    -- a reference `p::x` inside package `p` itself
    if let some (cp, len) := env.curPackage then
      if cp == p then return env.scopes[env.scopes.length - len]?.bind (·.get? n)
    -- The unadorned name of a parameterized class is only a class scope
    -- inside that class (8.25.1).  Resolve it before the general scope
    -- lookup below, which would otherwise return its members directly.
    if (env.packages.lookup p).isNone then
      if let some ck := classOfName? env none p then
        if let some (cd, _) := env.classDecls.get? ck then
          if !cd.params.isEmpty then
            let inside := env.curClass.any fun c => genericClass c == genericClass ck
            unless inside || env.adornedScope do
              error s!"'{p}::{n}': outside of the class, a parameterized class scope needs a specialization '{p}#(...)::' (8.25.1)"
    -- a covergroup type visible here (19.3)
    if (env.packages.lookup p).isNone then
      if let some k := coverOfName? env p then return lookupIn env (some k) n
    if (env.packages.lookup p).isNone && (env.classes.get? p).isNone then
      match resolveScope? env p with
      | some k => return lookupIn env (some k) n
      | none => error s!"unknown package or class '{p}'"
    -- the unadorned name of a parameterized class as a class scope only
    -- inside the class (8.25.1)
    let classKey? := (env.classDecls.get? p).map (fun _ => p) |>.orElse fun _ => classOfName? env none p
    if let some ck := classKey? then
      if let some (cd, _) := env.classDecls.get? ck then
        if !cd.params.isEmpty && (env.packages.lookup p).isNone then
          let inside := env.curClass.any fun c => genericClass c == genericClass ck
          unless inside || env.adornedScope do
            error s!"'{p}::{n}': outside of the class, a parameterized class scope needs a specialization '{p}#(...)::' (8.25.1)"
  match lookupIn env scope n, scope with
  -- the names of the built-in package `std` are visible everywhere,
  -- unless declared (26.7)
  | none, none => return (env.packages.lookup "std").bind (·.get? n)
  | r, none =>
    -- (the instantiation of a bind directive imports nothing, 23.11)
    if (bindScope? env).isSome then return r
    -- a reference to a wildcard candidate of the current scope makes it
    -- locally visible, so it can no longer be declared there (26.3)
    if env.redeclarable.contains n && (env.scopes.headD {}).contains n &&
        (env.importedAt.get? (env.scopeIds.headD 0, n)).any (!·.2.2) then
      modify fun e => { e with redeclarable := e.redeclarable.erase n }
    -- a reference to a wildcard candidate, also of an enclosing scope,
    -- imports it into the scope of the wildcard import (26.3)
    if !env.importedAt.isEmpty && env.scopes.length == env.scopeIds.length then
      if let some i := env.scopes.findIdx? (·.contains n) then
        let key := (env.scopeIds[i]?.getD 0, n)
        if (env.importedAt.get? key).any (!·.2.2) && !env.wildImported.contains key then
          modify fun e => { e with wildImported := e.wildImported.insert key }
    return r
  | r, _ => return r

/-- Run `m` for a class scope given with a specialization (8.25.1). -/
def adorned (m : TC α) : TC α := do
  let saved := (← get).adornedScope
  modify fun e => { e with adornedScope := true }
  let r ← m
  modify fun e => { e with adornedScope := saved }
  return r

def currentScope : TC Scope := do
  return (← get).scopes.headD {}

/-- The fully qualified scope key of a declaration in the current scope.
Classes and covergroups use the same qualification rules: package and
compilation-unit declarations use `p::n` and `$unit::n`; declarations in a
unit use the enclosing generate path, including the unit specialization but
not generate-loop indices (19.3, 23.9, 26.3). -/
def scopeKeyHere (n : String) : TC String := do
  let e ← get
  if let some (p, _) := e.curPackage then return s!"{p}::{n}"
  if e.curUnit.isSome then
    let path := match e.path.reverse, e.overrides with
      | m :: rest, ov@(_ :: _) =>
        let fmt (p : String × ParamVal) := s!"{p.1}={ParamVal.key p.2}"
        let k := s!"{m}#({String.intercalate "," (ov.map fmt)})"
        k :: rest
      | p, _ => p
    let strip (c : String) : String := (c.splitOn "[").headD c
    return String.intercalate "." ((path.take 1 ++ (path.drop 1).map strip) ++ [n])
  return s!"$unit::{n}"

/-- Resolve the internal key of a class declaration in the current scope.
The class name is already qualified while checking a specialization or a
nested class. -/
def classKeyOf (n : String) : TC String := do
  let e ← get
  match (← currentScope).get? n with
  | some (.classT k) => pure k
  | _ =>
    if n.contains "::" || n.contains '#' || e.classDecls.contains n then pure n
    else if let some c := e.curClass then pure (c ++ "::" ++ n)
    else scopeKeyHere n

/-- Declare a name in the current scope. -/
def declare (n : String) (s : Sym) : TC Unit := do
  if (← currentScope).contains n && !(← get).redeclarable.contains n then
    let e ← get
    if let some (p, _, false) := e.importedAt.get? (e.scopeIds.headD 0, n) then
      error s!"'{n}' is already declared in this scope: a reference made the wildcard import of '{p}::{n}' locally visible (26.3)"
    error s!"'{n}' is already declared in this scope"
  -- each updated field is used once, so that it is updated in place (a
  -- field that is still referenced, also by the old `e`, is copied)
  modify fun e =>
    -- a declaration that hides a wildcard candidate: the name is no
    -- longer imported (26.3)
    let key := (e.scopeIds.headD 0, n)
    let hides := e.importedAt.get? key matches some (_, _, false)
    let e := if hides then { e with importedAt := e.importedAt.erase key } else e
    let e := { e with redeclarable := e.redeclarable.erase n }
    match e.scopes with
    | sc :: rest => { e with scopes := sc.insert n s :: rest }
    | [] => { e with scopes := [({} : Scope).insert n s], scopeIds := [0] }

def allowRedeclaration (n : String) : TC Unit :=
  modify fun e => { e with redeclarable := e.redeclarable.insert n }


/-- The unit of a specialization key `M#(P=v,...)` (23.10), or of the
key `M@path` of an instance elaborated for simulation. -/
def unitBase (k : String) : String := (((k.splitOn "#(").headD k).splitOn "@").headD k

/-- Assignment compatibility (6.22.3): integral and real types are
assignment compatible with each other, except that only values of the
same enum type can be assigned to an enum variable (6.19.3); a `string`
variable accepts strings and integral values (string literals, 6.16); a
class handle accepts `null` and handles of derived classes (8.15); a
virtual interface accepts instances of its interface (25.9); other types
require equivalent types (6.22.2). -/
def assignCompatibleIn (env : Env) (lhs rhs : Ty) : Bool :=
  match lhs, rhs with
  | .enum .., _ => lhs.equiv rhs
  | .packedArr (.enum ..) _, _ => lhs.equiv rhs
  | .string, _ => rhs matches .string || rhs.isIntegral
  | .cls _, .null => true
  | .cls c, .cls d => derivesFrom env d c
  | .intf _ _, .null => true
  | .intf i _, .intf j _ => unitBase i == unitBase j
  -- fixed-size, dynamic and queue arrays of equivalent element types
  -- assign to each other; a fixed-size source and target have the same
  -- number of elements (7.6)
  | .unpacked e1 d1, .unpacked e2 d2 =>
    match d1, d2 with
    | .assoc _, _ | _, .assoc _ => lhs.equiv rhs
    | .range r1, .range r2 => r1.width == r2.width && e1.equiv e2
    | _, _ => e1.equiv e2
  | _, _ => if lhs.isNumeric then rhs.isNumeric else lhs.equiv rhs

def checkAssign (lhs rhs : Ty) : TC Unit := do
  unless assignCompatibleIn (← get) lhs rhs do
    error s!"a value of type '{rhs}' cannot be assigned to type '{lhs}' (6.22.3)"

/-- `checkAssign` for a typed right-hand side; a streaming concatenation
is checked against its target when it is typed (11.4.14). -/
def checkAssignE (lhs : Ty) (rhs : Expr Ty) : TC Unit := do
  match rhs with
  | .stream .. => pure ()
  | _ => checkAssign lhs rhs.ann

/-- Formal argument types of the subroutines visible in the environment;
scopes `class C`, `interface I`, `scope id` select methods (see
`Ty.memberScope`). -/
def formalsOf (env : Env) : Formals := fun s n =>
  let sym := match s with
    | some k =>
      if k.startsWith "class " then classMember? env (k.drop 6).toString n
      else if k.startsWith "interface " then
        (env.units.get? (k.drop 10).toString).bind fun u => u.scope.bind (·.get? n)
      else if k.startsWith "scope unit:" then
        (env.units.get? (k.drop 11).toString).bind fun u => u.scope.bind (·.get? n)
      else if k.startsWith "scope " then
        (env.blockScopes.get? (k.drop 6).toString).bind (·.get? n)
      else lookupIn env s n
    | none => lookupIn env s n
  match sym with
  | some (.subr _ _ fs _ _) => fs
  | _ => []

def formals : TC Formals := return formalsOf (← get)

/-! ### The type log of `svtype --show-types` -/

/-- The kind of an expression node in the type log. -/
def logKind : Expr α → String
  | .lit .. => "lit" | .ident .. => "name" | .select .. => "select"
  | .range .. | .indexed .. => "range" | .member .. => "member"
  | .unary .. => "unary" | .binary .. => "binary" | .cond .. => "cond"
  | .inside .. => "inside" | .concat .. => "concat" | .repl .. => "repl"
  | .call .. | .sysCall .. | .methodCall .. | .withCall .. => "call"
  | .castSimple .. | .castPrimary .. | .castSign .. | .castConst .. => "cast"
  | .pattern .. => "pattern" | .stream .. => "stream" | .incDec .. => "incdec"
  | .assign .. => "assign" | .tagged .. => "tagged" | .uconcat .. => "concat"
  | _ => "other"

/-- A type in the type log: `width signedness states` for an integral
type (`u`/`s`, `2`/`4`), then the type. -/
def logTy (t : Ty) : String :=
  let i := if t.isIntegral then s!"{t.width} {if t.signed then "s" else "u"} {if t.fs then 4 else 2}"
    else "- - -"
  s!"{i} {t}"

/-- The position where the source text of `e` starts: that of its first
operand for the infix and postfix forms. -/
def logAnchor : Nat → Expr Pos → Pos
  | 0, e => e.ann
  | fuel + 1, e =>
    match e with
    | .binary _ _ l _ | .select _ l _ | .range _ l _ _ | .indexed _ l _ _ _ | .member _ l _
    | .cond _ l _ _ | .inside _ l _ | .methodCall _ l _ _ | .withCall _ l _ _ _
    | .matchPat _ l _ => logAnchor fuel l
    | .incDec p _ x => let q := logAnchor fuel x; if q.line < p.line || (q.line == p.line && q.col < p.col) then q else p
    | e => e.ann

/-- The log lines of the annotated expression `r` elaborated from `src`:
one per node, as far as the two trees have the same shape, appended to
`acc`.  `outer`: the number of enclosing nodes of each kind and anchor,
for the nesting depth of nodes with the same kind and anchor (a
persistent map, as siblings share it). -/
def logLines (mode : String) : Nat → Std.TreeMap String Nat compare → Expr Pos → Expr Ann →
    Array String → Array String
  | 0, _, _, _, acc => acc
  | fuel + 1, outer, src, r, acc =>
    let k := logKind r
    let p := logAnchor 64 src
    let key := s!"{k} {p.file}:{p.line}:{p.col}"
    let depth := outer.getD key 0
    let acc := acc.push s!"T\t{p.file}:{p.line}:{p.col}\t{k}\t{depth}\t{mode}\t{logTy r.ann.self}\t{logTy r.ann.final}"
    let cs := src.children
    let rs := r.children
    if logKind src == k && cs.length == rs.length then
      let outer := outer.insert key (depth + 1)
      (cs.zip rs).foldl (fun acc (c, x) => logLines mode fuel outer c x acc) acc
    else acc

/-- Record the types of `r`, elaborated from `src`, in the type log. -/
def noteTypes (src : Expr Pos) (r : Expr Ann) : TC Unit := do
  let env ← get
  if env.typeLog.isSome then
    let mode := if env.select || env.unroll then "E" else "D"
    let ls := logLines mode 10000 {} src r #[]
    modify fun e => { e with typeLog := e.typeLog.map fun log => ls.foldl (fun l x => x :: l) log }

/-- Record the value of the parameter `name` declared at `p`. -/
def noteParam (p : Pos) (name : String) (t : Ty) (v : Option Sim.Val) : TC Unit := do
  let env ← get
  if env.typeLog.isSome then
    let mode := if env.select || env.unroll then "E" else "D"
    let vs := match v with
      | some (.bv b) =>
        let bits := String.ofList ((List.range b.w).reverse.map fun i =>
          match (b.a >>> i) % 2, (b.b >>> i) % 2 with
          | 0, 0 => '0' | _, 0 => '1' | 0, _ => 'z' | _, _ => 'x')
        s!"{b.w}'b{bits}"
      | some (.real f) => s!"real {f}"
      | some (.str s) => s!"str {s.quote}"
      | some _ => "other"
      | none => "none"
    let l := s!"P\t{p.file}:{p.line}:{p.col}\t{name}\t{mode}\t{logTy t}\t{vs}"
    modify fun e => { e with typeLog := e.typeLog.map (l :: ·) }

end TC

/-- Elaborate the specialization of the interface `md` with the
parameter values `vals` (23.10) for a virtual interface type (25.9), in
the environment `env`: the unit information of the specialization (port
signatures and scope), if it could be elaborated, and the environment
afterwards.  Elaborated by the specializer `env.intfSpec`. -/
def intfSpecialize (md : Module Pos) (vals : List (String × ParamVal)) (env : Env) :
    Except String (Option UnitInfo × Env) := do
  let (info, core) ← env.intfSpec md vals env.toCore
  return (info, Env.ofCore core env.intfSpec)

end SV
