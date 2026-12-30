/-
  Partial synthesis: from the elaborated design hierarchy of `svsim`
  (`simulation/Elaborate.lean`: one annotated `Module Ann` per instance,
  generate constructs expanded, parameters with the values of the
  instance) to the word-level RTL netlist of `Rtl.lean`.

  * Expressions are lowered at the types computed by the elaborator: each
    node is built at its self-determined type and converted to its final
    type (11.8.2) with an explicit extension or truncation, using the
    signedness of the final type, as `svsim` evaluates them.
  * Procedures are executed symbolically.  The state maps each variable
    written so far to its current value (a node) and to the bits written
    (a node: a mask, 1 for the bits that were assigned on the path); `if`
    and `case` merge the states of the branches with `mux` nodes;
    `break`, `continue` and `return` clear the condition `alive` under
    which assignments take effect; loops are unrolled while their
    condition is a constant; functions and tasks are inlined.
  * `always_ff` and `always @(posedge ...)` give registers, recognising
    asynchronous resets and sets by the usual template (an `if` on the
    asynchronous signals before the synchronous part); `always_comb` and
    `always @*` give combinational logic, and latches for the variables
    that are not assigned on all paths; `always_latch` gives latches.
  * Unpacked arrays and structures are flattened into one signal per
    element (`m[3]`, `s.f`); a read with a variable index is an `amux`
    node, a write a conditional write of every element.
  * Instances are flattened with hierarchical names.

  What is not synthesized is reported (`Diag`) and skipped.  See
  `synthesis/README.md`.
-/
import synthesis.Netlist
import simulation.Elaborate
import simulation.Exec

namespace SV.Synth

open SV SV.Rtl

/-! ## Variables, constants and scopes -/

/-- A value or variable of an unpacked type, flattened: integral leaves,
fixed-size unpacked arrays (elements from the left bound) and unpacked
structures. -/
inductive Agg (α : Type) where
  | leaf (x : α)
  | arr (r : Rng) (es : Array (Agg α))
  | strct (names : List String) (fs : Array (Agg α))
  deriving Inhabited

/-- A variable of the design or a temporary of a procedure (a local
variable of a subroutine or a block): an integral leaf. -/
structure VarInfo where
  name   : String
  width  : Nat
  signed : Bool
  /-- the signal of a variable of the design -/
  sig    : Option Nat
  /-- a variable of a block of a procedure with a static lifetime: its
  value is not kept between activations -/
  staticLocal : Bool := false
  /-- a static variable of a subroutine: its index in `SynSt.slots` -/
  slot : Option Nat := none
  deriving Inhabited

/-- A static variable of a subroutine (13.3.1, 13.4.2, 6.21): a formal,
the result variable (13.4.1) or a static local of a static subroutine,
or a local declared `static` in an automatic one.  There is one per
subroutine and instance of the scope that declares it, allocated when
the subroutine is declared (`Design.staticSub`).  A static variable
that a call may read before the call writes it (`stateful`, decided from
the body of the subroutine before synthesis, `Design.slotReads`) keeps
its value between calls, procedures and time steps: its leaves are
signals named `<path><subroutine>.<var>`, written by the procedures like
the variables of the scope (`slotSignals`: when the subroutine is
declared if the variable has an initializer, else when a procedure first
uses it).  The others are temporaries shared by the calls (no call reads
their values from before). -/
structure Slot where
  /-- the name of its signals -/
  name : String
  sub  : String
  var  : String
  ty   : Ty
  /-- the scope of the subroutine -/
  sid  : Nat
  /-- the initializer, executed once at time 0 (6.21) -/
  init : Option (Expr Ann)
  /-- the leaves; `none` if the type is not synthesized -/
  ag   : Option (Agg Nat)
  /-- the instance and the position of the declaration (for the
  diagnostics about its signals) -/
  inst : String
  pos  : Pos
  deriving Inhabited

/-- The static formals and the result variable of a static subroutine
(indices into `SynSt.slots`). -/
structure SubSlots where
  ports  : Std.HashMap String Nat := {}
  result : Option Nat := none
  deriving Inhabited

/-- Named entities. -/
inductive Ent where
  | var (a : Agg Nat) (ty : Ty)
  /-- a parameter or genvar: constant nodes, and the initializer (for case
  labels with x and z bits) -/
  | const (a : Agg Nat) (ty : Ty) (src : Option (Expr Ann))
  | func (f : Subroutine Ann) (sid : Nat)
  | scope (sid : Nat)
  /-- a declaration that is not synthesized, with the reason -/
  | bad (why : String)
  deriving Inhabited

structure ScopeInfo where
  /-- the prefix of the names of the signals declared in the scope -/
  path   : String
  names  : Std.HashMap String Ent := {}
  parent : Option Nat := none
  /-- for the scope of an instance: the name of its module or interface,
  its instance name, and the scope in which it is instantiated (for
  upward name references, 23.8) -/
  unit : Option (String × String) := none
  instParent : Option Nat := none
  deriving Inhabited

/-- The value and the written bits of a variable in a procedure. -/
structure Entry where
  val : Nat
  dfn : Nat
  deriving Inhabited

/-- The state of the symbolic execution of a procedure. -/
structure PSt where
  /-- values after blocking assignments -/
  env     : Std.HashMap Nat Entry := {}
  /-- pending nonblocking assignments -/
  nba     : Std.HashMap Nat Entry := {}
  /-- bits that may be written, per variable (a static over-approximation) -/
  touched : Std.HashMap Nat Nat := {}
  /-- 1: written with a blocking assignment, 2: with a nonblocking one -/
  kinds   : Std.HashMap Nat Nat := {}
  /-- variables whose value from before the procedure is read -/
  oldReads : Std.HashSet Nat := {}
  /-- the condition under which the statements take effect -/
  alive   : Nat := 0
  /-- the paths that left the innermost loop with `break` -/
  brk     : Nat := 0
  /-- the paths that left the current subroutine with `return` -/
  ret     : Nat := 0
  deriving Inhabited

/-- A driver of a range of a signal, before the drivers of all procedures
and assignments are merged. -/
structure PDrv where
  sig   : Nat
  lo    : Nat
  width : Nat
  kind  : Rtl.DriverKind
  /-- the procedure or assignment that drives it -/
  src   : Nat
  /-- the procedure only uses the variable as a temporary (it writes it
  before it reads it) -/
  temp  : Bool := false
  what  : String
  deriving Inhabited

/-- Work that gives initial values: an `initial` procedure without timing
controls, or the initializer of a variable declaration (6.8). -/
inductive InitWork where
  | proc (s : Stmt Ann)
  | decl (ag : Agg Nat) (init : Expr Ann)
  deriving Inhabited

/-- Initial-value work deferred to after the design is built, with the
context it is synthesized in. -/
structure InitJob where
  work : InitWork
  sid  : Nat
  inst : String
  pos  : Pos
  what : String

/-- Options of the synthesis for model checking (the EBMC bridge,
`bridge/README.md`): the assertions are synthesized (`Assertions.lean`),
and x and z bits of constants and undriven bits are free signals
(nondeterministic) instead of 0. -/
structure McOpts where
  asserts : Bool := false
  nondet  : Bool := false
  deriving Inhabited

/-- The source of an assertion recorded during the synthesis. -/
inductive PropSrc where
  /-- an immediate assertion (16.3, 16.4): its condition and the 1-bit
  node of it, lowered where the statement is executed -/
  | imm (c : Expr Ann) (cond : Nat)
  /-- a concurrent assertion (16.14), lowered after the synthesis of the
  items in the recorded context: the values of the temporaries of the
  procedure (loop variables) and its local scopes -/
  | conc (c : ConcAssert Ann) (env : Std.HashMap Nat Entry)
      (frames : List (Std.HashMap String Ent))
  /-- a construct that is not supported (the reason) -/
  | bad (why : String)
  deriving Inhabited

/-- An assertion, assumption or cover statement found during the
synthesis. -/
structure PropRec where
  /-- the name relative to the top-level module, as by the Verilog front
  end of EBMC: `[scopes.]label` or `[scopes.]assert.N` -/
  name    : String
  kind    : AssertKind
  pos     : Pos
  inst    : String
  scope   : Nat
  /-- in an `initial` procedure: checked in the initial state only -/
  initial : Bool
  /-- a module item (not procedural) -/
  moduleLevel : Bool
  /-- the 1-bit enabling condition (the path to the statement) -/
  guard   : Nat
  /-- the names of the named blocks around it, innermost first -/
  blocks  : List String
  /-- the description: the property in source form -/
  desc    : String
  src     : PropSrc
  deriving Inhabited

/-- A property for the model checker: the name relative to the top-level
module, the kind (`assert`, `assume` or `cover`), whether it holds in
the initial state only, the description, and the property as JSON
(`Assertions.lean`). -/
structure PropOut where
  name    : String
  kind    : String
  initial : Bool
  desc    : String
  json    : String
  pos     : Pos
  deriving Inhabited

structure SynSt where
  net      : Net := {}
  vars     : Array VarInfo := #[]
  scopes   : Array ScopeInfo := #[]
  /-- the local scopes of blocks and subroutines, innermost first -/
  frames   : List (Std.HashMap String Ent) := []
  cur      : Nat := 0
  unitScope : Nat := 0
  packages : List (String × Nat) := []
  p        : PSt := {}
  /-- in a procedure (side effects allowed) -/
  inProc   : Bool := false
  /-- the result variable of the function being inlined -/
  retVar   : Option (Agg Nat × Ty) := none
  callDepth : Nat := 0
  /-- the remaining loop iterations of the current procedure -/
  iterBudget : Nat := 0
  diags    : Array Diag := #[]
  seen     : Std.HashSet String := {}
  /-- the instance and the construct being synthesized, for diagnostics -/
  inst     : String := ""
  /-- per signal: the instance and position of its declaration -/
  origin   : Array (String × Pos) := #[]
  what     : String := ""
  pos      : Pos := {}
  pdrvs    : Array PDrv := #[]
  /-- initial values: signal ↦ (value, mask of the initialized bits) -/
  inits    : Std.HashMap Nat (Nat × Nat) := {}
  srcCount : Nat := 0
  /-- signal names in use -/
  names    : Std.HashSet String := {}
  /-- initial values that are not constants, and all initial-value work
  after the first of them (in order), evaluated at time 0 once the
  drivers of the design are known -/
  initJobs : Array InitJob := #[]
  /-- reads of the signals of the design give their values at time 0
  (`time0Value`) -/
  initMode : Bool := false
  /-- in `initMode`: the drivers (indices into `pdrvs`) of each signal -/
  drvIndex : Std.HashMap Nat (Array Nat) := {}

  /-- the classes of the covergroups declared so far, and of their
  coverpoints and crosses (Clause 19): covergroups are not synthesized,
  and the statements that construct or sample them are ignored -/
  covers   : Std.HashSet String := {}
  /-- the covergroups (keys as in `covers`) whose declaration has a part
  with a possible side effect, described: a construction of one is an
  error, as synthesis skips its sampling (19.3, 19.5) -/
  coverFx  : Std.HashMap String String := {}

  /-- the options for model checking -/
  mc       : McOpts := {}
  /-- the name of the top-level module -/
  topName  : String := ""
  /-- the properties of the assertions (after the synthesis) -/
  propOuts : Array PropOut := #[]
  /-- the assertions found so far, in the order of the source -/
  props    : Array PropRec := #[]
  /-- the number of each unlabeled assertion (by instance and position),
  and the number of unlabeled assertions of each instance -/
  propNums : Std.HashMap String Nat := {}
  propCounts : Std.HashMap String Nat := {}
  /-- the names of the named blocks around the statement, innermost
  first -/
  blocks   : List String := []
  /-- the label of the immediate assertion that is executed next -/
  propLabel : Option String := none
  /-- an enabling condition of assertions besides `p.alive` (the branch
  of an asynchronous control) -/
  propGuard : Option Nat := none
  /-- the conditions of the branches around the statement (with their
  polarity), innermost first: they enable the immediate assertions -/
  propPath : List (Nat × Bool) := []
  /-- in an `initial` procedure -/
  propInitial : Bool := false
  /-- in the condition of an assertion: the sampled value functions are
  synthesized (16.9.3) -/
  inAssert : Bool := false
  /-- the clock of the assertion (the clock of the registers of `$past`) -/
  propClock : Option Nat := none
  /-- the registers of `$past`: (node, ticks) ↦ node of the register -/
  pasts    : Std.HashMap (Nat × Nat) Nat := {}
  /-- free signals: not driven, nondeterministic in every state -/
  free     : Array Nat := #[]
  /-- auxiliary signals (not shown in traces) -/
  hidden   : Array Nat := #[]
  freeCount : Nat := 0
  /-- a context whose values must be constants (parameters): x and z bits
  are 0 -/
  noFree   : Bool := false
  /-- the static variables of subroutines -/
  slots    : Array Slot := #[]
  /-- the static variables of each static subroutine, by the scope that
  declares it and its name -/
  subSlots : Std.HashMap (Nat × String) SubSlots := {}
  /-- the static variables that keep their values (signals): those that
  a call may read before it writes them (`Design.slotReads`) -/
  stateful : Std.HashSet Nat := {}
  /-- the default lifetime of the subroutines of the current unit is
  automatic (`module automatic`, 13.3.1, 13.4.2) -/
  dfltAuto : Bool := false
  /-- in a procedure whose writes drive the variables (an `always` or
  `initial` procedure, an initializer); not in a continuous assignment,
  a port connection or an assertion -/
  procCtx  : Bool := false
  /-- a constant expression (a parameter value, 13.4.3): subroutines get
  fresh variables, initialized as at the start -/
  constEval : Bool := false
  /-- the static variables of subroutines whose reads before they are
  written are reported in the current context (`slotOldRead`) -/
  slotErrs : Std.HashSet Nat := {}
  /-- the static variables of subroutines whose values from before are
  read in a procedure (`readLeaf`) -/
  slotOldUse : Std.HashSet Nat := {}
  /-- the writes of static variables of subroutines that keep their values
  in calls outside of procedures, with the instance and the position:
  reported if a procedure reads the value from before
  (`Design.slotWriteErrs`) -/
  slotOutWrites : Array (Nat × String × Pos) := #[]
  /-- in a call of the static task of this name (`Lower.callSub`): its
  delays are not synthesized (13.3.2) -/
  staticTask : Option String := none
  deriving Inhabited

abbrev SM := StateT SynSt (Except String)

/-- Update the procedure state.  The state is taken out of `SynSt` first,
so that its maps are not shared and are updated in place. -/
@[inline] def modifyP (f : PSt → PSt) : SM Unit :=
  modify fun s =>
    let p := s.p
    let s := { s with p := {} }
    { s with p := f p }

/-- The nesting budget of the synthesis functions. -/
def synFuel : Nat := 100000

/-- The loop iterations allowed in one procedure (all loops). -/
def maxIterations : Nat := 1 <<< 18

/-- The number of elements of an unpacked variable that are flattened. -/
def maxElements : Nat := 4096

/-- The width of the widest integral variable that is synthesized (bits). -/
def maxWidth : Nat := 1 <<< 20

/-- The nesting depth of inlined subroutine calls. -/
def maxCallDepth : Nat := 64

def outOfFuel : SM α := throw "internal limit: synthesis recursion nested too deeply"

/-! ## Diagnostics -/

-- The state is updated with `modify`/`modifyGet` (not `get` and `set`),
-- so that its arrays and maps are not shared and are updated in place.

def report (err : Bool) (msg : String) : SM Unit := do
  let (inst, pos) := ((← get).inst, (← get).pos)
  let key := s!"{err}|{inst}|{msg}"
  if (← get).seen.contains key then return
  modify fun s => { s with seen := s.seen.insert key,
                           diags := s.diags.push { err, pos, ctx := inst, msg } }

/-- A construct that is not synthesized. -/
def serr (msg : String) : SM Unit := report true msg
/-- A construct synthesized with the usual synthesis interpretation, or
ignored as by synthesis tools. -/
def swarn (msg : String) : SM Unit := report false msg

/-! ### Covergroups (Clause 19)

Covergroups are simulation constructs: they are ignored, with a warning,
as are the statements that construct, sample or configure their
instances. -/

/-- Record the classes of a covergroup declaration. -/
def noteCover (cg : Covergroup Ann) : SM Unit := do
  let .cls k := cg.ann.self | pure ()
  let ks := k :: cg.items.filterMap fun
    | .point cp => some (k ++ "::" ++ cp.name)
    | .cross x => some (k ++ "::" ++ x.name)
    | .option _ => none
  modify fun s => { s with covers := ks.foldl (·.insert ·) s.covers }

/-- The covergroups embedded in a class (19.4) and in its nested
classes. -/
def classCovers (c : ClassDecl Ann) : List (Covergroup Ann) :=
  (sized c.items).flatMap fun
    | ⟨.covergroup cg, _⟩ => [cg]
    | ⟨.cls c', _⟩ => classCovers c'
    | _ => []
termination_by sizeOf c
decreasing_by all_goals (cases c; simp_all; omega)

def noteClassCovers (c : ClassDecl Ann) : SM Unit := do
  for cg in classCovers c do noteCover cg

/-- Is `t` the type of a handle of a covergroup (or of one of its
coverpoints or crosses)? -/
def isCoverTy (t : Ty) : SM Bool := do
  match t with
  | .cls k => return (← get).covers.contains k
  | _ => return false

/-- Is `e` a covergroup instance, or one of its members
(`g.option.at_least`, `cg::type_option.weight`)? -/
def coverRooted (e : Expr Ann) : SM Bool := do
  if ← isCoverTy e.ann.self then return true
  match e with
  | .member _ b _ => coverRooted b
  | .ident _ (some sc) _ => return (← get).covers.contains sc
  | _ => return false

/-- The system functions whose calls have no side effects (20): they
read their arguments, the time or the coverage. -/
def pureSysFuns : List String :=
  ["$bits", "$clog2", "$signed", "$unsigned", "$countones", "$countbits", "$onehot", "$onehot0",
   "$isunknown", "$size", "$left", "$right", "$low", "$high", "$increment", "$dimensions",
   "$unpacked_dimensions", "$itor", "$rtoi", "$bitstoreal", "$realtobits", "$bitstoshortreal",
   "$shortrealtobits", "$typename", "$time", "$stime", "$realtime", "$get_coverage",
   "$ln", "$log10", "$exp", "$sqrt", "$pow", "$floor", "$ceil", "$sin", "$cos", "$tan",
   "$asin", "$acos", "$atan", "$atan2", "$hypot", "$sinh", "$cosh", "$tanh", "$asinh",
   "$acosh", "$atanh", "$sampled", "$past", "$rose", "$fell", "$stable", "$changed",
   "$past_gclk", "$rose_gclk", "$fell_gclk", "$stable_gclk", "$changed_gclk",
   "$sformatf", "$psprintf"]

/-- The system tasks that only print: synthesis ignores them (21.2), so a
skipped call of one, or a call in a function whose call is skipped, loses
nothing. -/
def printSysTasks : List String :=
  ["$display", "$displayb", "$displayh", "$displayo", "$write", "$writeb", "$writeh",
   "$writeo", "$info", "$warning", "$error"]

/-- The operands of the lvalue `e` other than the variable (indices of
selects): what an assignment to `e` evaluates besides the value. -/
def lvalueOperands : Expr Ann → List (Expr Ann)
  | .select _ b i => i :: lvalueOperands b
  | .range _ b m l => m :: l :: lvalueOperands b
  | .indexed _ b s _ w => s :: w :: lvalueOperands b
  | .member _ b _ => lvalueOperands b
  | .concat _ es => es.attach.flatMap fun ⟨x, _⟩ => lvalueOperands x
  | .ident .. => []
  | e => [e]

/-- The parts of the value `e` assigned to a covergroup handle or option
that are evaluated: the arguments of `new` (the construction itself is
skipped, 19.3), or `e`. -/
def coverValueParts : Expr Ann → List (Expr Ann)
  | .newObj _ _ args => args
  | e => [e]

def withWhat (w : String) (m : SM α) : SM α := do
  let old := (← get).what
  modify fun s => { s with what := w }
  try
    let r ← m
    modify fun s => { s with what := old }
    return r
  catch e =>
    modify fun s => { s with what := old }
    throw e

/-! ## Nodes -/

def mk (op : Op) (w : Nat) : SM Nat := do
  if w == 0 then throw s!"internal error: a node of width 0 ({repr op})"
  if let .concat ps := op then
    let net := (← get).net
    let tot := ps.foldl (fun t x => t + net.width x) 0
    if tot != w then
      throw s!"internal error: concat of width {tot} as {w} ({(← get).what})"
  if let .extract a lo := op then
    if lo + w > (← get).net.width a then
      throw s!"internal error: extract of bits [{lo}, {lo + w}) of a node of width {(← get).net.width a} ({(← get).what})"
  modifyGet fun s =>
    let net := s.net
    let s := { s with net := {} }
    let (n, i) := net.node simpFuel op w
    (i, { s with net := n })

def cnst (v w : Nat) : SM Nat := mk (.const (v % 2 ^ w)) w

def wOf (i : Nat) : SM Nat := return (← get).net.width i

def constOf? (i : Nat) : SM (Option Nat) := return (← get).net.const? i

def opOf? (i : Nat) : SM (Option Op) := return (← get).net.op? i

/-- The limits of `constByCases?`: the bits of the signals that the node
depends on, and the number of node evaluations. -/
def maxCaseBits : Nat := 12
def maxCaseWork : Nat := 2 ^ 20

/-- The value of node `i` if it is the same for all values of the signals
it depends on (checked by enumeration, for nodes that depend on few
bits): for example the "assigned" condition of a `case` statement whose
items cover all values. -/
def Net.constByCases? (net : Net) (i : Nat) : Option Nat := Id.run do
  if let some v := net.const? i then return some v
  -- the cone of `i` (arguments have smaller indices than their users)
  let mut inCone : Std.HashMap Nat Unit := {}
  let mut cone : Array Nat := #[]
  let mut sigs : Array (Nat × Nat) := #[]
  let mut stack : List Nat := [i]
  for _ in [0:maxCaseWork] do
    match stack with
    | [] => break
    | j :: rest =>
      stack := rest
      if inCone.contains j then continue
      inCone := inCone.insert j ()
      cone := cone.push j
      if cone.size * 2 ^ maxCaseBits > maxCaseWork then return none
      match net.nodes[j]? with
      | some { op := .sig s, width } => sigs := sigs.push (s, width)
      | some nd => stack := nd.op.args ++ stack
      | none => return none
  unless stack.isEmpty do return none
  let total := sigs.foldl (· + ·.2) 0
  if total > maxCaseBits then return none
  let order := cone.qsort (· < ·)
  let wd := Rtl.widthIn net.nodes
  let mut result : Option Nat := none
  for a in [0:2 ^ total] do
    -- the values of the signals: consecutive fields of `a`
    let mut sv : Std.HashMap Nat Nat := {}
    let mut off := 0
    for (s, w) in sigs do
      sv := sv.insert s ((a >>> off) % 2 ^ w)
      off := off + w
    let mut vals : Std.HashMap Nat Nat := {}
    for j in order do
      let nd := net.nodes[j]!
      let v := Rtl.evalOp nd.width nd.op (fun k => vals.getD k 0) wd (fun k => sv.getD k 0)
      vals := vals.insert j v
    let v := vals.getD i 0
    match result with
    | none => result := some v
    | some r => if r != v then return none
  return result

def constByCases? (i : Nat) : SM (Option Nat) := return (← get).net.constByCases? i

/-- Is the Boolean connective `op` (of width `w`) evaluated by
`constByAtoms?` (and not an atom)? -/
def isConnective (op : Op) (w : Nat) : Bool :=
  match op with
  | .const _ | .not _ | .bin .and .. | .bin .or .. | .bin .xor .. | .mux .. | .repl ..
  | .concat _ => true
  | .extract .. => w > 1
  | _ => false

/-- The value of node `i` if it is the same for all values of its atoms:
the 1-bit nodes in its cone below the Boolean connectives
(`isConnective`), taken as independent bits (an over-approximation, so
that a constant found is the value).  For the masks of the bits written
on the paths of a procedure, which are such connectives of the
conditions of the branches (`readLeaf`).  `none` if the cone has other
nodes or more than `maxCaseBits` atoms. -/
def Net.constByAtoms? (net : Net) (i : Nat) : Option Nat := Id.run do
  if let some v := net.const? i then return some v
  let mut inCone : Std.HashSet Nat := {}
  let mut cone : Array Nat := #[]
  let mut atoms : Array Nat := #[]
  let mut stack : List Nat := [i]
  for _ in [0:maxCaseWork] do
    match stack with
    | [] => break
    | j :: rest =>
      stack := rest
      if inCone.contains j then continue
      inCone := inCone.insert j
      let some nd := net.nodes[j]? | return none
      if isConnective nd.op nd.width then
        cone := cone.push j
        stack := nd.op.args ++ stack
      else if nd.width == 1 then atoms := atoms.push j
      else return none
      if cone.size * 2 ^ maxCaseBits > maxCaseWork || atoms.size > maxCaseBits then return none
  unless stack.isEmpty do return none
  let order := cone.qsort (· < ·)
  let wd := Rtl.widthIn net.nodes
  let mut result : Option Nat := none
  for a in [0:2 ^ atoms.size] do
    let mut vals : Std.HashMap Nat Nat := {}
    let mut k := 0
    for j in atoms do
      vals := vals.insert j ((a >>> k) % 2)
      k := k + 1
    for j in order do
      let nd := net.nodes[j]!
      vals := vals.insert j (Rtl.evalOp nd.width nd.op (fun x => vals.getD x 0) wd (fun _ => 0))
    let v := vals.getD i 0
    match result with
    | none => result := some v
    | some r => if r != v then return none
  return result

def zero (w : Nat) : SM Nat := cnst 0 (max w 1)
def one1 : SM Nat := cnst 1 1
def zero1 : SM Nat := cnst 0 1

def notN (a : Nat) : SM Nat := do mk (.not a) (← wOf a)
def andN (a b : Nat) : SM Nat := do mk (.bin .and a b) (← wOf a)
def orN (a b : Nat) : SM Nat := do mk (.bin .or a b) (← wOf a)
def muxN (c a b : Nat) : SM Nat := do mk (.mux c a b) (← wOf a)

/-- Truncate or extend to width `w`. -/
def resize (n w : Nat) (signed : Bool) : SM Nat := do
  let wn ← wOf n
  if w == wn then return n
  if w == 0 then throw "internal error: resize to width 0"
  if w < wn then mk (.extract n 0) w
  else mk (if signed then .sext n else .zext n) w

/-- The truth value (1 bit) of a vector: any bit set (12.4). -/
def truth (n : Nat) : SM Nat := do
  if (← wOf n) == 1 then return n
  mk (.redOr n) 1

def isConst1 (n : Nat) : SM Bool := return (← constOf? n) == some 1
def isConst0 (n : Nat) : SM Bool := return (← constOf? n) == some 0

/-- Bits `[off, off+w)` of `n`; bits outside of `n` are 0. -/
def extractPad (n : Nat) (off : Int) (w : Nat) : SM Nat := do
  let wn ← wOf n
  if w == 0 then throw "internal error: extraction of width 0"
  if off ≥ 0 && off.toNat + w ≤ wn then return ← mk (.extract n off.toNat) w
  -- the bits from the least significant one; each step takes at least
  -- one bit
  let mut parts : List Nat := []
  let mut k : Nat := 0
  for _ in [0:w + 1] do
    if k < w then
      let i := off + k
      if i < 0 || i ≥ wn then
        -- a run of bits outside of `n`
        let len := if i < 0 then min (w - k) (-i).toNat else w - k
        parts := (← zero len) :: parts
        k := k + len
      else
        let len := min (w - k) (wn - i.toNat)
        parts := (← mk (.extract n i.toNat) len) :: parts
        k := k + len
  mk (.concat parts) w

/-! ## Aggregates -/

def Agg.leaves (fuel : Nat) : Agg α → List α
  | .leaf x => [x]
  | .arr _ es | .strct _ es => match fuel with
    | 0 => []
    | fuel + 1 => es.toList.flatMap (Agg.leaves fuel)

def Agg.mapM [Inhabited β] (fuel : Nat) (f : α → SM β) : Agg α → SM (Agg β)
  | .leaf x => return .leaf (← f x)
  | .arr r es => match fuel with
    | 0 => outOfFuel
    | fuel + 1 => return .arr r (← es.mapM (Agg.mapM fuel f))
  | .strct ns fs => match fuel with
    | 0 => outOfFuel
    | fuel + 1 => return .strct ns (← fs.mapM (Agg.mapM fuel f))

/-- Combine two aggregates of the same shape leaf by leaf. -/
def Agg.zipM [Inhabited γ] (fuel : Nat) (f : α → β → SM γ) : Agg α → Agg β → SM (Option (Agg γ))
  | .leaf x, .leaf y => return some (.leaf (← f x y))
  | .arr r xs, .arr _ ys => match fuel with
    | 0 => outOfFuel
    | fuel + 1 => do
      if xs.size != ys.size then return none
      let mut out := #[]
      for (x, y) in xs.zip ys do
        match ← Agg.zipM fuel f x y with
        | some z => out := out.push z
        | none => return none
      return some (.arr r out)
  | .strct ns xs, .strct _ ys => match fuel with
    | 0 => outOfFuel
    | fuel + 1 => do
      if xs.size != ys.size then return none
      let mut out := #[]
      for (x, y) in xs.zip ys do
        match ← Agg.zipM fuel f x y with
        | some z => out := out.push z
        | none => return none
      return some (.strct ns out)
  | _, _ => return none

def aggFuel : Nat := 64

/-- Replace the leaves of `x` by the elements of `xs`, in order. -/
def Agg.fill (fuel : Nat) (x : Agg α) (xs : List β) [Inhabited β] : Agg β × List β :=
  match x with
  | .leaf _ => match xs with
    | y :: ys => (.leaf y, ys)
    | [] => (.leaf default, [])
  | .arr r es => match fuel with
    | 0 => (.leaf default, xs)
    | fuel + 1 =>
      let (out, rest) := es.foldl (fun (acc, xs) e =>
        let (y, xs) := Agg.fill fuel e xs
        (acc.push y, xs)) (#[], xs)
      (.arr r out, rest)
  | .strct ns es => match fuel with
    | 0 => (.leaf default, xs)
    | fuel + 1 =>
      let (out, rest) := es.foldl (fun (acc, xs) e =>
        let (y, xs) := Agg.fill fuel e xs
        (acc.push y, xs)) (#[], xs)
      (.strct ns out, rest)

/-! ## Scopes and names -/

def curScope : SM ScopeInfo := do
  let s ← get
  return s.scopes[s.cur]!

def newScope (path : String) (parent : Option Nat) : SM Nat := do
  modifyGet fun s => (s.scopes.size, { s with scopes := s.scopes.push { path, parent } })

def declareIn (sid : Nat) (n : String) (e : Ent) : SM Unit :=
  modify fun s =>
    let scopes := s.scopes
    let s := { s with scopes := #[] }
    { s with scopes := scopes.modify sid fun sc => { sc with names := sc.names.insert n e } }

def declare (n : String) (e : Ent) : SM Unit := do
  if (← get).frames.isEmpty then declareIn (← get).cur n e
  else
    modify fun s =>
      let frames := s.frames
      let s := { s with frames := [] }
      match frames with
      | f :: fs => { s with frames := f.insert n e :: fs }
      | [] => s

def lookupChain (scopes : Array ScopeInfo) (sid : Nat) (n : String) : Option Ent :=
  go (scopes.size + 1) sid
where
  go : Nat → Nat → Option Ent
  | 0, _ => none
  | k + 1, sid =>
    match scopes[sid]? with
    | none => none
    | some sc =>
      match sc.names.get? n with
      | some e => some e
      | none => match sc.parent with
        | some p => go k p
        | none => none

/-- The scope of an instance named by the first component `n` of a
hierarchical name, upwards from scope `sid` (23.8): an enclosing instance
of the module `n` or with the instance name `n`, or an instance `n` in an
enclosing instance. -/
def upward (scopes : Array ScopeInfo) (sid : Nat) (n : String) : Option Nat :=
  go (scopes.size + 1) sid
where
  go : Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, sid =>
    match scopes[sid]? with
    | none => none
    | some sc =>
      match sc.unit with
      | some (m, i) =>
        if m == n || i == n then some sid
        else match sc.names.get? n with
          | some (.scope c) => some c
          | _ => match sc.instParent with
            | some p => go k p
            | none => none
      | none => match sc.parent with
        | some p => go k p
        | none => none

/-- Resolve `[scope::]n` (23.9, 26.3). -/
def lookup (pkg : Option String) (n : String) : SM (Option Ent) := do
  let s ← get
  match pkg with
  | some "$unit" => return (s.scopes[s.unitScope]?.bind (·.names.get? n))
  | some p =>
    match s.packages.lookup p with
    | some sid => return s.scopes[sid]?.bind (·.names.get? n)
    | none => return none
  | none =>
    if let some e := s.frames.findSome? (·.get? n) then return some e
    if let some e := lookupChain s.scopes s.cur n then return some e
    if let some e := lookupChain s.scopes s.unitScope n then return some e
    -- names imported from packages (26.3)
    return s.packages.findSome? fun (_, sid) => s.scopes[sid]?.bind (·.names.get? n)

/-! ## Signals and variables -/

/-- A fresh signal name: the hierarchical name, made unique. -/
def uniqueName (n : String) : SM String := do
  if !(← get).names.contains n then
    modify fun s => { s with names := s.names.insert n }
    return n
  let mut k := 2
  for _ in [0:(← get).net.sigs.size + 2] do
    let m := s!"{n}#{k}"
    if !(← get).names.contains m then
      modify fun s => { s with names := s.names.insert m }
      return m
    k := k + 1
  return n

def newSignal (name : String) (w : Nat) (dir : PortDir := .none) : SM Nat := do
  let name ← uniqueName name
  modifyGet fun s =>
    let i := s.net.sigs.size
    let o := (s.inst, s.pos)
    let net := s.net
    let s := { s with net := {} }
    (i, { s with net := { net with sigs := net.sigs.push { name, width := w, dir } },
                 origin := s.origin.push o })

def newVar (vi : VarInfo) : SM Nat := do
  modifyGet fun s => (s.vars.size, { s with vars := s.vars.push vi })

/-- The name of element `p` (position from the left bound) of a range. -/
def elemName (r : Rng) (p : Nat) : String :=
  s!"[{(UDim.range r).indexAt p}]"

/-- Allocate a variable of type `ty`: a signal for each leaf (`sig`), or
temporaries.  `none` if the type is not synthesized. -/
def allocVar (fuel : Nat) (name : String) (ty : Ty) (sig : Bool) (dir : PortDir := .none)
    (staticLocal := false) (slot : Option Nat := none) : SM (Option (Agg Nat)) := do
  let fuel + 1 := fuel | outOfFuel
  match ty.intInfo? with
  | some i =>
    if i.width == 0 || i.width > maxWidth then return none
    let sid ← if sig then some <$> newSignal name i.width dir else pure none
    let v ← newVar { name, width := i.width, signed := i.signed, sig := sid, staticLocal, slot }
    return some (.leaf v)
  | none =>
    match ty with
    | .unpacked et (.range r) =>
      if r.width * (max 1 (leafCount et)) > maxElements then return none
      let mut es := #[]
      for p in [0:r.width] do
        match ← allocVar fuel (name ++ elemName r p) et sig dir staticLocal slot with
        | some a => es := es.push a
        | none => return none
      return some (.arr r es)
    | .struct _ _ false _ ms =>
      let mut fs := #[]
      for (f, ft) in ms.toList do
        match ← allocVar fuel (name ++ "." ++ f) ft sig dir staticLocal slot with
        | some a => fs := fs.push a
        | none => return none
      return some (.strct (ms.toList.map (·.1)) fs)
    | _ => return none
where
  leafCount (t : Ty) : Nat :=
    match t with
    | .unpacked e (.range r) => r.width * (match e with
      | .unpacked _ (.range r2) => r2.width
      | _ => 1)
    | _ => 1

def typeWhy (ty : Ty) : String :=
  match ty.intInfo? with
  | some i =>
    if i.width > maxWidth then s!"variables wider than {maxWidth} bits are not synthesized ({i.width} bits)"
    else s!"variables of type '{ty}' are not synthesized"
  | none =>
  match ty with
  | .real _ => "real variables are not synthesized"
  | .string => "string variables are not synthesized"
  | .unpacked et (.range r) =>
    if r.width * (max 1 (allocVar.leafCount et)) > maxElements then
      s!"the unpacked array has more than {maxElements} elements (memories are flattened into signals)"
    else typeWhy et
  | .unpacked _ _ => "dynamic arrays, queues and associative arrays are not synthesized (7.5, 7.8, 7.10)"
  | .cls _ => "class handles are not synthesized (8)"
  | .event => "events are not synthesized"
  | .chandle => "chandles are not synthesized"
  | .intf .. => "virtual interfaces are not synthesized (25.9)"
  | t => s!"variables of type '{t}' are not synthesized"

/-- Record the unpacked array `name` of type `ty` (signals) for the
output. -/
def addArrayInfo (name : String) (ty : Ty) : SM Unit := do
  if let .unpacked _ (.range r) := ty then
    let inner := match ty with
      | .unpacked (.unpacked _ (.range r2)) _ => r2.width
      | _ => 1
    let info : ArrayInfo := { name, elems := r.width * inner, width := leafWidth ty }
    modify fun s => { s with net := { s.net with arrays := s.net.arrays.push info } }
where
  leafWidth (t : Ty) : Nat :=
    match t with
    | .unpacked e _ => match e with
      | .unpacked e2 _ => e2.width
      | e => e.width
    | t => t.width

/-- Make the static variable `k` of a subroutine, which keeps its value
(`SynSt.stateful`), of signals: one for each leaf, named like it. -/
def slotSignals (k : Nat) : SM Unit := do
  let sl := (← get).slots[k]!
  let some ag := sl.ag | return
  let (inst0, pos0) := ((← get).inst, (← get).pos)
  modify fun s => { s with inst := sl.inst, pos := sl.pos }
  discard <| ag.mapM aggFuel fun v => do
    let vi := (← get).vars[v]!
    if vi.sig.isNone then
      let s ← newSignal vi.name vi.width
      modify fun st => { st with vars := st.vars.set! v { vi with sig := some s } }
  addArrayInfo sl.name sl.ty
  modify fun s => { s with inst := inst0, pos := pos0 }

/-- Declare a variable of the design (signals) in the current scope. -/
def declVar (name : String) (ty : Ty) (dir : PortDir := .none) : SM (Option (Agg Nat)) := do
  let path := (← curScope).path
  match ← allocVar aggFuel (path ++ name) ty true dir with
  | some a =>
    declare name (.var a ty)
    addArrayInfo (path ++ name) ty
    return some a
  | none =>
    declare name (.bad (typeWhy ty))
    return none

/-! ## Reading and writing variables in procedures -/

def varInfo (v : Nat) : SM VarInfo := return (← get).vars[v]!

/-- The value of signal `s` (of width `w`) at time 0, before the
procedures run, for the evaluation of initial values (`initMode`): the
bits driven by a constant continuous driver have its value; the bits of
an input of the top module and the bits with another continuous driver or
a latch are not known (the signal); the other bits have their initial
value so far, or the default value 0 (x and z are synthesized as 0). -/
def time0Value (s w : Nat) : SM Nat := do
  let st ← get
  let full := mask w
  let (iv, im) := st.inits.getD s (0, 0)
  let mut cm := 0
  let mut cv := 0
  let mut um := 0
  if (st.net.sigs[s]?.map (·.dir)) == some .input then um := full
  else
    for k in st.drvIndex.getD s #[] do
      let some pd := st.pdrvs[k]? | continue
      let m := (mask pd.width <<< pd.lo) &&& full
      match pd.kind with
      | .comb n =>
        match st.net.const? n with
        | some c =>
          cm := cm ||| m
          cv := (cv &&& (full ^^^ m)) ||| ((c <<< pd.lo) &&& m)
        | none => um := um ||| m
      | .latch .. => um := um ||| m
      | .reg .. => pure ()
  let unk := um &&& (full ^^^ cm)
  let known := (cv &&& cm) ||| (iv &&& im &&& (full ^^^ cm) &&& (full ^^^ unk))
  if unk == 0 then return ← cnst known w
  let sg ← mk (.sig s) w
  if unk == full then return sg
  orN (← andN sg (← cnst unk w)) (← cnst known w)

/-- The value of variable `v` before the procedure (its signal, or its
value at time 0 in `initMode`), or the initial value 0 of a temporary. -/
def oldValue (v : Nat) : SM Nat := do
  let vi ← varInfo v
  match vi.sig with
  | some s => if (← get).initMode then time0Value s vi.width else mk (.sig s) vi.width
  | none => zero vi.width

def staticReadErr (vi : VarInfo) : SM Unit :=
  serr s!"the static variable '{vi.name}' of a block is read before it is written: the value of a previous activation is not synthesized (6.21)"

/-- The static variable `k` of a subroutine, which keeps its value
(`stateful`), is read where it may not have been written, in a call
outside of a procedure: its value from a previous call is not
synthesized.  Reported once per context (`SynSt.slotErrs`). -/
def slotOldRead (k : Nat) : SM Unit := do
  if (← get).slotErrs.contains k then return
  modify fun s => { s with slotErrs := s.slotErrs.insert k }
  let sl := (← get).slots[k]!
  serr s!"the static variable '{sl.var}' of '{sl.sub}' is read before it is written in a call outside of a procedure (a continuous assignment, a port connection or an assertion): its value from a previous call is not synthesized (13.3.2, 13.4.2)"

/-- The error about a write of the static variable `k` of a subroutine,
which keeps its value, in a call outside of a procedure. -/
def slotWriteMsg (sl : Slot) : String :=
  s!"the static variable '{sl.var}' of '{sl.sub}' keeps its value between calls (13.3.2, 13.4.2): a call outside of a procedure (a continuous assignment, a port connection or an assertion) that writes it is not synthesized"

/-- Are all bits of mask `dfn` (width `w`) written where the current path
condition `alive` holds? -/
def coveredAlive (dfn w : Nat) : SM Bool := do
  if (← constOf? dfn) == some (mask w) then return true
  let na ← notN (← get).p.alive
  let r ← orN dfn (← if w == 1 then pure na else mk (.repl w na) w)
  return (← get).net.constByAtoms? r == some (mask w)

/-- A use of variable `v` in the current context: the first use in a
procedure of a static variable of a subroutine that keeps its value makes
it of signals (`slotSignals`). -/
def useSlot (v : Nat) : SM Unit := do
  let vi := (← get).vars[v]!
  if let (some k, none) := (vi.slot, vi.sig) then
    if (← get).procCtx && (← get).stateful.contains k then slotSignals k

/-- The value of variable `v` (`write`: for a write of a part of it, or
under a condition).  A read in a procedure of the value from before of a
static variable of a subroutine that keeps its value is recorded
(`SynSt.slotOldUse`); a write does not read it in this sense, so that
a procedure that writes such a variable before it reads it uses it as a
temporary (`Design.finishProc`). -/
def readLeaf (v : Nat) (write := false) : SM Nat := do
  useSlot v
  let inProc := (← get).inProc
  -- a static variable of a subroutine that keeps its value, outside of a
  -- procedure (a temporary one is never read before it is written,
  -- `Design.slotReads`)
  let outside (vi : VarInfo) : SM (Option Nat) := do
    match vi.slot with
    | some k => return if (← get).procCtx || !(← get).stateful.contains k then none else some k
    | none => return none
  -- a read of a static variable of a subroutine that keeps its value, in
  -- a procedure
  let inside (vi : VarInfo) : SM (Option Nat) := do
    match vi.slot, vi.sig with
    | some k, some _ => return if (← get).procCtx && !write then some k else none
    | _, _ => return none
  let oldUse (k : Nat) : SM Unit := do
    modifyP fun p => { p with oldReads := p.oldReads.insert v }
    modify fun s => { s with slotOldUse := s.slotOldUse.insert k }
  match (← get).p.env.get? v with
  | some e =>
    let vi ← varInfo v
    if let some k ← outside vi then
      -- written on some paths only
      unless ← coveredAlive e.dfn vi.width do slotOldRead k
    else if let some k ← inside vi then
      unless ← coveredAlive e.dfn vi.width do oldUse k
    else if vi.staticLocal && vi.sig.isNone && inProc then
      -- written on some paths only
      if (← constOf? e.dfn) != some (mask vi.width) then staticReadErr vi
    return e.val
  | none =>
    let vi ← varInfo v
    if let some k ← outside vi then
      slotOldRead k
      return ← zero vi.width
    if let some k ← inside vi then oldUse k
    else if vi.sig.isSome && !(write && vi.slot.isSome) then
      modifyP fun p => { p with oldReads := p.oldReads.insert v }
    else if vi.staticLocal && inProc then staticReadErr vi
    oldValue v

/-- An offset of a write: constant, or a node with the shift amount and a
1-bit node that tells whether the write is in range. -/
inductive Off where
  | c (lo : Nat)
  | d (sh : Nat) (ok : Nat)

/-- The bits that may be written by a write at `off` of width `w` into a
variable of width `wv`. -/
def Off.bits (off : Off) (w wv : Nat) : Nat :=
  match off with
  | .c lo => (Rtl.mask w <<< lo) &&& Rtl.mask wv
  | .d .. => Rtl.mask wv

/-- Write `part` (width `w`) at `off` into variable `v`, under `alive`.
`blocking = false` for a nonblocking assignment (10.4.2). -/
def writeLeaf (v : Nat) (off : Off) (w : Nat) (part : Nat) (blocking : Bool)
    (fresh : Bool := false) : SM Unit := do
  useSlot v
  let vi ← varInfo v
  let wv := vi.width
  let st := (← get).p
  let cur? := if blocking then st.env.get? v else st.nba.get? v
  -- a write of all bits on all paths does not use the previous value
  let whole := match off with
    | .c lo => lo == 0 && w ≥ wv
    | .d .. => false
  let unused := whole && (fresh || (← isConst1 st.alive))
  -- a static variable of a subroutine written outside of a procedure: a
  -- temporary, or, if it keeps its value, the write is reported if a
  -- procedure reads the value from before (`Design.slotWriteErrs`)
  let outside := vi.slot.isSome && !(← get).procCtx
  if outside && (← get).stateful.contains (vi.slot.getD 0) then
    let k := vi.slot.getD 0
    unless (← get).slotErrs.contains k do
      modify fun s => { s with slotOutWrites := s.slotOutWrites.push (k, s.inst, s.pos) }
  let old ← match cur? with
    | some e => pure e.val
    | none =>
      -- the previous value of a static variable of a block or of a
      -- temporary static variable of a subroutine is only needed where it
      -- is read (`readLeaf`); that of a static variable of a subroutine
      -- outside of a procedure is not synthesized (its initial value 0)
      let temp := (vi.staticLocal || vi.slot.isSome) && vi.sig.isNone
      if outside then zero wv
      else if blocking && !unused && !temp then readLeaf v (write := true) else oldValue v
  let dfn0 ← match cur? with
    | some e => pure e.dfn
    | none => zero wv
  let pw ← wOf part
  let part ← if pw != w then resize part w false else pure part
  -- the new value and the written bits
  let (new, m) ← match off with
    | .c lo =>
      if lo == 0 && w ≥ wv then pure (← resize part wv false, ← cnst (mask wv) wv)
      else if lo ≥ wv then pure (old, ← zero wv)
      else
        let w' := min w (wv - lo)
        let p ← if w' < w then mk (.extract part 0) w' else pure part
        let mut parts : List Nat := []
        if lo + w' < wv then parts := parts ++ [← mk (.extract old (lo + w')) (wv - lo - w')]
        parts := parts ++ [p]
        if lo > 0 then parts := parts ++ [← mk (.extract old 0) lo]
        let new ← mk (.concat parts) wv
        pure (new, ← cnst ((mask w' <<< lo) &&& mask wv) wv)
    | .d sh ok =>
      let pz ← resize part wv false
      let ones ← resize (← cnst (mask w) w) wv false
      let msk ← mk (.shift .shl ones sh) wv
      let ins ← mk (.shift .shl pz sh) wv
      let kept ← andN old (← notN msk)
      let new ← orN kept ins
      let new ← muxN ok new old
      let m ← muxN ok msk (← zero wv)
      pure (new, m)
  let alive := (← get).p.alive
  let (new, m) ← if fresh || (← isConst1 alive) then pure (new, m) else do
    let a ← if wv == 1 then pure alive else mk (.repl wv alive) wv
    pure (← muxN alive new old, ← andN m a)
  let dfn ← orN dfn0 m
  let tm := off.bits w wv
  modifyP fun p =>
    let p := if blocking then { p with env := p.env.insert v { val := new, dfn } }
      else { p with nba := p.nba.insert v { val := new, dfn } }
    let k := (p.kinds.getD v 0) ||| (if blocking then 1 else 2)
    { p with touched := p.touched.insert v ((p.touched.getD v 0) ||| tm),
             kinds := if fresh then p.kinds else p.kinds.insert v k }

/-- Merge the states of the two branches of a condition `c` (both
derived from `st0`). -/
def mergeStates (c : Nat) (st0 stT stE : PSt) : SM PSt := do
  let keysOf (m : Std.HashMap Nat Entry) : List Nat := m.toList.map (·.1)
  let mergeMap (blocking : Bool) (m0 mt me : Std.HashMap Nat Entry) :
      SM (Std.HashMap Nat Entry) := do
    let ks := ((keysOf mt ++ keysOf me).toArray.qsort (· < ·)).toList.eraseDups
    let mut out := m0
    for k in ks do
      let et := mt.get? k
      let ee := me.get? k
      if let (some x, some y) := (et, ee) then
        if x.val == y.val && x.dfn == y.dfn then
          out := out.insert k x
          continue
      let base ← match m0.get? k with
        | some e => pure e
        | none => do
          let vi ← varInfo k
          let v ← if blocking then
              -- the value before the condition, read in the state `st0`
              match st0.env.get? k with
              | some e => pure e.val
              | none => oldValue k
            else oldValue k
          pure { val := v, dfn := ← zero vi.width : Entry }
      let x := et.getD base
      let y := ee.getD base
      out := out.insert k { val := ← muxN c x.val y.val, dfn := ← muxN c x.dfn y.dfn }
    return out
  let env ← mergeMap true st0.env stT.env stE.env
  let nba ← mergeMap false st0.nba stT.nba stE.nba
  let touched := stE.touched.fold (fun m k v => m.insert k ((m.getD k 0) ||| v)) stT.touched
  let kinds := stE.kinds.fold (fun m k v => m.insert k ((m.getD k 0) ||| v)) stT.kinds
  let oldReads := stE.oldReads.fold (fun m k => m.insert k) stT.oldReads
  return { env, nba, touched, kinds, oldReads,
           alive := ← muxN c stT.alive stE.alive,
           brk := ← muxN c stT.brk stE.brk,
           ret := ← muxN c stT.ret stE.ret }

/-- Run `t` and `e` as the branches of condition `c`. -/
def branch (c : Nat) (t e : SM Unit) : SM Unit := do
  match ← constOf? c with
  | some v => if v != 0 then t else e
  | none =>
    let st0 := (← get).p
    let path := (← get).propPath
    let track := (← get).mc.asserts
    if track then modify fun s => { s with propPath := (c, true) :: path }
    t
    let stT := (← get).p
    modify fun s => { s with p := st0 }
    if track then modify fun s => { s with propPath := (c, false) :: path }
    e
    if track then modify fun s => { s with propPath := path }
    let stE := (← get).p
    let m ← mergeStates c st0 stT stE
    modify fun s => { s with p := m }

/-- A fresh procedure state. -/
def freshPSt : SM PSt := do
  let o ← one1
  let z ← zero1
  return { alive := o, brk := z, ret := z }

/-! ## Constants of literals -/

/-- The 4-state value of an integer or unbased literal at its final type. -/
def litBV? (e : Expr Ann) : Option Sim.BV :=
  match e with
  | .lit a l@(.int _) | .lit a l@(.unbased _) =>
    match Sim.evalLit l a with
    | .bv x => some x
    | _ => none
  | _ => none

end SV.Synth
