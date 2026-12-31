/-
  The state of the simulator: signals, scopes, processes, continuous
  assignments, concurrent assertions, and the event queues of the
  stratified event scheduler (4.4).
-/
import simulation.Value
import simulation.Strength
import simulation.Cover
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeMap

namespace SV.Sim

open SV

/-- An entity named in a scope. -/
inductive Ent where
  /-- a net or variable -/
  | sig (id : Nat)
  /-- a parameter, localparam or genvar value -/
  | const (v : Val) (ty : Ty)
  /-- an instance, generate block, or interface instance -/
  | scope (id : Nat)
  /-- a function or task, with its defining scope -/
  | subr (f : Subroutine Ann) (scope : Nat)
  deriving Inhabited

/-- A runtime scope: an instance, a generate block, a package, or the
compilation unit. -/
structure ScopeR where
  /-- hierarchical name (for `%m`) -/
  name    : String
  /-- the lexically enclosing scope -/
  parent  : Option Nat
  /-- the enclosing instance (for upward references, 23.8) -/
  instParent : Option Nat := none
  /-- the unit of an instance scope -/
  unit    : Option String := none
  names   : Std.HashMap String Ent := {}
  /-- the time unit and precision (3.14.2), as powers of ten in seconds,
  and for delays: the steps of the global precision of the unit and of
  the precision, and the precisions of the unit, as a real -/
  tu      : Int := 0
  tp      : Int := 0
  uSteps  : Nat := 1
  pSteps  : Nat := 1
  uPrec   : Float := 1
  /-- for the scope of a class (8.5): its name, a key of `State.classes` -/
  cls     : Option String := none
  deriving Inhabited

structure SigInfo where
  name  : String
  ty    : Ty
  isNet : Bool
  /-- a static variable of a subroutine or block (6.21): never freed when
  its subroutine or block is left -/
  persistent : Bool := false
  /-- the number of spawned processes that can still refer to this local
  variable (`Proc.held`): it is not freed before they end (6.21) -/
  holds : Nat := 0
  /-- its subroutine or block was left while `holds` was not 0: the last
  of these processes frees it -/
  left : Bool := false
  deriving Inhabited

/-! ### Classes (Clause 8) -/

/-- A non-static property of a class: the class that declares it, its
name, type and initializer. -/
structure PropR where
  owner : String
  name  : String
  ty    : Ty
  init  : Option (Expr Ann) := none
  deriving Inhabited

/-- A method of a class with its qualifiers. -/
structure MethR where
  f      : Subroutine Ann
  quals  : Quals
  deriving Inhabited

/-- A class (8.2) as it is simulated.  The non-static properties of an
object are laid out base class first (8.13), so the properties visible in
class `K` are a prefix of the properties of an object of a class derived
from `K`. -/
structure ClassR where
  name      : String
  base      : Option String
  /-- the implemented (or, for an interface class, extended) interface
  classes (8.26) -/
  ifaces    : List String := []
  isAbstract : Bool := false
  isInterface : Bool := false
  /-- the scope of the class: its static properties and its methods; its
parent is the scope in which the class is declared -/
  scope     : Nat
  /-- the arguments of `extends B(args)` (8.17) -/
  baseArgs  : List (Expr Ann) := []
  ownProps  : Array PropR := #[]
  methods   : Std.HashMap String MethR := {}
  /-- the constructor, with the property initializers and the call of
the constructor of the base class (8.7, 8.15), once `Sim.linkClasses` has
run -/
  ctor      : Option (Subroutine Ann) := none
  /-- all non-static properties, base class first, and the index of the
visible property of each name (a derived class may hide a property of its
base class, 8.14) -/
  layout    : Array PropR := #[]
  vis       : Std.HashMap String Nat := {}
  linked    : Bool := false
  /-- a covergroup, or a coverpoint or cross of one (Clause 19,
`CoverRun.lean`): its objects are handled by their own class, the
covergroup of their scope, not by the class of the type of the handle -/
  cover     : Bool := false
  deriving Inhabited

/-- A class object: its class, the signals of its properties (in the order
of `ClassR.layout`) and the signal that holds its handle (`this`). -/
structure ObjR where
  cls    : String
  fields : Array Nat
  self   : Nat
  deriving Inhabited

/-- Selection inside a stored value, for writes (lvalues). -/
inductive Sel where
  /-- bits `[off, off+w)` of a vector -/
  | bits (off : Int) (w : Nat)
  /-- element of an unpacked array (position from the left bound) -/
  | elem (i : Int)
  /-- member of an unpacked structure -/
  | field (i : Nat)
  /-- character of a string -/
  | char (i : Int)
  /-- element of an associative array -/
  | key (k : Val)
  deriving Inhabited

/-- A resolved lvalue: a signal and a path into its value, and the type
of the selected part. -/
structure LRef where
  sig  : Nat
  path : List Sel
  ty   : Ty
  /-- an index was x/z or out of range: the write has no effect -/
  void : Bool := false
  deriving Inhabited

/-- Continuations of a process (the statement machine). -/
inductive K where
  | stmt (s : Stmt Ann)
  /-- leave a block: pop the innermost local scope and free its
  variables (those that forked processes share when these end) -/
  | popLocals
  /-- end of a named block (for `disable`, 9.6.2) -/
  | blockEnd (name : String)
  | whileK (c : Expr Ann) (body : Stmt Ann)
  | forK (c : Option (Expr Ann)) (step : List (Expr Ann)) (body : Stmt Ann)
  | repeatK (n : Nat) (body : Stmt Ann)
  | foreverK (body : Stmt Ann)
  | doWhileK (body : Stmt Ann) (c : Expr Ann)
  /-- remaining index tuples of a `foreach` loop and the loop variables -/
  | foreachK (vars : List Nat) (tuples : List (List Int)) (body : Stmt Ann)
  /-- `always_comb`/`always_latch`/`@*`: after the body, wait for a change of
  one of the signals read, then run it again -/
  | combK (sens : List Nat) (body : Stmt Ann)
  /-- a blocking assignment after its intra-assignment delay -/
  | assignK (lhs : Expr Ann) (v : Val) (vty : Ty)
  /-- a nonblocking assignment after its intra-assignment event control
  (9.4.5): schedule the update in the NBA region -/
  | nbaK (lhs : Expr Ann) (v : Val) (vty : Ty)
  /-- re-test a `wait` condition -/
  | waitK (c : Expr Ann) (body : Stmt Ann)
  /-- return from a task: copy out output arguments, restore the caller -/
  | taskRet (outs : List (Expr Ann × Nat × Ty)) (scope : Nat)
      (locals : List (Std.HashMap String Nat)) (frame : Std.HashMap String Nat)
  /-- the end of a named block (`sid`, `name = ""`) or of the task `name`
of the scope `sid`, run by the object `obj`, that a block event of a
covergroup may name (19.3): reached unless the block or task is
disabled -/
  | coverEnd (sid : Nat) (name : String) (obj : Option Nat)
  /-- return from a function (nested run) -/
  | funRet
  /-- end of a forked child process -/
  | forkDone (fid : Nat)
  /-- wait for the children of a fork (9.3.2) -/
  | joinK (fid : Nat)
  /-- `wait fork`: wait for the immediate subprocesses (9.6.1) -/
  | waitForkK
  /-- `await`: wait for the end of the process `pid` (9.7) -/
  | awaitK (pid : Nat)
  deriving Inhabited

inductive PStatus where
  | ready | waiting | done
  deriving BEq, Inhabited

/-- A process (9.2): its continuation and its activation. -/
structure Proc where
  stack  : List K
  scope  : Nat
  locals : List (Std.HashMap String Nat)
  /-- incremented on each wake-up; stale watches carry an older token -/
  token  : Nat := 0
  /-- the event control the process waits for, with the old values -/
  waitEvs : Array (EventExpr Ann × Val) := #[]
  status : PStatus := .ready
  /-- woken by an event control or `wait`: a deferred assertion flush
  point (16.4.2) when it runs -/
  flush : Bool := false
  /-- the local variables of the spawning process that the process shares
  (6.21): released when it ends -/
  held : Array Nat := #[]
  /-- the process that spawned it with `fork` -/
  parent : Option Nat := none
  /-- its subprocesses (9.5), also those that have ended, until they are
  terminated by `kill` or `disable fork` -/
  kids   : Array Nat := #[]
  /-- the number of its subprocesses that have not ended -/
  live   : Nat := 0
  /-- the processes that `await` its end (9.7) -/
  awaiting : List Nat := []
  /-- ended by `kill` or `disable fork` -/
  killed : Bool := false
  /-- suspended by `suspend` (9.7); `due`: it shall run when it is resumed -/
  susp   : Bool := false
  due    : Bool := false
  /-- the state of its random number generator (18.14) -/
  rng    : Nat := 0
  /-- the object of the class `process` that stands for it (9.7) -/
  obj    : Option Nat := none
  deriving Inhabited

/-- Something that reacts to the change of a signal. -/
inductive Watch where
  /-- process waiting for an event control or `wait` condition -/
  | proc (pid token : Nat)
  /-- continuous assignment -/
  | assign (aid : Nat)
  /-- the input `idx` of the UDP instance `uid` of continuous assignment
  `aid` -/
  | udpIn (aid uid idx : Nat)
  /-- clock of a concurrent assertion -/
  | aclock (aid : Nat)
  /-- `disable iff` condition of a concurrent assertion -/
  | adisable (aid : Nat)
  /-- the member `option` of the covergroup instance `oid` (19.7): an
  option set at the covergroup level is set for its coverpoints and
  crosses -/
  | coverOpt (oid : Nat)
  /-- a signal of the clocking event of the covergroup instance `oid`
  (19.3): the instance is sampled when the event occurs -/
  | coverEv (oid : Nat)
  deriving Inhabited

/-- A terminal of a gate, switch or UDP instance (28.3.6): an expression
and, for an instance of an array of instances connected to a part of a
wider expression, the position of its bit (from the LSB). -/
structure GTerm where
  e   : Expr Ann
  bit : Option Nat := none
  deriving Inhabited

/-- A part of the left-hand side of a continuous assignment driving a
resolved net (`Build.setupNets`): bits `[off, off+w)` of the value go to
the driver `slot`, or are assigned to the lvalue `e` (a part that does
not drive a resolved net). -/
structure DPart where
  off  : Nat
  w    : Nat
  slot : Option Nat
  e    : Option (Expr Ann) := none
  /-- for `e`: the bit of the lvalue (an instance of an array of gates) -/
  bit  : Option Nat := none
  deriving Inhabited

/-- One side of a continuous assignment. -/
inductive ASide where
  | expr (e : Expr Ann) (scope : Nat)
  | sig (id : Nat) (ty : Ty)
  /-- the output of a gate of type `kind` (28.4–28.6) with the input
  terminals `ins`: a 1-bit 4-state value -/
  | gate (kind : String) (ins : List GTerm) (scope : Nat)
  /-- the bit `bit` of the lvalue `e` (an output terminal of an instance
  of an array of instances, 28.3.6) -/
  | bitOf (e : Expr Ann) (bit : Nat) (scope : Nat)
  /-- drivers of resolved nets and other lvalues (`Build.setupNets`) -/
  | drv (parts : Array DPart) (scope : Nat)
  /-- the output of a MOS switch `kind` (28.7, 28.9): data input,
  control inputs (n and p control for `cmos`) -/
  | sw (kind : String) (data : GTerm) (ctl : List GTerm) (scope : Nat)
  /-- a `pullup` (value 1) or `pulldown` (28.10) -/
  | pull (one : Bool)
  /-- the output of instance `inst` of a UDP (29) with its inputs -/
  | udp (inst : Nat) (ins : List GTerm) (scope : Nat)
  /-- the control input of the bidirectional switch `sw` (28.8): a change
  re-resolves its nets -/
  | tranCtl (sw : Nat) (ctl : GTerm) (scope : Nat)
  /-- no target -/
  | none
  /-- the target of a procedural continuous assignment (10.6): `force`
  (or `assign` if `!isForce`) of signals: `(sig, voff, w, off)` puts
  bits `[voff, voff+w)` of the value on bits `[off, off+w)` of `sig` -/
  | pca (isForce : Bool) (tgts : Array (Nat × Nat × Nat × Nat)) (scope : Nat)
  deriving Inhabited

/-- A continuous assignment (10.3) or port connection (23.3.3). -/
structure CAssign where
  lhs     : ASide
  rhs     : ASide
  /-- the delay values (rise, fall, turn-off; 10.3.3, 28.16), `[]` if none -/
  delay   : List (Expr Ann) := []
  /-- the net delay of the net it drives (6.6, 10.3.3) and the scope of
  the net declaration -/
  netDelay : List (Expr Ann) := []
  netDelayScope : Nat := 0
  pending : Bool := false
  /-- with a delay (10.3.3): the generation of the scheduled propagation
  (a propagation of an older generation is descheduled), the value and
  strengths scheduled to propagate, and those last propagated -/
  gen     : Nat := 0
  sched   : Option (Val × Option (Array Nat)) := none
  out     : Option (Val × Option (Array Nat)) := none
  /-- the drive strength (10.3.4, 28.3.2) -/
  strength : Strength := {}
  /-- a connection of an `inout` port (23.3.3): both directions -/
  bidir : Bool := false
  /-- a released procedural continuous assignment -/
  dead : Bool := false
  deriving Inhabited

/-! ### Resolved nets (6.6, 28.11–28.15) -/

/-- The resolution of a net type (6.6). -/
inductive NetKind where
  | wire | wand | wor | tri0 | tri1 | supply0 | supply1
  /-- with the charge strength level (28.15.2) and the charge decay time
  (28.16.2), if any -/
  | trireg (charge : Nat) (decay : Option Nat)
  deriving Inhabited

/-- A driver of bits `[off, off+val.width)` of the resolved net `net`. -/
structure Driver where
  net : Nat
  off : Nat
  val : DV
  deriving Inhabited

/-- A net with several drivers, drivers with strengths, a wired net
type, or a net connected to a bidirectional switch.  Its value is the
resolution of its drivers (and of the nets connected to it through
bidirectional switches), computed by `Net.lean`. -/
structure NetR where
  sig     : Nat
  w       : Nat
  kind    : NetKind := .wire
  drivers : Array Nat := #[]
  /-- the strength codes of the bits (LSB first); `none`: strong, as
  given by the value -/
  str     : Option (Array Nat) := none
  /-- for a bit connected to bidirectional switches: its node in the
  switch network (`nodes`), plus 1; empty if there is none -/
  node    : Array Nat := #[]
  /-- `force` (10.6.2): the forced bits and their value -/
  forceMask : Nat := 0
  forceVal  : BV := BV.zero 0
  /-- `trireg`: the stored values of the bits (6.6.4), and the epoch of
  the capacitive state of the net (for charge decay, 28.16.2) -/
  stored  : BV := BV.zero 0
  epoch   : Nat := 0
  capacitive : Bool := false
  deriving Inhabited

/-- A bidirectional switch (28.8) between the nodes `a` and `b` (bits
of resolved nets, indices into `State.nodes`): `kind` 0 for a port
connection (no strength reduction), 1 for `tran` (supply becomes
strong), 2 for `rtran` (28.14); `ctl` is the control input and the value
that turns the switch on (`tranif1`: 1, `tranif0`: 0). -/
structure TranSw where
  a    : Nat
  b    : Nat
  kind : Nat
  ctl  : Option (GTerm × Nat × Nat) := none
  /-- the current control value (0, 1, 2 = x) -/
  on   : Nat := 1
  deriving Inhabited

/-- An instance of a UDP (29.8): its table, state and last input values. -/
structure UdpInst where
  tbl   : Nat
  state : Nat
  last  : Array Nat
  /-- not evaluated yet: the initial value is not delayed (29.7) -/
  fresh : Bool := true
  /-- the inputs that changed since the last evaluation, in order -/
  order : Array Nat := #[]
  deriving Inhabited

/-! ### Sequences and properties for concurrent assertions -/

/-- A compiled sequence or property; Boolean leaves are indices into the
per-tick history of the assertion. -/
inductive SP where
  | b (leaf : Nat)
  /-- `[lhs] ##[lo:hi] rhs`; `hi = none` is `$` -/
  | delay (lhs : Option SP) (lo : Nat) (hi : Option Nat) (rhs : SP)
  | rep (s : SP) (lo : Nat) (hi : Option Nat)
  | goto (leaf : Nat) (lo : Nat) (hi : Option Nat)
  | noncons (leaf : Nat) (lo : Nat) (hi : Option Nat)
  | sand (l r : SP)
  | sor (l r : SP)
  | intersect (l r : SP)
  | within (l r : SP)
  | throughout (c : Nat) (s : SP)
  | firstMatch (s : SP)
  /-- a sequence used as a property -/
  | seqProp (strong : Bool) (s : SP)
  | pnot (p : SP)
  | pand (l r : SP)
  | por (l r : SP)
  | impl (overlap : Bool) (l : SP) (r : SP)
  | followedBy (overlap : Bool) (l : SP) (r : SP)
  | implies (l r : SP)
  | iff (l r : SP)
  | ifElse (c : Nat) (t : SP) (e : Option SP)
  | nexttime (strong : Bool) (n : Nat) (p : SP)
  | always (strong : Bool) (lo : Nat) (hi : Option Nat) (bounded : Bool) (p : SP)
  | eventually (strong : Bool) (lo : Nat) (hi : Option Nat) (bounded : Bool) (p : SP)
  | until (strong overlap : Bool) (l r : SP)
  /-- `(s, item, ...)` (16.10, 16.11): the items are indices of `leaves`,
  expressions that are executed for each match of `s` -/
  | matchItems (s : SP) (items : Array Nat)
  /-- local variables (16.10): per variable, its index in `slots` and the
  index of the leaf with its initial value -/
  | locals (decls : Array (Nat × Option Nat)) (s : SP)
  deriving Inhabited

/-- A concurrent assertion (16.14) and the state of its evaluation. -/
structure CAssert where
  pos     : Pos
  kind    : AssertKind
  label   : Option String
  scope   : Nat
  clock   : Array (EventExpr Ann)
  clockOld : Array Val := #[]
  disableIff : Option (Expr Ann)
  prop    : SP
  /-- Boolean leaves, evaluated at every tick on sampled values -/
  leaves  : Array (Expr Ann)
  /-- the leaves that depend on local variables (16.10): they are not
  evaluated at the ticks, but for each thread of an attempt -/
  lvLeaf  : Std.HashSet Nat := {}
  /-- the signals that hold the local variables (16.10) -/
  slots   : Array Nat := #[]
  /-- arguments of sampled value functions (16.9.3) -/
  sargs   : Array (Expr Ann)
  pass    : Option (Stmt Ann)
  fail    : Option (Stmt Ann)
  /-- per tick: the leaf values -/
  hist    : Array (Array Bool) := #[]
  /-- per tick: the values of the arguments of sampled value functions -/
  argHist : Array (Array Val) := #[]
  /-- values of the arguments before the first tick -/
  argInit : Array Val := #[]
  /-- start ticks of the attempts that are not decided yet -/
  pending : Array Nat := #[]
  tickQueued : Bool := false
  /-- for `@s` with a named sequence `s` (9.4.2.4): the event signal that
  each match triggers -/
  trigger : Option Nat := none
  /-- an `expect` statement (16.17): the process it blocks, and whether
  its single attempt starts at the next tick -/
  waiter : Option Nat := none
  armed : Bool := false
  deriving Inhabited

/-- Events of the scheduler (4.4). -/
inductive Ev where
  | run (pid token : Nat)
  | assign (aid : Nat)
  /-- an update (nonblocking assignment, delayed continuous assignment) -/
  | update (r : LRef) (v : Val)
  | updateSig (id : Nat) (v : Val)
  | atick (aid : Nat)
  /-- a new value of a driver of a resolved net -/
  | drive (did : Nat) (v : DV)
  /-- the charge decay of a `trireg` net (28.16.2) in the given epoch of
  its capacitive state -/
  | decay (nid epoch : Nat)
  /-- the propagation of a delayed continuous assignment `aid` (10.3.3):
  its updates, unless it was descheduled (generation `gen`) -/
  | delayed (aid gen : Nat) (evs : Array Ev)
  deriving Inhabited

/-- `$monitor` (21.2.3) and `$strobe` (21.2.2) requests. -/
structure Monitor where
  args  : List (Expr Ann)
  scope : Nat
  locals : List (Std.HashMap String Nat)
  radix : Char
  last  : Option (List Val) := none
  deriving Inhabited

/-- A pending report of a deferred assertion (16.4.1): the action (a
subroutine call whose input arguments were evaluated when the assertion
was, in the variables of `frame`), or the default failure message. -/
structure DReport where
  /-- the process whose deferred assertion report queue holds it -/
  pid    : Nat
  /-- `assert final`: matures in the Postponed region; `assert #0`: in
  the Observed region -/
  final  : Bool
  pos    : Pos
  fail   : Bool
  action : Option (Stmt Ann)
  scope  : Nat
  locals : List (Std.HashMap String Nat)
  frame  : Std.HashMap String Nat := {}
  deriving Inhabited

structure Fork where
  parent : Nat
  total : Nat
  finished : Nat := 0
  kind : JoinKind
  deriving Inhabited

structure Opts where
  maxTime : Option Nat := none
  deriving Inhabited

/-- The arguments of `$timeformat` (20.4.3): the unit of `%t` (`none`:
the global time precision), the number of decimals, the suffix and the
minimum field width. -/
structure TimeFormat where
  unit   : Option Int := none
  prec   : Nat := 0
  suffix : String := ""
  width  : Nat := 20
  deriving Inhabited

/-- The state of resolved nets (6.6, 28.12), bidirectional switches
(28.8), UDP instances (29) and procedural continuous assignments (10.6). -/
structure NetSt where
  /-- resolved nets (6.6, 28.12), their drivers, and the signals of
  resolved nets -/
  nets     : Array NetR := #[]
  drivers  : Array Driver := #[]
  netOf    : Std.HashMap Nat Nat := {}
  /-- the bits of resolved nets connected by bidirectional switches
  (`(net, bit)`), the switches, and for each node the switches at it -/
  nodes    : Array (Nat × Nat) := #[]
  trans    : Array TranSw := #[]
  nodeSw   : Array (List Nat) := #[]
  /-- UDP tables and instances (29) -/
  udpTbls  : Array UdpTbl := #[]
  udps     : Array UdpInst := #[]
  /-- the continuous assignments that write each signal that is not a
  resolved net (reestablished by `release`, 10.6.2) -/
  sigDrivers : Std.HashMap Nat (List Nat) := {}
  /-- signals with an active `force` (10.6.2): the procedural continuous
  assignment and the forced bits (`none`: all), which other writes do
  not change; variables with an active `assign` (10.6.1) -/
  forced   : Std.HashMap Nat (Nat × Option Nat) := {}
  assigned : Std.HashMap Nat Nat := {}
  deriving Inhabited

structure State where
  vals     : Array Val := #[]
  sigs     : Array SigInfo := #[]
  /-- the formals of `ref` and `const ref` arguments (13.5.2): aliases of
  the actual arguments (a variable, an element of an unpacked array, a
  member of an unpacked structure); reads and writes of the formal go to
  the actual -/
  refs     : Std.HashMap Nat LRef := {}
  watchers : Array (List Watch) := #[]
  freeSigs : List Nat := []
  scopes   : Array ScopeR := #[]
  packages : Std.HashMap String Nat := {}
  unitScope : Nat := 0
  rootScope : Nat := 0
  procs    : Array Proc := #[]
  assigns  : Array CAssign := #[]
  asserts  : Array CAssert := #[]
  forks    : Array Fork := #[]
  finals   : Array (Stmt Ann × Nat) := #[]
  /-- the classes by name, and the objects (8) -/
  classes  : Std.HashMap String ClassR := {}
  objs     : Array ObjR := #[]
  /-- classes whose static initializers could not be run (an `unsupported`
  error), with the message: using the class is that error -/
  brokenClasses : Std.HashMap String String := {}
  -- the running activation
  cur      : Nat := 0
  /-- whether the process `cur` is running: not in the initialization of
  variables or in the Postponed region -/
  running  : Bool := false
  /-- the running process has killed or suspended itself (9.7) -/
  selfKill : Bool := false
  selfSusp : Bool := false
  /-- the processes of the objects of the class `process` -/
  procOf   : Std.HashMap Nat Nat := {}
  stack    : List K := []
  scope    : Nat := 0
  locals   : List (Std.HashMap String Nat) := []
  /-- nesting depth of function calls (no timing controls allowed) -/
  funDepth : Nat := 0
  retVal   : Option (Val × Ty) := none
  /-- set by a statement that suspends the running process -/
  suspended : Bool := false
  -- time and event regions
  /-- the current time, in steps of the global time precision (3.14.3) -/
  time     : Nat := 0
  /-- the global time precision (3.14.3), a power of ten in seconds -/
  prec     : Int := 0
  /-- the time unit and precision of the compilation unit (3.14.2.3) -/
  cuTime   : Option Int × Option Int := (none, none)
  timeFormat : TimeFormat := {}
  active   : Array Ev := #[]
  activeHead : Nat := 0
  inactive : Array Ev := #[]
  nba      : Array Ev := #[]
  wheel    : Std.TreeMap Nat (Array Ev) := {}
  /-- values at the beginning of the time step (Preponed, 16.5.1) -/
  prevVal  : Std.HashMap Nat Val := {}
  /-- 0: current values; 1: sampled values; 2: default values -/
  readMode : Nat := 0
  /-- the assertion whose leaves are evaluated, and the tick -/
  svaCtx   : Option (Nat × Nat) := none
  /-- the pending reports of deferred assertions of all processes
  (16.4.1), in the order of their execution -/
  deferred : Array DReport := #[]
  strobes  : Array Monitor := #[]
  monitors : Array Monitor := #[]
  monitorOn : Bool := true
  finished : Bool := false
  stopReq  : Bool := false
  /-- the assertions of `expect` statements (16.17), by scope and position -/
  expects  : Std.HashMap String Nat := {}
  /-- number of assertion failures and `$error`/`$fatal` calls -/
  failures : Nat := 0
  fatal    : Bool := false
  /-- the generator that seeds those of the processes (18.14.1), and that
  of the initialization of variables -/
  seed     : Nat := 0
  /-- the seed of `$random` without a seed argument (20.14.1) -/
  rseed    : Nat := 0
  /-- while the sensitivity of `always_comb` is computed: the functions
  whose bodies were already visited (9.2.2.2.1) -/
  combFuns : Option (List String) := none
  opts     : Opts := {}
  /-- resolved nets, switches, UDPs, procedural continuous assignments -/
  ns       : NetSt := {}
  /-- the covergroups and their instances (Clause 19) -/
  cov      : Cov.St := {}
  deriving Inhabited

abbrev SimM := StateT State IO

def modifyNs (f : NetSt → NetSt) : SimM Unit := modify fun s => { s with ns := f s.ns }

def simError (msg : String) : SimM α := throw (IO.userError msg)

def unsupported (what : String) : SimM α := simError s!"unsupported: {what}"

end SV.Sim
