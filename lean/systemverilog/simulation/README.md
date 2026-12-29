# svsim: an event-driven SystemVerilog simulator

`svsim` simulates IEEE 1800-2023 SystemVerilog designs.  It reuses the
preprocessor, parser and type checker of this project: every expression is
evaluated at the `final` type (width, signedness, 2/4-state) computed by the
elaborator (11.8.2), so evaluation is width-directed and does not repeat the
type rules.

```
lake build
.lake/build/bin/svsim [options] [-E] [--show-modules] [--top NAME] [--max-time T] FILE...
```

The files form one compilation unit, as with `svtype`. The options for
include directories, macros, the standard and top-level parameters
(`-P [TOP.]NAME=VALUE`) are those of `svtype`; see the top-level README.  Without `--top`, the
top-level units are the modules and programs that are not instantiated
anywhere; with `--top NAME`, only `NAME` is, and the units that it does
not instantiate are not checked with their default parameter values.
A compilation unit without a module (only packages, classes,
interfaces, or nothing) is accepted with a warning on stderr: svsim runs
only the initializers of the variables of packages, classes and the
compilation unit, and the exit code is 0 unless one of them fails (see
below).  `--top NAME` must name an existing unit.
`--max-time T` stops before the first time step after `T`
(in steps of the global time precision, see "Time units" below).
`-E` (or `--preprocess`) prints the preprocessed text, as with `svtype`,
and `--show-modules` prints the name and the position of each module in
the source text; neither elaborates or simulates the design.

Exit codes: 0 normal completion (no more events, `$finish`, `$stop`, or the
time limit); 1 error in the input (preprocessing, parsing, type checking,
elaboration); 2 usage; 3 runtime error, or an assertion that was ignored as
unsupported; 4 at least one assertion failure or `$error`/`$fatal`.
All simulation output goes to stdout, diagnostics to stderr.

## Files

| File | Contents |
|---|---|
| `Elaborate.lean` | design hierarchy: each instance elaborated with `checkUnit` in unroll mode |
| `Value.lean` | 4-state bit vectors, reals, strings, aggregates; operators; formatting |
| `Strength.lean` | strengths (28.11-28.15), `%v`, gate and switch truth tables, UDP tables (29) |
| `Net.lean` | resolution of nets with several drivers, strengths, switches and `trireg` charge |
| `State.lean` | simulator state: signals, scopes, processes, events, assertions |
| `Exec.lean` | expression evaluation, lvalues, subroutines, system tasks, statement machine |
| `Assert.lean` | evaluation of sequences and properties over sampled traces |
| `Build.lean` | runtime model: scopes, signals, port connections, processes, assertions |
| `Sim.lean` | the scheduler, `runDesign` |
| `Main.lean` | the `svsim` executable |

## Elaboration

`checkSourceEnv` checks every unit once; then each instance is elaborated
again with `checkUnit` in unroll mode (`Env.unroll`) with its parameter
values (`Env.overrides`): generate loops become `genBlock`s named `name[i]`
with the genvar as a `localparam`, conditional generate constructs are
resolved, and instances are recorded in `Env.instances`.  A unit with
instances is elaborated twice: the second pass types port connections and
hierarchical references against the children's actual parameterization
(`Env.instUnits`, which maps an instance path to a unit key `M@path`).
The result is a tree of `InstNode`s (path, unit, parameters, annotated
module, port signatures, connections, children).
The values of defparams with hierarchical targets (23.10.1), which
`checkSourceEnv` resolves to instance paths (`DefparamState.vals`), are
merged into the parameter values of the instance with that path; they take
precedence over its parameter value assignments (23.10.3).
The instances that bind directives (23.11) add are in the tables that
`checkSourceEnv` computes (`DefparamState.bindUnits`, `bindInsts`):
`checkUnit` elaborates them at the end of the unit of each target
instance, so they are children of the `InstNode` of their target like the
instances written there, with their processes, their concurrent and
immediate assertions and their hierarchical names (`%m` is
`top.dut.chk`).  What the bound instances see is decided by the
elaboration (23.11): a port that `.*` would connect to a name hidden
from the directive (in the compilation unit, or a wildcard import
candidate that is not imported) is not connected.  See "Bind directives"
in `elaboration/README.md`, also for the limitations.

## Scheduling model (4.4)

Each time step runs the Active region, then the Inactive region (`#0`), then
the NBA region (nonblocking updates), repeating while events remain; then the
Observed region, in which the reports of `#0` deferred assertions mature,
and their actions, which may lead to more events in the Active region (the
Reactive region, 16.4.1); then the
Postponed region (reports of `final` deferred assertions, `$strobe`,
`$monitor`); then time advances to the next
entry of the time wheel.  Processes are run one at a time until they
suspend; a process woken by an event is appended to the Active region (waiters
are woken in the order in which they started waiting).

* Processes: `initial`, `always`, `always_ff` (a `forever` loop),
  `always_comb`/`always_latch` (run once at time 0, then on a change of any
  signal read and not written, including the signals read by the functions
  they call, 9.2.2.2.1), `final`, forked processes.
* Continuous assignments, net declaration assignments and port connections are
  re-evaluated when an operand changes.  Delays of continuous assignments,
  gates, switches and UDPs are inertial (10.3.3, 28.16): the new value
  is scheduled `d` later (an Active event of that time step); if the
  right-hand side changes before it propagates, a pending propagation of
  another value is descheduled, and none is scheduled if the new value is
  the one last propagated, so pulses shorter than the delay are filtered.
  With two or three delays (rise, fall, turn-off; the turn-off delay is by
  default the smaller of rise and fall), the delay is chosen by the new
  value: fall for 0, turn-off for z, and for x the smallest delay if the
  target is a scalar (Table 28-9) and the rise delay if it is a vector
  (10.3.3); rise otherwise.  A driver with a delay of a net is x until
  its first propagation.  A net delay (`wire #d w;`, 10.3.3) is added to
  the delay of each continuous assignment, gate and port connection that
  drives the net; the delay of a net declaration assignment is that of
  the assignment.
* Ports: a port connected to a whole net or variable of the same width is
  collapsed with it; otherwise the connection is a continuous assignment from
  the parent expression to the port (`input`, `inout`) or from the port to the
  parent lvalue (`output`).  A variable output port collapsed with a net of
  the parent starts at the default value of the variable, and an output
  port with an initializer (`output reg o = 1`, 23.2.2) is initialized
  like a variable declaration.  Interface ports bind to interface instances.
  Non-ANSI ports with port expressions (`.x(e)`, `{a, b}`, `a[i:j]`) are a
  port signal with continuous assignments to and from the expression inside
  the instance; empty ports connect nothing.
* Event controls `@(e)`, `@(posedge e)`, `@(negedge e)`, `@(edge e)`, `or`/`,`
  lists, `iff`, `@*`, named events (`->`), `#delay`, `wait (c)`,
  intra-assignment delays, event controls and `repeat (n) @(e)` (also of
  nonblocking assignments, whose update is scheduled when the event control
  completes), `fork`/`join`/`join_any`/
  `join_none`, `disable` of named blocks and tasks (9.6.2).
* Time units (3.14, 22.7): each module, interface, program and package has
  the time unit and precision of its `timeunit`/`timeprecision`
  declarations, else of the `` `timescale `` in effect at its declaration
  (until `` `resetall ``), else of the declarations of the compilation
  unit, else 1 s (3.14.2.3; the default is implementation-specific, 1 s as
  in Icarus Verilog; a precision is never longer than the unit); generate
  blocks, subroutines and named blocks have those of their scope.  The
  simulation time is a natural number of steps of the global precision,
  the smallest precision of all design elements (3.14.3).  Delays are
  scaled by the time unit of the scope where they are evaluated and real
  delays are rounded to its precision (`#2.75` with `timeunit 1ns/100ps`
  is 2.8 ns); time literals (5.8) are reals in the time unit of their
  scope, rounded to its precision (`1step` is the global precision), also
  in constant expressions of the elaborator (parameter values).  `$time`,
  `$stime` (rounded) and `$realtime` return the time in the unit of the
  scope of the call (20.3).  The times in the diagnostics of the
  simulator (assertion failures, `$error`) are in steps of the global
  precision.

## Statements, expressions and data

* Blocking, nonblocking (with delay) and operator assignments; `++`/`--`;
  `if`, `case`/`casez`/`casex`/`case inside`, `for`, `while`, `do`-`while`,
  `repeat`, `forever`, `foreach`, `break`, `continue`, `return`.
* Functions and tasks with input/output/inout arguments (copy-in/copy-out),
  `ref` and `const ref` arguments (13.5.2): the formal is an alias of the
  actual (a variable, an element of an unpacked array, a member of an
  unpacked structure, also selected through another `ref` formal; the
  selects are evaluated at the call), so writes are visible at once in
  both directions, also while a task is suspended, and an event control
  on the formal waits for the actual (`State.refs`); default arguments
  (also for omitted arguments `f(a, , c)`), recursion.
  Tasks may contain timing controls.
* Lifetimes (6.21, 13.3.1, 13.4.2): subroutines and blocks are static
  unless declared `automatic` or in a `module automatic` (`interface`,
  `program`, `package automatic`); variables may be declared `static` or
  `automatic` explicitly; `for` loop variables are automatic.  Static
  variables, and the formals and result variable of a static subroutine,
  have one storage per instance of their module (or package), allocated
  before time 0; their initializers run once, with the module variable
  initializers.  Automatic subroutines and blocks get fresh variables on
  each call or entry.  `Build.lean` rewrites the subroutines and
  procedures of each instance: a static declaration gets a marker
  initializer that refers to its storage.  Named blocks and subroutines
  with static variables have runtime scopes for hierarchical references
  (`t.k`, `top.blk.k`, 23.6).
* Operators of Clause 11 with x/z semantics (computed as if all values
  were 4-state, 11.3.4: division by zero is x also for 2-state operands;
  x is coerced to 0 only when stored in a 2-state variable or cast, and
  an invalid bit- or part-select of a 2-state vector reads 0, 11.5.1;
  unary plus of an operand with x or z bits is x, 11.4.3; x and z bits
  are 0 when converted to real, 6.12.1; an integral operand of a real
  conditional is converted with its own signedness, and an x condition
  with real operands yields the value if both are equal, else 0.0,
  11.4.11; an unsized literal whose high-order bit is x or z is
  extended with x or z to the width of its context, 5.7.1):
  arithmetic, bitwise, reduction,
  logical (short-circuit), relational, equality, case and wildcard equality,
  shifts, power, conditional (with merging of x conditions), concatenation,
  replication, `inside`, casts, assignment patterns.
* Data: 2- and 4-state vectors of any width, integer atoms, enums (with
  `name`, `next`, `prev`, `first`, `last`, `num`), packed structures and
  unions, packed arrays, unpacked arrays, dynamic arrays (`new[]`), queues,
  associative arrays, unpacked structures, `real`/`shortreal`, `string` (with
  the common methods), packages, `$unit`, parameters, hierarchical references
  (downward, upward, `$root`, generate blocks).
* System tasks: `$display`/`$write`/`$strobe`/`$monitor` (and their `b`/`h`/`o`
  variants), `$finish`, `$stop`, `$exit`, `$error`, `$warning`, `$info`,
  `$fatal`, `$sformat`, `$swrite`, `$srandom`; `$fdisplay`/`$fwrite` to
  stdout; `$timeformat` (20.4.3) and `$printtimescale` (20.4.2, of the
  current design element, of one given by a hierarchical name, or of
  `$root`).  Format specifiers `%d %b %o %h %x %s %c %t %m %e %f %g %p %%` with
  widths (`%0d`, `%5d`, `%-5d`, `%.2f`); `%t` converts its argument from
  the time unit of the caller to the unit of `$timeformat` (by default the
  global precision) with its decimals and suffix, padded to its minimum
  width (20 by default) unless a width is given.  `%e`, `%f` and `%g` (also
  `%E`, `%G`) follow C, with a default precision of 6 (21.2.1.1).
  The optional argument of `$finish` and `$stop` selects the diagnostic
  messages, printed to stdout (20.2, Table 20-2): 0 prints nothing, 1 (the
  default) prints `FILE:LINE:COL: $finish called at time T` (`T` in steps
  of the global precision), 2 also prints the CPU time and the peak
  resident set size of the process.  Other values, and values with x/z
  bits, count as 1.  The argument does not set the exit code.  `$stop` ends the simulation, as
  there is no interactive mode.
  The finish number of `$fatal` (20.10), 1 if omitted, is passed to its implicit call of `$finish`: after its
  message, `$fatal` prints the same diagnostics, as
  `FILE:LINE:COL: $fatal called at time T`.  A string as the first
  argument of `$fatal` starts the message instead (as in common usage): a
  string literal or a concatenation of string literals, although these are
  integral values, or an expression of type `string`, e.g. a call of
  `$sformatf`.  A parameter without a type whose value is a string literal
  is a number, and hence a finish number.
  `$fatal`, `$error`, `$warning` and `$info` print
  `FILE:LINE:COL: SEVERITY at time T in SCOPE: MESSAGE` (20.10), where
  `SEVERITY` is `Fatal`, `Error`, `Warning` or `Info`, and `SCOPE` is the
  hierarchical name of the scope of the call: the instance, generate
  block, package or class, followed by the subroutine and the named
  blocks around the call (including labeled blocks and labeled immediate
  assertions, but not other labeled statements), which the elaborator
  passes as an extra argument.  Without a message, `: MESSAGE` is
  omitted.
* System functions: `$time`, `$stime`, `$realtime`, `$random` (the
  algorithm of Annex N, writing back its seed argument), `$urandom`,
  `$urandom_range` (a deterministic linear congruential generator),
  `$signed`, `$unsigned`, `$bits`, `$clog2`, `$size` and the other array
  queries (first dimension), `$countones`, `$countbits`, `$onehot`,
  `$onehot0`, `$isunknown`, `$itor`, `$rtoi`, `$realtobits`, `$bitstoreal`,
  the math functions, `$sampled`, `$sformatf`, `$typename`.

## Classes

Classes (Clause 8) are simulated from their annotated declarations
(`Build.declClass`, `Sim.linkClasses`).  An object is a `Val.obj` handle
of an entry of `State.objs`: its class and one signal per non-static
property, laid out base class first, so a method of class `K` sees the
properties of `K` as a prefix of those of an object of a derived class.
A method runs as a subroutine with a frame of local names (`objFrame`)
that binds the property names, `this` and `super` to the signals of the
object, below the frame of its arguments; so reads, writes, selects,
event controls and `wait` on properties need no special case, and a
property may hide a property of a base class (8.14).  Static properties
and the methods of a class are in the runtime scope of the class (a
child of the scope that declares it), which also holds the parameters of
the class and, for a derived class, the names of its base class; `C::x`
resolves in it (`resolve`).

* Handles: `null`, `==`, `!=`, `===`, `!==`, assignment between handles
  (the type checker admits only derived-to-base and `null`), handles as
  arguments, in arrays, queues and associative arrays; a null handle
  dereference is a runtime error (8.4).  `$cast` between class handles
  checks the class of the object (8.16, 8.26.5).
* Construction (8.7): `new(args)`, `C::new`, `C#(...)::new`, default
  arguments, `new` for a class without a constructor; the constructor
  runs `super.new(...)` first (explicit, or implicit with the arguments of
  `extends B(args)`, 8.15, 8.17), then the property initializers of the
  class, then its body.  Shallow copy `new obj` (8.12) copies the
  properties of the object into a new object of the class of the handle
  (not run through a constructor).
* Methods: functions and tasks (a task method may contain timing
  controls), `static` methods (8.10), `virtual` methods dispatched on the
  class of the object (8.20; also `pure virtual` and interface classes,
  8.21, 8.26), `super.m()`, calls without parentheses, `extern` methods
  (merged by the parser, 8.24), `local` and `protected` (checked by the
  type checker, 8.18).
* Parameterized classes (8.25): the type checker checks the body of each
  specialization (`specializationBodies` in `Items.lean`, with the
  parameter values of `classFacts`), and `Sim.runDesign` declares them
  under their class keys (`C#(5)`).  Nested classes (8.23, `C::D`),
  typedefs of class types as class scopes (`T::f()`, `super_type::f()`),
  enums declared in classes.
* The package `std` (`StdPkg.lean`): `semaphore` and `mailbox` are
  classes written in SystemVerilog that block with `wait` (15.3, 15.4).

## Assertions

Immediate assertions (`assert`, `assume`, `cover`): a false or unknown
condition executes the `else` statement; without one, the elaborator adds
`$error("assertion failed")` (16.3), which prints `file:line:col: Error
at time T in SCOPE: assertion failed`.  Deferred assertions (16.4) put their report
(the action, a subroutine call whose arguments passed by value are
evaluated at once, or the default message) on the deferred assertion
report queue of the process (`State.deferred`); the reports of `#0`
assertions mature in the Observed region and their actions run after it
(Reactive region), those of `final` assertions mature and run in the
Postponed region.  A process that resumes after an event control or
`wait` (also `always_comb` and `always_latch` woken by a change), or whose
outermost block is disabled, flushes its queue first (16.4.2, 16.4.4), so
a report of a glitch is not executed.  Deferred assertions as module items
are evaluated like `always_comb` (16.4.3).

Concurrent assertions (module items and procedural ones): at every clocking
event of the assertion, the operands are sampled with the values they had
at the beginning of the time step (Preponed region, 16.5.1), and a new
attempt starts.  Pending attempts are re-evaluated on the sampled trace at
each tick; a failure prints
`file:line:col: Error at time T in SCOPE: assertion LABEL failed` (or runs
the `else` statement; `SCOPE` is the scope of the assertion's design
element, without the named blocks of a procedural assertion), a success runs the pass statement.  Supported: Boolean
expressions, `##n`, `##[m:n]`, `##[m:$]`, `[*n]`, `[*m:n]`, `[*m:$]`,
`[->n]`, `[=n]` (of Boolean operands), `and`, `or`, `intersect`, `within`,
`throughout`, `first_match`, `not`, `|->`, `|=>`, `#-#`, `#=#`, `implies`,
`iff`, `if`/`else`, `nexttime`, `always`, `eventually`, `until` and
`until_with` (strong and weak forms), `$past(e[, n])`, `$rose`, `$fell`,
`$stable`, `$changed`, `disable iff` (evaluated at each tick and whenever its
operands change; it cancels the pending attempts), named sequences and
properties (expanded by the elaborator), default clocking and default
disable.  At the end of simulation (`$finish`, no more events, or the time
limit), before the `final` procedures, the attempts that are still pending
are decided on the complete trace (16.12.15): an obligation that needs
clock ticks after the end fails if its operator is strong (`s_nexttime`,
`s_always`, `s_eventually`, `s_until`, `s_until_with`, `strong`) and holds
if it is weak; a sequence used as a property without `strong`/`weak` is
weak in `assert` and `assume` (16.12.2).  A failure prints the message or
runs the `else` statement; the pass statement of an attempt that holds
only because it is unfinished is not run, and pending `cover` attempts are
not covered.  Unsupported constructs (multiple clocks, `accept_on`/`reject_on`,
`$past` with gating, sampled value functions outside of assertions, local
variables of sequences and properties and sequence match items, 16.10,
16.11) are reported as `unsupported` and the assertion is ignored (exit
code 3).

A concurrent assertion in procedural code (16.14.6) has an attempt only
when the procedure executes the statement: the attempt starts at the next
tick of the clock of the assertion, which is in the same time step if the
clock triggers the procedure.  The conditions of the procedure use current
values, the assertion uses sampled values.  A statement that is executed
several times before the tick (in a loop) has one attempt, and the
assertion cannot refer to automatic variables of the procedure
(16.14.6.1).  Assertions in subroutines are not checked.

`expect` statements (16.17) in `initial` and `always` procedures block the
process; the single attempt starts at the first clocking event after the
statement, and the process resumes with the pass or `else` statement of
the action block when the attempt is decided (a failure without `else`
prints the failure message).  An event control `@s` on a named sequence
`s` without arguments (9.4.2.4), in an `initial` or `always` procedure,
waits for the end point of a match of `s`: an attempt of `s` starts at
each of its clock ticks, and each match triggers the event.  `expect` and
`@s` elsewhere (in subroutines, or `@s(args)`) are `unsupported` when
executed.  `let` (11.12) is expanded by the elaborator; a name of a `let`
body that a declaration at the instance hides from the declaration of the
`let` is reported as unsupported by the elaborator in `svsim` (`svtype`
resolves it in the scope of the declaration).

## Nets and strengths

A net with one driver of the default strength (or only drivers whose
values are bitwise combined, `wire`/`wand`/`wor` with strong drivers) is
resolved on 4-state vectors (`resolveFast`).  Other nets get a `NetR`
record (`Net.lean`) when they need it: `tri0`/`tri1`/`supply0`/`supply1`/
`trireg` nets, nets with drivers of non-default strength (continuous
assignments with a drive strength, gates, switches, `pullup`/`pulldown`,
UDPs), terminals of `tran` switches, and nets driven from several
(possibly overlapping) continuous assignments or ports.  Each driver writes
a slot (a vector `BV` for strong drivers, or one strength code per bit:
a range of signed levels, 28.12); the net is the combination of 28.12-28.15
(`wand`/`wor` resolve ties of 0 and 1) and `%v` prints it (21.2.1.4).  Nonresistive
switches turn supply into strong (28.13), resistive ones reduce strengths
as Table 28-8 (28.14).  Bidirectional switches connect
bits into groups that are re-resolved when a driver or a control changes
(28.8, 28.10); `trireg` nets keep their charge when undriven, share charge
in a group (28.16.1) and decay to x after the third delay (28.16.2).
`inout` ports that are not collapsed become bidirectional connections.
`force`/`release` and `assign`/`deassign` (10.6) apply per signal (a
part-select of a net may be forced); a released net is re-resolved from its
drivers, a released variable keeps its value until the next assignment
(or a pending `assign`).

Gates (28.3-28.6) are simulated with the truth tables of 28.4-28.7
including `L`/`H`, with delays and strengths; arrays of instances split
vector terminals bit by bit (28.3.6).  UDP tables (29) are compiled once;
level rows take precedence over edge rows (29.9), an unmatched input
combination gives x, `-` keeps the state, `initial` sets the state of a
sequential UDP at time 0.  Inputs that change in the same time step are
processed one at a time in the order of their changes.

## Limits

The simulator is a total program (no `partial def`, no `while` or
`repeat` loops): every loop and recursion is bounded.  The limits fit in
32 bits: larger literals made the compiled code measurably slower.  The bounds that a
design can reach end the simulation with a runtime error (exit code 3):

| Limit | Value | Error |
|---|---|---|
| continuations a process runs without suspending (zero-delay loop) | 50,000,000 (`maxProcSteps`) | `process in '...' runs without suspending (zero-delay loop?)` |
| continuations one function call runs | 100,000,000 (`maxFunSteps`) | `function does not terminate` |
| nested function calls (recursion) | 1,000,000 (`maxCallDepth`) | `function calls nested too deeply (...)` |
| rounds of the scheduler in one time step (events run, region switches) | 4,000,000,000 (`maxStepRounds`) | `a time step exceeds the limit of ... scheduler rounds (zero-delay loop?)` |
| time steps of the simulation | 4,000,000,000 (`maxTimeSteps`) | `the simulation exceeds the limit of ... time steps` |
| nesting of instances (elaboration) | 64 | `instantiation is nested too deeply` (exit code 1) |

The other bounds cannot be reached; they only make the termination
evident:

* The interpreter (`Exec.lean`, namespace `Fuel`) passes a nesting
  budget (`topFuel`, 10^9).  `eval`, `callFunction` and the functions
  that call themselves (on subexpressions, sub-lvalues, the rest of a
  format string, ...) and `runAssign` (to `assignNow`) pass one less;
  the other functions pass it
  unchanged and only call functions of a lower rank (well-founded
  recursion on the budget and the rank).  The model builder
  (`Build.lean`, namespace `BFuel`) decrements the same budget in every
  call (structural recursion).  The native stack is exhausted long before
  the budget; exhausting it would report `internal limit: interpreter
  recursion nested too deeply`.
* Parent chains of scopes are followed at most once per scope.
* The nodes of a network of bidirectional switches are collected in at
  most `2 * switches + start nodes` rounds (each switch is listed at its
  two nodes); the values of a network reach their fixpoint in at most
  `nodes + 3` rounds, as before.  The strengths that pass through port
  connections are propagated in at most `signals + 2` rounds.
* Sequence and property evaluation (`Assert.lean`) recurses on the
  property, and its loops over ticks end at the end of the trace.
* The exponent of `%e` and `%g` is searched in at most 400 steps (the
  decimal exponent of a finite double is within ±324); infinite and NaN
  values print as `inf`, `-inf` and `nan`, as in C.

Building the model is close to linear in the size of the design (see
"Running time and memory" in `elaboration/README.md`): the children of an
instance and its port connections are looked up by name in hash maps
(`Build.ConnIndex`, `Deferred.kids`), and the events of a time slot are
appended in place (`schedAt`).

## Limitations

* Constraints and randomization (`rand`, `randc`, `randomize`, `constraint`
  blocks, `srandom` of objects, `rand_mode`, `constraint_mode`, 18), the
  `process` class (9.7: `self`, `status`, `kill`, `await`, `suspend`,
  `resume`), clocking blocks, program semantics (reactive regions),
  `$readmem*`, file I/O, VPI, and arrays of module instances are not
  supported; a call of a built-in method of a class that is not simulated
  is `unsupported` (exit code 3).
* Classes (see "Classes" above): a specialization of a parameterized class
  whose method bodies cannot be checked by the type checker for the actual
  parameters is simulated except for those methods, which are reported as
  `unsupported` when called, and a class whose static initializers hit
  such a method is `unsupported` when it is used.  The classes of the
  UVM library need DPI imports (35.5) and are not simulated.  A class
  declared in several instances of a module is the class of the first
  instance (static properties are shared), and two classes of the same
  name in different scopes are not distinguished.  Objects are never
  freed (there is no garbage collection; a destructor does not exist in
  SystemVerilog).  A mailbox or semaphore waiter is woken when the
  condition holds, in the order in which the waiters started waiting; a
  semaphore request for several keys does not block later requests for
  fewer keys (15.3 requires FIFO order of the requests).  The format of
  a handle printed with `%p` is `@N`, where `N` numbers the objects.
* These constructs are type-checked but reported as `unsupported` (exit
  code 3) when executed: calls of DPI imported subroutines, `wait fork`,
  `disable fork`, `randomize(...) with`, `std::randomize`, nonblocking
  event triggers `->>`, tagged unions and pattern matching, enum names with x/z values, `randsequence`, bidirectional
  switches with a terminal that is not a net, and clocking blocks with clocking variables, nets of user-defined
  nettypes with a resolution function, and `interconnect` nets and ports
  (6.6.7, 6.6.8).  A net of a nettype without a resolution function (it
  has at most one driver) is simulated like a variable of its data type,
  with the default value of the data type (6.7.3).
* Nets (see "Nets and strengths" above): user-defined nettypes, unpacked
  and non-integral nets keep "last update wins"; strengths of nets of a
  user-defined nettype are ignored.  `trireg` decay times are per net (a
  new charge restarts the decay).  Delays of `tranif` switches and of
  their control are ignored; a `tran` whose control is x/z passes the
  signal joined with HiZ (the result is L/H/x like a MOS switch).
  Forced values are strong (`St`).  An `L`/`H` input of a UDP on a net is
  x.  `defparam` takes effect, since it is
  merged into the parameter values during elaboration.
* References to elements of dynamic arrays, queues and associative arrays
  do not become outdated (13.5.2) when the array is resized or the
  element deleted: they denote the element at the same position or key.
* The labels of procedural immediate assertions are not kept: `disable`
  of a deferred assertion by its label (16.4.4) is not supported.  The
  actions of `#0` deferred assertions run as processes of the Active
  region after the Observed region; there is no separate Reactive region.
* A net delay is added to the delays of the drivers of the net rather
  than applied once to the resolved value; for a net with one driver this
  differs only in how pulses between the two delays are filtered.
  Delays of module paths (specify blocks, 30) and pulse limits are
  ignored.  `$printtimescale($unit)` is rejected by the type checker.
  Design elements with and without a time unit may be mixed (an error in
  3.14.2.3; Icarus Verilog warns).
* `unique`/`priority` violations are not reported.
* Hierarchical references are typed with the elaborated scope of the target;
  references into generate blocks of differently parameterized instances of
  the same unit may be typed with the wrong instance's types.
* Width rules of `%d`/`%h` padding follow the common simulator conventions
  approximately.
