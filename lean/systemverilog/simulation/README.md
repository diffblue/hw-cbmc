# svsim: an event-driven SystemVerilog simulator

`svsim` simulates IEEE 1800-2023 SystemVerilog designs.  It reuses the
preprocessor, parser and type checker of this project: every expression is
evaluated at the `final` type (width, signedness, 2/4-state) computed by the
elaborator (11.8.2), so evaluation is width-directed and does not repeat the
type rules.

```
lake build
.lake/build/bin/svsim [options] [-E] [--show-modules] [--top NAME] [--max-time T] [--coverage] FILE...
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

`--coverage` prints the coverage of the covergroups at the end of the
simulation (see "Covergroups" below).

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
| `Cover.lean` | covergroups: values of bins, distribution, transitions, cross bins, coverage numbers (no evaluation of expressions) |
| `State.lean` | simulator state: signals, scopes, processes, events, assertions |
| `CoverRun.lean` | covergroups: construction of instances, sampling, the built-in methods, the coverage report |
| `Circuit.lean`, `CircuitProof.lean` | Boolean circuits for the operators in constraints; proofs that they compute them |
| `Refute.lean` | a verified checker for the refutations of the SAT solver |
| `Solve.lean`, `SolveProof.lean` | the constraint solver: satisfiability, random solutions (no evaluation of expressions); its correctness theorems |
| `Random.lean` | `randomize`: the translation of constraints to a problem of the solver |
| `Exec.lean` | expression evaluation, lvalues, subroutines, system tasks, statement machine |
| `Assert.lean` | evaluation of sequences and properties over sampled traces |
| `AssertLv.lean` | the same with local variables and match items (16.10) |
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
  parent lvalue (`output`).  An output port that is a net (23.2.2.3) is
  then a net of the instance: the bits that the instance does not drive
  are z and do not drive the parent net, so a part-select, bit-select or
  concatenation of `tri0`/`tri1` nets keeps the pull value in those bits
  (6.6.5, 23.3.3.7), and the strengths of the bits that are driven pass
  to the parent net.  Inside the instance, these undriven bits read z,
  not the value of the parent net.  A variable output port collapsed with a net of
  the parent starts at the default value of the variable, and an output
  port with an initializer (`output reg o = 1`, 23.2.2) is initialized
  like a variable declaration.  Interface ports bind to interface instances.
  Non-ANSI ports with port expressions (`.x(e)`, `{a, b}`, `a[i:j]`) are a
  port signal with continuous assignments to and from the expression inside
  the instance; empty ports connect nothing.
* Pattern matching (12.6): `case`/`casez`/`casex ... matches`, `if (e matches
  p)`, `&&&` and conditional expressions with predicates.  Constant
  patterns compare with `===` at the common type of the pattern and the
  matched value, like the labels of a plain `case` (so `-1` matches a
  `byte` of value -1, and `'1` takes the width of the value); for `casez`/`casex` the `z` (and `x`) bits of
  either side are wildcards, as in 12.5.1.  A conditional
  expression whose predicate is unknown combines its branches (11.4.11); an
  `if` takes the `else` branch.  `.name` binds a local constant
  that lives for the branch; `.*` and structure patterns (positional or
  named, packed or unpacked) are supported.  `tagged` patterns report
  `unsupported`.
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
  default) prints `file FILE line LINE: $finish called at time T` (`T` in steps
  of the global precision), 2 also prints the CPU time and the peak
  resident set size of the process.  Other values, and values with x/z
  bits, count as 1.  The argument does not set the exit code.  `$stop` ends the simulation, as
  there is no interactive mode.
  The finish number of `$fatal` (20.10), 1 if omitted, is passed to its implicit call of `$finish`: after its
  message, `$fatal` prints the same diagnostics, as
  `file FILE line LINE: $fatal called at time T`.  A string as the first
  argument of `$fatal` starts the message instead (as in common usage): a
  string literal or a concatenation of string literals, although these are
  integral values, or an expression of type `string`, e.g. a call of
  `$sformatf`.  A parameter without a type whose value is a string literal
  is a number, and hence a finish number.
  `$fatal`, `$error`, `$warning` and `$info` print
  `file FILE line LINE: SEVERITY at time T in SCOPE: MESSAGE` (20.10), where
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

## Randomization

`obj.randomize()` (Clause 18), with `with { ... }` (18.7) and an argument
list (18.11), and `std::randomize` (18.12).

* Random variables: integral `rand` and `randc` properties, also static
  ones, arrays of them, and the objects that `rand` handles (and arrays of
  handles) refer to, whose variables and constraints are solved together
  (18.5.8).  Variables of an enumeration type get one of its named values.
* Constraints: expressions, `inside`, `dist`, `unique`, `->`, `if`-`else`,
  `foreach`, `soft`, `disable soft`, `solve`-`before`, the array reduction
  methods, elements with random indices, `$countones`, `$onehot`,
  `$onehot0`.  Constraint blocks are inherited and overridden (18.5.2).
* The sizes of `rand` dynamic arrays and queues that constraints refer to
  are solved before the elements.  Without an upper bound in the
  constraints, a size below 64 is preferred.
* The constraints are translated to a Boolean circuit (`Random.lean`), for
  which `Solve.lean` draws values from the ranges that the constraints
  give for each variable, until all constraints hold: each solution has
  the same probability (18.3).  If that finds none, a SAT solver decides
  whether there is a solution, and a random walk from the solution that it
  finds approximates the uniform distribution.  `randomize` returns 0 only
  if the solver has shown that there is no solution; giving up is
  `unsupported`.  The interpreter evaluates the constraints for the values
  found, as a check of the translation.
* If there is no solution, the variables keep their values, and
  `post_randomize` is not called (18.6.2, 18.6.3).
* A state variable with x or z bits in a constraint, `===` and `!==` are
  run-time errors (18.3).  A constraint in which a division by zero or an
  array index out of range is not guarded (18.5.12) does not hold.
* `rand_mode`, `constraint_mode`, `srandom`, `get_randstate` and
  `set_randstate`; each object has its own generator, seeded when it is
  created (18.14.2).  The processes share one generator, which `$urandom`
  and `std::randomize` use.

### Proofs about the constraint solver

The theorems are about the functions that `randomize` calls, not about a
model of them, and hold for all problems and all random numbers.

* `solve_sat`: if `solve` returns values, they satisfy the hard
  constraints, are values of the types of the variables, and a soft
  constraint fails only if it cannot hold together with the hard
  constraints and the soft constraints of higher priority that hold
  (18.5.13.1).
* `solve_unsat`: if `solve` returns `unsat`, the hard constraints have no
  solution.
* `CircuitProof.lean`: the circuits of the operators compute the operators
  of `BitVec`: `+`, `-`, `*`, division and remainder (signed and unsigned,
  for a divisor that is not 0), comparisons, shifts, bitwise operators,
  reductions with and and or, the conditional operator, extension and
  truncation, and
  `$countones`.

The heuristics of the solver need no proof.  The SAT solver names the
clauses that imply each clause that it learns, and `Refute.lean` checks
that they do; values that are found are evaluated (`certify`).  If a check
failed, `randomize` would give up (`unsupported`), not give a wrong answer.

Not proved:

* that the solver does not give up, and that its values have the
  distribution of the standard;
* the translation of expressions to circuits in `Random.lean`, that is,
  that it uses the right operator, width and sign.  The evaluation of the
  constraints by the interpreter checks it for the values found, but not
  for `unsat`.
* the choices for `randc` variables, distributions and `solve`-`before`
  (the hard and soft constraints hold for them, too).

## Covergroups

The tests named in this section are in
`regression/verilog-simulation/covergroup` (`make -C
regression/verilog-simulation test-svsim`).

Covergroups (Clause 19) are simulated as classes with built-in methods
(`Build.declCovergroup`): a covergroup is a class, and each of its
coverpoints and crosses a class `cg::x`; an instance is an object with
the property `option` and one property (an object with its own `option`)
for each coverpoint and cross; `type_option` is a static property.  So
handles, `c.option.at_least = 2`, `c.cp.option.weight`,
`cg::type_option.weight` and the calls of the methods need no special
case.  The bodies of the methods call the simulator (`Exec.covCall`),
which keeps the coverage data of each instance (`Cov.Inst` in
`State.cov`, by object).  A covergroup of a module is declared in each
instance of the module (its class is named by the scope, `top.u1.cg`),
so each instance of the module has its own covergroup type, which
samples the variables of that instance.  The type checker names a
covergroup type by the scope of its declaration (`m.cg`, `p::cg`,
`$unit::cg`, `C::cg`; see `elaboration/README.md`), and a handle of such
a type denotes the covergroup of that declaration that is declared in
the enclosing scopes, in the compilation unit or in a package
(`coverKey?`; each scope has its covergroups under the names of the type
checker); a type that no such scope declares (an embedded covergroup,
or a hierarchical reference to a covergroup of another instance) is its
only class, and with several (`i_a.c = new` from outside of `i_a`, with
several instances of the module of `i_a`), the construction is reported
as unsupported.  So `p::cg` and the `cg` of the module are different
types, and a class of the name of a covergroup of another scope is not
taken for the covergroup (`cover_scope_pkg.sv`, `cover_scope_class.sv`,
`cover_scope_hier.sv`).  An object is handled by its own class.  The expressions of a
covergroup are evaluated in the scope of its declaration, with its
formal arguments as local variables (`ref` arguments are aliases of the
actuals).

* Construction (19.3): `new(args)` binds the formal arguments (an
  input argument keeps the value passed to `new`; a `ref` argument is
  the variable itself), evaluates the options of the declaration (19.7)
  and then the bins of the coverpoints and of the crosses.  The
  expressions of bins are evaluated once, at the construction (19.5,
  19.5.1.1, 19.5.1.2).
* Sampling (19.3): a covergroup with a clocking event `@(...)` (also
  with `iff`) is sampled "the instant the clocking event takes place, as
  if the process triggering the event were to call the built-in sample()
  method": when a signal of the event is written and the event occurs,
  the instance is sampled at once, in the process that writes the signal
  and before the processes that wait for the event run (`Watch.coverEv`,
  `Cov.eventChanged`); an event that occurs several times in a time step
  samples several times.  With `type_option.strobe`, the instance is
  sampled once in the Postponed region of a time step in which the event
  occurred; the option has no effect on calls of `sample()`, which always
  sample at once.  With `with function sample(args)`, the arguments are
  visible in the expressions of the coverpoints and in the guards
  (19.8.1).  `stop()` and `start()` of a covergroup, coverpoint or cross
  disable and enable its sampling (19.8).
* Block events (19.3): a covergroup with `@@(begin X)` is sampled
  "immediately before" the named block, task, function or method X
  "begins executing its first statement", one with `@@(end X)`
  "immediately after" X "executes its last statement", each time X is
  executed, in the process that executes X, as if it called `sample()`.
  The names are those that `svtype` resolved (`elaboration/README.md`);
  the construction of an instance resolves them again in the instance of
  the scope of the declaration (`Cov.construct`, `Hooks.hier`, with
  `resolveHier`): a named block is its runtime scope (`Build.staticStmt`
  makes one for each named block of each instance), a task or function
  the scope that declares it and its name, so that the covergroup of
  `top.u1` samples at the blocks of `top.u1` and not at those of
  `top.u2` (`cover_block_instances.sv`).  The instance is entered into
  `Cov.St.blockWatch` (or, for a method through a handle,
  `methodWatch`).  A design without block events is not affected:
  `Cov.St.blockEvents` is false, and the hooks cost one test of it per
  subroutine call.  With block events, `Build.staticStmt` puts a marker
  with the runtime scope first in the body of each named block
  (`coverMark?`); `Fuel.execStmt` samples the begin after the variables
  of the block are declared and puts a frame `K.coverEnd` after its
  statements, `callFunctionO` and `callTaskO` sample the begin after the
  arguments are bound, the end of a function after its body returns, and
  the end of a task at a frame `K.coverEnd` (before the output arguments
  are copied to the caller).  Each of these is a hash lookup.  The
  readings, where the text leaves a choice:
  - `end` is not triggered when X is disabled (9.6.2): by `disable X`,
    by disabling a block or task that contains X, also from another
    process (the frames are dropped).  Nor when the simulation ends
    while X executes.
  - A jump statement (12.8) that leaves X is its end: `return` from a
    task or function X, or from a subroutine that contains the block X,
    and `break` or `continue` that leave a named block X of a loop body.
    19.3 excludes only `disable`, `return` is how a function returns a
    value (13.4.1) and a function cannot be disabled (9.6.2), so that
    `end f` would otherwise not be an event of most functions; `break`
    and `continue` are taken the same way, although disabling a loop
    body "acts like a continue" (9.6.2).  The blocks left are ended
    innermost first (`unwind` returns their frames).
  - A named `fork` block: begin is before its processes start, end is
    when the parent process leaves the block: after the join, after the
    first process with `join_any`, at once with `join_none`
    (`cover_block_fork.sv`).
  - Methods: `C::m` is the body of the method that `C` declares or
    inherits, on any object (an override in a derived class is another
    body, but `super.m()` runs this one).  `h.m` is the method that a
    call `h.m()` executes then (dispatched on the class of the object if
    it is virtual, 8.20), on the object that `h` refers to when the
    method is executed: the handle is evaluated at each execution, in
    the scope of the covergroup, so that the event follows assignments
    to `h`.  In a covergroup embedded in a class, `m` is `this.m`: each
    object's covergroup samples the calls on that object
    (`cover_block_method.sv`).  A static method has no object: any call.
  - An instance samples at each trigger while it exists and is started:
    one constructed while X executes samples at the end of X, a stopped
    one does not sample (`cover_block_stop.sv`).  `type_option.strobe`
    does not apply (it is for clocking events, 19.7.1); there is no
    `iff` in a block event expression (A.2.11).
  - Several events joined by `or` sample once per trigger; an event
    written twice (`begin X or begin X`) once; at one trigger, the
    instances are sampled in the order of their construction.
  - A coverpoint expression that calls a function that is a block event
    of the instance being sampled samples the instance again while it is
    sampled: a run-time error (19.8, exit code 3).
* Coverpoints (19.5): the value is converted to the type of the
  coverpoint (the given one, as in an assignment, or the self-determined
  type of the expression).  A guard `iff` of a coverpoint that is false
  skips the coverpoint for the sample; a guard of bins skips the hit of
  these bins.
* Bins (19.5.1): values and ranges, `$` for the lowest and highest value
  of the type; `b[]` has a bin `b[v]` for each distinct value; `b[n]`
  distributes the values (with repetitions, in order) among `n` bins
  `b[0]`...: `count / n` values each and the remaining ones in the last
  bin; with fewer values than bins, the other bins have no values.
  `with (e)` keeps the values for which `e` holds for `item`, before the
  distribution, or after it with `type_option.distribute_first`
  (19.5.1.1); `cp with (e)` takes all values of the coverpoint; a set
  expression takes the elements of an array (19.5.1.2).  A bin without
  values is not a bin (it is not counted, 19.11.1).
* Value resolution (19.5.7): a value of bins is cast to the type of the
  coverpoint.  It is in no bin, with a warning, if it is negative and the
  coverpoint is unsigned, if the cast changes it "under normal comparison
  rules for ==" (a signed value: the type does not have it; an unsigned
  value: it has a bit that is 1 above the width of the coverpoint; so
  `3'b111` is the value -1 of a signed coverpoint of 3 bits; a real: it
  is not an integer), or if it has x or z bits and the bins are not
  wildcard bins.  A range with such a bound that has x or z bits is in no
  bin; a range of which some values are not values of the type keeps the
  others, with a warning (`Cov.resolve`).  The values of an enum are
  values of its base type.
* Automatic bins (19.5.3) of a coverpoint without `bins` declarations:
  for an enum type, a bin `auto[NAME]` for each name; otherwise, with
  `N = min(2^M, option.auto_bin_max)` (64 by default), a bin `auto[v]`
  for each value if `N = 2^M`, else `N` bins `auto[lo:hi]` of `2^M / N`
  values, the last with the remaining values.  A sampled value with x or
  z bits is in none of them.
* `ignore_bins` and `illegal_bins` (19.5.5, 19.5.6): their values are
  removed from the other bins (after the distribution), and they do not
  count for the coverage.  A hit of an illegal bin (whose guard holds) is
  a run-time error, also if the value is in an ignored or another bin:
  as for the other run-time errors of `svsim`, the simulation ends with
  the message and the exit code 3 (the text does not say whether the
  simulation continues).  `default` bins (19.5) get the sampled values
  that are in no other bin (also in no ignored or illegal bin), and do
  not count for the coverage or in crosses; `b[] = default` has a bin
  `b[v]` for each such value that is sampled (19.5.1);
  `illegal_bins x = default` makes them an error.
* Wildcard bins (19.5.4): x, z and `?` bits of the values stand for 0
  and 1; a sampled value with x or z bits is in no wildcard bin.
* Transitions (19.5.2): `(a => b => c)` with sets and ranges, `[* n]`,
  `[* n:m]`, goto `[-> n]` and nonconsecutive `[= n]` repetitions
  (ranges of counts stand for each count), several transitions in a bin,
  and `b[]` with a bin `b[v1=>v2]` for each sequence of single values.
  Every sample of the coverpoint (with a true guard) is a step; a bin is
  hit when one of its sequences is complete with the sample, at most
  once per sample, also when matches overlap.  After `[= n]`, the next
  value completes the transition when it is first sampled (the example
  of 19.5.2: b7 is incremented on the 13th sample only).  A transition
  of the length 0 (`(v)`, `(v [* 1])`) is an error.  A match that has a
  match of a transition of an ignored or illegal bin among its samples
  is not a hit (the ignored `2=>3` removes `1=>2=>3=>4`), and a sequence
  whose every match has one is removed from its bin (`Cov.cleanMatch`).
  `default sequence` bins are incremented with a sample (not the first)
  if no transition bin increments and no transition that was in progress
  is still in progress.
* Crosses (19.6): the cross products of the bins of the coverpoints
  (those that count: not default, ignored or illegal bins), named
  `<b1,b2>`.  A sample hits each product of the bins that its
  coverpoints hit.  User-defined bins select products with `binsof(cp)`,
  `binsof(cp.b)`, `intersect { ... }` (the bins with a value in the
  list; for a bin with transitions, the last values of the transitions,
  19.6.1.1), `!`, `&&`, `||`, parentheses, the name of the cross (all
  products) and `with (e) [matches n]` (19.6.1.2: the products with at
  least `n` tuples of values of their bins, by default 1, for which `e`
  holds with the items of the cross as the values; `matches $`: all
  tuples), and with a cross set expression `e [matches n]` (19.6.1.4: a
  queue of `CrossValType` structures, which have a value for each item of
  the cross, 19.6.1.3; the products with at least `n` tuples of values of
  their bins among the elements of the queue).  The products of
  `ignore_bins` do not count, also not in the
  other bins (19.6.2); a hit of `illegal_bins` is a run-time error, also
  for a product that is ignored (19.6.3).  The products that no
  user-defined bin has are the automatic cross bins (19.6.1).  A cross of
  a variable has an implicit coverpoint with automatic bins, which is a
  coverpoint of the covergroup like the others (19.6).
* Options (19.7, 19.10): `weight` (a negative value, which `svtype`
  rejects in the declaration if it is constant, is a run-time error when
  the covergroup is constructed and when a coverage is computed, so a
  coverage is never computed with one; `cover_err_weight.sv`), `goal`,
  `comment`,
  `name` (by default `SCOPE.cg_N`), `at_least`, `auto_bin_max`,
  `detect_overlap` (a warning for each two `bins` of a coverpoint with a
  common value, or with a common transition), `per_instance`,
  `get_inst_coverage`, `cross_num_print_missing`; type options `weight`,
  `goal`, `comment`, `strobe`, `merge_instances`, `distribute_first`.
  `at_least`, `auto_bin_max`, `detect_overlap` and
  `cross_num_print_missing` set for the covergroup are the default for
  its coverpoints and crosses (Table 19-2); an option of a coverpoint or
  cross in the declaration overrides it.  The type options of a
  declaration are set before the simulation starts.  `goal` has no
  effect, and `per_instance` none either (the report lists every
  instance, which 19.7 permits).
* Coverage (19.11): a bin is covered with `at_least` hits.  The coverage
  of a coverpoint or cross is the percentage of its bins that are
  covered (19.11.1; for a cross, of the user-defined bins that have a
  cross product and the automatic cross bins, 19.11.2); of an instance
  (`get_inst_coverage()`), the average of its coverpoints and crosses
  weighted with their `option.weight`.  The coverage of the type
  (`get_coverage()`, `cg::get_coverage()`, 19.11.3) is the average of
  the instances weighted with their `option.weight`; with
  `type_option.merge_instances`, it is computed on the merged bins (the
  bins of a name of all instances are one bin, with the sum of the hits,
  covered with the largest `at_least` of the instances), weighted with
  the `type_option.weight` of the coverpoints and crosses, and
  `get_inst_coverage()` returns it too unless `option.get_inst_coverage`
  is set.  The optional arguments get the numbers of covered bins and of
  bins (19.8; for a type without merged instances, the sums over the
  instances).  A zero denominator (a coverpoint or cross without bins, a
  covergroup without items that contribute or whose weights are all 0, a
  type without instances) makes the coverage 0 if the weight of the item
  or covergroup is not 0, else 100, with 0 for both numbers of bins, and
  the item or covergroup does not contribute to the coverage above it.
  `$get_coverage()` (19.9) is the average of the types that contribute,
  weighted with `type_option.weight`; it is 100 if there is none.
  `$set_coverage_db_name` and `$load_coverage_db` have no effect (there
  is no coverage database).
* Embedded covergroups (19.4): the instance also sees the properties of
  the object that constructed it (also local and protected ones).
* `--coverage` prints, at the end of the simulation, the coverage of each
  covergroup type and instance and the hit counts of the bins, under the
  names of 19.11.3 (`b[v]`, `b[i]`, `b[v1=>v2]`, `auto[v]`,
  `auto[lo:hi]`, `auto[NAME]`, `<b1,b2>`): a user-defined bin of a cross
  with the number of its cross products, the automatic cross bins that
  were hit, the first `option.cross_num_print_missing` automatic cross
  bins that are not covered (`missing <b1,b2>`), the bins `b[v]` of
  `b[] = default` that were hit, and the comments (`option.comment`,
  `type_option.comment`).

Where the text is silent or ambiguous, and the reading taken:

* 19.5.4 says that a bin value with x or z is matched with `===`;
  19.5.7 b) 3) says that an implementation "shall issue a warning" for
  such a value of bins that are not wildcard bins and that the element
  "shall not participate".  The rule of 19.5.7 is followed, so a sampled
  value with x or z bits is in a default bin or in no bin.
* A default bin also gets sampled values with x or z bits (19.5 excludes
  none of "the values ... that do not lie within any of the defined
  bins").  `b[n] = default` is allowed by A.2.11 and not described: the
  values of the type that are in no other bin are distributed among the
  `n` bins as in 19.5.1.
* A sample that the guard of the coverpoint skips is not a sample of its
  transitions (they are not reset); the guard of a transition bin is
  evaluated when the transition is complete; the transitions of an
  ignored or illegal bin exclude matches whatever its guard is, as its
  values are removed from the other bins.
* A `default sequence` bin: the first sample of a coverpoint is no
  transition; the guards of the other bins are not considered.
* A repetition count is positive, and the first count of a range is not
  larger than the second: 19.5.2 names no count of 0 (a sequence of the
  length 0 is illegal), so other counts are errors.  A transition of a
  single set of several values, `(v, w)`, has one sample and is rejected
  as one of the length 0, like `([v:w])`.
* Automatic bins of a signed coverpoint start with the lowest value.  An
  enum coverpoint has as many bins as names (19.5.3), which is also the
  denominator of its coverage (the equation of 19.11.1 has
  `MIN(auto_bin_max, 2^M)`).  `auto_bin_max = 0` makes no bins; a
  negative value is an error.
* The weight that decides between 0 and 100 for a zero denominator is
  `option.weight` for `get_inst_coverage` and `type_option.weight` for
  `get_coverage`.  Instances (and items of instances) with a zero
  denominator are left out of the average of the type.  The numbers of
  bins of `get_coverage` with merged instances are those of the merged
  bins.
* 19.7 says that options set at the covergroup level are defaults for
  the coverpoints and crosses, which can overwrite them.  `at_least` and
  `cross_num_print_missing` assigned through a handle after the
  construction are set for the coverpoints and crosses that follow the
  default: not for one that sets the option in its declaration, nor for
  one whose option was assigned a value other than the default
  (`cover_option_default.sv`).  One that was assigned the value of the
  default follows it again.
* A user-defined bin of a cross is "significant" (19.11.2) if a cross
  product is left after the ignored and illegal ones are removed.  A
  `with` expression of a bins selection takes the last values of the
  transitions of a bin with transitions, as `binsof` does.
* A range `[b1:b2]` with `b1 > b2` has no values (with a warning); a
  range with real bounds has the integers between them (19.5.7 gives
  the rule for the values of a range that the type does not have).
* The bounds of a range `[b1:b2]` of bins have their own values; the
  values of the range are compared as signed numbers if both bounds are
  signed (19.5.7 speaks of single values).  In a wildcard bin, a bound
  with x or z bits stands for its lowest (first bound) or highest value.

Not supported: a coverpoint of a signal of a clocking block (19.5;
`svsim` has no clockvars, 14.3); function declarations in a cross
(19.6.1.4), which `svtype` rejects (see
`elaboration/README.md`); the coverage database.  Reported as
unsupported when the covergroup is constructed (implementation limits):
a `with` expression on more than 2^20 values or tuples of values, more
than 65536 bins of a coverpoint, more than 2^20 cross products, more
than 4096 sequences of a transition bin, an element of a cross set
expression that is in more than 2^20 cross products, and a wildcard
value with more than 12 x, z or `?` bits above a bit that is 0 or 1.
The limits are checked before the values, bins or sequences are built
(`cover_seq_limit.sv`: `b[] = ([0:4095] [* 2:4096])` is rejected at
once).
A covergroup declared in a module has a type in each instance of the
module; a hierarchical reference that names it from outside, e.g. `new`
for `a.c` from the parent of two instances of the module of `a`, is
reported as unsupported, as `svsim` does not know which of these types
is meant.

## Assertions

Immediate assertions (`assert`, `assume`, `cover`): a false or unknown
condition executes the `else` statement; without one, the elaborator adds
`$error("assertion failed")` (16.3), which prints `file FILE line LINE: Error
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
`file FILE line LINE: Error at time T in SCOPE: assertion LABEL failed` (or runs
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
`$past` with gating, sampled value functions outside of assertions) are
reported as `unsupported` and the assertion is ignored (exit code 3).

Local variables of sequences and properties and sequence match items
(16.10, 16.11): each thread of an attempt (a match of a sequence with its
own copy of the variables, `AssertLv.lean`) carries the values of the
local variables, which flow through the sequence operators as in 16.10:
`##`, repetition and the consequent of `|->`/`|=>` get the values at the
end of the left operand, `or` branches start with the same values, `and`,
`intersect` and `within` combine the assignments of both operands, and
each match of the antecedent is checked on its own.  `(s, v = e, v++,
f(...))` runs its items at the end tick of each match of `s`; variables are
initialized at the start of their sequence or property (declaration with
an initial value, or the default value of the type), and `local input`
formal arguments with a data type are initialized with the actual
argument (an untyped formal, or `local output`, stands for the actual
variable).  Expressions with local variables are evaluated at the end
tick of the thread with the sampled values of their other operands.
Limitations: a sampled value function (`$past`, `$rose`, ...) of an
argument that reads a local variable is `unsupported`; the condition of `c throughout s` sees the
variables at the start of the attempt of `s`; subroutines called by an
expression with local variables read current, not sampled, values; a
subroutine call as a match item runs for the matches that end at the
current tick only (attempts are evaluated again at every tick), so it runs
once for each match, but not again if the match is found again by another
operand of the same attempt; tasks that consume time are not supported as
match items.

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
| values enumerated for a `with` expression of bins, or cross products of a cross | 1,048,576 | `unsupported: ...` |
| bins of an array of bins `b[]`/`b[n]`, or automatic bins of a coverpoint | 65,536 | `unsupported: ...` |
| sequences of a transition bin (after the expansion of repetitions and, for `b[]`, of sets) | 4,096 | `unsupported: ...` |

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

* Randomization (see "Randomization" above): random variables of real
  types and of unpacked structures, functions with random arguments in
  constraints (18.5.11), powers with a random base, random keys of
  associative arrays, a conditional `disable soft`, `std::randomize` of a
  part of a variable, and `rand_mode` of an element of an array are not
  supported.  The size of an array inside a random array is not changed.  With
  `solve`-`before`, soft constraints and distributions, the distribution
  of the values is only approximately that of the standard.
* The `process` class (9.7: `self`, `status`, `kill`, `await`, `suspend`,
  `resume`), clocking blocks, program semantics (reactive regions),
  `$readmem*`, file I/O, VPI, and arrays of module instances are not
  supported; a call of a built-in method of a class that is not simulated
  is `unsupported` (exit code 3).
* Covergroups (see "Covergroups" above): function declarations in a
  cross are rejected by the type checker (19.6.1.4); a coverpoint of a
  signal of a clocking block is not
  simulated (no clockvars).  Reported as `unsupported` (exit code 3)
  when the covergroup is constructed: the implementation limits listed
  above.  Run-time errors (exit code 3, as for the other run-time errors
  of `svsim`): a hit of an illegal bin (19.5.6, 19.6.3), and, when the
  covergroup is constructed with a value that is not a constant, a
  number of bins or a `matches` number that is not positive, a
  transition of the length 0, repetition counts `n:m` with `n > m`, a
  negative weight or `auto_bin_max`.  There is no coverage database:
  `$set_coverage_db_name` and `$load_coverage_db` have no effect, and
  `goal` and `per_instance` have none either.  A covergroup embedded in
  a class is declared once (as its class is).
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
  `disable fork`, nonblocking
  event triggers `->>`, tagged unions and tagged patterns, enum names with x/z values, `randsequence`, bidirectional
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
