# svsim: an event-driven SystemVerilog simulator

`svsim` simulates IEEE 1800-2023 SystemVerilog designs.  It reuses the
preprocessor, parser and type checker of this project: every expression is
evaluated at the `final` type (width, signedness, 2/4-state) computed by the
elaborator (11.8.2), so evaluation is width-directed and does not repeat the
type rules.

```
lake build
.lake/build/bin/svsim [options] [--top NAME] [--max-time T] FILE...
```

The files form one compilation unit, as with `svtype`. The options for
include directories, macros, the standard and top-level parameters
(`-P [TOP.]NAME=VALUE`) are those of `svtype`; see the top-level README.  Without `--top`, the
top-level units are the modules and programs that are not instantiated
anywhere.  `--max-time T` stops before the first time step after `T`.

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
| `Sim.lean` | the scheduler |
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

## Scheduling model (4.4)

Each time step runs the Active region, then the Inactive region (`#0`), then
the NBA region (nonblocking updates), repeating while events remain; then the
Postponed region (`$strobe`, `$monitor`); then time advances to the next
entry of the time wheel.  Processes are run one at a time until they
suspend; a process woken by an event is appended to the Active region (waiters
are woken in the order in which they started waiting).

* Processes: `initial`, `always`, `always_ff` (a `forever` loop),
  `always_comb`/`always_latch` (run once at time 0, then on a change of any
  signal read and not written), `final`, forked processes.
* Continuous assignments, net declaration assignments and port connections are
  re-evaluated when an operand changes; `assign #d` and nets with delays
  schedule the update `d` units later (transport delay).  With two or three
  delays (rise, fall, turn-off, 10.3.3), the delay is chosen by the new
  value: fall for 0, turn-off (by default the smaller of rise and fall) for
  z, rise otherwise.
* Ports: a port connected to a whole net or variable of the same width is
  collapsed with it; otherwise the connection is a continuous assignment from
  the parent expression to the port (`input`, `inout`) or from the port to the
  parent lvalue (`output`).  Interface ports bind to interface instances.
  Non-ANSI ports with port expressions (`.x(e)`, `{a, b}`, `a[i:j]`) are a
  port signal with continuous assignments to and from the expression inside
  the instance; empty ports connect nothing.
* Event controls `@(e)`, `@(posedge e)`, `@(negedge e)`, `@(edge e)`, `or`/`,`
  lists, `iff`, `@*`, named events (`->`), `#delay`, `wait (c)`,
  intra-assignment delays, event controls and `repeat (n) @(e)` (also of
  nonblocking assignments, whose update is scheduled when the event control
  completes), `fork`/`join`/`join_any`/
  `join_none`, `disable` of named blocks.
* Time is a natural number of time units; `` `timescale `` and the units of
  time literals are ignored.

## Statements, expressions and data

* Blocking, nonblocking (with delay) and operator assignments; `++`/`--`;
  `if`, `case`/`casez`/`casex`/`case inside`, `for`, `while`, `do`-`while`,
  `repeat`, `forever`, `foreach`, `break`, `continue`, `return`.
* Functions and tasks with input/output/inout arguments (copy-in/copy-out),
  default arguments (also for omitted arguments `f(a, , c)`), recursion.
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
  x is coerced to 0 only when stored in a 2-state variable or cast):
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
  stdout.  Format specifiers `%d %b %o %h %x %s %c %t %m %e %f %g %p %%` with
  widths (`%0d`, `%5d`, `%-5d`, `%.2f`); `%t` uses a minimum width of 20 as
  without `$timeformat`.
* System functions: `$time`, `$stime`, `$realtime`, `$random`, `$urandom`,
  `$urandom_range` (a deterministic linear congruential generator),
  `$signed`, `$unsigned`, `$bits`, `$clog2`, `$size` and the other array
  queries (first dimension), `$countones`, `$countbits`, `$onehot`,
  `$onehot0`, `$isunknown`, `$itor`, `$rtoi`, `$realtobits`, `$bitstoreal`,
  the math functions, `$sampled`, `$sformatf`, `$typename`.

## Assertions

Immediate assertions (`assert`, `assume`, `cover`, also deferred ones, which
are treated as immediate): a false or unknown condition executes the `else`
statement, or prints `file:line:col: assertion failed at time T`.  Deferred
assertions as module items are evaluated like `always_comb`.

Concurrent assertions (module items and procedural ones): at every clocking
event of the assertion, the operands are sampled with the values they had
at the beginning of the time step (Preponed region, 16.5.1), and a new
attempt starts.  Pending attempts are re-evaluated on the sampled trace at
each tick; a failure prints
`file:line:col: assertion LABEL failed at time T` (or runs the `else`
statement), a success runs the pass statement.  Supported: Boolean
expressions, `##n`, `##[m:n]`, `##[m:$]`, `[*n]`, `[*m:n]`, `[*m:$]`,
`[->n]`, `[=n]` (of Boolean operands), `and`, `or`, `intersect`, `within`,
`throughout`, `first_match`, `not`, `|->`, `|=>`, `#-#`, `#=#`, `implies`,
`iff`, `if`/`else`, `nexttime`, `always`, `eventually`, `until` and
`until_with` (strong and weak forms), `$past(e[, n])`, `$rose`, `$fell`,
`$stable`, `$changed`, `disable iff` (evaluated at each tick and whenever its
operands change; it cancels the pending attempts), named sequences and
properties (expanded by the elaborator), default clocking and default
disable.  Unsupported constructs (multiple clocks, `accept_on`/`reject_on`,
`$past` with gating, sampled value functions outside of assertions, local
variables of sequences and properties and sequence match items, 16.10,
16.11) are reported as `unsupported` and the assertion is ignored (exit
code 3).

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
  format string, ...) pass one less; the other functions pass it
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
* The exponent of `%e` is searched in at most 400 steps (the decimal
  exponent of a finite double is within ±324); for an infinite value,
on which the search did not end before, `%e` prints `inf` with the
exponent `e+400`.

## Limitations

* Classes, constraints, randomization, clocking blocks, program semantics
  (reactive regions), `$readmem*`, file I/O, VPI, and arrays of module
  instances are not supported; using a class object or calling a static
  method of a class (also in a parameter value) is a runtime error.
* These constructs are type-checked but reported as `unsupported` (exit
  code 3) when executed: calls of DPI imported subroutines, `wait fork`,
  `disable fork`, `randomize(...) with`, `std::randomize`, nonblocking
  event triggers `->>`, tagged unions and pattern matching, shallow copies
  `new obj`, enum names with x/z values, `randsequence`, bidirectional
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
* `ref` arguments are copied in and out.
* Delays are transport delays; there is no inertial cancellation.
* `unique`/`priority` violations are not reported.
* Attempts of concurrent assertions that are still pending at the end of
  simulation are dropped (weak semantics also for strong operators).
* Hierarchical references are typed with the elaborated scope of the target;
  references into generate blocks of differently parameterized instances of
  the same unit may be typed with the wrong instance's types.
* Width rules of `%d`/`%h` padding follow the common simulator conventions
  approximately.
