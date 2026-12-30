# svsynth: partial synthesis into a word-level RTL netlist

`svsynth` translates the synthesizable subset of an elaborated
SystemVerilog design into a flattened word-level RTL netlist: named
signals with widths, a DAG of combinational word-level operators, and
drivers (combinational assignments, edge-triggered registers with
asynchronous controls, latches).  It reuses the preprocessor, parser, type
checker and the elaboration of `svsim` (`simulation/Elaborate.lean`): the
input is the tree of `InstNode`s with every generate construct expanded
and every parameter known, and every expression carries the `final` type of
11.8.2, so the translation is width-directed like `svsim` and does not
repeat the type rules.

```
lake build
.lake/build/bin/svsynth [options] [--top NAME] [--json] [--stats] [--quiet] [--sim FILE] FILE...
```

The options for include directories, macros, the standard and top-level
parameters are those of `svtype` (see the top-level README).  Without
`--top`, the top-level module is the module that is not instantiated; there
must be exactly one.  With `--top NAME`, the other modules that `NAME` does
not instantiate are not part of the design (23.3.1): they are not checked
with their default parameter values (a module whose type parameter
defaults to `logic` is valid only with an override).  `--json` prints the netlist as JSON instead of text,
`--stats` prints statistics instead of the netlist, `--quiet` prints no
netlist (only the diagnostics), and `--sim FILE` runs the stimulus `FILE`
on the netlist (see "Evaluator").

Exit codes: 0 the design was synthesized completely; 1 error in the input
(preprocessing, parsing, type checking, elaboration); 2 usage; 3 internal
error (the netlist is not well-formed, `Rtl.checkDesign`); 4 partial: at
least one construct was not synthesized (a `synthesis error`), or there
is a combinational loop.  The netlist is printed also for exit code 4: the
constructs that were not synthesized are left out (their targets are
undriven and tied to 0).

Diagnostics go to stderr, one per line, as
`FILE:LINE:COL: synthesis error|warning: INSTANCE: MESSAGE`.  The
position is that of the item when the parse tree has one (instances,
gates, UDP instances), else of the module of the instance (the annotated
expressions and statements carry no positions); `INSTANCE` is the
hierarchical path of the instance.  Errors are constructs that are not
synthesized; warnings are constructs that are synthesized with the usual
synthesis interpretation (1364.1), or ignored as synthesis tools do
(delays, system tasks, assertions).

## Files

| File | Contents |
|---|---|
| `Rtl.lean` | the netlist data structure; operator semantics (`evalOp`); well-formedness `WF`, the checker `checkNodes` and its soundness proof, the driver check; statistics |
| `Netlist.lean` | netlist construction with hash-consing, constant folding and peephole simplification (`Net.node`) |
| `Synth.lean` | synthesis state: scopes, variables (flattened aggregates), the symbolic state of a procedure, reads and writes |
| `Lower.lean` | expressions, lvalues, statements, subroutine inlining, loop unrolling (symbolic execution) |
| `Design.lean` | items: continuous assignments, procedures (`always*`, `initial`), gates, instances, ports; driver merging |
| `Print.lean` | the text and JSON formats |
| `Eval.lean` | scheduling, combinational loop detection, the cycle-based evaluator, stimulus files |
| `Main.lean` | the `svsynth` executable |

## The netlist (`Rtl.lean`)

A `Design` has

- `sigs`: signals with a hierarchical name relative to the top-level
  module (`u1.g[0].q`, `mem[3]`, `s.f`) and a width; the ports of the top
  module are marked `input` or `output`;
- `nodes`: combinational operators over bit vectors, in topological order
  (the operands of node `i` are nodes `< i`), each with a width of at
  least 1;
- `drivers`: each drives the bits `[lo, lo + width)` of one signal and is
  `comb n` (the value of node `n`), `reg clk pos d arst` (an edge-triggered
  register) or `latch en d`;
- `arrays`: the flattened unpacked arrays (for the statistics).

The operators (`Op`) are `const`, `sig` (read a signal), `not`, `neg`,
`redand`, `redor`, `redxor`, `and`, `or`, `xor`, `add`, `sub`, `mul`,
`udiv`, `sdiv`, `umod`, `smod` (operands and result of one width), `eq`,
`ult`, `ule`, `slt`, `sle` (1-bit result), `shl`, `lshr`, `ashr` (unsigned
amount of any width), `pow` with the signedness of base and exponent
(Table 11-4), `mux c a b` (1-bit `c`), `concat` (most significant first),
`extract a lo`, `zext`, `sext`, `repl n a`, and `amux i [a0, ...] d` (element
`i` of a flattened array, `d` if `i` is out of range).  Operators carry no
signedness: every signed operation is a separate operator, and every
extension or truncation that the annotations imply (11.6, 11.8.2) is an
explicit `zext`, `sext` or `extract`.  Integral operators of 11.4 map as
follows: arithmetic `+ - * / % **` and unary `-` at the final width;
bitwise and reduction operators; logical operators on the truth values
(`redor`); relational and equality operators (also `=== !==` and
`==? !=?`, see "4-state values") on operands extended to a common width,
signed only if both are signed (11.8.1); shifts (`<<<` is `shl`, `>>>` is
`ashr` for a signed result); `?:`, concatenation, replication, streaming
operators with constant slice sizes, `inside`.  Division by zero gives all
ones and the remainder by zero gives the dividend (the usual hardware
semantics; 1800 gives x).  `evalOp` is the semantics of every operator, and
`evalOp_lt` proves that its result fits in the width of the node.

A register `reg clk pos d arst` takes the value of node `d` on the rising
(`pos`) or falling edge of the 1-bit node `clk`.  `arst` is a list of
asynchronous controls in priority order: on an edge of the clock, or when
the 1-bit node `cond` of a control becomes active (1 if `high`, else 0),
the first active control gives the new value (node `val`, which may be the
register itself for a control that only holds the value), otherwise `d`.
This is the behavior of the simulation of the template of 1364.1 5.2.2.
A clock enable is a `mux` in `d`.  A latch is transparent while `en` is 1;
`en` has 1 bit or one bit per bit of the latch.  Registers and latches may
have an initial value (`init`).

`WF` is the well-formedness of the nodes: operand indices are smaller than
the node index, operand widths match the operator, constants fit their
width, signals exist with the width of the `sig` node.  `checkNodes`
decides it (`checkNodes_sound`: `checkNodes ns ss = true → WF ns ss`).
`checkDrivers` checks that the drivers reference existing nodes of the
right widths and partition the bits of every signal that is not an input.
`svsynth` runs `checkDesign` on every netlist (exit code 3 on a failure).

### Design decisions

- **Flattened netlist.** Instances are flattened into hierarchical names;
  this is what equivalence checkers, model checkers and simulators of
  netlists consume, and it makes every signal of every instance visible
  for the validation against `svsim`.
- **Flattened memories.** An unpacked array (and an unpacked structure)
  becomes one signal per element (member).  A read with a variable index
  is an `amux`, a write with a variable index is a conditional write of
  every element.  This keeps the netlist a pure word-level DAG with
  registers and latches (no memory primitive with ports, whose number is
  not known before all procedures are seen), and multi-dimensional arrays
  and arrays of structures need nothing special.  The price is size:
  arrays are limited to 4096 elements (larger ones are reported).
- **2-state values.** The netlist is 2-state.  x and z bits of constants
  are don't-care values and synthesized as 0 (warning), as in 1364.1
  (5.1, 5.2); `===`/`!==` are `==`/`!=`; in `casez`, `casex`, `case ...
  inside` and `==?`/`!=?`, z (and `?`) bits of the labels, x bits of `casex`
  labels, and x/z bits of the right operand of `==?` are wildcards
  (12.5.1, 11.4.6); a `case` label with x or z bits never matches.
  Uninitialized registers start at 0 in the evaluator.
- **Multiple drivers.** Each bit has one driver.  A bit with two drivers
  (two continuous assignments, two procedures, an assignment and a port)
  is an error and only the first driver is kept; resolution of nets with
  several drivers (`wand`, `wor`, tri-state) and strengths are not
  synthesized.  A variable that several procedures use only as a
  temporary (written before it is read, on all paths, with blocking
  assignments) gets a warning and the value of the first procedure.
  Undriven bits are tied to 0 (warning, if they are read or are outputs;
  in the model-checking mode of the EBMC bridge they are free instead, see
  `bridge/README.md`);
  a variable that is never written but has an initial value is a
  constant (a ROM).

## Synthesized subset

- **Continuous assignments and nets** (10.3, 6.5, 6.6): also net
  declaration assignments, implicit nets (6.10), `supply0/1`; the delays
  are ignored (warning).  The left-hand side can be a concatenation of
  variables, part-selects with constant bounds and members.
- **Combinational procedures** (`always_comb`, `always @*`, `always
  @(a or b)`; an incomplete sensitivity list gets a warning, 1364.1 5.2.1)
  are symbolically executed: every variable gets the value at
  the end of the procedure as a function of the values at its start.
  `if` and `case` merge the branch values with `mux`; `unique`/`priority`
  are ignored; a `case` whose items cover all values of the expression
  (checked by enumeration for expressions of up to 12 bits) has no
  "no match" path.  Variables that are not written on all paths become
  latches (warning: latch inferred).  Loops (`for`, `while`, `do while`,
  `repeat`, `foreach`, `forever` with `break`) are unrolled as long as
  their condition is a constant, at most 262144 iterations per procedure;
  `break`, `continue` and `return` are path conditions.  Functions and
  tasks without timing controls are inlined (up to a call depth of 64);
  the formals of `ref` and `const ref` arguments are aliases of the
  actuals (13.5.2: a variable, an element with constant indices, a
  member; an actual that is anything else, such as an element selected
  by a variable index, is reported).  The other formals and the locals of
  an automatic subroutine, and the locals declared `automatic` and the
  loop variables (12.7.1, 12.7.3) of a static one, are temporaries, fresh
  at each call.  A static variable of a block of a procedure that is read
  before it is written in an activation would keep its value from the
  previous activation: this is reported.
- **Static subroutines** (13.3.1, 13.3.2, 13.4.2): a function or task of a
  module, interface, program, package or `$unit` without `automatic` (and
  not in a unit declared `automatic`) is static.  Its formals (other than
  `ref` ones), its result variable (13.4.1) and its locals that are not
  declared `automatic` are its static variables, as are the locals
  declared `static` in an automatic subroutine.  Each exists once per
  instance of the declaring scope (`u1.cnt.cnt` and `u2.cnt.cnt` for two
  instances of a module, one for a package: `pkg::f.k`), and keeps its
  value between calls and clock cycles.  A static variable is a variable of
  the declaring scope, named `<scope>.<subroutine>.<variable>` (`f.blk.k`
  in the named block `blk`): every call writes it in execution order
  within its procedure (a call that is not executed, such as one in the
  other branch of an `if`, does not), and between procedures and time
  steps it holds its value as any variable that procedures assign, so it
  becomes a register, combinational logic or a latch, and a static
  variable written by calls in several procedures has several drivers,
  which is reported like any variable written by several procedures.  Its
  initializer is its initial value, executed once at time 0 (6.21, 6.8),
  not at each call; a call in an `initial` procedure gives initial values
  like the other assignments there.  Only a static variable that a call
  may read before the call writes all its bits gets signals; the others
  (inputs, which each call writes first; a result variable that each call
  assigns before it reads it) stay temporaries.  This is decided once,
  before synthesis, from the body of the subroutine (`Design.slotReads`),
  by a conservative analysis of the paths of one call: a variable counts as
  written after an assignment to the whole of it (also `++`, an operator
  assignment, the copy-out of an output argument of a call, and `return`
  for the result variable), on all branches of an `if` or `case`; the
  writes in a loop, which may run zero times, in a fork-join block, and
  in a block that `disable` may leave do not count after it; a write of a
  part (`rev[i] = ...`) does not count, and any read of the variable or of
  a part of it, the copy-out of an output formal and the value of a
  function at the end of the call are reads.  The first argument of
  `$bits` and of the other type and array query functions (20.6, 20.7) is
  not read.  So a variable that a call writes bit by bit before it reads
  it, and one that a procedure writes in one call before another call
  reads it, get signals, which hold values that no call reads.  A variable with an initializer gets its
  signals when the subroutine is declared; the others when a procedure
  first uses them, so a subroutine that no procedure calls adds no
  signals.  A procedure that writes such a variable before it reads it
  uses it as a temporary: written by several procedures, it is reported
  with a warning only, as for the variables of the scope.  A call outside
  of a procedure (a continuous assignment, a port connection, a concurrent
  assertion, an immediate assertion that is a module item) may use static
  variables only as temporaries: one that reads the value of a variable
  that keeps its value from before the call is reported, and one that
  writes it is reported if a procedure reads its value from before (the
  call would change it at times that synthesis does not model).  A
  constant function call (13.4.3, in a parameter value, a range or another
  constant expression) gets fresh variables, initialized as at the start
  of the simulation: it does not see or change the values of other
  calls.  A delay or an intra-assignment timing control in a static task is
  reported: its calls could overlap in time and share its static variables
  (event controls and `wait` inside procedures are not synthesized
  anyway).  svsynth does not resolve hierarchical references to the
  variables of subroutines (`cnt.k`): they are reported.  Tests:
  `regression/verilog-rtl/static-functions/`.
- **Clocked procedures** (`always_ff`, `always @(posedge clk ...)`): the
  values of the nonblocking (and blocking) assignments at the end of the
  procedure are the inputs of registers.  With several edges in the event
  list, the procedure must follow the template of 1364.1 5.2.2: an `if`
  (or `else if` chain) at the top whose conditions are the asynchronous
  controls (the event signal for `posedge`, its negation for `negedge`);
  the last `else` is the clocked behavior.  A register that the branch of
  a control does not assign holds its value while that control is active
  (a control without a value).  Variables written with both blocking and
  nonblocking assignments in one procedure are reported.  A clock may be
  any 1-bit expression of the event list (derived clocks become nodes).
- **Latch procedures** (`always_latch`): variables not assigned on all
  paths are latches with the "assigned" condition as the enable;
  variables assigned on all paths are combinational (warning).
- **Initial procedures** give initial values: the values that an
  `initial` procedure without timing controls assigns are the initial
  values of the variables (registers and latches get `init`, variables
  that are never written become constants); initial procedures with
  timing controls are testbench code and ignored (warning).  Variable
  declaration initializers are initial values likewise, before the
  initial procedures (6.8).  Values that are not constant expressions are
  evaluated at time 0, in order: a variable read has its initial value so
  far (`initial n = 0; initial n = n + 1;` gives 1), a net or variable
  with a constant continuous driver has that value, and other variables
  the default value 0 (x is 0).  An initial value that depends on the
  value at time 0 of an input of the design, of a variable or net with
  another continuous driver or of a latch (`const logic c = i;`, 6.20.6)
  is reported (`synthesis/tests/err_init.sv`).
- **Instances** (23.3) are flattened; ports are connected by continuous
  assignments (inputs: the actual drives the port; outputs: the port
  drives the actual), also non-ANSI port expressions.  An input port
  with a default value (23.2.2.4) that is omitted from the connections
  (not named, after the last ordered connection, or not declared in the
  parent with `.*`) is driven by the default value; `.a()` and a blank
  ordered connection leave it unconnected (23.3.2).  Hierarchical
  references downwards (`u1.x`) are resolved, also for writes.
  The instances that bind directives add (23.11) are instances of their
  target scopes in the elaborated hierarchy (see "Bind directives" in
  `elaboration/README.md`), and are flattened like the others
  (`u1.chk.x`, `synthesis/tests/bind.sv`); in the model-checking mode of
  the EBMC bridge, the assertions of a bound module are properties
  (`u1.chk.p0`).  The rules of 23.11 (where a directive may be written,
  what the bound instance sees, defparams below it, references to its
  parameters) are checked by the elaboration.
- **Interfaces** (25): an interface instance is flattened like a module
  instance (its signals are named `bus.sig`), with its nets and
  variables, continuous assignments, procedures, generate blocks, nested
  interface instances and its own interface ports.  An interface port
  (ANSI `I.mp p`, `I p` or generic `interface p`; non-ANSI `I p;` or
  `I.mp p;` in the body) names the interface instance that it is
  connected to: `p.sig` is the signal of that instance, also through
  several levels of port passing and through a modport selection at the
  instance (`.p(bus.mp)`).  Parameterized interfaces use the
  specializations of the elaboration (the port of a module takes the
  parameters of the connected instance, 23.10, 25.3).  Modport directions
  are checked by the elaboration; synthesis needs no direction (each
  signal is driven where it is assigned).  Subroutines of an interface are
  inlined when called through a port or an instance name (`p.f(x)`,
  modport `import`, 25.7).  Hierarchical references into interface
  instances, also upwards from the top (`top.bus.sig`, 23.8), are
  resolved.
- **Gates** (28.4, 28.5) `and`, `nand`, `or`, `nor`, `xor`, `xnor`, `buf`,
  `not` are operators.
- **Types**: integral types of any width (packed arrays, packed structures
  and unions, enums), unpacked arrays with constant ranges and unpacked
  structures (flattened), with assignment patterns (10.9) and unpacked
  array concatenation.  `$signed`, `$unsigned`, `$clog2`, `$bits`,
  `$countones`, `$onehot`, `$onehot0`, `$isunknown` (0) and the array query
  functions with constant arguments are evaluated or synthesized; casts
  (6.24) are explicit extensions or truncations.

## Not synthesized (reported)

Each of these is a `synthesis error` (exit code 4) unless noted:

- tri-state primitives, switches, pulls (28.6-28.8) and user-defined
  primitives (29): their outputs are not resolved logic functions in a
  2-state netlist; `inout` ports (treated as inputs) and `ref` ports
  (of modules; `ref` arguments of subroutines are synthesized);
  arrays of gate instances;
- interface ports of the top module (only an interface instance in the
  design gives the signals of a port), unconnected interface ports,
  virtual interfaces (25.9; dynamic references), arrays of interface
  instances and interface port arrays (rejected by the elaboration, like
  arrays of module instances), `interconnect` (6.6.8),
  user-defined nettypes (6.6.7), classes (8), `real`, `string`, `event`,
  `chandle` variables, dynamic arrays, queues, associative arrays;
- procedures with timing controls other than the event control at the
  start (`#`, `@`, `wait` inside, `fork`), `always` without an event
  control, procedural continuous assignments (`assign`/`force`, 10.6),
  `disable`;
- loops whose condition is not a constant after unrolling, loops that
  exceed the iteration limit, recursion deeper than the call limit;
- actuals of `ref` arguments that are not a variable, an element with
  constant indices or a member (`synthesis/tests/err_ref.sv`); initial
  values that depend on inputs or continuous drivers at time 0 (see
  "Initial procedures");
- writes with nested variable selects (`a[i][j] = ...` with both
  variable) and continuous assignments to elements selected by a variable
  index;
- multiple drivers (see above), asynchronous controls that do not follow
  the template of 1364.1 5.2.2, combinational loops (see "Evaluator");
- `$readmemh`/`$readmemb` (memory initialization from files), DPI
  functions;
- an instance with a port, variable or net (also in its generate blocks)
  wider than 2^20 bits, for example `logic [W-1:0]` with an `int unsigned`
  parameter `W = 0` (2^32 bits): the instance is not synthesized
  (`synthesis/tests/err_wide.sv`).

Ignored with a warning: delays, system tasks such as `$display`,
immediate and concurrent assertions (recorded as properties in the
model-checking mode of the EBMC bridge, `bridge/README.md`), `final`
procedures, clocking blocks (also in interfaces), and covergroups (19;
`regression/verilog-rtl/covergroup/synth_covergroup.sv`): covergroup declarations (also in
packages), variables of covergroup types with their initializers, and the
statements that construct, sample or configure an instance (`c = new(...)`,
`c.sample(...)`, `c.stop()`, `c.option.at_least = 2`,
`cg::type_option.weight = 2`).  The rest of the design is synthesized;
the EBMC bridge does the same.  A covergroup handle or a coverage value
that is used in other logic (`if (c == null)`, `x = c.get_coverage()`) is
a synthesis error, as class handles and reals are.  So that skipping a
statement of a covergroup does not skip a side effect, these are
synthesis errors (`regression/verilog-rtl/covergroup/err_cover_effects.sv`):
`get_coverage` and `get_inst_coverage` (of an instance, a coverpoint, a
cross or the type) with arguments, which write them (19.8); a skipped
statement or initializer whose skipped parts may have a side effect (the
arguments of a method or of `new`, the value assigned to a handle or
option, the indices of the handle, as in `cs[i++].sample()`); and the
construction of a covergroup whose declaration has a part with a possible
side effect, which its construction and sampling would evaluate: the
default values of its arguments and of the arguments of `sample`, the
clocking event with its `iff` guards, the options, and the expressions,
guards and bins of its coverpoints and crosses (19.3, 19.5, 19.6, 19.7).
The constructions of covergroups in the initializer of an array or a
structure of handles are checked as well.  A covergroup with a
block event expression `@@(begin X or end Y)` (19.3) is skipped like the
others (`synth_covergroup.sv`): its names denote blocks and subroutines, which
are not evaluated, so they are no part of this check.  A covergroup that
is never constructed is not checked.  A part may have a side effect if it
has an assignment, increment or decrement operator on a variable that is
not local to the function being checked, `new`, a call of a task, of a
method, of a system function other than the pure ones (`$bits`, `$clog2`,
`$signed`, `$countones`, `$size`, the conversion and math functions, the
sampled value functions of 16.9.3, `$sformatf`, `$time`,
`$get_coverage`, ...), of a built-in method other than those of enums,
strings and arrays that only read the object (`name`, `len`, `size`,
`sum`, `find`, ...), or of a function that may have one or that has an
output, inout or ref argument.  A function called without parentheses
(13.5.5) is a call too.  The body of a called function is
analyzed: the variables local to it are those whose writes no later call
can observe: its arguments (each call writes them before its body runs;
svsynth does not resolve hierarchical references to them), its automatic
variables (all variables of an automatic function, those declared
`automatic`, and loop variables, 12.7), the result variable of an
automatic function, and a static variable (13.3.1, 13.3.2: the result
variable of a static function, a local of a static function not
declared `automatic`, a local declared `static`) whose value from a
previous call no call reads: one that does not keep its value, by the
analysis that decides which static variables get signals (see "Static
subroutines" above), so that the two agree.  Writing any other static
variable of a function is a side effect, since a later call may read it
(`regression/verilog-rtl/covergroup/err_cover_static.sv`: `cnt++` on the
result variable, `return acc + v;`, a static local of an automatic
function; `err_cover_static2.sv`: a result variable that a path without
`return` reads, and variables written on both branches of an `if` or
after another statement before they are read); so is writing a static
variable of a type that synthesis does not have.  The initializer of a static variable is executed once at
time 0, not by the call, so it is no part of the call.  The
default values of the arguments of the function count as its parts.  Printing system tasks in a function are ignored, as
everywhere in synthesis; any other statement that synthesis does not
analyze (a fork, a timing control, an assertion, ...) counts as a side
effect, and so does a recursive function (its calls are nested too
deeply for the analysis).  Parts that only read variables, parameters
and constants, or call functions without side effects, are skipped with
the warning.  The covergroups are those of the type
checker, whose names are qualified by the scope of the declaration
(`elaboration/README.md`), so a class, package or covergroup of the same
name in another scope is not taken for one
(`cover_names.sv`, `err_cover_names.sv`).  The
diagnostics of statements have the position of the module, as for the
other constructs of procedures.
Ignored silently: `specify` blocks, timing checks, `timeunit`, `defparam`
and `bind` (already applied by the elaboration).

## Output format

The text format has one item per line:

```
design NAME
  input|output|signal NAME : WIDTH
  array NAME : ELEMENTS x WIDTH
  %I : WIDTH = OP ARGS
  assign TARGET = %N
  dff TARGET = %D @(posedge|negedge %C) [arst(%C=0|1: %V)]... [init W'hX]
  latch TARGET = %D en %E [init W'hX]
end
```

Signals are listed in declaration order (ports first), nodes in
topological order, drivers in the order of the source.  `TARGET` is a
signal name, or `NAME[HI:LO]` for a driver of a part of a signal.  Node
arguments are node references `%N`, except `const W'hX` (a hexadecimal
value), `sig NAME`, `extract %A LO`, `repl N %A` and `amux %I [%A, ...]
%D`.  For example (`synthesis/tests/ff.sv`):

```
design ff
  input clk : 1
  input rst_n : 1
  ...
  %0 : 1 = sig clk
  %1 : 1 = sig rst_n
  %2 : 1 = sig en
  %3 : 4 = sig d
  %4 : 4 = sig q1
  %7 : 4 = mux %2 %3 %4
  %8 : 4 = const 4'h9
  ...
  dff q1 = %7 @(posedge %0) arst(%1=0: %8)
  dff q3 = %15 @(negedge %0)
  dff q4 = %3 @(posedge %0) arst(%9=1: %6) arst(%1=0: %5)
end
```

`--json` prints an object with `design`, `signals` (`name`, `width`,
`dir`), `arrays`, `nodes` (`op`, `width`, `args`, and `value` (hex string),
`signal`, `lo`, `count`, `index`/`default` where applicable) and `drivers`
(`signal`, `lo`, `width`, `kind` = `comb`/`dff`/`latch`, and `node`, or
`clock`, `edge`, `d`, `async` (`cond`, `active`, `value`), or `en`, `d`,
and `init`); see `synthesis/tests/json.expected`.  `--stats` prints the
number of inputs, outputs, signals, nodes, combinational drivers,
registers, latches and flattened arrays with their bits.

## Evaluator (`Eval.lean`)

`schedule` orders the nodes and the combinational drivers topologically
(Kahn's algorithm), with exact dependencies for reads of bit ranges of a
signal (`extract` of a `sig` node, which is also what a mask with one run
of ones is simplified into), so that a signal whose bits depend on other
bits of itself (a ripple chain written bit by bit) is not a loop.  The
drivers that cannot be ordered are on combinational loops: `svsynth`
reports them as an error with the signals involved.  Before scheduling,
a combinational driver whose value is a concatenation, a part of one, or
a multiplexer of such values is split into drivers of the parts (with
one multiplexer per part; a part that is the same in both operands does
not depend on the condition), so that an aggregate assembled in a
procedure from members of other aggregates (a request/response struct
whose ready bit depends on the valid bit of another) is not a false loop
(`synthesis/tests/split.sv`).  The new part nodes are not split again, so
that the work stays linear in a chain of multiplexers (a loop unrolled
over an array of structs).  The printed netlist is not changed by this.

The evaluator is cycle-based: `settle` evaluates the combinational logic,
updates the latches, and then fires, all at once, the registers whose
clock had its edge or whose asynchronous control became active since the
previous evaluation; this repeats until nothing changes (derived clocks,
latches), at most 1000 rounds.  A stimulus file has one command per line:
`set NAME BITS` (an input, or the state of a register or latch),
`init` (evaluate without firing registers: the start state), `settle`,
`print NAME...` (prints `NAME=BITS ...`), and `#` comments.

## Validation

The netlists were compared with `svsim` on random 2-state stimuli (see the
top-level README and the report of this stage): a generated testbench
instantiates the top module, sets random input values, forces all
registers and latches to random values after time 0 (by hierarchical
assignments), and then alternates steps that change the data inputs with
steps that toggle the clocks and asynchronous controls (inputs that the
clock and control nodes depend on); after every step it prints the outputs
and the registers.  The same stimulus runs on the netlist with `--sim`,
and the values are compared bit by bit where `svsim` knows them (0 or 1).
Inputs that only asynchronous controls depend on change in a step of their
own (a clock edge and a reset release at the same time are a race in the
simulation), registers of enum types are forced with streaming assignments,
and the steps are 100 time units apart (designs with `#1` delays).

| corpus | designs | full | partial | fail | simulated | steps | known bits | mismatching |
|---|---|---|---|---|---|---|---|---|
| `simulation/tests` | 30 | 16 | 13 | 1 | 15 | 655 | 2005 | 0 |
| `tests` | 168 | 61 | 31 | 76 | 55 | 2295 | 11250 | 0 |
| ebmc `regression/verilog` | 650 | 418 | 60 | 172 | 405 | 24525 | 2993592 | 0 |
| GitHub designs | 274 | 152 | 41 | 81 | 141 | 12583 | 119912362 | 3175 (2 designs) |
| AXI interface wrappers | 14 | 12 | 2 | 0 | 12 | 1132 | 426137 | 0 |

The AXI interface wrappers instantiate the `*_intf` modules of the
`axi` repository (`AXI_BUS`/`AXI_LITE` interface instances connected to
modport ports, with the `AXI_ASSIGN` macros) between struct ports, so
that the interface flattening is compared with `svsim`; the two partial
designs use nested variable selects in an lvalue.  In the ebmc corpus,
the remaining partial interface designs are jobs whose top module has
interface ports (each such file also has a job for its real top).

All failures are front-end errors (syntax, elaboration, missing modules,
error tests); `svsynth` itself rejects nothing completely in these corpora.
The two remaining GitHub mismatches are artifacts of the x semantics of
the simulation, not of the netlist: in `data_offload` an unconnected input
(`z`) selects no `case` item, and in `openMSP430` a reset synchronizer that
is not forced starts at x in `svsim` and 0 in the netlist, so that its
first rising edge resets registers only in `svsim`.

## Tests

```
sh synthesis/tests/run.sh
```

Each `synthesis/tests/NAME.sv` is synthesized with the options in
`NAME.args`; stdout must equal `NAME.expected`, stderr `NAME.diag` (empty
if missing), and the exit code `NAME.exit` (0 if missing).  With a
stimulus `NAME.stim`, the output of `--sim` must equal `NAME.simout`.  The
`err_*` tests cover the diagnostics of constructs that are not
synthesized.

## Limits and termination

Everything is total: recursion over expressions, statements, aggregates
and the instance tree uses fuel (100000 levels; 64 levels of aggregates;
64 nested calls; exhausting it is an internal error).  Loops are unrolled
at most 262144 iterations per procedure, arrays have at most 4096
elements, integral variables at most 2^20 bits, the enumeration of `case` coverage is limited to 12 bits and
2^20 node evaluations, the peephole simplifier to 64 rewrites per node,
and the evaluator to 1000 rounds per `settle`.
