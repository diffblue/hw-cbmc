# The bridge to EBMC

`bridge/Bridge.lean` exports the pipeline of `svsynth` (preprocessing,
parsing, type checking, validation, elaboration, synthesis) as a C
function, so that EBMC can use this front end instead of its own Verilog
front end, linked into the `ebmc` binary:

```
make -C src LEAN_FRONTEND=1
src/ebmc/ebmc design.sv --lean-frontend --top main --bound 10
src/ebmc/ebmc design.sv --lean-frontend --top main -p "main.u1.q != 5" --bound 10
```

The C++ side is in `src/lean-frontend/` of EBMC; the tests are in
`regression/lean-frontend/`.

## The interface

```lean
@[export ebmc_lean_synthesize]
def SV.Bridge.synthesizeForEbmc (args : Array String) : IO String
```

The arguments are those of `svsynth` (the common options of the
top-level README, `--top NAME`, the files); EBMC passes its own `-I`,
`-D`, `+incdir+`, `+define+`, standard options, `--top`/`--module`,
`--parameter` and file names.  The result is one JSON object:

```
{"status": N,
 "diagnostics": [{"severity": "error"|"warning", "message": "...",
                  "file": "...", "line": L, "column": C, "context": "..."}, ...],
 "netlist": NETLIST | null,
 "properties": [{"name": "p0", "kind": "assert"|"assume"|"cover",
                 "initial": B, "description": "...", "file": "...",
                 "line": L, "property": TREE}, ...],
 "hidden": [S, ...]}
```

`status` is the exit code of `svsynth` (0 complete, 1 error in the input,
2 usage, 3 internal error, 4 partial); `NETLIST` is the output of `svsynth
--json` (`synthesis/README.md`).  The diagnostics carry their position and
their context (the path of the instance, or the enclosing constructs, such
as `module 'main', initial`) as fields; `Bridge.lean` takes them from the
messages of the stages before the synthesis, which `svsynth` prints as
`file:line:col: type error in CONTEXT: MESSAGE`.  Messages without a
position, e.g., those of internal errors, do not have these fields.
The errors that have a position and are not from the synthesis also have a
member `"kind"`: `"syntax"` for syntax errors, `"input"` for the others.
Exceptions of `IO` (unreadable files) become diagnostics with status 1.

EBMC prints the errors like those of its own Verilog front end, with the
context on a second line, and exits with code 2 (1 for syntax errors):

```
file design.sv line 6: assignment to 'a', an input of modport 'simple_if.rd' (25.5)
in module 'user'
```

Errors in the options (status 2) give exit code 1.

For the bridge, the synthesis runs in a model-checking mode
(`Synth.synthesizeMc`), which differs from `svsynth` as follows:

- **Nondeterminism.** Undriven bits (nets that are never assigned,
  unconnected input ports, the bits of a partly assigned variable),
  except the bits of `tri0`/`tri1` nets, which have their pull value
  (6.6.5), and the
  x and z bits of literals (also `'x`, as in `c = 'x`) are free: the
  netlist gets fresh signals `$free…` without drivers, listed in the member
  `"nondet"` of the netlist, which EBMC leaves unconstrained in every
  state.  The values of parameters and other constants stay 2-state (x is
  0).  Registers without an initial value are free at time 0, as before.
  `svsynth` (text, `--json`, `--sim`) keeps the 2-state reading (x and
  undriven bits 0).
  The condition of `?:` is evaluated with 4-state values
  (11.4.11): x and z bits of constants are tracked through `?:`, `!`, `~`,
  `&&`, `||`, `&`, `|`, `^`, `==` and `!=`, while variables are 2-state.
  When it is ambiguous, integral operands keep the bits that are the same,
  and the others are free; equal unpacked operands are kept, and otherwise
  the elements of an array that differ, or the structure, have the default
  value of the type (Table 7-1; the bits of 4-state types are x, hence
  free).  Unpacked unions are not supported there.
- **Assertions.** Immediate assertions (`assert`, `assume`, `cover`, also
  deferred ones) and concurrent assertions (`assert`/`assume`/`cover
  property`, at module level and in procedures) are recorded with their
  enabling condition (the path to the statement in the procedure, the
  inactive asynchronous controls of an `always_ff`) instead of ignored.
  The Boolean leaves of a property become signals of the netlist (`$prop…`)
  and the property a tree over them: `{"op": "bool", "signal": S}`,
  `delay` (`lhs` or null, `lo`, `hi` (a number or `"$"`), `rhs`), `rep`
  (`kind` star/goto/nonconsecutive), `and`, `or`, `not`, `intersect`,
  `within`, `throughout`, `first_match`, `strong`, `weak`, `implication`
  and `followed_by` (`overlap`), `implies`, `iff`, `if`, `nexttime`,
  `always`, `eventually`, `until` (`strong`, `with`, ranges as `lo`/`hi`),
  `abort` (`accept`, `sync`) and `disable_iff`; operands are in `args`.
  `$past` (and `$rose`, `$fell`, `$stable`, `$changed`) become registers
  (`$past…`) on the clock of the assertion, 0 at time 0; the clocking
  event is otherwise ignored (as by EBMC).  `hidden` lists the auxiliary
  signals, which EBMC does not show in traces.  The names are those of
  EBMC: the label with the path of instances, generate blocks and named
  blocks (`main.s.chk.q0`), else `assert.N`, `assume.N`, `cover.N`,
  numbered per module in source order; the description follows EBMC's
  `expr2verilog`.  A local variable with an initial value (a `local
  input` formal, `int x = e;`) that is read a fixed number `k` of ticks
  after the start of its sequence or property is `$past(e, k)`.
  If `e` is constant (also a net with a constant driver), it can be read
  at any tick.
  Assertions with constructs the bridge does not
  translate (`$past` with a gating expression or a clocking event,
  `expect`, sequence match items, other uses of local variables, goto repetition of a sequence) are
  reported as warnings ("is not supported (...): ignored") and are not
  checked.
- **Covergroups.** Covergroups (19), their instances, and the statements
  that construct, sample or configure them are ignored with a warning, as
  by `svsynth` (`synthesis/README.md`); a skipped statement that may have
  a side effect (`c.sample(f())`, `c = new(++n)`,
  `c.get_inst_coverage(covered, total)`) is an error (status 4).

- **Types.** The signals of the netlist are plain bit vectors.  The
  members `types` and `signal_types` of the result give their declared
  types, for the values in traces: `signal_types` is a list of pairs
  `[SIGNAL, T]`, where `T` is an index into `types`.  Signals without an
  entry are single bits or unsigned vectors.  A type is `{"kind": K, ...}`:
  `bit`, `bits` (`width`, `signed`), `enum` (`base`, and `names`, each with
  its `name`, qualified by the scope that declares the enum as in
  `main.u1.RED`, `$unit::RED` or `pkg::RED`, and its `value`, hexadecimal),
  `struct` and `union` (packed; `members`, each with `name` and `type`),
  `array` (packed; `left`, `right`, `element`), `real`, `shortreal` and
  `event`.  An enum name whose value has x or z bits is left out
  (`synthesis/SigTypes.lean`).
- **Events.** A variable of type `event` is a register of 32 bits that keeps
  its value, initially 0 for `event e = null;`, so that traces show it, as
  with the Verilog front end.  Nothing reads it: any use of the event is an
  error, as for `svsynth`.  There is no register for an event initialized
  with another event, or for arrays of events.

Why JSON: the format exists, is documented and tested
(`synthesis/tests/json.expected`), the netlist is flat (arrays of
signals, nodes and drivers that refer to each other by index), and EBMC
already has a JSON parser (CBMC's `json/`).  A purpose-built binary
serialization would save the parsing time, which is small next to
elaboration and model checking, at the price of a second format to keep in
sync.  Passing Lean objects across the interface would tie the C++ side to
the memory layout of the Lean structures.

`Bridge.lean` does not import `synthesis.Main` (or any other module with a
`main`), so that the static libraries can be linked into a program with
its own `main`.

## Building and linking

`lakefile.toml` has a library `EbmcBridge` (root `bridge.Bridge`); it is a
default target, so that `lake build` (and the CI of the Lean proofs) type
checks it.  EBMC's `src/lean-frontend/Makefile`, with `LEAN_FRONTEND=1`,

1. runs `lake build EbmcBridge:static SystemVerilog:static`, which gives
   `.lake/build/lib/libsystemverilog_EbmcBridge.a` and
   `libsystemverilog_SystemVerilog.a`;
2. compiles `src/lean-frontend/lean_bridge.c` against `lean.h` of the
   toolchain (`lean --print-prefix`, run in this directory, so that elan
   picks the toolchain of `lean-toolchain`);
3. links `lean_bridge.o` with the two archives and those of the toolchain
   (`libStd`, `libInit`, `libleanrt`, `libcadical`, `libuv`, `libgmp`,
   `libc++`, `libc++abi`) into one relocatable object (`ld -r`), and makes
   all its symbols local except `ebmc_lean_available` and `ebmc_lean_run`
   (`objcopy --keep-global-symbol`).

The last step is what makes static linking safe: the Lean runtime is
built with LLVM's libc++ and libc++abi and contains its own CaDiCaL,
while EBMC is built with libstdc++ and may link its own CaDiCaL; with the
symbols local, none of these can clash or be interposed.  `ebmc` then
needs only `-lpthread -ldl -lrt -lm`, and the binary does not depend on
the toolchain at run time.  This uses GNU `ld` and `objcopy`, i.e. Linux;
other platforms are not supported yet.

`lean_bridge.c` initializes the runtime once, on the first call, as the
`main` of a Lean executable does: `lean_initialize_runtime_module()`,
then `initialize_systemverilog_bridge_Bridge(builtin = 1)`, which
initializes the imported modules, then
`lean_io_mark_end_initialization()`.  The task manager is not started:
the front end does not use tasks.  The call itself runs through
`lean_run_main`, which gives it the thread stack of a Lean executable.
The C interface (`src/lean-frontend/lean_bridge.h`) is plain C (strings
in, a `malloc`ed string out), so the C++ side does not include `lean.h`.

## The translation into a transition system

`src/lean-frontend/lean_netlist.cpp` builds EBMC's word-level transition
system in the style of the Verilog front end:

- **Names.** Signal `u1.q` of top module `main` is the symbol
  `Verilog::$root.main.u1.q` (shown as `main.u1.q`), the module symbol is
  `Verilog::$root`, and the instances get symbols of type
  `verilog_module_instance`, so that traces, `--show-varmap` and the
  expressions of `-p` and `--reset` use the names of the Verilog front end
  (`-p "main.u1.q != 5"`).  The mode is `Verilog`: `-p` is parsed and type
  checked by the Verilog front end against these symbols.  Single bits are
  Booleans, wider signals unsigned bit vectors (the lowered types of the
  Verilog front end).
- **Declared types.** The type of a symbol is annotated with the declared
  type of the signal (`src/verilog/verilog_declared_type.h`), which is used
  to show its values in traces: `main.s = main.RED`,
  `main.st = '{ a: 4'b0001, b: 0 }`, `main.x = -3`.  The transition relation,
  the solvers, and the VCD output see the bit vector.
- **Wires.** A signal with combinational drivers is a wire: a state
  constraint `s == value`.  Nodes used more than once get an auxiliary
  wire (`main.$n17`, hidden in traces), so that the expressions are as
  large as the netlist and not as its unfolding.
- **Registers.** Every transition is a clock tick of every register, as
  for `always @(posedge clk)` in the Verilog front end: `next(q) == d`.
  The clock nodes and edges are not used.  The asynchronous controls are
  sampled like the data: `next(q) == (c1 active ? v1 : c2 active ? v2 :
  d)`, which is what the Verilog front end gives for the template of
  1364.1 5.2.2.
- **Latches** are transparent: `q == (en ? d : q$state)` with a hidden
  state variable `q$state` and `next(q$state) == q`; one enable bit per bit
  is a bitwise multiplexer.  Signals with drivers of several kinds use the
  same scheme.
- **Initial values** (`init` of registers and latches) are initial state
  constraints; registers without one are unconstrained, as in the Verilog
  front end.  `--ignore-initial` and `--initial-zero` are honoured.
  With `--initial-zero`, which is passed to the synthesis, variables (not
  nets) that are never assigned are 0, also those bits of a variable that
  are not assigned.  The members of an unpacked union are separate signals:
  if one is assigned, the others are nondeterministic instead.
- **Reals.** A `real` or `shortreal` variable of the design is a signal
  with the bits of its IEEE 754 encoding.  Assignments, literals, unary
  minus, `==`, `!=`, `?:` and the conversions from `shortreal` to `real`
  and from integral types to the real types are supported, and the
  conversion of constants to `shortreal`.  An integral value that is not
  representable is rounded to the nearest value, and to even in the case of
  a tie, as by `svsim`; the Verilog front end rounds a tie away from zero.
  Arithmetic, relational operators, other conversions, parameters, and
  variables of subroutines and procedures are not.  `svsynth` does not
  synthesize reals.
- **Operators** map to CBMC expressions, with the semantics of `evalRaw`
  in `synthesis/Rtl.lean` made explicit where CBMC's differ or are
  unspecified: division by zero (all ones), remainder by zero (the
  dividend), shift distances of the width or more, `**` (by squaring, with
  the negative exponents of Table 11-4), `amux` (an `if` chain with the
  default).

## Validation

`regression/lean-frontend/` has tests for both front ends on the same
designs (`combined/`: an asynchronous reset, a latch, a memory and
arithmetic; the verdicts agree), for hierarchical names in `-p`, traces,
`--reset`, k-induction, IC3 and BDDs, the diagnostics, the assertions of
the source (`assertions/`: concurrent and immediate assertions, their
names, path conditions, an unsupported one), the assertions of modules
bound by bind directives (`bind/`, 23.11) and nondeterminism
(`nondet/`), and the deviations below.

`regression/lean-frontend/agreement.py` checks the properties `TOP.s ==
0` and `TOP.s != 1` (BMC, bound 3) for up to three signals of every
design of `regression/verilog-*` and `regression/ebmc` with both front ends.
Of the 1291 designs (with their options), 588 were checked (408 are
rejected by the Lean front end: error tests and unsupported constructs;
295 have no signal to check); of the 1878 properties, 1794 have the same
verdict, 74 are rejected by the Verilog front end, and 10 differ: x bits
of constants (non-deterministic here, 0 there), out-of-range selects of
packed arrays (0 here), a signed one-bit wire, an input port with a
default value, an interface port, and the layout of an unpacked union.

`agreement.py --assertions` checks the assertions of the source instead
(BMC, bound 3) and compares the result lines.  For the 689 designs that
both front ends accept, the result lines are: 2722 identical (name,
description, verdict); 31 with a different verdict (x and z bits of
constants and parameters, which are 2-state here, 4-state there, unless
the expression is a constant; literals such as `'sb1`, which are
zero-extended here (5.7.1) and sign-extended there; non-constant initial
values and input port defaults, which `svsynth` does not synthesize;
a Verilog-1995 port with a separate type declaration; an unpacked union);
154 with a different description only (EBMC shows instances of named
sequences and properties by name, `##[*]`/`##[+]` in some positions, the
arguments of defaults, casts by their type, folded constants and package
names, the Lean front end the expanded or source form); 117 assertions
in unnamed blocks of procedures, whose names lack the number EBMC gives
the block (so they appear once under each name); and 19 that EBMC checks
and the Lean front end does not synthesize (strings, `chandle`,
`$typename`, `$time`).  254 designs that EBMC accepts are rejected by the
Lean front end.

## Deviations from the Verilog front end and limitations

- **Properties.** The assertions in the source are carried over (see
  above); EBMC wraps assertions and assumptions that are not in an
  `initial` procedure in `always`, as for its own front end.  Differences:
  the name of an assertion in an unnamed block of a procedure lacks the
  number EBMC gives that block (`main.p1`, not `main.0.p1`), as does a
  loop variable in a description (`main.i`, not `main.1.2.i`); the
  descriptions of instances of named sequences and properties show the
  instance expanded; `$past` and friends before the first clock tick
  read 0 (as in EBMC); unsupported assertions are skipped with a warning.
  Properties can still be given with `-p`.  Unpacked arrays are flattened
  into one signal per element (`main.mem[3]`), which `-p` cannot name.
- **Latches** keep their value while closed; the Verilog front end makes
  the value of a closed latch (a combinational `always` that does not
  assign on all paths) non-deterministic and does not support
  `always_latch` (`regression/lean-frontend/latch`).
- **x and undriven bits** are non-deterministic (see above), as in the
  Verilog front end for undriven nets and z; the Verilog front end makes
  the x bits of constants 0, the Lean front end makes them free, so that a
  property that holds only for one value of an x bit is refuted
  (`regression/lean-frontend/nondet`).  Constant `===`, `!==` and system
  function calls (`$isunknown('x)`) are evaluated with 4-state values, as
  in the Verilog front end; other `===` and `!==` with a literal with x
  or z bits are false and true.  Out-of-range reads of arrays are 0, as in
  the Verilog front end.
- **Signedness.** All signals are unsigned bit vectors, also in the
  expressions of `-p` (use `$signed`).  Traces show signed values.
- **Partial netlists** (status 4: constructs that are not synthesized,
  combinational loops) are rejected; the diagnostics are shown.
- **Options.** `--preprocess`, `--show-parse`, `--show-modules`,
  `--show-module-hierarchy`, library files and directories, and
  `--vl2smv-extensions` are not supported with `--lean-frontend`.
  `--show-rtl` prints the netlist as JSON.  Top-level parameter overrides
  (`-P`) are supported by the interface, but EBMC has no such option yet.
