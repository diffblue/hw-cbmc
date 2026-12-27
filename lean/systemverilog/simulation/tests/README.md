# svsim regression tests

Run from `lean/systemverilog` after `lake build`:

```
sh simulation/tests/run.sh
```

Each `NAME.sv` is simulated with `.lake/build/bin/svsim`, with the options
in `NAME.args` (if it exists); its standard output must equal
`NAME.expected` and its exit code must be 0, or the number in `NAME.exit`
(4 for assertion failures and `$error`/`$fatal`, 3 for run-time errors).
If `NAME.stderr` exists, the standard error output (the warnings and the
message of a run-time error) must equal it.

The expected outputs were checked by hand against the semantics of IEEE
1800-2023 (the comments in the tests explain the expected values where
they are not obvious).
Icarus Verilog 13.0 rejects `ref` arguments, deferred assertions and the
strong and weak property operators (with `sorry` messages or syntax
errors), so the expected outputs of `ref_args.sv`, `deferred_assert.sv`, `sva_strong.sv`
and `sva_strong_finish.sv` were also derived from the standard (13.5.2,
16.4, 16.12.15); slang accepts these files.
Icarus Verilog 13 (`iverilog -g2012`): `timescale.sv` and `inertial.sv` give the same output
with it, except one line of `inertial.sv` where Icarus Verilog chooses
the fall delay for a vector that changes from 5 to 3 (10.3.3: the rise
delay).  Icarus Verilog does not run `timescale2.sv` (package task calls
with `::`, `1step`, `$printtimescale($root)`; it also evaluates a time
literal as the default of a parameter port as 0), `net_delays.sv` (net
delays), nor `features2.sv`, `gate_arrays.sv` and `udp.sv` (unpacked
structures, `inside`, arrays of UDP instances, the UDP tables).

| Test | Covers |
|---|---|
| `counter.sv` | counter with a clock generator, synchronous reset, `$display` formats |
| `nba.sv` | nonblocking vs. blocking swap, Inactive (`#0`) and NBA regions, `$strobe` |
| `ports.sv` | continuous assignments through ports, parameterized instances, non-ANSI ports, net declaration assignment, hierarchical parameters |
| `generate.sv` | generate loop of instances (ripple-carry adder), conditional generate, generate block names |
| `hier_spec_genblock.sv` | hierarchical references into generate blocks of two specializations of one module have the types of their own specialization (23.6, 27.6) |
| `port_collapse_member.sv` | an output port of a packed struct type collapsed with a vector net of the parent is written with the member layout of the port's type (23.3.3, 7.2.1) |
| `intf_modport_param.sv` | parameters and types of an interface specialization are visible through a modport, with a non-ANSI interface port `I.mp p;` (25.5, A.2.1.2) |
| `spec_type_same_name.sv` | type parameter values that are different structures with the same name give different specializations (the key of a type has its structure; before, the second instance reused the specialization of the first) (6.22.1, 23.10) |
| `recursion.sv` | recursive automatic functions, task with delay and output, loops, `break`/`continue`, queues, `foreach` |
| `immediate.sv` | immediate assertions: pass action, default failure message, `else $error`, x condition |
| `sva_pass.sv` | concurrent assertions that hold: `\|->`, `\|=>`, `##[1:3]`, `[*2]`, `$rose`, `$past`, `$stable`, `disable iff` |
| `sva_fail.sv` | concurrent assertions that fail, with sampled values and an `else` action |
| `features.sv` | packages, interfaces with tasks, enums, packed structures, strings, fork/join, events, `disable`, `wait`, `case`/`casez`, formatting, `final` |
| `features2.sv` | `$monitor`, an inertial delay of a net declaration assignment, `always_latch`, associative and unpacked arrays, unpacked structures, x semantics, operators |
| `upward.sv` | upward and `$root` hierarchical references, `%m`, `$fatal` |
| `literals.sv` | widths and values of unsized literals: signed based literals with the top bit set are 32-bit negative numbers, wider ones (5.7.1) |
| `elab_select.sv` | only the selected generate blocks are elaborated (missing modules in the others), zero replications in concatenations |
| `case_equality.sv` | the result of `===`/`!==` is 4-state with 4-state operands; division by zero is x also for 2-state operands, coerced to 0 on storing (11.3.4, 11.4.5) |
| `static_vars.sv` | static and automatic lifetimes: static function/task/block variables per instance, static initializers, the 6.21 example, `module automatic`, `package automatic`, hierarchical references to static variables (6.21, 13.3, 13.4.2) |
| `local_names.sv` | a module variable with the name of a local of a task, function or named block declared before it; hierarchical references to those locals (6.21, 23.6) |
| `drivers.sv` | legal multiple writes of variables: members, elements and bits by different continuous assignments, generate loops, exclusive generate branches, several procedural writers (6.5) |
| `annexA.sv` | non-ANSI port expressions and empty ports, rise/fall delays of a continuous assignment, omitted arguments, `$display` with an empty argument, type keys in assignment patterns, intra-assignment `repeat (n) @(e)` of blocking and nonblocking assignments |
| `cast.sv` | `$cast` as a function and as a task (6.24.2) |
| `gen_else_if.sv` | a conditional generate construct directly nested in an `else` branch (`else if`) is not a generate block of its own: names and `genblk` numbers of its blocks (27.5, 27.6) |
| `array_concat.sv` | unpacked array concatenation (10.10), queue slices with `$` (7.10.1), streaming concatenation (11.4.14) |
| `array_methods.sv` | array methods (7.9, 7.12) with and without parentheses (13.5.5) and with `with` clauses |
| `randcase.sv` | `randcase` (18.16): only branches with nonzero weight are taken |
| `named_args.sv` | named argument binding and default argument values (13.5.3, 13.5.4) |
| `string_bytes.sv` | string literals assigned to unpacked arrays of bytes, left justified (5.9); replication in a structure pattern (10.9.2) |
| `enum_ranges.sv` | enum name ranges `n[N]`, `n[N:M]` (6.19.2), `specparam` delays (6.20.5) |
| `type_op.sv` | type comparisons `type(a) == type(b)` in expressions, `case` statements and generate `case` are constants; casts to `type(e)` (6.23) |
| `nettype.sv` | nets of user-defined nettypes without a resolution function (`real`, a structure, `logic`) driven by continuous assignments, net declaration assignments and output ports; the initial value is that of the data type (6.6.7, 6.7.3) |
| `let.sv` | `let` declarations (11.12): arguments by position and by name, defaults, typed formals (cast of the actual), `let` in packages, the compilation unit, functions and blocks, in constant expressions |
| `sva_expect.sv` | `expect` statements (16.17) that pass, fail with an `else` statement, fail without one; `@s` on a named sequence (9.4.2.4) |
| `const_eval.sv` | constant expressions at the bit lengths of 11.6 (wrap-around, sign extension), constant functions with loops and recursion, real parameters, members of structure parameters, used in widths and at run time |
| `nested_classes.sv` | types of nested classes (8.23) in a design with constraint blocks (18.5) but no objects |
| `defparam_hier.sv` | defparams with hierarchical targets (23.10.1): through instances and generate loop blocks, two instances of one unit with different values, upward names (a unit name, an instance of the parent scope), a defparam that selects a generate block with the target of another one, a second top-level module |
| `strengths.sv` | strengths and their combination: the examples of 28.12.1-28.12.3, ambiguous strengths, the `%v` format (21.2.1.4) |
| `default_nettype.sv` | `` `default_nettype `` (22.8): implicit `wor` nets of continuous assignments, gate terminals and generate blocks (6.10), `wand` ports without a net type (ANSI and non-ANSI, 23.2.2.3), an implicit `tri1` net after `` `resetall `` (the output was cross-checked with Icarus Verilog 13.0, which gives the same output; slang agrees that ports without a net type get the default net type) |
| `nonansi_net_ports.sv` | non-ANSI ports without a net type and data type are `wire` nets (23.2.2.3): two drivers of an output port, an undriven output; `output r; reg r;` (23.2.2.1) (cross-checked with Icarus Verilog 13.0) |
| `string_escapes.sv` | escape sequences in string literals: `\xdd` with one or two hexadecimal digits, `\ddd` octal, `\t`, `\\`, `\"` (5.9.1, Table 5-1; cross-checked with Icarus Verilog 13.0) |
| `wired_nets.sv` | resolution of `wire`/`tri`, `wand`/`triand`, `wor`/`trior`, `tri0`, `tri1`, `supply0`, `supply1` (6.6, Tables 6-2 to 6-4) |
| `trireg.sv` | `trireg` nets: charge storage, charge sharing through switches (Figures 6-2 and 6-3), charge decay (28.16.2) |
| `switches.sv` | MOS switches (Table 28-6), resistive switches (Table 28-8), `cmos`, `tran`/`tranif0`/`tranif1` and their resistive forms, `pullup`/`pulldown` (28.7-28.10) |
| `udp.sv` | user-defined primitives (29): the multiplexer, latch, edge-sensitive flip-flops, SR and JK flip-flops of the clause, initial values (Figure 29-1), level and edge entries mixed (29.9), unmatched rows give x, delays, strengths, instance arrays |
| `gate_arrays.sv` | arrays of gate and UDP instances (28.3.6) |
| `instance_arrays.sv` | arrays of module and interface instances (23.3.2, 23.3.3): elements `n[i]` and `n[i][j]`, `[l:r]` and `[size]` dimensions, connections split over the elements (inputs, outputs into a concatenation, inouts, an expression, an ascending range) or given to every element, named, positional, `.name` and `.*` connections, unpacked arrays connected element by element (23.3.3.5), a defparam of an element (23.10.1), hierarchical references to elements, elements of an array of interface instances connected to interface ports (25.3); the assertions were cross-checked with EBMC |
| `instance_arrays_nested.sv` | arrays of instances in generate loops and in arrays of instances, a defparam of an element below them, `integer` and ascending connections split over the elements, unpacked array ports connected element by element (23.3.3.5) |
| `intf_param_port.sv` | interface ports and interface-based typedefs with the parameterization of the connected interface, generic interface ports (25.3, 6.18) |
| `unsized_xz.sv` | unsized based literals with a leftmost x or z extended to the size of the expression (5.7.1) |
| `force_release.sv` | `assign`/`deassign` and `force`/`release` (10.6.1, 10.6.2), forcing a part-select of a net |
| `union_pattern.sv` | assignment patterns of packed unions (10.9.2): member keys, positional items, `default`, nested structures and unions, a soft union, parameters; the members share the bits from the LSB, so the member set last gives the value (7.3.1) |
| `ref_args.sv` | `ref` and `const ref` arguments are aliases (13.5.2): a suspended task with a `ref` argument sees the writes of other processes and they see its writes, an event control and `wait` on a `const ref` formal, elements of unpacked and dynamic arrays and members of unpacked structures as actuals, a `ref` formal passed on, a queue method through a `ref` formal, two formals with the same actual |
| `deferred_assert.sv` | deferred assertions (16.4): `assert #0` filters a glitch (a process that resumes after an event control flushes its report queue), the arguments of the action are evaluated when the assertion is executed, `#0` actions run before the `final` reports mature (a `#0` action that makes the process run again flushes its `final` report), `assert final` with pass and fail actions, `cover #0`, `disable` of the outermost block flushes the queue (16.4.4), per-process queues of an assertion in a function (16.4.5), a static deferred assertion with the default message (16.4.3) |
| `sva_strong.sv` | at the end of simulation (no more events), the pending attempts of strong properties fail and those of weak ones do not (16.12.15): `s_eventually`, `strong`, `s_until`, `s_nexttime`, `s_always` against their weak forms, a sequence as a property (weak in `assert`, 16.12.2), `#=#`, `not` of a weak sequence, an `else` action at the end, `cover` |
| `sva_strong_finish.sv` | the same at `$finish`, with an attempt cancelled by `disable iff` before |
| `finish_level0.sv` | `$stop(0)` prints no diagnostic message; the argument is evaluated, does not set the exit code, and ends the simulation (20.2) |
| `finish_level1.sv` | `$finish` with a non-constant argument 1 prints the time and location (20.2, Table 20-2) |
| `fatal_level0.sv` | `$fatal(0, ...)` prints its message without the diagnostics of `$finish` (20.10) |
| `fatal_default.sv` | `$fatal` with only a message uses the finish number 1 (20.10, 20.2) |
| `fatal_sformatf.sv` | a call of `$sformatf` as the first argument of `$fatal` starts the message, and its result is not a format string (20.10) |
| `fatal_concat.sv` | a concatenation of string literals as the first argument of `$fatal` is a format string, as a string literal is |
| `fatal_string_param.sv` | a `string` parameter as the first argument of `$fatal`, in the `else` action of an assertion |
| `fatal_string_var.sv` | a `string` variable as the first argument of `$fatal` |
| `fatal_level_var.sv` | a variable finish number of `$fatal` with the value 3 counts as 1 (20.10) |
| `finish_level3.sv` | the argument 3 of `$finish` counts as 1 (20.2) |
| `severity_scope.sv` | the messages of the severity tasks have the position, time and hierarchical scope name of the call (20.10): generate blocks, a function, nested named blocks, a named fork, a package task, a class method, a labeled deferred assertion (default `$error`, 16.3) |
| `mixed_nets.sv` | an `inout` port driven from two instances, resistive switches, `tran`/`rtran` with strengths, forcing a bit of a resolved net |
| `expr_xz.sv` | x and z at run time and in constant expressions: unsized x/z literals extended to the context width (5.7.1), unary plus of x/z (11.4.3), invalid selects of 2-state vectors (11.5.1), integral branches of a real `?:` and an x condition (11.8.2, 11.4.11), x/z bits converted to real (6.12.1), conversion of reals of 2**64 and more |
| `timescale.sv` | time units and precisions (3.14, 22.7): `` `timescale `` and `` `resetall ``, `timeunit`/`timeprecision` in modules, packages and the compilation unit, time literals (5.8), rounding of delays to the precision, the example of 20.3.1, `$time`/`$stime`/`$realtime` in the unit of the caller, `%t` with `$timeformat` (20.4.3), `$printtimescale` (20.4.2), parameter values given in the unit of the instantiating module |
| `timescale2.sv` | `1step`, `$printtimescale($root)`, a package task called with `::`, the charge decay time of a `trireg` in the time unit, a time literal as a parameter port default |
| `inertial.sv` | inertial delays (10.3.3, 28.16): filtered pulses, a pulse as long as the delay, rise/fall/turn-off delays of assignments, gates, three-state gates and UDPs, the delay for x of scalars and vectors, drivers that are x until their first propagation, two delayed drivers of a `wor` net, `#0` |
| `net_delays.sv` | net delays (6.6, 10.3.3): added to the delays of continuous assignments, gates and output ports, rise/fall net delays, the delay of a net declaration assignment |
| `ivtest_fixes.sv` | behaviour found with the Icarus Verilog test suite: `` `timescale `` with delays, time literals, `$time`/`$realtime`, `$timeformat` and `%t`, `$printtimescale` (3.14, 20.4); delayed drivers start at x; x/z bits convert to 0 in reals (6.12.2); an ANSI `output reg o = 1` initializer; `$random` with and without a seed (Annex N); `%g`/`%e`/`%f` with precision (21.2.1.1); a function port redeclared as `real`; `always_comb` sensitive to what called functions read (9.2.2.2.1); `disable` of a task (9.6.2); `$monitor` with empty arguments |
| `bind.sv` | bind directives with a target scope (23.11), in the compilation unit and in a module: an assertion module bound into two instances of a unit with different parameter values; `%m`, processes, concurrent assertions that fail and that hold, an immediate assertion, a parameter value and actuals of the target scope, a reference into a bound instance |
| `bind_instances.sv` | bind directives with target instances: only the named instances get the bound instance; downward and upward names, `$root`, a target scope with a list of instances, a block of a generate loop, a directive in a generate block that some instances select, an interface as the bound instance, a bound module with a directive of its own, a defparam of a parameter of a bound instance |
| `bind_lrm.sv` | the examples of 23.11: a program bound into all instances of `cpu` and into listed instances, the interface `range` with an assertion bound into `cr_unit` with an expression as an actual, and `mycheck` bound into `targetmod` with parameter values, `.*`, a function call, a reference into an instance and an absolute name as actuals |
| `bind_inst_name.sv` | `bind name ...` where `name` is a module and also resolves to an instance (also upwards): only the instance gets the bound instance (23.11); a generate block or the module of an enclosing instance of that name binds into all instances of the module |
| `bind_visibility.sv` | what a bound instance sees (23.11): an imported wildcard candidate and a package item by its scoped name; `.*` leaves the ports unconnected whose names only a wildcard candidate that is not imported or the compilation unit declares; an instance named like such a candidate or like a name in a generate block; a type parameter value that denotes the same type in both scopes |
| `bind_defparam.sv` | defparams in and below a bound instance that change its own parameters, and a defparam outside of it that changes a parameter in it (23.11, 23.10.1) |
| `bind_param_ref.sv` | references to a parameter of a bound instance outside of it that are not constant expressions, and one inside of it in a constant expression (23.11) |
| `bind_order.sv` | the instance of a directive connected to a variable of the instance of a later directive (23.11: the order does not matter) |
| `*_unsupported.sv` | constructs that are type-checked but not simulated stop with `unsupported` (exit code 3) after the output before them: clocking variables, a `tran` terminal that is not a net, `randsequence`, pattern matching, `->>`, DPI calls, nets of a nettype with a resolution function, interconnect nets |

The tests of covergroups (Clause 19) are `.desc` tests in
`regression/verilog-simulation/covergroup`, run with
`make -C regression/verilog-simulation test-svsim` (see the README there).
