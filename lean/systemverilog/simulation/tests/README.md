# svsim regression tests

Run from `lean/systemverilog` after `lake build`:

```
sh simulation/tests/run.sh
```

Each `NAME.sv` is simulated with `.lake/build/bin/svsim`; its standard output
must equal `NAME.expected` and its exit code must be 0, or the number in
`NAME.exit` (4 for assertion failures and `$error`/`$fatal`).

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
| `intf_param_port.sv` | interface ports and interface-based typedefs with the parameterization of the connected interface, generic interface ports (25.3, 6.18) |
| `unsized_xz.sv` | unsized based literals with a leftmost x or z extended to the size of the expression (5.7.1) |
| `force_release.sv` | `assign`/`deassign` and `force`/`release` (10.6.1, 10.6.2), forcing a part-select of a net |
| `ref_args.sv` | `ref` and `const ref` arguments are aliases (13.5.2): a suspended task with a `ref` argument sees the writes of other processes and they see its writes, an event control and `wait` on a `const ref` formal, elements of unpacked and dynamic arrays and members of unpacked structures as actuals, a `ref` formal passed on, a queue method through a `ref` formal, two formals with the same actual |
| `deferred_assert.sv` | deferred assertions (16.4): `assert #0` filters a glitch (a process that resumes after an event control flushes its report queue), the arguments of the action are evaluated when the assertion is executed, `#0` actions run before the `final` reports mature (a `#0` action that makes the process run again flushes its `final` report), `assert final` with pass and fail actions, `cover #0`, `disable` of the outermost block flushes the queue (16.4.4), per-process queues of an assertion in a function (16.4.5), a static deferred assertion with the default message (16.4.3) |
| `sva_strong.sv` | at the end of simulation (no more events), the pending attempts of strong properties fail and those of weak ones do not (16.12.15): `s_eventually`, `strong`, `s_until`, `s_nexttime`, `s_always` against their weak forms, a sequence as a property (weak in `assert`, 16.12.2), `#=#`, `not` of a weak sequence, an `else` action at the end, `cover` |
| `sva_strong_finish.sv` | the same at `$finish`, with an attempt cancelled by `disable iff` before |
| `mixed_nets.sv` | an `inout` port driven from two instances, resistive switches, `tran`/`rtran` with strengths, forcing a bit of a resolved net |
| `expr_xz.sv` | x and z at run time and in constant expressions: unsized x/z literals extended to the context width (5.7.1), unary plus of x/z (11.4.3), invalid selects of 2-state vectors (11.5.1), integral branches of a real `?:` and an x condition (11.8.2, 11.4.11), x/z bits converted to real (6.12.1), conversion of reals of 2**64 and more |
| `timescale.sv` | time units and precisions (3.14, 22.7): `` `timescale `` and `` `resetall ``, `timeunit`/`timeprecision` in modules, packages and the compilation unit, time literals (5.8), rounding of delays to the precision, the example of 20.3.1, `$time`/`$stime`/`$realtime` in the unit of the caller, `%t` with `$timeformat` (20.4.3), `$printtimescale` (20.4.2), parameter values given in the unit of the instantiating module |
| `timescale2.sv` | `1step`, `$printtimescale($root)`, a package task called with `::`, the charge decay time of a `trireg` in the time unit, a time literal as a parameter port default |
| `inertial.sv` | inertial delays (10.3.3, 28.16): filtered pulses, a pulse as long as the delay, rise/fall/turn-off delays of assignments, gates, three-state gates and UDPs, the delay for x of scalars and vectors, drivers that are x until their first propagation, two delayed drivers of a `wor` net, `#0` |
| `net_delays.sv` | net delays (6.6, 10.3.3): added to the delays of continuous assignments, gates and output ports, rise/fall net delays, the delay of a net declaration assignment |
| `ivtest_fixes.sv` | behaviour found with the Icarus Verilog test suite: `` `timescale `` with delays, time literals, `$time`/`$realtime`, `$timeformat` and `%t`, `$printtimescale` (3.14, 20.4); delayed drivers start at x; x/z bits convert to 0 in reals (6.12.2); an ANSI `output reg o = 1` initializer; `$random` with and without a seed (Annex N); `%g`/`%e`/`%f` with precision (21.2.1.1); a function port redeclared as `real`; `always_comb` sensitive to what called functions read (9.2.2.2.1); `disable` of a task (9.6.2); `$monitor` with empty arguments |
| `sys_functions.sv` | system functions at run time: bit counting with x and z (20.9), `$clog2`, array query functions of queues and dynamic arrays (20.7), `$bits` of a string (20.6.2), conversions (20.5), real math functions (20.8), `$sformatf`, `$urandom_range` |
| `builtin_methods.sv` | string (6.16), enumeration (6.19.5), queue (7.10.2), reduction (7.12.3) and associative array methods (7.8), signed `int` indices ordered as signed values (7.8.4) |
| `assign_patterns.sv` | assignment patterns (10.9): index, type and default keys and their priority, replication, nested patterns, queues, dynamic arrays, unpacked and packed structures, vectors, packed arrays |
| `op_assign.sv` | assignment operators (11.4.1) with the operand types of `a = a op b`, shifts, x bits, real operands rounded to integer targets (6.12.2), selects, elements and members as targets, assignment operators in expressions (11.3.6) |
| `case_kinds.sv` | `case`, `casez`, `casex` and `case inside` (12.5, 12.5.4) for all 4-bit values and with x and z bits in the case expression; `case` of strings and reals, `case (1'b1)`, `unique`/`priority` |
| `pca_concat.sv` | `force`/`release` of a concatenation of a net part-select and a variable, `assign`/`deassign` of a concatenation, `force` over `assign` (10.6); nonblocking assignments to concatenations of selects, intra-assignment delay |
| `comb_sensitivity.sv` | implicit sensitivity of `always_comb` (9.2.2.2.1) and `@*` (9.4.2.2) through loops, `case`, variable selects, `foreach` and assertions, without the variables the block writes |
| `streaming.sv` | streaming concatenations (11.4.14): slice sizes that do not divide the stream, constant and type slice sizes, packing from and to queues and unpacked arrays, unpacking into several targets and a queue that takes the rest |
| `processes.sv` | `fork` with `join_any` and `join_none` (9.3.2), `disable` of named blocks (9.6.2), `do`-`while`, `return` from a task, events (15.5), `@(posedge clk iff en)`, the edge of a vector (9.4.2) |
| `severity.sv` | severity tasks in assertion action blocks (16.3, 20.10), immediate `assume` and `cover`, `$fatal` ends the simulation (exit code 4) |
| `expressions.sv` | `inside` with `$` bounds, real ranges and wildcards (11.4.13), `new[]` with an initializer (7.5.1), unpacked array concatenation (10.10), `with` clauses (7.12), casts (6.24.1), string operators (6.16), out-of-range selects of 2-state variables (11.5.1) |
| `net_parts.sv` | several drivers of parts of vector nets with different strengths, `wor`/`wand`/`tri0`/`tri1` vectors with partial drivers, a weak output port against a gate (6.6, 28.11, `%v`) |
| `sva_operators.sv` | the sequence and property operators of 16.9 and 16.12 (`and`, `or`, `intersect`, `within`, `throughout`, `first_match`, `[->]`, `[=]`, `[*m:n]` with 0, `not`, `implies`, `iff`, `#-#`, `#=#`, `nexttime [n]`, `always [m:n]`, `eventually [m:n]`, `s_eventually [m:n]`, `until`, `until_with`, `s_until_with`, `if`-`else`) on a fixed ten-tick trace, each failure reported at the tick where the attempt fails |
| `sva_sampled.sv` | `$changed`, `$fell`, `$stable`, `$rose` and `$past` with a delay (16.9.3) on selects, part-selects, members, conditional expressions, calls, casts, concatenations, `inside` and array elements; `disable iff`, concurrent `assume` and `cover` with a pass action (16.14) |
| `*_unsupported.sv` | constructs that are type-checked but not simulated stop with `unsupported` (exit code 3) after the output before them: clocking variables, a `tran` terminal that is not a net, `randsequence`, pattern matching, `->>`, DPI calls, nets of a nettype with a resolution function, interconnect nets; assertions with local variables or sequence match items are ignored (16.10, 16.11) |

The tests in the table from `sys_functions.sv` to `sva_sampled.sv` were
checked against Verilator 5.054 (`--binary`, with `--assert
--coverage-user` for the assertions) and, where it accepts them, Icarus
Verilog 13.0; Verilator is a 2-state simulator, so the lines with x and z
were checked with Icarus Verilog or by hand.  Where they differ from the
expected outputs, these follow the standard:
the associative array with `int` indices is ordered by signed value
(7.8.4; Verilator orders -3 last); `q.size()` after the `pop` methods is
evaluated in order (Verilator hoists the pops); `str.compare` is only
checked for its sign (6.16.8); `i -= 2.5` rounds 7.5 to 8 (6.12.2;
Icarus Verilog truncates); in `sva_operators.sv` Verilator does not
accept `intersect`, `within`, `first_match` with a range, `[=]`, `#-#`
and `#=#` with a sequence, nor the ranged `nexttime`, `eventually` and
`s_eventually`, and it does not report the failures of a property `or`
(even `(p) or (p)` for a failing `p`) nor of `[->2] ##1`; the expected
failures of every assertion of that file were derived by hand from 16.9
and 16.12 and are listed next to it.  The queue cases of `streaming.sv`
(not compiled by Verilator) were derived from 11.4.14.2/3.
