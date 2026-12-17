# svsim regression tests

Run from `lean/systemverilog` after `lake build`:

```
sh simulation/tests/run.sh
```

Each `NAME.sv` is simulated with `.lake/build/bin/svsim`; its standard output
must equal `NAME.expected` and its exit code must be 0, or the number in
`NAME.exit` (4 for assertion failures and `$error`/`$fatal`).

No reference simulator was available; the expected outputs were checked
by hand against the semantics of IEEE 1800-2023 (the comments in the tests
explain the expected values where they are not obvious).

| Test | Covers |
|---|---|
| `counter.sv` | counter with a clock generator, synchronous reset, `$display` formats |
| `nba.sv` | nonblocking vs. blocking swap, Inactive (`#0`) and NBA regions, `$strobe` |
| `ports.sv` | continuous assignments through ports, parameterized instances, non-ANSI ports, net declaration assignment, hierarchical parameters |
| `generate.sv` | generate loop of instances (ripple-carry adder), conditional generate, generate block names |
| `recursion.sv` | recursive automatic functions, task with delay and output, loops, `break`/`continue`, queues, `foreach` |
| `immediate.sv` | immediate assertions: pass action, default failure message, `else $error`, x condition |
| `sva_pass.sv` | concurrent assertions that hold: `\|->`, `\|=>`, `##[1:3]`, `[*2]`, `$rose`, `$past`, `$stable`, `disable iff` |
| `sva_fail.sv` | concurrent assertions that fail, with sampled values and an `else` action |
| `features.sv` | packages, interfaces with tasks, enums, packed structures, strings, fork/join, events, `disable`, `wait`, `case`/`casez`, formatting, `final` |
| `features2.sv` | `$monitor`, net delays, `always_latch`, associative and unpacked arrays, unpacked structures, x semantics, operators |
| `upward.sv` | upward and `$root` hierarchical references, `%m`, `$fatal` |
| `literals.sv` | widths and values of unsized literals: signed based literals with the top bit set are 32-bit negative numbers, wider ones (5.7.1) |
| `elab_select.sv` | only the selected generate blocks are elaborated (missing modules in the others), zero replications in concatenations |
| `case_equality.sv` | the result of `===`/`!==` is 4-state with 4-state operands; division by zero is x also for 2-state operands, coerced to 0 on storing (11.3.4, 11.4.5) |
| `static_vars.sv` | static and automatic lifetimes: static function/task/block variables per instance, static initializers, the 6.21 example, `module automatic`, `package automatic`, hierarchical references to static variables (6.21, 13.3, 13.4.2) |
| `local_names.sv` | a module variable with the name of a local of a task, function or named block declared before it; hierarchical references to those locals (6.21, 23.6) |
| `drivers.sv` | legal multiple writes of variables: members, elements and bits by different continuous assignments, generate loops, exclusive generate branches, several procedural writers (6.5) |
| `annexA.sv` | non-ANSI port expressions and empty ports, rise/fall delays of a continuous assignment, omitted arguments, `$display` with an empty argument, type keys in assignment patterns, intra-assignment `repeat (n) @(e)` of blocking and nonblocking assignments |
| `cast.sv` | `$cast` as a function and as a task (6.24.2) |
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
| `wired_nets.sv` | resolution of `wire`/`tri`, `wand`/`triand`, `wor`/`trior`, `tri0`, `tri1`, `supply0`, `supply1` (6.6, Tables 6-2 to 6-4) |
| `trireg.sv` | `trireg` nets: charge storage, charge sharing through switches (Figures 6-2 and 6-3), charge decay (28.16.2) |
| `switches.sv` | MOS switches (Table 28-6), resistive switches (Table 28-8), `cmos`, `tran`/`tranif0`/`tranif1` and their resistive forms, `pullup`/`pulldown` (28.7-28.10) |
| `udp.sv` | user-defined primitives (29): the multiplexer, latch, edge-sensitive flip-flops, SR and JK flip-flops of the clause, initial values (Figure 29-1), level and edge entries mixed (29.9), unmatched rows give x, delays, strengths, instance arrays |
| `gate_arrays.sv` | arrays of gate and UDP instances (28.3.6) |
| `force_release.sv` | `assign`/`deassign` and `force`/`release` (10.6.1, 10.6.2), forcing a part-select of a net |
| `mixed_nets.sv` | an `inout` port driven from two instances, resistive switches, `tran`/`rtran` with strengths, forcing a bit of a resolved net |
| `*_unsupported.sv` | constructs that are type-checked but not simulated stop with `unsupported` (exit code 3) after the output before them: clocking variables, a `tran` terminal that is not a net, `randsequence`, pattern matching, `->>`, DPI calls, nets of a nettype with a resolution function, interconnect nets; assertions with local variables or sequence match items are ignored (16.10, 16.11) |
