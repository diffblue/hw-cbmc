# Simulation tests

The tests are run with both simulators of this repository, with the
`.desc` test runner of CBMC (`lib/cbmc/regression/test.pl`):

```
make -C regression/verilog-simulation test-vlsim   # vlsim (src/vlsim)
make -C regression/verilog-simulation test-svsim   # svsim (lean/systemverilog, after lake build)
```

A test that a simulator does not pass is tagged `vlsim-unsupported` or
`svsim-unsupported` (see the `Makefile`).  The expected lines of a test
are the output of the simulation (`$display`, the coverage report of
`svsim --coverage`) and its messages, with the exit code.

## arrays

Arrays (IEEE 1800-2017 7.4 to 7.10, 20.7).  vlsim does not support
dimension arguments of the array query functions and dynamic arrays, so
these are `vlsim-unsupported`.

| Test | Checks |
|---|---|
| `array_query.sv` | array query functions (20.7) for packed and unpacked dimensions, through type definitions, on types and expressions, at run time and in localparams; dynamic arrays, queues, associative arrays and strings; `'x` for a dimension that does not exist (cross-checked with Verilator 5.054, which agrees except where it does not follow the clause: it gives `$left(q, 2)` of a queue of `int` as 0 instead of 31, `$size(dq, 3)` of `int dq [][3]` as 2 instead of 32, `$dimensions` of an unpacked structure as 1 instead of 0, values instead of `'x` for a dimension that does not exist, and does not implement the queries on associative arrays) |
| `array_query2.sv` | array query functions (20.7) of scalars (no dimensions), enums (the range of the base type) and strings, also as the elements of arrays and queues; empty arrays; an x dimension; `foreach` in constant functions, which uses the same dimensions |
| `array_query3.sv` | a dynamically sized dimension other than the first is an error (20.7.1) |
| `inside_arrays.sv` | unpacked arrays (fixed-size, nested, dynamic, queues, associative) in the set of `inside` (11.4.13) and of a `case inside` item (12.5.4); the elements are compared at the common type, x bits in them are don't-care (cross-checked with Verilator 5.054, which is 2-state, compares a `byte` element at its own width rather than at the common width of `==` (11.8.2), rejects associative arrays, nested arrays and arrays in `case` items) |

## assignment-patterns

Assignment patterns (IEEE 1800-2017 10.9).  vlsim does not evaluate the
patterns in constant expressions, so these are `vlsim-unsupported`.

| Test | Checks |
|---|---|
| `pattern_keys.sv` | type keys and `default` in assignment patterns apply recursively to nested arrays and structures (10.9.1, 10.9.2), index and member keys take precedence, the last type key wins, a member of the type of the default value is set as a whole, type names as keys (also aliases of `int` and structure types, in nested structures and arrays), at run time and in localparams (cross-checked with Verilator 5.054 where it supports the patterns; it rejects type keys in array patterns, and it sets a packed structure member and a member with two packed dimensions as a whole, where 10.9.2 applies the default to their members and elements because they are not simple bit vector types, 6.11.1) |

## subroutines

Tasks and functions (IEEE 1800-2017 13).  vlsim supports default values
for input arguments only, so these are `vlsim-unsupported`.

| Test | Checks |
|---|---|
| `default_args.sv` | the default of an omitted `ref`, `const ref`, `output` or `inout` argument is the actual (13.5.2, 13.5.3): a `ref` formal aliases the default variable, also while the task waits on it (cross-checked with Verilator 5.054, which gives the same output for `ref` and does not support defaults of `output` and `inout` arguments) |

## covergroup

Covergroups (IEEE 1800-2017 Clause 19).  vlsim does not support
covergroups, so all of these are `vlsim-unsupported`.  Each `.sv` file
states the computation of the expected values in comments.

| Test | Checks |
|---|---|
| `cover_bins.sv`, `cover_auto.sv`, `cover_trans.sv`, `cover_trans_ignore.sv`, `cover_cross.sv`, `cover_options.sv`, `cover_type.sv`, `cover_event.sv`, `cover_inst.sv`, `cover_class.sv`, `cover_class_param.sv`, `cover_misc.sv` | covergroups (Clause 19): bins and their distribution, automatic, default, ignored and wildcard bins, transitions, crosses and bins selections, options, weights, the coverage of instances and types, clocking events and `type_option.strobe`, covergroups of module instances and packages, embedded covergroups; the numbers in the comments are derived from the text of 19.5 to 19.11 |
| `cover_report.sv`, `cover_default.sv` | the report of `svsim --coverage` (the options in the `.desc` file): the hit counts of the bins, default bins `b = default`, `b[] = default` and `b[n] = default` (19.5, 19.5.1), `option.detect_overlap` (the warnings are in `cover_default.stderr`), `option.cross_num_print_missing` and `option.comment` (19.7) |
| `cover_lrm_bins.sv`, `cover_lrm_with.sv`, `cover_lrm_trans.sv`, `cover_lrm_auto.sv`, `cover_lrm_wildcard.sv`, `cover_lrm_ignore.sv`, `cover_lrm_resolve.sv` | the examples of 19.5.1 (the distribution `<1,2,3>, <4,5,6>, <7,8,9>, <10,1,4,7>`, the 65 bins `b[127]`...`b[191]`, `[1000:$]`, `others[] = default`, the generic covergroup), 19.5.1.1 and 19.5.1.2 (`with`, set expressions), 19.5.2 (the sequences of `sa`, `sb[]`, `sc`, `default sequence` incremented twice; `b2`, `b3`, `b5`, `b6`, `b7` with the samples at which they are incremented), 19.3, 19.5.3, 19.11.1 and 19.11.3 (automatic bins: an enum, `<0:1>, <2:3>, <4,5,6,7>`, ignored values, 96 bins of the type), 19.5.4 (wildcard bins of values and transitions; sampled values with x or z), 19.5.5 (ignored values and transitions) and 19.5.7 (the bins `b1` to `b4` with the warnings that the text lists, in `cover_lrm_resolve.stderr`) |
| `cover_warn.sv` | the other warnings of the value resolution (19.5.7, on standard error): wildcard values that stand for no value, or not only for values, of the type of the coverpoint, real bounds, a bound with x in bins that are not wildcard bins, an empty range, and the bins that are left |
| `cover_lrm_cross_set.sv` | the first example of 19.6.1.4 (the cross set expression `'{ '{1,2}, '{3,4}, '{5,6} }` with its three bin tuples), `matches` with a set, and casts to the `CrossQueueType` of the cross (19.6.1.3) |
| `cover_lrm_cross.sv`, `cover_lrm_cross_with.sv`, `cover_lrm_cross_ignore.sv` | the examples of 19.6 (256 and 160 cross products, `<auto[15],yy[9]>`), 19.6.1 (`i_zero` and the retained automatic bins), 19.6.1.1 (`c1`, `c2`, `c3` with 4, 7 and 1 cross products and the 6 automatic bins that the text names), 19.6.1.2 (`apple`, `cherry`, `plum`; `matches`) and 19.6.2 (ignored cross products) |
| `cover_lrm_tables.sv` | the members of `option` and `type_option` at the three levels with their default values (Table 19-1, Table 19-3, 19.10), and the options that are assigned through a handle or through the type (19.7, 19.7.1) |
| `cover_lrm_coverage.sv`, `cover_lrm_empty.sv`, `cover_lrm_options.sv` | the examples of 19.8 (the numbers of bins 2, 5, 6, 16), 19.11.3 (66.6667 for the merged type, 100 and 50 for the instances), 19.11.1 (the maximum of `at_least` for merged instances), the rules for zero denominators of 19.11, 19.11.1 and 19.11.2, `$get_coverage` without instances and with weights 0 (19.11), and the equations of the example of 19.7.1 for the weights `option.weight` and `type_option.weight` |
| `cover_lrm_class.sv`, `cover_lrm_points.sv`, `cover_lrm_sample.sv` | the examples of 19.4 (embedded covergroups: `xyz`, `MC`, `MyClass`, `C1`), of 19.3 and 19.5 (the names of coverpoints, implicit coverpoints, guards, input and `ref` arguments, a const variable as the actual of a `ref` argument, constants of the class in bins), `binsof` on transition bins (19.6.1.1), sampling at the instant of the clocking event, several events in a time step, `type_option.strobe` and `sample()` (19.3), and `with function sample` (19.8.1) |
| `cover_illegal.sv`, `cover_cross_illegal.sv`, `cover_lrm_illegal.sv`, `cover_lrm_illegal_trans.sv`, `cover_lrm_cross_illegal.sv` | an illegal value, transition or cross product is a run-time error (19.5.6, 19.6.3; exit code 3, the message is in `NAME.stderr`), also if it is ignored or in another bin |
| `cover_err_trans_length.sv`, `cover_err_repetition.sv`, `cover_err_bins_number.sv`, `cover_err_matches.sv`, `cover_err_weight.sv`, `cover_err_auto_bin_max.sv`, `cover_unsupported.sv` | errors that are found when a covergroup is constructed (exit code 3, the message is in `NAME.stderr`): a transition of the length 0 and repetition counts `n:m` with `n > m` (19.5.2), a number of bins `b[N]` that is not positive (19.5.1), a `matches` number that is not positive (19.6.1.2), a negative weight (19.7), a negative `auto_bin_max`, and an implementation limit |
| `cover_block_begin_end.sv`, `cover_block_disable.sv`, `cover_block_subroutine.sv`, `cover_block_fork.sv`, `cover_block_method.sv`, `cover_block_instances.sv`, `cover_block_stop.sv`, `cover_block_reentrant.sv` | block event expressions (19.3), with the sampled values printed by a function that the coverpoints call: `begin` samples the old value of a variable that the named block assigns, `end` the new one; `or` of `begin` and `end`, an event written twice; blocks of `always` procedures and generate blocks; `end` is not triggered by `disable` (of the block, of an enclosing block, from another process, of a task), but by `return`, `break` and `continue`; tasks with timing controls (the end at a later time, before the output arguments are copied) and functions in expressions (the arguments bound at the begin); named fork blocks with `join`, `join_any` and `join_none`; methods through a handle (on the object that it refers to, dispatched), `C::m` (any object) and the methods of an embedded covergroup's class (that object); the covergroup of each module instance samples its own block; `stop()`/`start()` and an instance constructed while the block executes; a coverpoint that calls the function of its own block event (a run-time error, 19.8) |

## expressions

vlsim does not support the types and constant aggregates in these, so they
are `vlsim-unsupported`.

| Test | Checks |
|---|---|
| `conditional_operator_x1.sv` | the conditional operator with an ambiguous condition (11.4.11) on unpacked structures, unions and arrays and on reals, also in constant expressions |
| `conditional_operator_x2.sv` | the same on strings, class handles, dynamic arrays, queues and associative arrays |
| `conditional_operator_types1.sv` | the type of the result for operands of different types (11.3.1, 11.4.11), arrays of equivalent types (6.22.2) |

## strings

The `string` data type (IEEE 1800-2017 6.16).  vlsim does not support
variables of type `string`, so these are `vlsim-unsupported`.

| Test | Checks |
|---|---|
| `string_conv.sv` | the conversion methods `atoi`, `atohex`, `atooct`, `atobin`, `atoreal`, `itoa`, `hextoa`, `octtoa`, `bintoa` and `realtoa` (6.16.9 to 6.16.15) |

## patterns

Pattern matching (IEEE 1800-2017 12.6).  vlsim does not support
`matches`, so these are `vlsim-unsupported`.

| Test | Checks |
|---|---|
| `pattern_matching.sv` | `case`, `casez` and `casex` with `matches`, `if` with `matches`, `&&&`, conditional expressions; constant, wildcard, variable and structure patterns |
| `pattern_const_types.sv` | constant patterns are compared at the common type of the pattern and the value (12.5, 12.6); predicates with an unknown value (11.4.11) |

## parameters

The `--parameter name=value` option, which overrides a parameter of the
top-level module (`-P` for svsim).  The same option for `ebmc` is tested in
`regression/verilog-elaboration/parameters`.

| Test | Checks |
|---|---|
| `parameter_option1.sv` | the defaults of parameters, one of which depends on another one (`parameter_option1.desc`); an override of that parameter (`parameter_option2.desc`); an override of both (`parameter_option4.desc`); an option that names no parameter (`parameter_option3.desc`) |

## nets

Nets and port connections (IEEE 1800-2017 6.6, 23.3.3).

| Test | Checks |
|---|---|
| `pulled_partial_ports.sv` | ports connected by a part-select, a bit-select or a concatenation: the bits that the instance does not drive are z, and `tri0`/`tri1` bits keep their pull value (6.6.5, 23.3.3.7); `vlsim-unsupported` |

## system-functions

System functions (IEEE 1800-2017 Clause 20): the array query functions
(20.7), with constant and non-constant dimensions, and dynamically sized
types.
