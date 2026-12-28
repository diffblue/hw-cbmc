# svtype error tests

Each `X.sv` must be rejected with exit code 1. The message on stderr must
match `X.expected` exactly, including `file:line:col`. `include_pos.svh` is
included by `include_pos.sv`; it checks that positions inside an included
file refer to that file. `tests/run.sh` runs these tests.

`drivers_*.sv` check the rules of 6.5 for variables: a continuous and a
procedural assignment, two continuous assignments, overlapping members and
bit ranges (the example of 6.5), a non-constant index, output port
connections, a variable input port, and a variable initialization.
`local_redeclared.sv` checks that a name is still declared only once in
the scope of a task.

`const_function_*.sv` check the restrictions of constant functions
(13.4.3): no DPI imports, `output` formals, references to variables
outside the function, hierarchical references, non-blocking assignments,
side effects or non-constant system functions; `$fatal`; the bounds on
the recursion depth and on the number of loop iterations; for class
methods, a method that is not static (`const_function_nonstatic.sv`,
also called from a static one, `const_function_calls_nonstatic.sv`), a
call through a handle, references to `static` and `const` properties,
`output` formals of static methods, and `$error` in one specialization
of a class (`const_function_class_spec.sv`).
`const_width_limit.sv` checks the limit on the width of a constant value,
`const_enum_param.sv` that an enum parameter is overridden by a value of
its enum type (6.19.3, 23.10).

`constraint_*.sv`, `inline_constraint_*.sv` and `local_scope_outside.sv`
check constraint blocks and inline constraints (18.5, 18.7): `randc`
variables in `soft`, `dist`, `unique` and `solve ... before`, circular
orderings, state variables in `solve ... before`, `dist` weights and
`default`, side effects, types, scopes and `local::`;
`scope_randomize_null.sv` that `std::randomize(null)` is illegal (18.12).  `rand_*.sv` and
`randc_*.sv` check the types of random variables (18.4),
`nested_class_outer_prop.sv` the access of a nested class to the members
of its containing class (8.23), and `resetall_in_module.sv`,
`default_nettype_in_module.sv`, `begin_keywords_in_module.sv` and
`end_keywords_in_module.sv` that `` `resetall ``, `` `default_nettype ``,
`` `begin_keywords `` and `` `end_keywords `` are not allowed in a design
element (22.3, 22.8, 22.14).  `default_nettype_none_*.sv` check that
with `` `default_nettype none `` there are no implicit nets (gate
terminals, continuous assignments, port connections, generate blocks;
6.10, 22.8), `default_nettype_invalid.sv` an invalid value,
`string_hex_escape.sv` a `\x` without hexadecimal digits (Table 5-1),
`line_zero.sv` a `` `line `` with line number 0 (22.12), and
`nonansi_output_net.sv` that a non-ANSI output port without a data type
is a net (23.2.2.3).

`elab_*.sv` check the elaboration of the design from its top-level
modules (23.3.1, 27.3–27.5): errors in the selected generate blocks
(missing modules, driver conflicts, `$error`), in the iterations of a
generate loop and in specializations with the parameter values of an
instance, and a design whose only module has a parameter without a
default (6.20.2); `elab_interface_unused.sv` that an interface that is not
instantiated is still checked.  `repl_*.sv` check the multiplier of a
replication (11.4.12.1): zero outside a concatenation or alone in one,
negative, x/z.  `unit_*.sv` and `package_*.sv` check that only
`package_item`s are allowed in the compilation unit and in packages
(A.1.2, A.1.11).

`proc_comb_*.sv`, `proc_latch_*.sv` and `proc_ff_*.sv` check the
restrictions of `always_comb`/`always_latch` (9.2.2.2.2, 9.2.2.3: no
timing controls, also of blocking assignments, no `wait`, no `fork` with
any join, no calls of tasks that block, also through another task) and of
`always_ff` (9.2.2.4: one and only one event control, no delay controls,
no timing controls of blocking assignments, no calls of tasks that
block). `final_*.sv` check that a `final` procedure allows only the
statements of a function (9.2.3): no delays, `wait`, task calls,
`fork`-`join`, and no `return`. `jump_*.sv` check that `break` and
`continue` are only used in a loop, not in a `fork` to control a loop
outside of it, nor (`continue`) in a `randsequence` without a loop, and
that `return` is only used in a subroutine (12.8, 18.17.6).
`function_wait_fork.sv` and `function_intra_delay.sv` check that `wait
fork` and the timing control of a blocking assignment are not allowed in
a function (13.4.4). All are also rejected by slang.

`case_default_twice.sv` and `casez_inside.sv` check that a case statement
has at most one default item (12.5) and that `inside` follows `case` only
(12.5.4); `default_clocking_twice.sv` and `default_disable_twice.sv` one
default clocking and one default disable iff per unit (14.12, 16.15; those
of a generate block apply in the block); `enum_dup_value.sv` unique enum
values (6.19); `class_method_static_lifetime.sv`, `class_static_virtual.sv`
and `super_new_not_first.sv` the rules for methods of 8.6, 8.10 and 8.15;
`automatic_module_var.sv` no `automatic` outside of procedural contexts
(A.10, footnote 14); `modport_subroutine.sv` that a subroutine of an
interface is only accessible through a modport that imports it (25.5,
25.7); `const_function_output_unused.sv` that a parameter value that
violates the rules of constant functions is an error even if the
parameter is not used (13.4.3); `intf_typedef_not_port.sv` the prefix of an
interface-based typedef (6.18).

`deferred_action.sv` checks that the actions of deferred assertions are
subroutine calls (16.4).

`intf_port_not_in_list.sv` checks that an interface port declaration
`I.mp x;` of a non-ANSI module names a port of the port list (23.2.2.1).
`intf_port_array_nonansi.sv` checks that an array of interface ports in
the body of a non-ANSI module is reported as not supported (25.5), like
the arrays of interface instances, and not as a port that is missing from
the port list.

`bind_*.sv` check bind directives (23.11, A.1.4).  The target:
`bind_target_scope.sv` and `bind_target_scope_list.sv` a target scope
that is not found, `bind_target_instance.sv` and `bind_target_name.sv` a
target instance that does not exist, `bind_target_other_scope.sv` a
target instance that is not an instance of the target scope,
`bind_target_genblock.sv`, `bind_target_program.sv`,
`bind_target_program_unit.sv`, `bind_target_program_instance.sv` and
`bind_target_udp.sv` a generate block, a program or a primitive as the
target, `bind_scope_not_identifier.sv` a hierarchical name as the target
scope.  The place: `bind_program.sv` and `bind_program_generate.sv` a
directive in a program, also in a generate block (23.11, A.1.7).
`bind_intf_scope.sv`, `bind_intf_instance.sv` and
`bind_intf_instance_list.sv` a module or program bound into an interface
or an interface instance (footnote 4 of A.10).  The instantiation: `bind_module_unknown.sv` an unknown unit,
`bind_udp.sv` a primitive, `bind_checker.sv` a checker (not supported),
`bind_actual.sv` and `bind_param.sv` that the actuals and the parameter
values are resolved in the target scope, not where the directive is
written, `bind_ports.sv` and `bind_drivers.sv` that the connections are
checked like those of an instantiation in the target scope (also 6.5).
Visibility (23.11): `bind_wildcard.sv` and `bind_wildcard_param.sv` a
wildcard import candidate of the target scope that is not imported,
`bind_unit_decl.sv`, `bind_unit_param.sv`, `bind_unit_scope.sv` and
`bind_unit_import.sv` a declaration of, or a name imported into, the
compilation unit, also as `$unit::U` and also when the target scope
uses it; `bind_type_directive.sv`, `bind_type_target.sv`,
`bind_type_unit.sv` and `bind_type_mismatch.sv` a type parameter value
that is not visible in the scope of the directive or in the target
scope, or denotes types that do not match.  `bind_defparam.sv` and
`bind_defparam_below.sv` a defparam in or below a bound instance that
changes a parameter outside of it; `bind_param_ref_range.sv`,
`bind_param_ref_param.sv`, `bind_param_ref_generate.sv`,
`bind_param_ref_shared.sv` and `bind_param_ref_target.sv` a hierarchical
reference to a parameter of a bound instance in a constant expression
outside of it (a range, a parameter value, a generate condition, a unit
instantiated inside and outside of the bound instance, the target
scope).  `bind_name_clash.sv`, `bind_name_clash_bind.sv`,
`bind_name_clash_forms.sv`, `bind_name_clash_twice.sv`,
`bind_name_clash_same.sv`, `bind_name_clash_import.sv` and
`bind_name_clash_port.sv` check that the name of a bound instance is not
a name of the target scope (3.13), by a declaration, by another directive
(also of the other form), by the same directive in a unit with two
instances, by two instances of one directive, by an imported name or by
a port; `bind_under_bind.sv`, `bind_under_bind_instance.sv`,
`bind_under_bind_cached.sv`, `bind_under_bind_scope.sv` and
`bind_self.sv` that no directive binds into or below an instance created
by a bind directive, also with a target scope of which only one instance
is below a bound instance.
`bind_other_instance.sv` checks that a directive with a target instance
does not add the instance to the other instances of the unit,
`bind_array_element.sv` that an element of an array of instances is a
target, `bind_fallback.sv` and `bind_fallback_target.sv` the directives
and targets in generate blocks that the constant evaluator cannot
select (not supported), `bind_package.sv` that a bind directive is not a
package item (A.1.11), and `bind_keyword.sv` that `bind` is a keyword in
SystemVerilog (22.14).
