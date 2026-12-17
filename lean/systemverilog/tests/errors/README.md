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
of its containing class (8.23), and `resetall_in_module.sv` that
`` `resetall `` is not allowed in a design element (22.3).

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
