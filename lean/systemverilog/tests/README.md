# svtype tests

Run `tests/run.sh` from `lean/systemverilog` after `lake build`.

- `*.sv` and `*.v` must be accepted (exit code 0) and pass translation validation:
  - `bitlength.sv`: expression bit lengths (11.6, 11.8);
  - `rtl.sv`: packages, structs, enums, functions, generate, instances;
  - `sva.sv`: sequences, properties, concurrent assertions (16);
  - `intf.sv`: interfaces, modports, interface ports (25);
  - `intf_typedef.sv`: interface-based typedefs (6.18), interface ports
    with the parameterization of the connected interface, generic
    interface ports (25.3), modport imports (25.7);
  - `intf_nonansi_port.sv`: interface ports of non-ANSI modules, `I x;`
    and `I.mp x;` in the body (A.2.1.2, 25.3);
  - `param_array_override.sv`: overrides of parameters with unpacked
    dimensions and assignment patterns as parameter values (23.10);
  - `classes.sv`: classes, inheritance, parameterized classes (8);
  - `hier.sv`: hierarchical references, generate block names,
    parameterized instances (23.6, 23.10, 27.6);
  - `keywords_1364.v`: SystemVerilog keywords are identifiers in 1364-2005;
  - `bind.sv`: bind directives with a target scope (23.11), in the
    compilation unit and in a module: several instances of the target,
    named, ordered and `.name` connections and parameter values that
    refer to declarations of the target scope, a type name that is
    visible in the scope of the directive and in the target scope, an
    interface bound into an interface and a program into a module, a
    non-ANSI module as the target, references into bound instances;
  - `bind_instances.sv`: bind directives with target instances: downward
    and upward names, `$root`, a target scope with a list of instances,
    targets in generate blocks and in an array of instances, directives
    in a generate block and in a second top-level module, references to
    parameters of bound instances that are not constant expressions;
  - `bind_identifier.v`: `bind` is an identifier in 1364-2005 (22.14);
  - `begin_keywords.sv`: `` `begin_keywords `` regions (22.14);
  - `nonansi_net_ports.sv`: non-ANSI ports without a net type and a data
    type are nets (23.2.2.3) unless the body declares them as variables;
  - `default_nettype.sv`: `` `default_nettype `` (22.8): `none` with
    explicitly declared nets and ports without a net type, all other
    values for implicit nets (6.10) and ports (23.2.2.3), in generate
    blocks, `` `resetall ``;
  - `validate_case.sv`: the run-time check of the labels of case
    statements, generate `case`, `case` productions of a `randsequence`
    (18.17.3) and case statements of constant functions (12.5), and of
    enum names in the values of later names of the same enum (6.19);
  - `validate_class_spec.sv`: the run-time check of identifiers that
    are members of the specialization of a parameterized base class
    (8.25), with the types of that specialization;
  - `annexA.sv`: constructs of the formal syntax found by differential
    fuzzing against EBMC: delays with several and mintypmax values,
    `1step`, attribute instances where Annex A allows them, timing controls
    `@name`/`#name` without parentheses, intra-assignment `repeat`,
    procedural continuous assignments, omitted arguments, `for` steps,
    assignment pattern keys (including type keys), non-ANSI port
    expressions and empty ports, casts in parameter connections, generate
    `if` without `begin`, `genvar_iteration`;
  - `arrays.sv`: unpacked array concatenation, queue slices, array
    methods and `with` clauses (7.10, 7.12, 10.10);
  - `strengths.sv`: drive and charge strengths (10.3.4, 6.3.2);
  - `iface_classes.sv`: interface classes (8.26);
  - `out_of_block.sv`: `extern` methods and constraints (8.24, 18.5.1);
  - `clocking.sv`: clocking blocks (14);
  - `randseq.sv`: `randcase` and `randsequence` (18.16, 18.17);
  - `procedure_restrictions.sv`: statements allowed in `always_comb`,
    `always_latch`, `always_ff` and `final` procedures (9.2.2.2.2, 9.2.2.4,
    9.2.3), and placements of `break`, `continue` and `return` (12.8,
    18.17.6); checked with slang, which also rejects the two cases marked
    `(*)` (a task that blocks only in a `fork`-`join_none`, and `->> #1 e`
    in a function), which the standard allows;
  - `sysfuns.sv`: system function signatures (20);
  - `class_consts.sv`: `const` properties assigned in `new` (8.19),
    lists of type parameters;
  - `tagged.sv`: tagged unions and pattern matching (11.9, 12.6);
  - `ivtest_fixes.v`: constructs of the Icarus Verilog test suite that
    were rejected: a function called before its declaration whose return
    type uses a parameter, a hierarchical reference to a later instance, a
    subroutine port redeclared with a type, a non-ANSI output net with two
    gate drivers, `$sdf_annotate`;
  - `misc_decls.sv`: enum name ranges and x/z values (6.19), `specparam`,
    string literals to byte arrays (5.9), replication in structure
    patterns, shallow copies, `->>`;
  - `dpi_std.sv`: DPI imports and exports (35), named arguments (13.5.4),
    the `std` package (`semaphore`, `mailbox`, `process`), randomization
    methods (18.6–18.11), class scopes `P::C#(...)::T`;
  - `encapsulation.sv`: `local` and `protected` members (8.18);
  - `type_op.sv`: type references `type(e)` and `type(data_type)` in
    declarations, parameters and casts, type comparisons in expressions,
    `case` and generate `case`/`if` (6.23);
  - `nettypes.sv`: user-defined nettypes with and without resolution
    functions (also class static methods), aliases, nets and ports of
    nettypes, `interconnect` nets and ports (the examples of 6.6.7, 6.6.8
    and 6.7);
  - `sva_locals.sv`: local variables of sequences and properties and their
    flow, sequence match items with subroutine calls (16.10, 16.11),
    `expect` (16.17), `@s` on a named sequence (9.4.2.4);
  - `let.sv`: `let` declarations (11.12): defaults, typed formals, named
    arguments, packages, blocks, subroutines, generate blocks, scoping in
    the declarative context, sampled value functions, constant
    expressions;
  - `constraints.sv`: constraint blocks and inline constraints with every
    kind of constraint item, class and local scopes, `local::` (18.5, 18.7,
    18.12);
  - `covergroup_block_events.sv`: block event expressions (19.3):
    `begin` and `end` of named blocks of procedures, subroutines and
    generate blocks (also nested, in an unnamed block and in a `for`
    loop without a loop variable declaration, and through instances),
    tasks and functions (also of an instance and an interface
    instance), methods through a handle, `C::m`, a static method, and
    the methods of the class of an embedded covergroup; `run.sh` lists
    the lines of the typed tree that tell what each name denotes;
  - `nested_classes.sv`: nested classes, class scopes `A::B` and `A::B::t`,
    access to the members of the containing class (8.23);
  - `class_const_function.sv`: static class methods as constant functions
    (13.4.3, 13.8): `C#(...)::f`, `P::C#(...)::f`, typedefs, base and
    nested classes, type parameters, parameters without defaults (the
    example of 13.8), classes declared in parameterized modules;
  - `elaboration.sv`: elaboration from the top-level modules (23.3.1,
    27.3–27.5): generate blocks that are not selected (missing modules,
    zero replications, loops without iterations, driver conflicts),
    parameters without defaults (6.20.2), one elaboration per
    specialization, modules only instantiated in blocks that are not
    selected, zero replications in concatenations (11.4.12.1);
  - `defparam_hier.sv`: defparams with hierarchical targets (23.10.1):
    downwards through instances, generate blocks and an element of an
    array of instances (also of a two-dimensional one), from a generate
    block, two instances of a unit
    with different values, upward and absolute names from other units, a
    defparam that selects a generate block with the target of another
    one, the last of several defparams, early resolution (23.10.4.2);
    each check is a `$error` in a module whose parameter `W` must have
    the expected value;
  - `const_width.sv`, `const_function.sv`, `const_param_select.sv`,
    `const_struct_param.sv`, `const_real.sv`, `const_enum_param.sv`:
    constant evaluation (11.2.1) at the bit lengths of 11.6 with 4-state
    values, constant functions (13.4.3), selects of parameters, members of
    structure parameters, real constants (6.12.2) and enum parameters
    passed through instances (23.10); each check is a `$bits` or an
    unpacked dimension that is negative if the check fails.
- `param_implicit.sv`: the types of parameters without a type (6.20.2),
  `cond_states.sv`: the 2- or 4-state type of the conditional operator
  (11.4.11); each check is a type comparison (6.23) in an unpacked
  dimension that is negative if it fails.
- `const_queries.sv`: constant evaluation, checked with the values that
  `--show-types` prints (`run.sh`): the array query functions for several
  packed and unpacked dimensions and type definitions, `'x` for a
  dimension that does not exist (20.7), type keys and `default` applied
  recursively to nested arrays and structures (10.9.1, 10.9.2), and an
  unpacked array parameter in the set of `inside` (11.4.13), which is
  evaluated at its own type.
- `port_types.sv`: port connections of compatible types (23.3.3, 6.22):
  converted integral and real types, unpacked arrays with other ranges and
  the number of elements of the specialization, `ref` and inout ports,
  `.name` and `.*` connections, non-ANSI port expressions, class handles;
  checked with slang.
- `subroutine_names.sv`: subroutines and the name spaces of their scopes
  (3.13): out-of-block and pure virtual methods, DPI imports and exports,
  modport imports, subroutines of the same name in other scopes, calls
  before the declaration; checked with slang.
- `forward_subroutine.sv`: calls of functions before their declaration
  whose signature uses a type of the scope (23.8).
- `parse/trees.sv` and `parse/sva_let.sv` must be accepted, and `svtype
  --show-parse` must print the parse trees listed in `run.sh` (timing
  controls without parentheses, a generate `if` with one item, unary
  operators, `let`, local variables and match items, `expect`).
  Likewise `parse/bind.sv` (the forms of a bind directive, A.1.4, also
  with attribute instances, in the places where A.1.2 and A.1.4 allow
  it); for
  `bind.sv` and `bind_instances.sv`, `run.sh` also lists lines of the
  typed tree (the directive, and the bound instance in its target unit).
- The svtype tests of covergroups are `.desc` tests in
  `regression/verilog-elaboration/covergroup`, tagged `svtype` and run
  with `make -C regression/verilog-elaboration test-svtype`: the parse
  trees (`covergroups_parse`, `svtype --show-parse`), the accepted
  syntax (`covergroups`, `covergroup_scopes`), and one test for each
  diagnostic (`covergroup_*`).
- `errors/*.sv` and `errors/*.v` must be rejected (exit code 1) with
  exactly the message in the matching `.expected` file, including the
  source position. Two of the tests check positions through a macro and an
  `` `include `` file; three check constructs and keywords that the
  default standard of the file does not have.  The others check
  deviations from Annex A: unary operators on non-primaries, null
  statements after `always`/`final`/labels, port declarations after a port
  list, `for` steps and `genvar_iteration`, mixed assignment patterns and
  port connections, attribute instances, enum base types, delays and
  `1step`, and type errors of procedural continuous assignments, omitted
  arguments and port expressions.  The rest check the legality rules of
  the features above (one file per rule, named after it).
- `options/`: include directories (`-I`, `--incdir`, `+incdir+`), macro
  definitions (`-D`, `--define`), parameter overrides of the top-level
  module (`-P`, `--parameter`, including a type parameter), and errors for
  unknown parameters or modules and for two standard options.
