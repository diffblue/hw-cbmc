# Elaboration

Type checking and elaboration: `SourceText Pos` → `SourceText Ann`, where
every expression carries `Ann = {self, final}`:

- `self`: the self-determined type (Table 11-21), computed by `infer`;
- `final`: the type at which the expression is evaluated after context
  propagation (11.8.2), computed by the pure, total function `propagate`.

The printer shows `node : self ⇒ final` where the two differ.

## Modules

| File | Contents | Spec |
|---|---|---|
| `Types.lean` | `Ty`, operator typing rules, `propagate` | 6.11, 6.22, 11.4–11.8 |
| `SelfSpec.lean` | `SelfRule`: independent specification of self-determined types; agreement of the operator typing functions | Table 11-21, 11.3.1, 11.3.4, 11.4, 11.5.1, 11.7, 11.8.1, 6.24.1, 20.6, 20.7 |
| `Spec.lean` | specification of propagation (`PropRule`); proofs | 11.8.2 |
| `NoTrunc.lean` | no-truncation theorem | 11.6, 11.8.3 |
| `Check.lean` | the run-time check of annotated expressions (`exprCheck`) | |
| `Env.lean` | symbols, scopes, unit/class info, the `TC` monad, positioned errors | |
| `Builtins.lean` | system functions, built-in methods (string, enum, array, queue) | 20, 6.16, 6.19.5, 7.5–7.12 |
| `Expr.lean` | constant evaluation (front end), constant function calls, data types, class specialization, expressions, lvalues | 6–8, 10, 11, 13, 23.6 |
| `ConstEval.lean` | evaluation of annotated constant expressions with 4-state values (`simulation/Value.lean`); the interpreter of constant functions | 11.2.1, 11.6–11.8, 13.4.3, 6.12.2 |
| `Sva.lean` | sequence and property instances (expansion by substitution), SVA checks, local variables and their flow | 16, F.4.1, F.5.4 |
| `Cover.lean` | covergroups as types: the predefined members of covergroups, coverpoints and crosses, and their classes | 19.7, 19.8, 19.10 |
| `Stmt.lean` | declarations, statements, assertions, subroutines | 6, 10, 12, 13, 16 |
| `Covergroup.lean` | covergroup declarations: arguments, coverage events, options, coverpoints, bins, crosses | 19, A.2.11 |
| `Items.lean` | module items, generate, instances, classes, design units, `checkSource` | 8, 23, 25, 27 |
| `Validate.lean` | translation validation: the walk over the annotated design, the declarations | |
| `Print.lean` | printer for the annotated tree, as a document (`parser/Doc.lean`) that `svtype` writes piece by piece | |
| `Options.lean` | command-line options shared by `svtype` and `svsim`; the front end (preprocess and parse) | 22.4, 22.5.1, 22.14, 23.10 |
| `StdPkg.lean` | the built-in package `std` (`semaphore`, `mailbox`, `process`) as SystemVerilog source | 15.3, 15.4, 9.7 |
| `Main.lean` | the `svtype` executable | |

## Proofs (no `sorry`) and run-time checks

The elaborator (`infer` in `Expr.lean`, the statements and items) is not
verified.  What is proved is that the pure functions that type operators
and propagate context types follow the standard, and that the run-time
check (translation validation) of the elaborator's output checks the
rules of the standard.  `Axioms.lean` lists the theorems; they use only
`propext`, `Classical.choice` and `Quot.sound`.

### The specification (`SelfSpec.lean`)

`SelfRule e` states the self-determined type at the root of `e` in terms
of the integral view (6.11.1: width, signedness, 2- or 4-state) of the
types of its operands, written from the standard without the typing
functions of the implementation (`unaryTy`, `binaryTy`, `condTy`,
`condTyC`, `concatTy`, `replTy`, `arithTy`, `cmpCtx`, `Literal.ty`,
`SimpleType.ty`, `Ty.selectTy?`, `Ty.sliceTy?`, `sysFunTy`):

- literals (`LitSpec`): sized numbers have the given size, unsized ones at
  least 32 bits and enough for the value (Table 11-21, 5.7.1); decimal
  numbers are signed, based numbers unsigned unless `s` is given (11.8.1);
  integer literals are 4-state; `'0`..`'z` are 1 bit; a string literal has
  8 bits per character (5.9, 11.10); real and time literals are `real` and
  `realtime`;
- unary and binary operators (`UnarySpec`, `BinarySpec`): Table 11-21 for
  the width (`max(L(i),L(j))`, `L(i)`, 1 bit), 11.8.1 for the sign (signed
  iff all context-determined operands are; comparison, reduction and
  logical results unsigned; shifts and `**` take the sign of the left
  operand), 11.3.4 for the value set (4-state iff an operand is), 11.3.1
  for real operands (`real` if an operand is `real`/`realtime`, else
  `shortreal`), and the operand types of Table 11-1 (no real operands of
  `%`, bitwise operators, shifts, `===`, wildcard equality);
- the conditional operator (`CondSpec`, 11.4.11): `max(L(t),L(e))`, signed
  iff both branches are, 4-state if a branch or the condition is (a
  condition with x combines the branches); real by 11.3.1; other branch
  types give the type of a branch.  Deviation (as common tools do): two
  branches of the same enum type give that type;
- concatenation (`ConcatSpec`, 11.4.12): the sum of the widths, unsigned;
  a string if an operand is a string; replication (`ReplSpec`,
  11.4.12.1): a positive multiple of the widths of the operands, `n`
  times for a literal multiplier `n`;
- `inside` (11.4.13): 1 bit unsigned; a value range: the common type of
  its bounds (`CommonSpec`, as for the operands of a comparison);
- bit-selects and part-selects of integral values (`SelectSpec`,
  `SliceSpec`, 11.5.1, 11.8.1): unsigned (except the elements of packed
  arrays of signed structures or enums), the value set of the vector, the
  width of an element of the outermost packed dimension, times `|m-l|+1`
  or `w` for literal bounds and widths; an element of an unpacked array has
  the element type, a character of a string is a `byte` (6.16); the
  an element of an array of interface instances is an interface (25.3),
  and those of arrays of module instances (23.3.2) are not checked;
- members of structures and unions: the member type (7.2);
- casts (6.24.1, 11.7): `signed'(x)` and `unsigned'(x)` keep the width;
  a cast to a `simple_type` keyword has that type (Table 6-8); a size cast
  `n'(x)` has the size `n` (for a literal `n`) and the sign of `x`, a cast
  to a named type the type of the type expression; `const'(x)`, `++`/`--`,
  and assignment operators have the type of the operand;
- system functions (`SysSpec`): `$signed`/`$unsigned` (11.7), `$bits`
  (20.6.2), the array query functions (20.7: `integer`), `$typename`,
  `$realtime`, the conversion functions (20.5), the real math functions
  (20.8.2), `$sampled` and `$past` (16.9.3).

Not specified by `SelfRule` (unconstrained, or only checked at run time,
see below): identifiers and function calls (`DeclRule`), members of
classes, interfaces and instances, method calls (built-in and user
defined), assignment patterns, `new`, streaming concatenations, tagged
union expressions, the other system functions, and the replications of
assignment patterns (10.9.1, which have the type of the pattern).

### Theorems

Agreement of the implementation with the specification (`SelfSpec.lean`);
`*_spec`: for all inputs, the result of the implementation satisfies the
specification; `*_complete`: on the integral domain (integral operands)
the implementation is defined, so its result has the integral view the
standard prescribes (`IsInt.unique`).  The operand types are assumed to
have positive widths (`PosWidth`), as all integral types of the
elaborator have (a packed structure has a member, A.2.2.1):

- `lit_spec` (literals, for sizes other than 0), `simpleType_spec`;
- `unaryTy_spec`, `unaryTy_complete`; `binaryTy_spec`,
  `binaryTy_complete`; `condTyC_spec`, `condTyC_complete`; `cmpCtx_spec`,
  `cmpCtx_complete`; `concatTy_spec`, `concatTy_complete`; `replTy_spec`;
  `selectTy_spec`, `sliceTy_spec`.

`sysFunTy` is not covered by a theorem (its matching on the names of the
system functions makes the proof too expensive); it is checked at run
time.

Propagation (`Spec.lean`):

- `propagate_self`: propagation does not change self types;
- `erase_propagate`: propagation does not change the shape of the tree;
- `propagate_sound`: every node of the result satisfies `PropRule` (11.8.2):
  context-determined operands get the context type, self-determined
  operands (shift counts, concatenation members, conditions, indices,
  subroutine arguments, ...) keep their own.

No truncation (`NoTrunc.lean`):

- `no_truncation`: if every node follows the specification `SelfRule` and
  the context is at least as wide as the root, then no integral operand is
  evaluated at a width smaller than its self width (11.6.2), and no other
  operand at another type; `no_truncation_self_determined` and
  `no_truncation_assignment` for self-determined expressions and
  right-hand sides of assignments.

The run-time check (`Check.lean`):

- `exprCheck_sound`: an expression that `exprCheck` accepts satisfies
  `SelfRule`, `ReplRule`, `DeclRule`, `NT` and `PropRule` (with the
  formal types read back from the arguments) at every node;
- `propagate_checked`: the check does not reject the output of
  `propagate` for an input that follows `SelfRule`, evaluated at an
  admissible type (`NoTrunc`);
- `propRule_local`: `PropRule` with the formals read back from the
  arguments (`localFormals`) follows from `PropRule` with any formals.

### What is checked at run time

`svtype` and `svsim` check every annotated expression of the design
(`Validate.check`): the expressions of the annotated tree and of the
specializations elaborated for the design (`Env.elaborated`); with
`--no-validate`, they do not.  `exprCheck` decides at every node:

- `SelfRule`, the specification above, on the self types;
- `ReplRule`: a replication that is not an item of an assignment pattern
  follows `ReplSpec`;
- `DeclRule`: an identifier without a scope has the type of a
  declaration of its name in the design (a variable, net, parameter or
  port: the declared type; a typedef or type parameter used as a type
  argument: the type; an enum name: its enum type, or its base type in the
  values of the names of the same enum; a genvar: `int`; the name of a
  function in its body: the return type, 13.4.1), and a function call
  without a scope the return type of a function of its name.  The
  declarations are those of the annotated tree and the members of the
  elaborated class specializations (`Env.classes`), whose types a method
  of a class sees for the members of the specialization that its class
  extends (8.25).  The check
  is not scope-sensitive (the type must be that of some declaration of
  the name), and names without declarations in the tree (instances,
  blocks, loop variables of `foreach`, iterators of `with` clauses,
  pattern identifiers, implicit nets) and names with a package or class
  scope are not checked.  The formal arguments of a covergroup and of
  its sample function are declarations; the iterator `item` of the `with`
  expressions of bins, and the items of a cross in the `with` expression
  of a bins selection, are names whose types are not recorded.  The
  bounds of a range of bins are checked as two self-determined
  expressions;
- `NT`: no truncation at the node (`NoTrunc final self`);
- `PropRule`: the final types of the operands follow from the final type
  of the node (11.8.2), with the formal argument types of calls read back
  from the arguments.

The expression and the labels of a case statement, of a generate `case`
and of a `case` production of a `randsequence` (18.17.3), whose final
types are computed outside of `propagate`, are checked as the operands of
an `inside` node, so that `PropRule` checks that they are evaluated at
their common type (12.5); the patterns of a pattern-matching case
statement are self-determined.  The statements of constant functions,
which are typed during elaboration and are not part of the annotated
tree, are checked when they are typed (without `DeclRule`), including
their case statements; the first failure is recorded in `Env.invalid`
(a failure in a construct whose error is caught by the elaborator, as in
a tentative constant evaluation, is lost).  A failure is reported as an
internal error with the expression and its smallest violating
subexpression (exit code 3).

## What is checked

- assignment compatibility (6.22.3), type equivalence (6.22.2), strict
  enums; nets must have 4-state types (6.7.1); no procedural assignment to
  nets; `const`; unsized constants in concatenations; implicit nets (6.10)
  of the net type of `` `default_nettype `` (22.8): with `none`, an
  identifier that would be an implicit net is an error; with a net type
  other than `wire`, the annotated tree gets a net declaration of that
  type for each implicit net (at the start of its scope), and net ports
  without a net type get it (23.2.2.3; a non-ANSI port only if the body
  does not declare it again).  With `none`, ports without a net type are
  accepted as `wire` ports (as slang, Icarus and Verilator do; the
  standard says they have the default net type);
  procedural continuous assignments (10.6): `assign`/`deassign` of
  variables, `force`/`release` also of nets and of bit- or part-selects of
  vector nets, no bit- or part-selects of variables;
- parameters and type parameters; parameter overrides of instances: an
  instance `M #(...)` refers to a specialization of `M` that is elaborated
  with the overridden values (23.10), so port and hierarchical reference
  types reflect the instance;
- the type of a value parameter without a type and range (6.20.2): that
  of its final value, as a logic vector `[size-1:0]` of its size and
  signedness for an integral value (also for a value of an enum, structure, string literal
  or 2-state type, so `parameter P = A` is not of the enum type), at least
  32 bits for an unsized value (`'0`); a real value gives `real`.  With
  only `signed`, a signed logic vector of the size of the value;
- writes of variables (6.5): a variable may be written by one continuous
  assignment, by one output port of an instance, or by procedural
  statements, but not by a mixture; a variable input port (`input var`)
  is driven by the port.  Variable initializations and procedural
  `assign` count as procedural, `force` as neither; nets may have any
  number of drivers.  Each write is recorded with the longest static
  prefix of its lvalue (11.5.3: members, and selects with constant
  indices, including genvars and parameters), and two writes conflict if
  their prefixes overlap: different members, elements and bits are
  independent (`assign abc.A[3:0]` and `always abc.A[7:4] <= ...` are
  legal, `abc.A[7:3]` is not; `m[i]` with a variable `i` covers all of
  `m`).  Only the selected generate blocks are elaborated (in the
  default mode, the branches of a generate `if`/`case` are exclusive).
  The error is
  reported at the later write, with the position of the earlier one;
- package exports (26.6): only in a package; the package must exist and
  the exported name must be a member that is imported into the package
  (explicitly, or as a wildcard candidate); `p::*` exports all names
  imported from `p`, `*::*` all imported names.  A package then makes
  visible only its own declarations and its exported imports: a name a
  package imports, but does not export, is not visible to an importer of
  that package.  A local declaration hides a wildcard candidate of the
  same name (26.3), and an explicit import of a name already imported
  from the same origin is no conflict.  Deviation: a wildcard candidate
  is exported by `p::*` even if the package never references it;
- `defparam` (23.10.1): `inst.P = v` in the scope of the instance
  `inst` is merged into the parameter values of that instance before
  elaboration (the last one wins; an instance with several instances in
  one item is split); not a local parameter (6.20.4, including the
  body parameters of a module with a parameter port list), not a type
  parameter (6.20.3); other targets (hierarchical, upward, into instance
  arrays or generate blocks) are resolved during the elaboration of the
  design (see "Defparams with hierarchical targets");
- bind directives (23.11): the bound instances are type checked in their
  target scopes like instantiations written at the end of them, with the
  visibility rules of 23.11 (see "Bind directives");
- gates and UDP instances (28, 29): terminals are 1-bit (or, for an
  instance array of n instances, 1 or n bits wide); output terminals are
  net lvalues (as for continuous assignments), inputs are expressions;
  an undeclared identifier in a terminal is an implicit net (6.10, see
  below for `` `default_nettype ``);
  instance array ranges are constant; a UDP instance has one terminal
  per port; `timeunit`/`timeprecision` values are accepted (see the
  parser for the checks);
- virtual interfaces with parameter values (25.9): `virtual I #(...)` is
  the interface type of the specialization of `I` with these values
  (specialized like an instance), so its members have the types of the
  specialization; modport selection as for interface ports.  Deviation:
  assignment compatibility of virtual interfaces compares the interface
  name only, not the parameter values;
- sampled value functions with a clocking event (16.9.3): the event is
  the last argument (the fourth one of `$past`) and its expressions are
  typed like event expressions;
- assignment patterns as operands of `?:` (10.9, 11.4.11): a pattern
  operand takes the type of the other operand, or the target type of the
  conditional;
- design units: duplicate definitions (3.13), unknown units, too many
  parameter or port connections, ports connected twice;
- name spaces (3.13): a subroutine (also a DPI import) cannot have the name
  of another subroutine, a named block, a generate block, an instance, a
  class, a sequence or property, a clocking block or a modport of the same
  scope (module, interface, program, package, compilation unit, generate
  block; in a generate region, the enclosing scope), checked on the items
  of the scope before the predeclaration of its subroutines; the other
  names of a scope are checked when they are declared;
- port connection types (23.3.3): the connection of an input port is
  assignment compatible with the port type, the port type with the
  connection of an output port, and both ways for an inout port (6.22.3:
  integral and real types are converted, unpacked arrays have the same
  number of elements and equivalent element types, unpacked structures
  are of the same type); a `ref` port and its connection have equivalent
  types (23.3.3.2, 6.22.2), as do a port and its implicit `.name` or `.*`
  connection (23.3.2.3, 23.3.2.4); an inout port connects to nets only
  (23.3.3.2, 23.3.3.3).  The connection of an array of instances
  (23.3.3) has the bit length of the port, or that of the port times the
  number of instances, or it is an unpacked array whose leading unpacked
  dimensions have the sizes of the dimensions of the array (23.3.3.5);
  in unroll mode, the types of the parts are checked as the connections
  of the elements (see "Arrays of instances");
- replications (11.4.12.1): the multiplier is a constant without x or z
  bits that is not negative; a replication with a zero multiplier has
  size zero and is only allowed within a concatenation (or the
  concatenation of a replication) with an operand of positive size;
- interfaces (25): interface instances and ports, modport selection
  (`bus.mp`), access restricted to the members of the modport (also the
  subroutines: only those that the modport imports, 25.7), no
  assignment to modport inputs, interface type matching on connection;
  an instance whose interface ports are connected to a specialization of
  the interface with other parameter values, or whose generic interface
  ports (`interface p`) are connected, refers to a specialization of its
  unit in which these ports have the type of the connected interface
  (key `M#(...,.p=interface I#(...))`), so their members have the types of
  that parameterization (`intfArgs`);
- interface-based typedefs (6.18): `typedef p.T name;` for an interface
  port (or instance) `p` and a type `T` of its interface;
- classes (8): properties, methods, constructors and `new` (argument
  checks), inheritance and `super`, `this`, static members `C::m`,
  parameterized classes (specialized on demand), virtual classes cannot be
  constructed, handle assignment only from derived classes or `null`,
  handle comparison;
  For the simulator, the annotated tree names the class that a scope
  prefix of a call or an identifier denotes (`canonScope`: a type name
  `T::f` of a class type, or the name of the class inside the class,
  becomes the class key), and `specializationBodies` checks the body of
  each class specialization (and of each generic class with type
  parameters) with its parameter values (`ClassFacts` has the key of the
  base class and the parameter values).  A method that does not check for
  the actual parameters is kept with its signature, and its name is in
  `ClassDecl.stubs`;
- hierarchical references (23.6): `inst.sig`, `inst.sub.sig`,
  `blk.sig`, `blk[i].sig`, variables of subroutines (`t.k`, `top.f.blk.k`),
  `$root.top.sig`, upward references to unit
  names, references to subroutines in other instances; generate blocks are
  named per 27.6 (`genblkN`); an item that names a later instance or
  generate block of its scope (a hierarchical reference in a process,
  continuous assignment, assertion or net declaration) is checked at the
  end of the scope;
- forward references to subroutines: a subroutine whose signature
  depends on a later item (a parameter or type in its return or port
  types) is declared again before each following item until it can be;
- old-style subroutine ports: `input x; real x;` gives the port the
  type of the later declaration (13.3, 13.4), in the signature and in
  the body;
- unpacked arrays: unpacked array concatenation `{a, b}` and `{}` with an
  unpacked array target (10.10; not for associative arrays, sizes of
  fixed-size targets), `$` in queue selects and slices (7.10.1); the
  array methods with `with` clauses and their iterators, `item.index`
  (7.12);
- functions and class methods called without parentheses (13.5.5);
- drive and charge strengths (10.3.4, 6.3.2.1): no `highz0, highz1`,
  charge strengths only on `trireg`, strengths only on nets;
- interface classes (8.26): `implements`, `extends` between interface
  classes, pure virtual methods only, no construction, implementation of
  all methods with the same prototype, inherited type conflicts
  (8.26.6);
- nested classes (8.23): a nested class `D` of class `C` is the member
  `C::D` (with the key `K::D` for the specialization `K` of `C`), declared
  in the scope of `C`; it sees the types, parameters and static members of
  `C`, has the access rights of the methods of `C` to `local` and
  `protected` members, and no unqualified access to the non-static
  members of `C`; `C::D`, `C::D::t` and `P::C#(...)::D` denote it;
- covergroups (19, `Cover.lean`, `Covergroup.lean`): a covergroup `cg`
  is a type of handles.  It is entered into `Env.classes` like a class
  (`ClassInfo.cover`), under a key qualified by the scope of the
  declaration (`coverKeyHere`): `p::cg` in a package `p`, `$unit::cg` in
  the compilation unit, `m.cg` in a module, interface or program `m`,
  `m.g.cg` in its generate block `g` (without the indices of a generate
  loop), `m#(W=8).cg` in a specialization (as in the ids of blocks); each
  of its coverpoints and crosses `x` is entered under `K::x` for the key
  `K`, as a nested class.  A covergroup embedded in a class `C` (19.4)
  has the key `C::cg` (`ClassInfo.coverOwner`) and declares the property
  `cg` of that anonymous type.  The scope declares the name `cg` as the
  type with its key, so `cg`, `p::cg`, `$unit::cg`, `cg::type_option` and
  `cg::x::type_option` denote the covergroup that the scoping rules make
  visible (3.13, 23.9, 26.3): a covergroup that is visible hides a class
  of the name that is declared elsewhere (`coverOfName?`), and a package
  or class of the name of a covergroup of another scope (`stats::total`
  of a package `stats`) is not affected (`covergroup_scopes.sv` in
  `regression/verilog-elaboration/covergroup`).
  Two covergroups of one name in different scopes are different types,
  and a hierarchical reference `i_a.c.sample(...)` is checked against the
  covergroup of the module of `i_a` (with the parameter values of the
  instance, if the default mode checked it with them).  The types of
  handles are printed with the key (`class m.cg`, `class p::cg`).  So `cg c = new(args);`, `c = new;`,
  `c == null`, handle assignments (only between handles of the same
  covergroup) and handles as arguments or array elements are typed as
  for classes, and the arguments of `new` and of `sample` are checked
  against the formal arguments of the covergroup and of `with function
  sample`.  The predefined members (19.7, 19.8, 19.10):
  `option` and `type_option`, unpacked structures with the members and
  types of 19.10 (covergroup: `name`, `weight`, `goal`, `comment`,
  `at_least`, `auto_bin_max`, `cross_num_print_missing`,
  `detect_overlap`, `per_instance`, `get_inst_coverage`; coverpoint:
  `weight`, `goal`, `comment`, `at_least`, `auto_bin_max`,
  `detect_overlap`; cross: `weight`, `goal`, `comment`, `at_least`,
  `cross_num_print_missing`; type options: `weight`, `goal`, `comment`,
  and for a covergroup `strobe`, `merge_instances`, `distribute_first`;
  `string` for `name` and `comment`, `bit` for `detect_overlap`,
  `per_instance`, `get_inst_coverage`, `strobe`, `merge_instances` and
  `distribute_first`, `int` otherwise), readable as `c.option.at_least`,
  `c.cp.option.weight`, `cg::type_option.goal` and
  `cg::cp::type_option.weight`, and assignable except for
  `option.per_instance` and `option.get_inst_coverage` ("can only be set
  in the covergroup definition"), `option.auto_bin_max` and
  `option.detect_overlap` ("only ... in the covergroup or coverpoint
  definition", 19.7) and `type_option.strobe` (19.7.1); the coverpoints
  and crosses as members (`c.cp`); the methods of Table 19-5:
  `sample(...)`, `get_coverage([covered_bins, total_bins])`,
  `get_inst_coverage([...])` (no arguments, or two variables of type
  `int`, which are passed by reference), `set_inst_name(string)`,
  `start()` and `stop()` of a covergroup, and `get_coverage`,
  `get_inst_coverage`, `start` and `stop` of a coverpoint or cross;
  `cg::get_coverage()` on the type.  Through the type, only
  `type_option` and `get_coverage` are accessible; a covergroup has no
  other members or methods (the formal arguments are not members, 19.3,
  and the methods of classes such as `randomize` do not apply).
  `$get_coverage()` returns a real; `$set_coverage_db_name` and
  `$load_coverage_db` take one argument, the file name (19.9).
  Checked in a declaration:
  the formal arguments (no `output` or `inout`, 19.3); the arguments of
  the sample function (no name of a covergroup argument, no `output` or
  `inout`, used only in the expressions of coverpoints and in guards,
  19.8.1); the clocking event; the options (the members that the level
  has in Table 19-2 and Table 19-4, the type of the value, a constant
  expression for a type option, 19.7.1; a weight that is a constant is
  not negative as an `int`, Table 19-1, Table 19-3, while one that
  depends on an argument is checked by `svsim`; no option set twice in
  the covergroup, in a coverpoint or in a cross, 19.7); coverpoints (an
  integral expression, also if a type is given for the coverpoint, to
  which it is then converted as in an assignment; the type is integral,
  19.5); guards (a condition); bins (integral or real values,
  which the simulator casts to the type of the coverpoint, 19.5.7;
  ranges whose bounds may be `$`, but not both; an integral number of
  bins and repetition counts; a `with` expression on the iterator `item`
  of the type of the coverpoint, `cp with` only for the coverpoint
  itself, 19.5.1.1; a set expression that is an array, not an
  associative one, of integral or real elements, 19.5.1.2; no
  `ignore_bins` that is `default` or `default sequence`, 19.5; no
  transition of the length 0: a single set of values, also with a
  repetition whose (first) count is the constant 1, `(v)`, `(v, w)` or
  `(v [* 1])`; no array of bins and
  no `ignore_bins` or `illegal_bins` with a goto or nonconsecutive
  repetition, 19.5.2, 19.5.5, 19.5.6); the expressions of bins
  (`covergroup_expression`, footnote 28 of A.10: values, bounds, numbers
  of bins, repetition counts, `with` and set expressions, also in a
  cross): their variables are non-ref arguments of the covergroup or
  constants (`const` properties) of the class of an embedded covergroup,
  everything else is a constant expression (no other variable or net,
  no hierarchical name), their system function calls are constant
  system function calls (19.5, 11.2.1), and the functions that they call
  have only `input` and `const ref` arguments (19.5); in a class, the
  constructor initializes an instance constant that such an expression
  of an embedded covergroup uses before the (first) constructor call of
  the covergroup, and not with it in the body of a loop or of a
  fork-join_none (19.5); crosses
  (items that are coverpoints of the covergroup or integral variables,
  for which the cross declares an implicit coverpoint, listed in the
  tree as `implicit coverpoint`; `binsof(x)` of an item, `binsof(x.b)`
  of bins of its coverpoint, the `intersect` list, a `with` expression
  on the items as variables of the types of their coverpoints, an
  integral number or `$` after `matches`, 19.6.1.2; a cross set
  expression that is assignment compatible with `CrossQueueType`, the
  queue of the structure `CrossValType` with a member for each item of
  the cross, of its name and of the type of its coverpoint; the two
  types are implicit typedefs in the body of the cross, so that
  `CrossQueueType'(q)` casts a queue of another type; an identifier that
  is not the name of the cross is a cross set expression, 19.6.1.3,
  19.6.1.4); no two coverpoints,
  crosses or bins of a name, no coverpoint or cross with the name of a
  predefined member.  The variable of an embedded covergroup is assigned
  only in the constructor of its class (19.4).  A coverpoint without a
  label has the name of the variable that is its expression (19.5),
  otherwise no name (`<N>` in the tree, for the `N`-th item of the
  covergroup), as a cross without a label;
- block event expressions of covergroups (19.3, A.2.11): `@@(begin X or
  end Y ...)`, where each name is a `hierarchical_btf_identifier`,
  resolved in the scope of the covergroup declaration
  (`Cover.blockTarget`): a named block of a statement (9.3.4, a `begin`
  or `fork` block, also of a procedure, a subroutine or a generate
  block, reached by a hierarchical name, `blk.inner`, `t.blk`,
  `g[1].blk`, `u1.blk`, `top.blk`), a task or function (also of an
  instance or interface instance, `u1.t`, `bus.t`), or a class method:
  `C::m` (the method that class `C` declares or inherits, on any
  object), `h.m` through a class handle
  `h` (the method that `h.m()` calls, on the object of `h`), and in a
  covergroup embedded in a class (19.4) a method `m` of the class, which
  is `this.m`.  A static method has no object: `h.sm` is the method of
  the class.  Rejected, with the position of the name and the section:
  a name that is not declared, one that denotes something else (a
  variable, an instance, a generate block, 27.6, a clocking block, 14.3,
  a type, a property of a class), a member of a package, a scope `q::`
  that is not a class, a class without the method, a method that is not
  visible (8.18), a pure virtual method or a method of an interface
  class without a handle (8.21, 8.26), a method of a covergroup (they
  are built-in, 19.8), a prefix that is neither a scope nor a class
  handle, and a scope without the member.  Since hierarchical names are
  not resolved in the order of the declarations, the names of a
  covergroup that is not embedded in a class are resolved at the end of
  its scope (the module, generate block, package or compilation unit,
  `itemsF`), so that a covergroup may name the blocks of procedures that
  follow it.  A named block in an unnamed block without declarations,
  or in a `for` loop that declares no loop variable, is a name of the
  enclosing scope (9.3.5, 12.7.1), also for other hierarchical
  references; the named blocks are told from generate and clocking
  blocks by `Env.stmtBlocks`.  The typed tree keeps the name as written
  with what it denotes (`BlockTarget`: `named block`, `task`,
  `function`, `method C::m`, or `method m through a handle of class C`
  with the annotated handle, which translation validation checks): the
  name is resolved again by `svsim` in each instance of the scope of the
  declaration, so that the covergroup of `top.u1` names the blocks of
  `top.u1` (`simulation/README.md`).  There is no `iff` in a block event
  expression (A.2.11);
- `extern` methods and constraints with out-of-block declarations (8.24,
  18.5.1) whose prototypes must match; `pure` constraints (18.5.2);
- constraint blocks and inline constraints (18.5, 18.7, 18.12.1): the
  expressions are typed in the scope of the class (inline: of the class
  of the object, then the scope of the call; with an identifier list,
  only the listed names in the class; `local::` names and `local::this`
  in the scope of the call, 18.7.1; `this` and `super` bind to the object);
  constraint expressions and the conditions of `->` and `if` are integral
  or real and have no operators with side effects (18.5); `dist`: the
  expression and values typed as for `inside`, integral weights, at most
  one `default` (with `:/`), real ranges with a `:/` weight, not applied
  to `randc` variables (18.5.3); `unique`: variables or arrays of
  equivalent integral or real leaf types, no `randc` (18.5.4); `foreach`:
  loop variables of the index types, no more than the dimensions, not the
  name of the array (18.5.7.1); `soft`: no `randc` variables (18.5.13);
  `disable soft`: an integral or real variable (18.5.13.2);
  `solve ... before`: integral or real `rand` variables (not `randc`, not
  state variables) or `size()`, no circular orderings among the
  constraints of a class or an inline block (18.5.9); function calls
  are checked as calls; a scope randomize takes no identifier list and
  no `null` (18.7, 18.12);
- random variables (18.4): no `randc` of real types, class handles or
  unpacked structures; no `rand`/`randc` of unpacked or tagged unions;
- streaming concatenation (11.4.14): bit-stream operands, slice sizes,
  widths of source and target, `with [...]` items;
- clocking blocks (14): named, `default` and `global` clocking, clocking
  variables (inputs read-only), `##` cycle delays, `$global_clock` and
  the sampled-value functions of global clocking;
- `randcase` weights and `randsequence` productions (18.16, 18.17);
- system functions and tasks (20, 21): argument counts and types;
- encapsulation (8.18): `local` members are visible only in their class,
  `protected` members also in subclasses; `const` properties without an
  initializer are assigned only in `new` (8.19);
- the built-in methods `randomize`, `pre_randomize`, `post_randomize`,
  `srandom`, `get_randstate`, `set_randstate`, `rand_mode` and
  `constraint_mode` (18.6–18.9), which cannot be overridden; the
  arguments of `randomize(...)` and `std::randomize(...)` (18.11, 18.12);
- the package `std` (15.3, 15.4, 9.7): `semaphore`, `mailbox #(T)` and
  `process` are declared by a SystemVerilog prelude
  (`StdPkg.lean`) that is parsed before the user's files unless they
  define a package `std`; its names are found after those of the user;
- subroutine calls: named argument binding `.a(e)` and per-formal
  defaults (13.5.4), `const ref` formals are read-only; functions may not
  contain timing controls (also of blocking assignments), `wait`,
  `wait fork`, `expect`, `fork`-`join`/`join_any` or task calls
  (13.4.4); `return` is not allowed in a `fork` (9.3.2);
- procedures (9.2.2.2–9.2.3): `always_comb` and `always_latch` may not
  contain timing controls (also of blocking assignments; the delay of a
  nonblocking assignment is allowed), `wait`, `wait fork`, `expect`,
  `fork` (any join) or calls of tasks that can block; `always_ff` has
  exactly one event control (counted in its text, also in loops and
  branches), no delay controls, no timing controls of blocking
  assignments and no calls of tasks that can block; a `final` procedure
  allows only the statements of a function. A task can block if its body
  contains, other than in a `fork`-`join_none`, a timing control, `wait`,
  `wait fork`, `expect` or a call of such a task; the called tasks are
  looked up in the scope of the procedure, and method calls of tasks
  (`obj.t()`, `intf.t()`) are not checked. A nonblocking event trigger
  with a delay (`->> #d e`) is allowed in these procedures and in
  functions (13.4.4: it does not block);
- jump statements (12.8): `break` and `continue` only in a loop, not in a
  `fork` to control a loop outside of it; `break` also in the code blocks
  of a `randsequence`, `return` only in a subroutine or in the code blocks
  of a `randsequence` (18.17.6). Statements without an expression carry no
  position, so the errors of `break`, `continue`, `return;`, `fork` and of
  the event controls of `always_ff` give the position of an enclosing
  construct;
- DPI (35): imported subroutines (`pure`/`context`, C names), with the
  argument and result type restrictions of 35.5.4–35.5.6 (no `ref`
  formals, small result types); exports of subroutines of the same scope;
- tagged unions and pattern matching (11.9, 12.6): `tagged m [e]` needs a
  member `m` of the tagged union target and a value exactly when `m` is
  not `void`; patterns (`.v`, `.*`, constant integral expressions,
  `tagged m [p]`, structure patterns by position or by name) are checked
  against the type they match, their identifiers are unique and are
  declared for the filter, the remaining clauses of the predicate and the
  true branch (`case ... matches`, `if (e matches p &&& ...)`,
  `e matches p ? a : b`);
- enums (6.19): name ranges `n[N]`, `n[N:M]`; a sized literal value has
  the width of the base type; x/z values only for 4-state base types and
  not followed by a name without a value; no operator assignment or
  increment of an enum variable without a cast (6.19.4);
- assignment patterns: one item per element of a fixed-size array
  (10.9.1); replication in structure patterns (`'{3{1}}`, 10.9.2); a
  string literal assigned to an unpacked array of bytes (5.9);
- event controls: no edge of a real expression (9.4.2); event triggers
  `->`/`->>` need an event (15.5.1); forward type declarations must be
  resolved in the same scope (6.18); `specparam`s (6.20.5) are checked
  as `const` variables, so they cannot be used in parameter values;
- user-defined nettypes (6.6.7, 6.7.2): valid data types (integral,
  `real`/`shortreal`, fixed-size unpacked arrays and unpacked structures
  of these), aliases, the resolution function (a function returning the
  data type with one argument, a dynamic array of the data type; a static
  method for a class scope); a nettype only declares nets and ports; a
  net of a nettype without a resolution function has at most one driver
  (continuous assignments, net declaration assignments, output port
  connections, being an input port; checked like the variables of 6.5);
- `interconnect` nets and ports (6.6.8, 6.7.1, 23.2.2): no data type, no
  strength, at most one delay, no net declaration assignment, no
  `signed` and no default value for ports; an interconnect is only used
  in port connections, as a net lvalue of interconnects only, and not
  connected to a variable port (23.3.3.2); it takes the type of its
  connections;
- the type operator (6.23): `type(e)` (not evaluated, no hierarchical
  references) and `type(data_type)` in declarations, parameter values and
  casts; `==`, `!=`, `===` and `!==` of two type references are the
  constants `1'b1`/`1'b0` (matching types, 6.22.1: identical types, and
  an integer atom type and the vector type of the same width, signedness
  and states); a `case` or generate `case` over a type reference has type
  references as items and is elaborated as a `case` over these constants;
  type references are not allowed as other operands;
- SVA (16): Boolean expressions in sequences must be integral; sequence
  and property instances are expanded with argument checks (missing and
  extra arguments, defaults; named arguments are not supported); clocks
  resolve from the explicit clocking event, the enclosing `always` block,
  or `default clocking`;
  `disable iff` from the property or `default disable iff`; `$past`,
  `$rose`, `$fell`, `$stable`, `$changed`, `$sampled`;
- local variables of sequences and properties (16.10): their types (those
  of 16.6), their initializers (in order, each may read the ones before
  it), no local variable with the name of a formal; sequence match items
  `(s, item, ...)` and `first_match(s, item, ...)` (16.10, 16.11) assign
  only local variables (or untyped formals bound to them), call only tasks,
  void functions and system tasks, and are not attached to a sequence that
  admits an empty match; the flow of local variables (F.5.4): a local
  variable is read only where it is assigned, through `##`, repetition,
  `or` (assigned in both operands), `and`/`intersect`/`within` (not
  assigned in both), the antecedent of `|->`/`|=>`, and instances of
  named sequences (a local variable passed as an entire actual flows out
  if the formal does); no local variable in a clocking event.  An instance
  of a sequence or property with local variables keeps them, around its
  expanded body (`Sva.locals`);
- `expect` (16.17): like a concurrent assertion, a blocking statement, so
  not in functions;
- `@s` on a named sequence `s` (9.4.2.4): `s` is a sequence (not a
  property), without an edge; the event expression is the name of the
  sequence, of type `void`;
- `let` (11.12): declarations in modules, interfaces, programs, packages,
  the compilation unit, generate blocks, blocks and subroutines; the names
  of the body are resolved in the scope of the declaration (and must be
  declared there), the actual arguments in the scope of the instance;
  arguments by position and by name `.x(e)`, defaults (typed in the scope
  of the declaration), typed formals of the types of 16.6 (the actual is
  cast compatible and cast to the type of the formal, shown as a cast);
  each instance is replaced by its expanded, typed body; instances in
  constant expressions are evaluated (without the casts of typed formals);
  hierarchical references to a `let` are not supported.

## `svtype --show-types`

For comparisons with other tools, `--show-types` prints the elaborated
types and parameter values with source positions instead of the
annotated tree, as tab-separated lines (each distinct line once):

```
T  file:line:col  kind  depth  mode  self  final
P  file:line:col  name  mode  type  value
```

- `T`: an expression node.  The position is where its source text
  starts (for infix and postfix forms, the start of the first operand);
  `kind` is one of `lit`, `name`, `select`, `range` (part-selects),
  `member`, `unary`, `binary`, `cond`, `inside`, `concat`, `repl`,
  `call` (also system and method calls), `cast`, `pattern`, `stream`,
  `incdec`, `assign`, `tagged`, `other`; `depth` is the number of
  enclosing nodes of the same kind at the same position (`a + b + c`
  has the `binary` nodes 0 and 1 at `a`).  A type is `width s|u 2|4
  type` (width, signedness, 2- or 4-state) for integral types and
  `- - - type` otherwise.  The nodes are those of the top-level
  expressions of the annotated tree (assignments, parameter values,
  conditions, case expressions and labels, ...) whose parse tree has the
  same shape, so nodes that the elaborator rewrites are not listed.
- `P`: a value parameter at the position of its name, with its type and
  its value (`W'b...` with x/z bits, `real r`, `str "..."`, `other` for
  unpacked values, `none` if it cannot be evaluated).
- `mode`: `D` for the elaboration in the default mode (step 1 below),
  `E` for the elaboration from the top-level units (step 2), so a unit
  with several specializations has one `E` line per distinct type or
  value.

Errors are reported as `file:line:col: type error in <context>: <message>`,
where the context is the chain of units, instances, blocks and subroutines
being elaborated.

## Parameters of top-level modules

`checkSourceEnv src params` overrides parameters of the top-level modules
(the modules not instantiated anywhere, 23.3.1) with the values of
`params` (from `-P [TOP.]NAME=VALUE`). Values are constant expressions or
types and are checked like the parameter assignments of an instance; the
values are recorded in `Env.topParams` for the simulator. Values may be
real, 4-state (`-P 'X=4\'b1x0z'`), strings, structures and arrays.

## Constant expressions

A constant expression (11.2.1) is typed like any other expression
(`infer` and `propagate`), and the annotated tree is evaluated by
`ConstEval.lean` with the 4-state values of the simulator
(`simulation/Value.lean`): each operator is evaluated at its final type
(11.6, 11.8.2), so `4'd15 + 4'd1 == 4'd0` holds, with truncation, sign
extension, x/z bits, `real` arithmetic and the conversions of 6.12.2
(`$rtoi`, `$itor`, `$realtobits`, `$bitstoreal`, real parameters).  This
applies to parameter values (at the type of the parameter), ranges,
replication counts, generate conditions and loops, and case labels of
generate `case`.  Where an integer is needed (a range bound, a count), a
value with x or z bits is an error.  Selects and part-selects of
parameters, members of structure parameters (nested, with array
elements, from assignment patterns) and the methods of enum, string and
array parameters are evaluated.  A parameter whose value cannot be
evaluated reports its error where it is used.  A constant value has at
most 2^24 bits (an implementation limit; for example, `v[n-1:0]` with an
unsigned `n = 0` has 2^32 bits).

Parameter overrides (23.10) are passed as literals of the value at the
type of the actual, which is checked for assignment compatibility with
the parameter (so an enum parameter takes a value of its enum type).

## Constant functions

A call of a function in a constant expression is a constant function
call (13.4.3).  The body of the function, recorded when the function is
declared, is typed once (into the `CEval.CStmt` form) and interpreted:
local variables and arguments (with defaults), blocking assignments
(also to selects and members, with `+=` etc. and `++`/`--`), `if`,
`case`/`casex`/`casez`, `for`, `while`, `do while`, `repeat`, `forever`,
`foreach`, `break`, `continue`, `return`, calls of other constant
functions (also recursive and in packages) and the constant system
functions.  `$display` and similar tasks are ignored; `$error` and
`$fatal` end the evaluation with an error.  Calls are memoized by their
argument values.  Errors: a task, a DPI import, a function with
`output`/`inout`/`ref` formals, a hierarchical reference, a reference
to a variable or net outside the function, a non-blocking assignment, a
system function that is not constant, a call deeper than 1000 levels or
an evaluation of more than 1000000 loop iterations and calls.

Static functions of classes (8.10) are constant functions too (13.4.3,
13.8): `C::f(...)`, `C#(...)::f(...)` (also `C#()::f`), `P::C#(...)::f`,
through a typedef of a specialization, a derived class or a nested class,
and unqualified inside the class.  Each specialization (8.25) records its
own declaration of each static function with a body, and its body is
typed and interpreted in the scope of the specialization, with its
parameter values and types, in the scopes of the class declaration (so a
class declared in a module sees the module's parameters and functions).
A parameter of the class may call a static function of the class that
is declared after it.  The restrictions of 13.4.3 apply: a reference to
a property (also a `static` or `const` one) is an error, as is a call of
a method that is not static (also from a static function) or a call
through a class handle.  A class declared again (in another
parameterization of the module that declares it) has its specializations
elaborated again.

A class with a parameter without a default (8.25, as in the example of
13.8) is elaborated for its specializations; its generic class, if it
cannot be elaborated without the values of these parameters, is kept
without members and its method bodies are not checked.

A module with a parameter without a default value (`#(parameter int N)`,
6.20.1) is not implicitly instantiated (6.20.2): if it is not
instantiated, it is a top-level module only if `-P` gives the values of
all such parameters, and otherwise it is not elaborated at all.  If no
top-level module remains because of this, that is an error.

## Elaboration of the design

`checkSourceEnv` checks a design in two steps:

1. **Default mode.** Each unit is checked once, with its default parameter
   values (top-level units with those of `-P`); generate loops are
   annotated once (for the first iteration), and both branches of a
   generate `if`/`case` are checked (as exclusive alternatives, 6.5).
   An instance with parameter overrides refers to a specialization of its
   unit, checked on demand in the same mode.  The defaults need not be
   the values of any instance, and generate blocks that are not selected
   are not elaborated (27.5), so an error in a block of a conditional or
   loop generate construct is not reported here (`deferGen`, counted in
   `Env.deferred`): the block is kept empty.  This step gives the scopes
   of the units for hierarchical references between units, and the
   annotated tree that `svtype` prints.  Its errors are not reported for
   the units that step 2 elaborates.
2. **Elaboration from the top-level units** (`Env.select`, 23.3.1,
   23.10, 27.3–27.5). Each top-level unit is checked with its parameter
   values, and each instance, recursively, refers to the specialization of
   its unit with the instance's values (also an instance without
   overrides: key `M#()`), elaborated once per distinct set of values
   (key `M#(P=v,...)`).  Generate loops are unrolled, and only the
   selected blocks of conditional generate constructs are elaborated, so
   missing modules or primitives, zero replications, driver conflicts or
   elaboration tasks (`$error`, `$fatal`, 20.11) in blocks that are not
   selected are not errors, while those in selected blocks are.  The
   specializations are collected in `Env.elaborated`; `svtype` and `svsim`
   validate them (`Validate.check`), and `svtype` prints the first one of a unit whose check
   in step 1 failed or deferred a block.

A unit that is only instantiated in generate blocks that are not selected
is not part of the design and is not elaborated (27.5), so its errors are
not reported; nor are those of a unit that is not implicitly instantiated
(6.20.2).  The errors of step 1 are reported for the remaining units that
step 2 does not elaborate: the interfaces that are not instantiated.

If the constant evaluator cannot compute a value that step 2 needs (a
generate condition, case item or loop bound that uses a parameter whose
value it cannot compute, or an unsupported constant expression; an
overriding parameter value that it cannot compute), the generate
construct, or the specialization, is checked as in step 1
(`Env.fallback`), and the step-1 errors of the units instantiated there
are reported (`Env.unsure`).

## Defparams with hierarchical targets

A defparam whose target is not an instance of its own scope (`a.b.c.P`,
`g[1].u.P`, `u[2].P`, `top.u.P`, `$root.top.u.P`, or `P` for a parameter
of its own instance) is resolved during step 2 above (23.10.1, 23.10.4):

- Step 2 records the absolute path of every instance and generate block
  it elaborates (`DefparamState.paths`) and every defparam
  (`DefparamRec`): its scope, the enclosing instances, and its value,
  evaluated in the scope of the defparam (23.10.1), self-determined.
- `resolveDefparams` resolves each name as in 23.8: downwards from the
  scope of the defparam or an enclosing scope of its unit, then upwards
  in the scopes of the enclosing instances (also by the unit name of an
  enclosing instance), then among the top-level units.  Following 23.10.4.1
  and 23.10.4.2, a defparam is resolved as early as possible: first with
  the scopes that are inside at most as many generate blocks as the
  defparam, then with one more, and so on (so `m.n.p` in the example of
  23.10.4.2 is the parameter of `m1`).
- The values are applied by instance path: they take precedence over the
  parameter value assignments of the instance (23.10.3), and the key of a
  specialization includes the values of the defparams that target
  instances below it (`M#(P=v){a.b.Q=w}`), so two instances of a unit
  with different defparams (also deep below them) are different
  specializations.  With such defparams, an item with several instances is
  split into one item per instance (`Rewrite.splitInsts`); likewise with
  bind directives that are resolved here (see "Bind directives").
- The design is elaborated again with the values of the previous pass
  until they do not change (`checkSourceEnv`).  The first pass, and a pass
  after one that failed, only collect the defparams: errors in items are
  ignored.  This is a fixed point of the order of 23.10.4.1: a defparam may
  change a parameter that controls a generate construct, and target
  instances in the generate blocks that this selects.  If the values do
  not converge within 16 passes (a defparam that changes a parameter that
  its own value or target depends on), that is an error.
- The svsim elaboration (`Sim.elabInst`) merges the final values into the
  parameter values of the instances by path.

Errors: a name that is not found; a target that is not an instance (a
generate block) or does not exist; a local parameter (6.20.4), a type
parameter (6.20.3) or a specparam (6.20.5); a defparam in a generate block
or in an array of instances whose target is not below it (23.10.1), or
in or below an instance created by a bind directive whose target is not
in that instance (23.11); a
defparam of a parameter of its own instance whose value depends on that
parameter.

Decisions on the cases that 23.10.1 leaves open or undefined: of several
defparams of one parameter, the last one in the source text wins, with
the units in the order of the source text (also across files) and then
by line and column; one defparam in several instances of its unit that
sets different values of one parameter (through an upward or absolute
name) is an error; a defparam of a parameter of its own instance (by an
upward name, as in 23.10.4.2, or by a simple name) is allowed.

Limitations: the value is not evaluated in the assignment context of the
type of the target parameter (as for an override of a parameter whose type
depends on other parameters); an element of an array of instances (only
one-dimensional arrays) that defparams target is elaborated as a
specialization of its own; in the annotated tree of `svtype`, its ports
and the hierarchical references into it are those of the array (in
unroll mode, those of the element, see "Arrays of instances"); targets below generate constructs or
instances that are checked in the default mode (`Env.fallback`) are not
checked; defparams in such regions are ignored.

## Bind directives

A bind directive `bind target [: instances] M #(...) i(...), ...;` (23.11,
A.1.4) adds the instances of its instantiation to its target scopes.  It
may be written in the compilation unit (a `description`, A.1.2), in a
module or an interface, and in a generate block of these (a
`module_common_item`); not in a program, also not in a generate block of
a program (A.1.7 and footnote 5 of A.10: a parse error), and not in a
package (A.1.11).

- **Targets.**  With a list of target instances, `target` is the target
  scope, a module or an interface, and the instances are bound into the
  listed instances, which must be instances of it.  Without the list, a
  `target` that is not the name of a design unit is one target instance.
  A simple name that is the name of a design unit is the target scope,
  and the instances are bound into every instance of that unit, unless
  the name also resolves to an instance name: then they are bound into
  that instance only (23.11).  A simple name resolves to an instance name
  as the first name of a hierarchical name does (23.8 a to c): an
  instance in the scope of the directive or an enclosing scope up to its
  unit, then in the parent scopes of the enclosing instances
  (`dpTarget` with `instOnly`).  The name of the unit of an enclosing
  instance and a generate block of that name are no instance names.  In
  the compilation unit, the only instance of that name is the top-level
  instance of the unit itself (23.3.1), so the two readings agree.  A
  target instance is a hierarchical name with constant selects, resolved
  like the target of a defparam (23.8, `dpTarget`): downwards from the
  scope of the directive or an enclosing scope of its unit, upwards
  through the enclosing instances (also by the name of the unit of an
  enclosing instance), among the top-level units, or from `$root`.  It
  may be in generate blocks, also of a loop (`g[1].u`), and it may be an
  element of an array of instances (`u[1]`).  If the target scope is an
  interface or the target instance is an instance of an interface, the
  instantiation is one of an interface (footnote 4 of A.10; checkers are
  not supported).
- **The bound instance** behaves as if it were instantiated at the end of
  the target scope: it is elaborated after the other items of the scope
  (also after the deferred ones, except those that refer to the bound
  instances, `itemsF`), its port connections (ordered, named, `.name`,
  `.*`) and its parameter values are resolved and type checked in the
  target scope, an identifier that is not declared there is an implicit
  net of the target unit (6.10), an output drives the variables and nets
  of the target scope (6.5), and the instance can be referenced
  hierarchically (`dut.chk.x`, also from the target unit itself).  `M`
  is a module, an interface or a program, found by the usual lookup of a
  definition name (definition names are not declarations of the
  compilation unit).  A unit that is only instantiated by bind
  directives is not a top-level unit (23.3.1).  The order of the
  directives does not matter: an instance that refers to the instance of
  a later directive is elaborated after it.
- **Visibility** (23.11).  The instantiation sees the declarations of the
  target scope and the names imported into it, and nothing outside of it
  (`DefparamState.inBind`, `Env.bindLookup`): not the compilation-unit
  scope (also not by `$unit::x`, and not the names imported into it),
  and of the wildcard import candidates of the target scope only those
  that a reference of the target scope has imported (`Env.wildImported`,
  26.3); the directive itself imports none.  `.*` does not connect a
  port whose name only such a hidden declaration has: the connection is
  replaced by `.name` connections of the other ports, and the port is
  not connected (its default value applies, 23.3.2.4).  An error for an
  undeclared name says why the name is hidden (`bindHiddenNote`).  Names
  of the built-in package `std` stay visible, although 26.7 imports it
  into the compilation unit: 26.7 also says that its declarations are
  available in every scope.  A constant function or a `let` body is
  evaluated in the scopes of its declaration.
- **Type parameters** (23.11).  A type parameter value that is a type
  name (`T`, `p::T`, also with dimensions) is looked up in the scope of
  the directive when the directive is checked (`bindTargets`,
  `BoundInst.types`) and in the target scope when the instance is
  elaborated; it must be visible in both, and the two types must match
  (`Ty.matching`, 6.22.1).
- **Defparams** (23.11).  A defparam in or below a bound instance changes
  only parameters in that instance (`DefparamRec.bound`, checked in
  `resolveDefparams` like the generate-block rule of 23.10.1).  A
  defparam outside of the instance may change parameters in it.
- **Parameters of bound instances** (23.11).  A hierarchical reference
  to a parameter of a bound instance is an error in a constant
  expression outside of that instance (`Expr.boundParamRefs`, called by
  the constant evaluator during the elaboration of the design): in a
  range or type, a parameter value, a generate condition.  Uses that are
  not constant (continuous assignments, procedural code, delays) are
  allowed, and so are constant uses inside of the instance (a unit
  that is instantiated inside and outside of the bound instance is an
  error for the instance outside, also when its specialization is reused,
  `DefparamState.bindRefHit`).  In the target unit itself, a constant
  expression cannot refer to the bound instance at all, as it is added
  at the end of the scope (the error says so, `boundNote`).
- **Mechanism.**  The elaboration environment has two tables
  (`DefparamState.bindUnits`: the instances bound into all instances of
  a unit; `bindInsts`: the instances bound into single instances, by
  absolute instance path), and `checkUnit` elaborates the instances of
  the tables at the end of the unit it checks (`itemsF`, `boundInst`),
  in every mode.  So a bound instance is an ordinary `inst` item of the
  annotated unit, which is what `svtype` prints and validates and what
  `svsim` and `svsynth` see (`Sim.elabUnit` gives the path of the
  instance).  A directive of the compilation unit with a target scope
  and without target instances is entered into `bindUnits` when it is
  checked, before the units are.  All other directives are recorded
  during step 2 of the elaboration of the design, like defparams with
  hierarchical targets (`DefparamRec.bind`): only the directives of the
  selected generate blocks of the elaborated instances take effect.
  `resolveBinds` resolves the target instances against the scopes of
  the design, and the design is elaborated again with the tables until
  they (and the values of the defparams) do not change, so a bound
  module may itself contain defparams and bind directives, and a
  defparam may set a parameter of a bound instance or select the
  generate block of a directive.  The key of a specialization includes
  the instances bound into its instance and into the instances below it
  (`M#(P=v)[.u<file:line:col:name]`), with the types of their type
  parameter values, so that the instances of a unit with different bound
  instances are different specializations.
- **What `svtype` prints.**  The directive is printed where it is
  written (`bind` with the target as in `--show-parse`, and the names of
  its instances); the bound instance is printed, with its annotated
  connections and parameter values, as an `instance` at the end of its
  target unit.  For a unit with bound instances that only the
  elaboration of the design adds, the tree of the unit is that of its
  first elaborated specialization with the most bound instances.

Errors (at the position of the directive, unless noted): a directive in
a program (a syntax error); the target scope or the target instance is
not found; the target is a program, an instance of a program, a
user-defined primitive or a generate block; a target instance is not an
instance of the target scope of the directive; the instantiated unit is
not found, or is a user-defined primitive; a module or program bound
into an interface or an interface instance; a type parameter value that
is not visible, or does not denote matching types, in the two scopes; a
name that is hidden from the instantiation (see "Visibility"; the error
is at the name); the name of a bound instance is a name of the module
name space of the target scope (3.13: a declaration, a port, an
instance, a generate block, a named block, an explicitly imported name or
a wildcard import candidate that a reference has imported; a candidate
that is not imported is hidden by the instance, 26.3), also by another
bind directive, by another instance of the same directive, and by the
same directive if its unit has several instances that bind into the same
scope (23.11); the target is an instance created by a bind directive, or
below one, also when the directive has a target scope and only some
instances of that scope are below a bound instance (23.11: no binding
underneath another bind instantiation; this includes binding a unit into
itself); a defparam in or below a bound instance whose target is outside
of it (at the defparam); a hierarchical reference to a parameter of a
bound instance in a constant expression outside of it (at the
reference); and the errors of the instantiation in the target scope (an
undeclared identifier in an expression, port types, driver conflicts).

Not applicable: configurations and libraries (33) are not supported (the
parser rejects `config` and `library`), so there is no library mapping
for a bind directive to use or ignore (23.11).  For the same reason, and
because a second definition of a name is an error (3.13 a) and nested
module declarations are not supported, the design never has two modules
or interfaces with the name of a target scope, which 23.11 makes an error
for a directive without target instances.

Differences to the Verilog front end of EBMC (`src/verilog`), each decided
by 23.11: a directive takes effect also if its target was elaborated
before the unit of the directive (there: "bind target has already been
elaborated"; 23.11: the order of the directives does not matter, and the
instance is as if at the end of the target scope); a directive in a unit
with several instances that binds into the same scope more than once is
an error (there, it is applied once; 23.11 names this case as a name
clash); a simple name that is not a design unit is looked up as an
instance (there: "not found"; a `bind_target_instance` is a
`hierarchical_identifier`, A.1.4); a directive with a target scope, one
of whose instances is below a bound instance, is an error (there, it is
accepted; 23.11 forbids binding underneath another bind instantiation,
without an exception for target scopes).

Limitations:

- Checkers are not supported, so a checker instantiation in a bind
  directive is rejected: `p::c` as a syntax error, a simple name as a
  unit that is not found (23.11 allows them).
- Only a type parameter value that is a type name is checked in the scope
  of the directive; type names inside a type (`struct { T a; }`) are only
  resolved in the target scope.  Types match by `Ty.matching`, which
  compares structures and unions by their members and typedef name: two
  struct types declared separately with the same name and members are
  taken as matching, although 6.22.1 says they are not.
- A directive in a part of the design that is checked in the default mode
  (`Env.fallback`: a generate condition or parameter value that the
  constant evaluator cannot compute), and a target instance in such a
  part, are errors ("not supported").
- A bound instance in an element of an array of instances is type
  checked (the element is elaborated as a specialization of its own, as
  for defparams), but `svsim` and `svsynth` do not support arrays of
  instances at all.  A directive in a unit that is instantiated as an
  array of instances is recorded once, for the array, not for each
  element; so a directive with a target scope in an array of several
  elements is not the name clash that 23.11 makes it.
- Step 1 (the default mode) only knows the bound instances of the
  directives of the compilation unit without target instances.  A unit
  that refers into another bound instance (`u.chk.x`) fails step 1 and is
  only checked in step 2; if another unit refers hierarchically into
  that unit by an upward name (`top.u.x` in a module below `top`), this
  reference is not resolved (the error is "has no member").
- Not specific to bind directives: an upward reference by an instance
  name (`c.W` in the module of the instance `c`, 23.8 b) is not
  supported, so a bound module refers to its own parameters from below
  only by the module name (`chk.W`); `svsim` does not evaluate absolute
  hierarchical references to parameters (`top.t.c.W`) in constant
  expressions; and `.*` in an ordinary instantiation connects a wildcard
  import candidate that is not imported (23.3.2.4 says it does not
  import it), which the bound instances do not.
- As for ordinary instantiations, a module instance in an interface and
  a connection to a port that does not exist are not rejected.

## Directly nested conditional generate constructs

A branch of a generate `if` that is only a conditional generate construct
(an `if` or `case` without `begin`-`end`, as in `else if`) is not a
generate block of its own (27.5): the nested construct is elaborated in
the enclosing scope, so the names of its blocks are visible there, and
its unnamed blocks have the number of the outer construct (`genblkN`,
27.6).  A branch `begin if ... end` without a label is taken the same way
(the parse tree does not tell it from `if ...`).

## Elaboration modes

With `Env.unroll`, generate constructs are expanded as with `Env.select`,
with the genvar values substituted, unnamed generate blocks carry their
implicit names (`genblkN`), and instances are recorded in
`Env.instances`; `Env.instUnits` maps an instance path to the unit key
(`M@path`) of the instance's own parameterization, used for its port
connections and hierarchical references.  This mode is used by the
simulator (`simulation/`); in its first pass, an instance uses the
specialization of step 2 above (`M#(...)`), if there is one.

### Arrays of instances

In unroll mode, each element of an array of module or interface
instances (23.3.2) is an instance of its own, named `n[i]`, or
`n[i][j]` for a multi-dimensional array (`[l:r]` and `[size]`
dimensions), recorded in `Env.instances` from the left index to the
right index of each dimension, the last dimension fastest.  The
instance item is elaborated once per element (`Items.elemConns`), with
the element's own parameterization (`Env.instUnits`, also the values of
defparams that target the element, `defparam a[1].P = 9;`), and the name
`n` of the array denotes its first element.  The connection of each port
(named, positional, `.name` and `.*`, which become named connections) is
split per 23.3.3:

- a connection with the type or the bit length of the port goes to every
  element (also an unbased unsized literal, 5.7.1, and the interface
  instance of an interface port);
- a connection with the bit length of the port times the number of
  elements is split: the element with the left index of the range (of
  the first dimension) gets the leftmost bits.  The part of a net or
  variable (also of a bit- or part-select of one, and of a packed
  structure) is a bit-select or part-select of it, a concatenation is
  split into the parts of its operands, and any other expression
  connected to an input port is shifted and cast, `W'(e >> off)`;
- an unpacked array whose leading unpacked dimensions have the sizes of
  the dimensions of the array of instances is connected element by
  element, left index to left index (23.3.3.5);
- so is an array of interface instances, or a slice of one (`q[1:2]`,
  `q[1+:2]`, `q[2-:2]`, 7.4.6), with the dimensions of the array of
  instances that is connected to an interface port: the elements are
  bound pairwise (23.3.3.5).  One with other dimensions is an error;
- any other bit length is an error.

Hierarchical references with constant indices (`a[1].value`,
`b[1][0].x`, `blk.b[1][0].x`) have the types of the element's own
parameterization.  The elements of an array of interface instances are
declared also in the default mode, so that `ifc i[2](); user u(i[1]);`
(also `i[1].mp`, 25.5) is typed by `svtype` too.  The name of the array
(`Sym.intfArr`) has the type of an unpacked array of interfaces.  In
unroll mode, the index of an element is a constant (23.6) in the range of
the array.

### Arrays of interface ports

An array of interface ports (25.4), `ifc p[0:1]`, `ifc.mp p[2]` or
`interface p[2]` in an ANSI header, or `ifc p[0:1];` in the body of a unit
with a non-ANSI header, has the type of an unpacked array of interfaces, and
its elements are declared as `p[i]` (`declareIntfPort`), as those of an
array of interface instances.  It is connected to an array of interface
instances or of interface ports with the same dimensions, to a slice of
one, or to an assignment pattern of interface instances (10.9.1), also
with replications and nested.  In unroll mode, the connection becomes an
assignment pattern of single interface instances (`intfArrConns`), from the
left index to the right index of each dimension; `svsim` and `svsynth` bind
each element `p[i]` to the scope of its instance.  In an array of
instances, the connection has the dimensions of the port, or those of the
array of instances followed by those of the port (23.3.3.5).

The unit is specialized for the interface of the elements (as for a single
interface port), so that they must have the same parameter values; other
connections are an error in unroll mode.  Not supported: assignment
patterns with keys (`'{default: i}`), and dimensions of a port of a
non-ANSI header that depend on parameters declared in the body.

Units that refer to each other hierarchically (e.g. a testbench reading
`dut.x` and the DUT reading `tb.y`) are checked with a preliminary scope
of each unit (parameters, subroutines, nets and variables), and units
that fail are checked again until no more progress is made.  Inside a
function, a call of the function's own name refers to the function, not
to its result variable (13.4.1).

## Limitations

- Interface ports refer to the parameterization of the connected
  interface only if all instances of the instantiation item connect the
  same interfaces; otherwise to the default parameterization.  A modport
  of an interface port is not checked against the modport of the
  connection (25.5).  An interface-based typedef cannot select an
  element of an array of interfaces.
- In the default mode (step 1 above), hierarchical references into
  generate-loop blocks see the first iteration.
- An actual argument of a sequence or property instance that uses the
  name of a local variable of the sequence or property refers to the
  local variable (no renaming).  Local variable formal arguments (`local
  input`, 16.8.2) are taken as ordinary formals; `.triggered` and
  `.matched` are not supported.
- Checkers are not supported.
- Covergroups (19): function declarations in a cross (19.6.1.4) are
  parsed and rejected as not supported, so a cross set expression cannot
  call a function that returns the `CrossQueueType` of the cross (no
  other function can name the type, 19.6.1.3).  Not checked: that
  a function that an expression of bins calls is automatic or keeps no
  state, has no side effects and refers to no variables outside of the
  function (19.5; only the directions of its arguments are checked, and
  only for a function, not for a method called through a handle); the
  order of the initializer of an instance constant and of the
  constructor call of the covergroup in a constructor that calls other
  methods to do one of them, or on the paths of its `if` statements (the
  check compares the positions of the first assignments in the source,
  19.5); that the actual of a `ref` argument of `new` or `sample` is a
  variable (as for the `ref` arguments of subroutines).  A transition
  `(v, w)` of a single set of several values is rejected as one of the
  length 0, although 19.5.2 describes these as "a single
  covergroup_value_range" (it has one sample).  An assignment to the whole
  structure `c.option` is not rejected (`svsim` reports a change of
  `per_instance`, `get_inst_coverage` and `auto_bin_max` that it makes).
  An `inout` argument of the sample function is rejected like an
  `output` (19.8.1: no "output direction").  A value of bins has an
  integral or real type (19.5.7 casts it to the type of the coverpoint;
  the text does not name the types).  `option.cross_auto_bin_max` is not
  an option of 1800-2017 (Table 19-1, 19.10) and is rejected under every
  standard (under 1800-2005, where it is an option, by the parser as not
  supported; the text of 1800-2009 and 1800-2012 was not consulted).
  A coverpoint of a signal of a clocking block (19.5) is typed, but
  `svsim` does not simulate clocking blocks with clockvars.
  The features of 1800-2023 are not supported: real coverpoints,
  tolerance ranges `[a +/- b]` in bins, and covergroups that extend an
  embedded covergroup.  The keys of covergroups follow their scopes, but
  those of classes are their names (the key of a nested class is `C::D`):
  two classes of one name in different modules are one class for the
  type checker, and so are the embedded covergroups of such classes.  A
  package `p` and a class `p` with a nested class `cg` would have the
  key `p::cg` of a covergroup `cg` of the package.  The covergroups of
  generate blocks of the same name in the branches of one generate `if`
  or `case` (which the default mode checks all) have one key, and so
  have the covergroups of the iterations of a generate loop.  A
  covergroup in a checker or an anonymous program (19.3, A.1.11) cannot
  be written: checkers and anonymous programs are not supported.
- The direction and lifetime of a nettype resolution function are not
  checked (only its signature); nettypes of the two sides of a port
  connection are not required to match (23.3.3), and an interconnect that
  is connected to no net of another type is not rejected (23.3.3.7.1).
  A type reference in an expression (`type(t) == ...`) can only name the
  data types that the class scope encoding covers (see
  `parser/README.md`).
- Constraints: the restrictions on functions in constraints (no
  `output`/`inout`/`ref` formals, no side effects, 18.5.11), that a
  `dist` expression contains a `rand` variable (18.5.3), the
  `dynamic_override_specifiers` (`:initial`, `:extends`, `:final`) and
  the matching of `static` between a constraint prototype and its
  out-of-block block (18.5.10) are not checked.  The typed inline
  constraints are not kept in the annotated tree; those of class
  constraint blocks are printed and validated.  The constraints of a class
  with type parameters are checked as far as the default types allow (as
  its methods).  Visibility (`local`, `protected`) is not checked for the
  names of an inline constraint that resolve in the class of the object.
- The class declarations are keyed by their names: two classes of the
  same name in different packages (or a package class and a
  compilation-unit class) are not told apart.
- The bodies of the methods of a class with type parameters are checked
  for the default specialization; if that fails (code that only makes
  sense for other type arguments), the method is kept with its prototype
  only.
- An enum name with an x/z value is an error in a constant expression;
  `svsim` reports such names as unsupported.
- Constant functions: that a constant function is not declared in a
  generate block that is not the one of the call (13.4.3) and the
  restrictions on `static` variables are not checked.  The method bodies
  of a class with a parameter without a default whose generic class
  cannot be elaborated are only checked when they are called as constant
  functions.
- The specialization of a generic class `C` with its default parameter
  values is the class `C` itself.
- In a delay `#obj.member`, the member select is accepted as a delay value.
- A conditional expression whose branches are of the same enum type has
  that enum type (11.4.11 leaves it to the operand types).  Otherwise, a
  4-state condition makes the result of 2-state integral branches 4-state
  (an ambiguous condition gives x bits, 11.4.11, Table 11-20).
- The index of an associative array with an integral index type is
  self-determined, not evaluated as a cast to the index type (7.8.4); this
  differs only for an index with context-determined operators (`a[4'hF +
  4'h1]` with an `int` index).
- Attributes are dropped.
- A replication with a zero multiplier is checked, but it is not kept in
  the annotated tree (there is no type of width zero), so `svsim` does not
  evaluate its operands (11.4.12.1 evaluates them once).
- The checks of 6.5 do not see writes through hierarchical references,
  to package variables, or by output arguments of subroutine calls; a
  member select and a bit select at the same position of a longest static
  prefix (a packed structure written by members and by bits) are taken as
  independent.  The position of a `.name` or `.*` connection is that of
  the instantiation.
- A static variable with an initializer in a procedural block does not
  require the `static` keyword (6.21), and hierarchical references to
  automatic variables are not rejected.
- Non-ANSI port expressions (`.x(e)`, `{a, b}`, `a[i:j]`, 23.2.2.1) must be
  integral, and all their port identifiers must have the same direction;
  empty ports and `.x()` connect nothing.
- Type keys in assignment patterns (`'{int: 0}`, `'{n_t: 0}` for a type
  name `n_t`, 10.9) apply to the members or elements of exactly that type,
  not to the members of nested structures.  A key that is a member of the
  structure or union is a member key, even if a type has the same name;
  another identifier is a type key if it names a type, and otherwise an
  index key of an array pattern.
- An omitted argument `f(a, , c)` (13.5.3) is accepted for every formal
  after the leading formals without default.

## Implementation limits and termination

All functions of the elaborator are total (no `partial def`): the
recursion over the syntax tree is structural or well founded, and the
other loops and recursions are bounded by the limits below, which are
passed as fuel.

- Nesting of elaboration steps: the recursive elaboration of statements
  (`stmtF`), expressions used as statements (`exprStmtF`), and of module
  items, generate blocks, classes and the units that instances specialize
  (`itemF`, `checkUnitF` etc. in `Items.lean`) is bounded by
  `elabDepthLimit` = 1,000,000 nested steps, far beyond what the stack
  allows; when it is exhausted, the error is "the design is nested too
  deeply".
- Specializations of instances: nested at most 64 levels with the design
  elaboration (`select`), 8 otherwise (`Env.specDepth`), as before.
  Specializations of interfaces for virtual interface types: at most 8
  nested (`intfSpecLimit`); the specializer is a field of the environment
  (`Env.intfSpec`, set by `checkSourceEnv`), because the type elaboration
  cannot call `checkUnit` directly.
- Generate loops: more than 100000 iterations are an error (27.4).
  Defparam passes: at most 16 (see above).  The passes for upward
  hierarchical references stop when a pass makes no progress (at most one
  pass per unit).
- Class hierarchies (base classes and interface classes): the walks are
  bounded by the number of class specializations, which bounds the depth
  of an acyclic hierarchy.

### Running time and memory

The elaborator is close to linear in the size of the design: elaborating
N declarations, statements, ports, instances, parameters, enum names,
case items, generate iterations or design units takes time about
proportional to N (tested up to N = 40,000, see `tests/run.sh`).  This
relies on Lean updating a value in place only if it is not shared:

- `Scope` is a persistent map (`Std.TreeMap`): the elaborator keeps
  earlier states of the environment (`try` restores the state on an
  error; class declarations, `let` declarations and blocks record their
  scopes), and an insertion into a scope that is also kept elsewhere
  copies a path of the tree instead of the whole scope.
- Other tables that a kept state may share are lists (`Env.drivers`,
  `Env.typeLog`, newest first) or are updated outside of `try`: the
  predeclarations (`predeclareData` etc.) evaluate the types in the `try`
  and declare the names after it.  `checkUnitF` and constant function
  calls save only the fields they restore, not the whole state.
- An update of a field uses the field once (`TC.declare`), and an array
  in a map is updated with `alter`, not with `insert` of `getD` (which
  copies it).
- Lists that grow at the end are built as arrays, and lookups by name in
  long lists (ports, connections, units, instances) use hash maps.

The printed trees are documents written piece by piece (see
`parser/Doc.lean`): their memory is linear in the size of the tree.

The run-time validation (`Validate.check`) is linear in the size of the
annotated design too (a few percent of the run time on the scaling test
of `tests/run.sh`):

- The walk pushes the expressions and the declarations (`Mark`) into
  arrays (`Acc`), without intermediate lists.
- The common type of an `inside` (and of the labels of a case statement)
  is computed once per node, not once per operand (`PropRule`).
- The declarations of a description are looked up first (`table`): its
  identifiers have the type objects of its own declarations, which the
  comparison of types (`tyDecEqFast`) finds by pointer.  Types that are
  equal but not shared (the specializations of a module elaborate their
  types anew) are not compared across descriptions; the declarations of
  the whole design are computed only if a name is not found in its
  description (a `Thunk`).
- An enum type declares its names once: the declarators of a list
  usually share their type, whose enum types are recorded once
  (`declMarks`), and an enum type equal to an earlier one adds nothing
  (`Decls.add`).
- The integral view of the common types (`intInfoFast`) and the check of
  unsized literals (`litUnsized`) avoid intermediate arrays and big
  powers of two.

A comparison of two types that are equal but not shared still costs the
size of the types (for example, of an enum type with many names).

### The expression elaborator and the constant evaluator

The expression elaborator (`Expr.lean`), the constant evaluator
(`ConstEval.lean`) and the type, printing, validation and SVA helpers
(`Types.lean`, `Print.lean`, `Validate.lean`, `Sva.lean`) have no
`partial def` and no `while`/`repeat` loop:

- The recursion over the syntax tree, the types and the values is
  structural or well founded (on the size of the term).
- The mutually recursive expression elaboration (`SV.F.*` in `Expr.lean`:
  `infer`, `check`, the calls, the assignment patterns, the constant
  evaluation hooks etc.) is not structural, as it elaborates the bodies
  of functions, the types of parameters and the like.  It is bounded by
  `elabFuel` = 2^40 nested calls (an implementation limit that is never
  reached in practice, as the stack is exhausted much earlier); when it is
  exhausted, the error is "the elaboration nests deeper than ... calls".
- The loops of constant functions (`for`, `while`, `do while`, `repeat`,
  `forever`) run at most `constStepLimit` + 1 iterations; the existing
  limit of 1000000 loop iterations and calls (see "Constant functions")
  reports the error first.  `$clog2` stops after about log2 of its argument
  iterations.
- Sequence and property instances nest at most 64 levels (as before);
  the local variable flow analysis looks into at most 16 nested instances
  (as before).

`Axioms.lean` (at the root) prints the axioms that the theorems of
`SelfSpec.lean`, `Spec.lean`, `NoTrunc.lean` and `Check.lean` depend on
(`lake env lean Axioms.lean`):
only `propext`, `Classical.choice` and `Quot.sound`.
