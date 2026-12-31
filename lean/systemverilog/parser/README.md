# Parser

Recursive-descent parser for IEEE 1800-2023 (Annex A, subset) producing a
parse tree annotated with source positions.

- `Syntax.lean` (`parser.Syntax`): the abstract syntax, generic in the
  annotation type `α` of expressions. The parser produces
  `SourceText Pos`; elaboration produces `SourceText Ann`. Constructs that
  report errors outside expressions store a `Pos` explicitly (modules,
  packages, classes, instances, assertions, sequence/property declarations
  and instances, covergroups with their coverpoints, crosses, bins and
  options).
- `Parser.lean` (`parser.Parser`): `SV.parse (src : String) (file := "") :
  Except String (SourceText Pos)`.
- `Show.lean` (`parser.Show`): `SV.Show.source`, the canonical
  structure-only form of a parse tree, printed by `svtype --show-parse`
  (see below).
- `Doc.lean` (`parser.Doc`): `SV.Doc`, printed output as a tree of text
  pieces and indentations, written piece by piece (`Doc.write`); the
  printers of `Show.lean` and `elaboration/Print.lean` produce one, so
  that the text of a large tree is never held in memory as a whole.

## `svtype --show-parse`

Prints the parse tree before elaboration as one S-expression per
description and stops.  Source positions are not printed; white space is
not significant, but every module item and statement starts on a new line.
Absent optional parts are `_`.  Atoms with characters other than letters,
digits and `_$'.:+-*/%<>=!~&|^?#` are quoted.  The vocabulary:

| Construct | Form |
|---|---|
| identifier, `p::x` | `(id x)`, `(id p::x)` |
| integer literal | `(num 12)` (unsized decimal, no leading zeros), `(num 8'shff)` (digits lowercase, no `_`, `?` is `z`), `(num 'x)` |
| other literals | `(real 1.5e3)`, `(time 10ns)`, `(str "s")`, `(null)` |
| selects | `(index a i)`, `(range a m l)`, `(+: a s w)`, `(-: a s w)`, `(. a f)` |
| unary operators | `(u+ e)` `(u- e)` `(! e)` `(~ e)` `(u& e)` `(u~& e)` `(u\| e)` `(u~\| e)` `(u^ e)` `(u~^ e)` |
| binary operators | `(op l r)`, `op` as in Table 11-2 (`^~` is `~^`) |
| other expressions | `(?: c t e)`, `(inside e item...)`, `(range_item lo hi)`, `(concat e...)`, `(repl n e...)`, `(call f arg...)` (an omitted argument is `_`), `(sys $f arg...)`, `(cast T e)`, `(pattern item...)`, `(key m e)`, `(key_index k e)`, `(pre++ e)`, `(post-- e)`, `(assign_expr op l r)`, `(type T)`, `(method e m arg...)` |
| data types | `(vec logic\|bit\|reg SIGN)`, `(atom int SIGN)`, `(real real)`, `(implicit SIGN)`, `string`, `(enum BASE (A) (B e)...)`, `(struct\|union packed\|_ SIGN (member T name (udims...) [DEFAULT])...)`, `(named T (params...))`; packed dimensions wrap the type: `(packed T (r m l)...)` |
| declarators | `(dcl name (udims dim...) INIT)`; dimensions `(r m l)`, `(size n)`, `(unsized)`, `(queue b)`, `(assoc k)` |
| declarations | `(var CONST LIFETIME T dcl...)`, `(net NETTYPE STRENGTH T DELAY dcl...)` (STRENGTH is `_` for the default `(strong0, strong1)`, `(strength S0 S1)` with the strength of the value 0 first, as in `(strength pull0 weak1)`, or `(charge small\|medium\|large)`; DELAY is `_`, `e`, or `(delays rise fall [turnoff])`; NETTYPE is a `net_type`, `interconnect` or `(nettype [p::]n)` for a user-defined nettype), `(nettype T name [p::]f\|_)`, `(param LOCAL T dcl...)`, `(type_param LOCAL name T)`, `(typedef T name (udims...))`, `(import p x)`, `(genvar x...)` |
| module items | `(port_decl DIR NETTYPE VAR T dcl...)`, `(assign STRENGTH DELAY (= l r)...)`, `(initial S)`, `(always S)`, `(always_ff S)`, ..., `(function LIFETIME T name (ports (tfport DIR T dcl)...) decl... S...)` (DIR `const_ref` for `const ref`), `(task ...)`, `(dpi_import SPEC PURE\|context\|_ CNAME\|_ function\|task T name (ports (tfport DIR T dcl)...))`, `(inst M (params (o e)\|(n x e)...) (i name (udims...) conn...)...)` with connections `(o e)`, `(n x e)`, `(n. x)`, `(.*)` |
| other items | `(export p\|* x\|*)` (26.6), `(defparam (= l r)...)` (23.10.1), `(bind TARGET (instances TARGET...)\|_ (inst M (params ...) (i ...)...))` (23.11), `(timeunits U\|_ P\|_)` (3.14.2), `(gate KIND STRENGTH DELAY (g name\|_ (r m l)\|_ term...)...)` (28), `(udp_inst U STRENGTH DELAY (g ...)...)`, `(primitive name (ports x...) reg\|_ INIT (row sym... STATE\|_ out)...)` (29); a virtual interface type is `(virtual I (params ...) mp\|_)` |
| generate | `(generate item...)`, `(gen_for genvar\|_ x init cond step B)`, `(gen_if c B B)`, `(gen_case e (item (labels...) B)... (default B))`, blocks `(gblock name item...)` |
| SVA | `(match_items s item...)`, `(sva_locals decl... s)`, `(sva_inst n arg...)`, `(## l r s)`, ...; `let`: `(let name (ports (let_port T\|_ x DEFAULT)...) body)` |
| statements | `(= l r [CTL])`, `(+= l r)`, ..., `(nb<= l r [CTL])`, `(do e)`, `(void e)`, `(proc_assign l r)`, `(deassign l)`, `(force l r)`, `(release l)`, `(if Q c S S)`, `(case\|casez\|casex Q inside\|_ e (item (labels...) S)... (default S))`, `(begin name decl... S...)`, `(fork join\|join_any\|join_none name ...)`, `(for (init...) c (step...) S)`, `(while c S)`, `(do_while c S)`, `(repeat n S)`, `(forever S)`, `(timed CTL S)`, `(wait c S)`, `(return [e])`, `(disable x)`, `(-> e)`, `(null)`, `(randsequence TOP (production T name (ports (tfport DIR T dcl)...) (rule WEIGHT P...)...)...)` |
| timing controls | `(# e)`, `(@ (ev posedge\|negedge\|edge\|_ e [iff])...)`, `(@*)`, `(repeat_ctl n CTL)` |
| classes | `(class virtual\|_ name (extends B (params...) arg...)\|_ (class_param decl)... item...)` with items `(property (quals...) decl)`, `(method (quals...) S)`, `(prototype (quals...) S)`, `(constraint (quals...) name C...)` and nested classes |
| covergroups | `(covergroup name (ports (tfport ...)...)\|_ EVENT item...)`, EVENT `_`, `(@ (ev ...)...)`, `(with_sample (ports ...))` or `(@@ (begin e)\|(end e)...)`; items `(option m e)`, `(type_option m e)`, `(coverpoint T\|_ label\|_ e IFF item...)` and `(cross label\|_ (items x...) IFF item...)`, IFF `_` or `(iff e)`; bins of a coverpoint `(bins\|illegal_bins\|ignore_bins wildcard\|_ name ARRAY RHS IFF)`, ARRAY `_`, `(array)` for `[]` or `(array n)`, RHS `(ranges item... [(with e)])`, `(cp_with cp e)`, `(set e)`, `(trans (set (t item... [(rep *\|->\|= lo hi\|_)])...)...)`, `default` or `default_sequence`; bins of a cross `(bins\|... name SEL IFF)`, SEL `(binsof cp bin\|_ [(intersect item...)])`, `(! SEL)`, `(&& SEL SEL)`, `(\|\| SEL SEL)`, `(with SEL e [(matches m)])`, `(cross_id x)` or `(cross_set e [(matches m)])`; a function of a cross body is a `(function ...)` |
| constraints | `e`, `(soft C)`, `(dist e (item r)\|(:= r w)\|(:/ r w)\|(default w)...)`, `(unique e...)`, `(c_implies c C...)`, `(c_if c (set C...) (set C...)\|_)`, `(c_foreach arr (vars x\|_...) C...)`, `(disable_soft e)`, `(solve (set e...) (set e...))`; inline constraints `(with (method o randomize) randomize (constraint_block (ids x...)\|_ C...))` |
| design units | `(module m (imports...) (params decl...) (ansi_ports\|ports (port DIR NETTYPE VAR T dcl)...) item...)`, `(package p item...)`, `(unit_item item)` |

A non-ANSI header lists its ports as `(port _ _ _ _ (dcl x (udims) _))`,
and ports with a port expression as `(port_expr NAME e)` (`.x(e)`,
`{a, b}`, `a[i]`; NAME is `_` without a port name, `e` is `_` for an empty
port); an ANSI port that inherits the direction and type of the previous
port has `_` for all four.  A `mintypmax_expression` is shown as its
typical value; attribute instances are not shown.

Coverage:

- design units: `module`, `interface` (with modports, 25.5), `program`;
  packages and imports; ANSI and non-ANSI ports, including non-ANSI port
  expressions (`.x(e)`, `.x()`, `{a, b}`, `a[i:j]`) and empty ports
  (`m(a, )`); interface ports (`bus_if.mp b`, `interface b`);
- the items of packages and of the compilation unit are `package_item`s
  (A.1.11, A.1.2): declarations (nets, variables, parameters, types,
  nettypes, imports, `let`), subroutines, DPI imports and exports,
  classes, and sequence and property declarations.  Port declarations,
  continuous assignments, `initial`, `final` and `always` procedures,
  instantiations, generate constructs, genvars, `specparam`s,
  elaboration system tasks, assertions, clocking and `default disable
  iff` declarations and modports are syntax errors there
  (`notPackageItem?`);
- attribute instances `(* name [= e], ... *)` (A.9.1) where Annex A allows
  them: before design units, module/class/struct items, block item and
  port declarations, ANSI and subroutine ports, port connections,
  statements (including `(* a *) ;`), after binary and unary operators and
  `?`, around `++`/`--`, and after a subroutine name (`f (* a *) (x)`;
  `f (* a *)` without arguments is a call, `tf_call` A.8.2); they are
  checked and dropped;
- delays (A.2.2.3): `# delay_value` (unsigned number, real, time literal,
  `1step`, `ps_identifier`) or `#(mintypmax, ...)` with up to three values
  for nets and continuous assignments (`delay3`) and one for timing
  controls; intra-assignment `repeat (n) @(e)`; `@name` and `@a.b` take no
  parentheses (`@q (a) & b` is `@q` followed by `(a) & b`);
- user-defined nettypes (6.6.7): `nettype T n [with [p::]f];` and the
  alias form `nettype [p::]n2 n;`; nettype names are remembered like type
  names, so that `n x;`, `p::n #d x = e;` and ports `input n x` are net
  declarations of the nettype; `interconnect` nets and ports (6.6.8) are
  nets with the net type `interconnect`;
- type references (6.23): `type(data_type)` or `type(expression)`; in a
  data type, `type(data_type)` is that data type; as a primary (operands of
  comparisons, `case` expressions and items, casts `type(e)'(x)`) it is
  `$type(t)`, with the data type `t` encoded as for class scopes (simple
  types, integral vector types with signing and ranges, type names with
  ranges, virtual interfaces), or `$typeof(e)`;
- declarations: nets, variables, parameters and type parameters, typedefs
  (including forward typedefs and interface-based typedefs `typedef p.T
  name;`, 6.18, whose type is printed `(named p.T (params))`), enums, packed/unpacked structs and unions,
  packed/unpacked/dynamic/associative arrays and queues, `virtual`
  interface handles, class types with parameters `C#(...)`;
- classes (Clause 8): `extends` with constructor arguments, parameters,
  properties and methods with qualifiers (`static`, `virtual`, `pure
  virtual`, `local`, `protected`, `rand`, `const`), methods defined in the
  class body or `extern` with an out-of-block declaration (merged into the
  class), interface classes and `implements`, `this`, `super`, `new`,
  `C::new`, shallow copies `new obj`; class scopes `C#(...)::m`,
  `P::C#(...)::T`, `A::B::c`, types `A::B::t`; nested classes (8.23);
- constraints (18.5, A.1.10): constraint blocks with all
  `constraint_block_item`s (`soft`, `dist` with `:=`, `:/` and `default
  :/`, `unique`, `->` and `if`-`else` with constraint sets, `foreach`,
  `disable soft`, `solve ... before`), out-of-block constraint blocks
  (merged into the class), `rand`/`randc` (at most one of them); inline
  constraints `randomize(...) with [(ids)] {...}` (18.7), kept as the `w`
  operand of `Expr.withCall _ _ "randomize" "{}" w` in an encoding by
  `call` nodes (`ConstraintItem.encodeBlock`), and `local::x`,
  `local::this` (18.7.1); a `{` after `->`, `if (...)` or `else` starts a
  constraint set unless it does not parse as one (then it is a
  concatenation);
- covergroups (Clause 19, A.2.11): `covergroup name [(tf_port_list)]
  [coverage_event]; ... endgroup [: name]` as a package, module,
  interface, program, generate or compilation-unit item (`Item.covergroup`)
  and as a class item (an embedded covergroup, 19.4,
  `ClassItem.covergroup`); the coverage event is a clocking event,
  `with function sample (...)` or a block event expression `@@(begin x or
  end y)` (each `BlockEvent` with its position and the name as written,
  a hierarchical name or `C::m`; the type checker adds what it denotes,
  `BlockTarget`); `option.m = e;` and `type_option.m = e;` in the covergroup, in
  a coverpoint and in a cross; coverpoints `[[data_type_or_implicit]
  label :] coverpoint e [iff (g)]` with bins `[wildcard] bins |
  illegal_bins | ignore_bins name [[ [n] ]] = ... [iff (g)]` for a
  `covergroup_range_list` in braces (ranges with `$` bounds) with an
  optional `with (e)`, `cp with (e)`, a set expression, a `trans_list`
  (`(a => b, [c:d] => e)`, repetitions `[* n]`, `[* n:m]`, `[-> n]`,
  `[= n]`), `default` and `default sequence`; crosses `[label :] cross x,
  y, ... [iff (g)]` with `bins`/`ignore_bins`/`illegal_bins name =
  select_expression [iff (g)]`, options and function declarations.
  Notes: `=>` is the two tokens `=` and `>` without white space between
  them; in a `select_expression`, `&&` binds tighter than `||` (as in
  expressions, 11.3.2; A.2.11 gives no precedence for the two),
  `matches` binds tighter than both (A.10, footnote 24: its operand, and
  a cross set expression before it, has no `&&` or `||` outside of
  parentheses) and its operand may be `$` (19.6.1.2), `!` applies to a
  `binsof` condition, and `with` to the selection before it (as in the
  example of 19.6.1.2); a bins selection or option of a cross may be
  followed by a second `;` (`cross_body_item ::=
  bins_selection_or_option ;` in `{ cross_body_item ; }`); a bins value
  in parentheses is a `trans_list` if it has a `=>` or parses as one
  (the type checker takes `( e )` for an array `e` as a set expression,
  and rejects other transitions of the length 0, 19.5.2); the ranges of
  a `covergroup_range_list` are `[a:b]` with `$` for a bound (footnote
  25; not the tolerance ranges of 1800-2023); an item of a cross is an
  identifier (an expression is reported as such, 19.6); a `wildcard`
  `default`, a number of bins for transitions (`b[3] = (1 => 2)`) and an
  array of
  `default sequence` bins are syntax errors (the forms of
  `bins_or_options`).  `option.cross_auto_bin_max` under
  `` `begin_keywords "1800-2005" `` (or `--1800-2005`) is rejected as not
  supported: it is an option of 1800-2005 that 1800-2017 does not have
  (Table 19-1, 19.10); under the other standards the type checker
  rejects it as it rejects any name that is not an option.  A covergroup
  declaration is not a block item (A.2.8); anonymous programs (A.1.11,
  another place of covergroup declarations) are not parsed.  The name of
  a covergroup that is not embedded in a class is remembered as a type
  name;
- DPI (Clause 35): `import "DPI-C"` with `pure`/`context` and C names,
  prototypes with unnamed formals, `export "DPI-C"`;
- tagged unions and pattern matching (11.9, 12.6): `tagged m [primary]`,
  patterns (`.v`, `.*`, `tagged m [p]`, `'{p, ...}`, `'{m: p, ...}`,
  constant expressions), `e matches p` and `&&&` in the predicates of `if`
  and `?:`, `case (e) matches` with `pattern [&&& filter]` items;
- enums: name ranges `n[N]`, `n[N:M]` (6.19.2), expanded by the parser;
- `specparam` declarations (6.20.5) as `const` variables (`integer`, or
  `real` for a real literal value, or the given packed range);
- streaming concatenation, unpacked array concatenation, clocking blocks,
  `randcase`, `randsequence`, drive and charge strengths;
- expressions (Clause 11): all operators with the precedence of Table
  11-2 (the operand of a unary operator is a primary: `-(-a)`, not
  `- -a`), `inside`, casts, assignment patterns (all positional, all
  keyed with member, index, `default` and simple-type keys, or one
  replication; an identifier key `x: e` is a member key, which elaboration
  resolves as a member, type or index key), a data type as an argument
  (`$bits(logic [7:0])`, 20.6.2, 20.7), omitted arguments `f(a, , c)`, method calls `.m(...)`,
  `new`, `new[n](init)`, hierarchical names, `$root`, `$unit::`, package
  scopes;
- statements (Clause 12): all procedural statements of the RTL subset,
  `foreach`, `wait fork`, `disable fork`, `->>` with an optional delay or
  event control, immediate and deferred assertions, procedural concurrent
  assertions, procedural continuous assignments (`assign`, `deassign`,
  `force`, `release`); `always` and `final` take a statement, not `;`; a
  `for` step is a list of operator assignments, increments/decrements and
  function calls; subroutines with a port list have no port declarations
  in their body (13.3);
- SVA (Clause 16): `sequence` and `property` declarations with typed and
  untyped formal arguments and defaults; sequence operators (`##n`,
  `##[m:n]`, `##[*]`, `##[+]`, `[*]`, `[=]`, `[->]`, `and`, `or`,
  `intersect`, `within`, `throughout`, `first_match`); property operators
  (`not`, `|->`, `|=>`, `#-#`, `#=#`, `implies`, `iff`, `if`/`else`,
  `nexttime`, `always`, `eventually`, `until` and their strong forms,
  `accept_on`/`reject_on` and the `sync_` forms, `strong`, `weak`), clocking
  events and `disable iff`; precedence per Table 16-3;
  `default clocking` and `default disable iff`;
  local variable declarations of sequences and properties (as an
  `Sva.locals` node around the body), sequence match items `(s, item,
  ...)` and `first_match(s, item, ...)` (`Sva.matchItems`), `expect`
  statements (`AssertKind.expect`); `let` declarations (11.12, A.2.12) as
  `Decl.letDecl` with typed or untyped formals and defaults (a formal
  without a type takes that of the previous formal), as module, package,
  generate and block items; the body and the defaults are kept
  unannotated, since they are typed at each instance;
- type names: a type name, a class or package scoped type name `p::t`
  or a `$unit::` name, with or without parameter values and packed
  dimensions, starts a declaration when it is followed by a declared
  name (`t x`, `t [3:0] x`, `p::t [1:0] x`, then `;`, `,`, `=` or an
  unpacked dimension), also in parameter and localparam declarations,
  port lists and subroutine formals, so that a package type need not be
  known when the file is parsed (SystemVerilog only);
- virtual interface types with parameter values and a modport
  (`virtual I #(.P(1)) v`, `virtual interface I #(2).mp v`, 25.9);
- package export declarations `export p::x;`, `export p::*;`,
  `export *::*;` (26.6) as package items;
- `defparam` (23.10.1) with one or more `hierarchical_identifier =
  constant_mintypmax_expression` assignments;
- bind directives (23.11, A.1.4): `bind bind_target_scope [ :
  bind_target_instance_list ] bind_instantiation ;` and `bind
  bind_target_instance bind_instantiation ;`, in the compilation unit
  (a `description`, A.1.2) and as an item of a module, an interface or a
  generate block of these (a `module_common_item`, A.1.4), also with
  attribute instances; not in a program or a generate block of a program
  (A.1.7, footnote 5 of A.10; 23.11 lists a module, an interface and the
  compilation-unit scope), and not in a package (A.1.11).  A target is a
  hierarchical identifier, also with `$root`, whose components may have
  constant selects, also the last one (`a.b[1]`, an element of an array
  of instances); the target scope before a `:` is a simple identifier.
  The instantiation is parsed like a module, interface or program
  instantiation (parameter value assignment, one or more instances with
  optional ranges, ordered, named, `.name` and `.*` connections).
  Whether a target without a list of instances is a target scope or a
  target instance is decided by elaboration.  A checker instantiation
  with a package scope (`p::c`) is rejected as not supported; `bind` is
  an identifier in the Verilog standards (22.14);
- `timeunit` and `timeprecision` (3.14.2.2): at most one declaration of
  each per time scope (repetitions must match), before the other items
  of the module, interface, program or package (or anywhere in the
  compilation unit); `timeunit U / P`; the precision is not coarser than
  the unit;
- `specify` blocks (30) are skipped up to `endspecify`;
- gate and switch instances (28): all gate types with the drive strengths
  and delays that A.3.1 allows them (no delay for `pullup`/`pulldown`, two
  for `n_input`/`n_output` gates, three for enable gates and MOS
  switches), optional instance names and instance arrays; terminal counts
  (28.4–28.9); a `pullup`/`pulldown` strength that is not given is
  `pull` (28.10);
- user-defined primitives (29): ANSI and non-ANSI headers, `output reg`,
  `initial` with a 1-bit value, combinational and sequential tables with
  level symbols, edge symbols and `(vw)` edges (the symbols of a row
  may be written without spaces, `01?:1;`, and a lexed number keeps its
  text with leading zeros, `IntLit.raw`); each row has one symbol
  per input, at most one edge (none in a combinational table), and a
  valid current state and output; instances of a primitive declared
  earlier in the source text are parsed as UDP instances (strength and
  delay as for `n_input` gates, at least two terminals);
- sampled value functions with a clocking event (16.9.3): `$rose(e, @(posedge
  clk))`, `$past(e, n, gate, @clk)` and the like; the event is kept as
  the last argument, encoded as `(sys $clocking_event (sys $posedge e
  [iff])...)`, and must be the last argument;
- generate `for` (with `genvar_iteration`), `if`, `case` and blocks (a
  generate block without `begin` is exactly one item); module instances
  with parameter connections (expressions, `mintypmax` values, types) and
  port connections (ordered, with empty connections, or named, `.name`,
  `.*`; not mixed); enum base types are integer atom or vector types or
  type names (not implicit).

An expression is tried first inside sequences and properties; on failure
the parser backtracks and reads a parenthesized sequence or a sequence or
property instance.

Constructs that 1364 does not have are rejected in 1364 mode (the standard
of the token, see `lexer/Standard.lean`): `$root`, `$unit`, default
argument values, multiple packed dimensions, unpacked array sizes `[N]`,
dynamic arrays and queues, and `.name`/`.*` port connections. Keywords
introduced by later standards are identifiers in earlier ones, so, e.g.,
`parameter type T` is not a type parameter in 1364-2005.

`parseArgument` parses a constant expression or simple type from text (for
`-P` parameter overrides).

A `` `resetall ``, `` `default_nettype ``, `` `begin_keywords `` or
`` `end_keywords `` between the first and the last token of a module,
interface, program, package or primitive is an error (22.3, 22.8, 22.14);
checkers and configurations are not supported (nor are checker
instantiations in bind directives).  A module, interface or
program records the `` `default_nettype `` in effect at its first token
(`Module.implicitNet`, 22.8).

Errors: `file:line:col: syntax error: message`.

## Termination

The parser, `Show` and the out-of-block declarations have no `partial`
definitions.  The recursive productions of `Parser.lean` take a budget
`(rem, lvl)` and terminate by well-founded recursion on it,
lexicographically: `rem` bounds the number of tokens left, and `lvl` the
number of nested productions that may still be entered without consuming
a token.  A call (`rc% f ...`) after a token was consumed passes the
number of tokens left, which is smaller, and resets `lvl`; a call without
progress passes `lvl - 1`.  The grammar recurses without consuming a token
only through a bounded number of precedence levels and lookahead
dispatches, so `lvl` starts at `maxLvl` = 10000, far beyond what any input
can reach.  If it were exhausted, the parse stops with `file:line:col:
internal error: more than 10000 nested productions without consuming a
token`, which would indicate a parser loop rather than a limit of the
input.  `while` and `repeat` loops in `Parser.lean` do not use core's
`Loop.forIn` (a `partial` definition): a local macro makes them iterate
with `loopGo`, by well-founded recursion on the tokens left and on the
number of consecutive iterations that consume no token, again at most
`maxLvl`; exceeding it stops the parse with `internal error: more than
10000 loop iterations without consuming a token`.  The printer and the
out-of-block pass recurse on the size of the tree (`sizeOf`).
