# The finite TLA+ subset supported by EBMC

EBMC reads TLA+ modules (`.tla`) together with a TLC model
configuration (`.cfg`).  It supports a subset of TLA+ in which every
state variable ranges over a finite set that can be computed from the
module and the configuration.  The specification is translated into a
transition system (INIT, TRANS) and properties for the EBMC engines.

Anything outside the subset is rejected with an error message that
contains the word `unsupported`, and ebmc exits with code 2.  The
front-end never ignores a construct that could change a verdict.

## Files and options

- `ebmc Spec.tla` uses `Spec.cfg` from the same directory.
- `ebmc Spec.tla --tla-config other.cfg` uses another configuration.
- `--tla-int-width N` sets the bit width of integer values (default 32).
- `--show-parse` prints the parse tree.

EXTENDS and `INSTANCE M` look for `M.tla` in the directory of the root
module.  Naturals, Integers, FiniteSets, TLC and TLAPS are built in.
Circular EXTENDS and INSTANCE dependencies are rejected, as by SANY.
As in SANY, an identifier or operator must be declared or defined
before it is used, in the module or in a module that it extends or
instantiates; the operators of the standard modules (e.g., `+`,
`Cardinality`, `:>`) are only available when their module is extended
(FiniteSets, Sequences and TLC do not export Naturals).  The scope
check follows SANY also in these rules:

- A bound identifier (of `\A`, `\E`, `CHOOSE`, `{x \in S : P}`,
  `{e : x \in S}`, `[x \in S |-> e]`, also in a tuple pattern), an
  operator parameter and a LET definition must not have the name of a
  symbol that is visible there: a definition, constant or variable of
  the module or of a module it extends or instantiates (also a
  standard operator such as `Nat`), or an enclosing bound identifier or
  parameter.  The bounding sets of a binder are outside the scope of all
  of its identifiers (`\E x \in S, y \in x : P` is rejected).
- An operator (also a LET definition) cannot refer to itself, since
  `RECURSIVE` is not supported; a recursive function definition
  `f[x \in S] == ... f[...]` passes the scope check (and is rejected
  later as unsupported).
- A definition, also a named instance, must not have the name of a
  visible symbol (defined earlier in the module, or imported, also from
  a user module).  A CONSTANT, VARIABLE or named ASSUME may repeat a
  visible symbol of the same kind (SANY only warns), but not one of
  another kind.  The same definition imported twice (a module extends
  `A` and `B`, which both extend `C`) is fine.  Two different
  definitions of one name imported by two EXTENDS modules are accepted
  by SANY with a warning (the first one wins); ebmc rejects them later
  ("multiple definitions").  A name that EXTENDS imports as a
  declaration from one module and as a definition from another, and a
  definition imported by an unnamed INSTANCE whose name is visible with
  another kind or number of arguments, are rejected.
- `INSTANCE M` (named or unnamed) substitutes every CONSTANT and
  VARIABLE of `M` and of the modules that `M` extends: by `WITH`, at
  most once per name, or else implicitly by the symbol of the same name,
  which must be visible at the INSTANCE.  `WITH` can only substitute
  the constants and variables of `M`.  An unnamed INSTANCE imports the
  definitions of `M`, not its constants and variables.

The parser follows the precedence rules of SANY: operators whose
precedence ranges overlap must be parenthesized (`a = b = c` is
rejected).  Labels `l :: e` are accepted and ignored; as in SANY, a
label is rejected if removing it would change the parse (`a = l :: b = c`,
`a * l :: b + c`, `- l :: a + b`).  Like SANY, ebmc does not check this
when the outermost operator of `e` is `\X` or `e` is itself labelled,
and then reads the label as parentheses (`a \X l :: b \X c` is
`a \X (b \X c)`).  Expressions, including subscripts such as
`<<A>>_<<B>>_v`, may be nested at most a few hundred levels deep
("expression nested too deeply").

## Supported constructs

Values

- `BOOLEAN`, `TRUE`, `FALSE`, and the Boolean operators `/\ \/ ~ => <=>`
  and `=`, `#`, including the indentation-sensitive bulleted
  conjunction and disjunction lists.
- Integers with `+ - * \div %` (floor division and the non-negative
  remainder, as in TLC), `a ^ b` with a constant exponent `b`, unary `-`,
  `< > <= >= \leq \geq`, ranges `a..b`, `Nat` and `Int` (membership
  tests only).
- Strings and model values.  They are atoms: they can only be compared
  for equality and collected in sets.
- Finite sets: `{a, b}`, `{x \in S : P}`, `{e : x \in S}`, `\in`,
  `\notin`, `\cup \union \cap \intersect \ \subseteq`, `SUBSET S` and
  `UNION S` for finite `S`, `Cardinality`, `IsFiniteSet`.
- Functions whose domain is a constant finite set: `[x \in S |-> e]`,
  `f[e]`, `DOMAIN f`, `[S -> T]`, `[f EXCEPT ![a] = e, !.r = e, ...]`
  including `@`, and TLC's `:>` and `@@`.
- Records `[a |-> e]`, record sets `[a : S]`, field access `r.a`.
- Tuples `<<a, b>>`, `t[i]` for constant `i`, Cartesian products `S \X T`.
- `IF THEN ELSE`, `CASE` with or without `OTHER`, `LET ... IN`.  The
  branches of a conditional can be an integer and a string or model
  value (`IF c THEN Nil ELSE 3`).  The integers then are represented as
  atoms: the translation is repeated in this mode, and every integer
  that is mixed with a model value must appear as a literal in the
  specification or the configuration.  Arithmetic on such a value
  converts it back and reports an evaluation error if it is a model
  value.
- Named instances (`N == INSTANCE M WITH a <- e, ...`) and unnamed
  instances with `WITH`.  The definitions of `M` are copied as `N!Op`,
  with the constants and variables of `M` replaced by the expressions
  of `WITH`; names that are not substituted refer to the symbols of
  the same name of the instantiating module.  Instances can be nested
  (`N!I!Op`).  A module that is only instantiated does not add its
  definitions, constants or variables to the root module.
- `\E x \in S : P` and `\A x \in S : P` over finite sets, including tuple
  patterns `\E <<x, y>> \in S : P`.
- `CHOOSE x \in S : P` over a finite set whose elements are constants
  (the set and `P` may depend on the state).  TLC takes the first
  element in its internal order of values; for integers this is the
  least one, which ebmc takes as well.  For other values the order is
  not known: a constant CHOOSE with several candidates is rejected, and
  a state-dependent one reports an evaluation error (`well_defined`) in
  every state where more than one element qualifies.
- Operator definitions with parameters (no operator parameters), with
  call-by-name semantics, local definitions, `LOCAL`.
- Constant-level `ASSUME`: evaluated when the configuration is known; a
  false assumption is an error.  A named assumption `ASSUME A == P` also
  defines `A`.  A configuration without a specification only checks the
  assumptions; ebmc then reports the property `assumptions`.  `THEOREM` statements without proofs are
  ignored, as by TLC.
- TLC's `Print(out, val)` and `PrintT(val)` evaluate to `val` and
  `TRUE`, without printing.  `Assert(P, msg)` reports an evaluation
  error when `P` is false.

Actions and temporal formulas

- Primed variables `x'`, primed expressions `e'`, `UNCHANGED e`,
  `[A]_v`, `<<A>>_v`, `ENABLED A`.
- `Spec == Init /\ [][Next]_vars /\ L` where `L` is a conjunction of
  `WF_v(A)` and `SF_v(A)`.
- Properties built from state predicates with `[]`, `<>`, `~>`, `/\`,
  `\/`, `~`, `=>`, `[][A]_v` and `WF`/`SF`.

Configuration file

- `INIT`/`NEXT` or `SPECIFICATION`.
- `CONSTANT(S)`: `C = value` (integers, strings, Booleans, model values,
  sets of these), `C = C` / `C <- [model value]`, `C <- Op` for a
  constant operator `Op` defined in the module.
- `INVARIANT(S)`, `PROPERTY`/`PROPERTIES`, `CHECK_DEADLOCK`.
- `CONSTRAINT`: states that do not satisfy the constraint have no
  successors (other than stuttering), as in TLC.
- `SYMMETRY`, `VIEW` and `ALIAS` are accepted and ignored.  `ALIAS` only
  changes TLC's trace output.  `SYMMETRY` and `VIEW` reduce TLC's
  search; TLC's result is only correct when the symmetry or view
  preserves the properties.  ebmc checks the specification itself, so
  it can report a violation that TLC misses with an incorrect symmetry
  (see `regression/tla/config/model_values1.desc`).

## Rejected constructs

The following are rejected as unsupported:

- The Sequences module (`Seq`, `Append`, `Len`, `Head`, `Tail`, `SubSeq`,
  `SelectSeq`, `\o`).  Tuples of fixed length are supported.
- Functions whose domain depends on state, unbounded sets (`Nat`, `Int`,
  `STRING`) except as the right-hand side of `\in`/`\notin`, and
  enumerating sets with more elements than a fixed limit (`SUBSET` of
  large sets, large `[S -> T]`).
- `CHOOSE` over infinite sets or over sets that depend on state, and
  under-determined `CHOOSE` over non-integers.
- `\EE`, `\AA`, `\cdot`, `LAMBDA`, operator parameters (`F(_)`),
  `RECURSIVE` and recursive function definitions.
- Instances of the standard modules (`M == INSTANCE Naturals`),
  instances with parameters (`M(a) == INSTANCE N WITH x <- a`) and
  `M(e)!Op`.
- A substitution of `INSTANCE ... WITH` whose expression mentions a name
  that the instantiated module binds (the capture is reported).
- Proofs (`PROOF`, `BY`, `OBVIOUS`, `QED`, numbered steps).
- Bags, Reals, Json, Randomization, TLCExt and the CommunityModules.
- TLC's `ToString`, `TLCGet`, `TLCSet`, `RandomElement`, `Any`,
  `JavaTime`, `TLCEval`, `Permutations` outside an ignored SYMMETRY
  definition.
- `ACTION_CONSTRAINT` and `POSTCONDITION` in the configuration.
- A next-state action in which a branch does not determine every
  variable (TLC reports this as an error, too), and actions whose primed
  variables are used before they are assigned.

## Translation

The state variables are the TLA+ variables, flattened into Boolean and
bit-vector components: a function `f` over domain `{p1, p2}` becomes
`f[p1]` and `f[p2]`; a set over a finite universe becomes one bit per
element; atoms (strings and model values) become an index into the
list of all atoms of the specification.

The finite domain of each variable comes from, in this order:

1. a `\* @type: S;` annotation directly before the variable in its
   `VARIABLE(S)` declaration, where `S` is a constant set expression
   such as `0..7` or `[Proc -> BOOLEAN]`.  Annotations that are not
   constant set expressions (e.g., Apalache types such as `Set(Int)`)
   are ignored with a warning;
2. a conjunct `x \in S` (or `x \subseteq S`) of a definition that is an
   INVARIANT of the configuration, where `S` is a constant, non-empty set
   expression; if there are several, the smallest one.  A definition
   that TLC does not check (e.g., a `TypeOK` that is not listed in the
   configuration) is not used;
3. the values that `Init` assigns, widened by a fixpoint iteration over
   `Next`: the shapes (Booleans, integers, atoms, sets, and functions,
   records and tuples over constant domains) must agree, integer ranges
   grow to the hull of the assigned values, and set universes to the
   values that are added.  After ten iterations without a fixpoint,
   integer ranges are widened to the type invariant's range or to
   `--tla-int-width` bits, and sets of atoms to all atoms.  The same
   iteration narrows large ranges such as `Nat` from a type invariant.

A step that assigns a value outside a domain that comes from a
configured invariant violates that invariant in the successor state,
as TLC would report it; the front-end adds the step's condition to the
invariant property (the counterexample ends in the state before the
step).  For domains from annotations or from Init and Next, such a step
is an evaluation error (see below).  Steps that leave a domain are
not explored further, so the other properties are only checked for the
behaviours within the domains: a proof of a property is reported as
`PROVED` only when the invariants that give domains are proved, too,
and otherwise as `INCONCLUSIVE: proved if TypeOK holds`.  So a narrow
domain cannot hide behaviours; but once a property is REFUTED, the
`PROVED up to bound` verdicts of the other properties only cover the
behaviours up to that point, as TLC stops at the first violation.  The
domains are also a state invariant (INVAR) of the transition system,
which holds in every reachable state and helps k-induction.

Actions are evaluated the way TLC evaluates them: the formula is split
into branches at `\/`, `\E`, `IF`, `CASE` and `x' \in S`.  In Init,
`x \in S` is enumerated when `S` has at most 1000 elements; larger sets
constrain the state variable directly (then all of `S` must lie in the
domain of `x`).  In predicates, `/\`, `\/`, `=>`, `\E`, `\A` and
`CHOOSE` stop at the first operand or element that decides the result,
and evaluation errors after that point are not reported, as in TLC.  Within a
branch, the first `x' = e` or `x' \in S` assigns `x'`; later occurrences
of `x'` are tests.  Each branch yields a guard over the current state
and a value for every variable.

## Stuttering and deadlock

TLA+ behaviours may always stutter.  The front-end makes this explicit:

    TRANS  ==  Next(x, x')  \/  x' = x

so the transition relation is left-total by construction, as the EBMC
engines require, and a state without Next-successors stutters forever.
A CONSTRAINT `C` restricts the first disjunct to states that satisfy `C`.

The relation is emitted in functional form: an input `tla_branch`
selects one of the branches of `Next`, and every state component gets
`next(c) = IF branch b is selected and enabled THEN value_b ELSE c`.
Selecting a disabled branch, or the extra value reserved for it, is a
stuttering step.  A disjunctive (relational) TRANS would be translated
into netlist transition constraints, which `--old-ic3` does not
handle (see `regression/tla/engines/ic3_relational_trans2.desc`).

Deadlock follows TLC's default: unless the configuration says
`CHECK_DEADLOCK FALSE`, the front-end adds the invariant property
`deadlock`, which holds in a state when some branch of `Next` is
enabled there (`ENABLED Next`, computed from the branch guards).  A
reachable deadlock refutes this property, which corresponds to TLC's
"Deadlock reached".  States that violate the CONSTRAINT are exempt, as
in TLC.

## Evaluation errors

TLC stops with an error when it evaluates, for example, `f[x]` with `x`
outside `DOMAIN f`, `x % 0`, `0 ^ 0`, a comparison of a string with an
integer, or a false `Assert`.  TLC also compares values when it builds
a set (it sorts the elements) and when it compares two sets or two
functions with different domains, so `{1, "a"}`, `{1} = {"a"}` and
`[a |-> 1] = <<1>>` are errors, too.  Model values can be compared with
every value.  The front-end records
these conditions together with the branch (path) condition under which
they are evaluated, and adds the invariant property `well_defined`.
The same property covers integer overflow and values outside the
finite domain of a variable.  A REFUTED `well_defined` corresponds to a
TLC error, not to a property violation.

The other properties are checked on the behaviours without evaluation
errors, as TLC stops at the first error: an invariant is not refuted
by a state in which its evaluation fails, or that of an invariant
listed before it, or that is reached after an error; a temporal
property is not refuted by a behaviour with an error, and a state in
which Next cannot be evaluated is not a deadlock.  A proof of a
property is therefore reported as `PROVED` only when `well_defined` is
proved, too, and otherwise as `INCONCLUSIVE: proved if well_defined
holds` (also with `--property`, which does not check `well_defined`).

## Properties and verdicts

- An INVARIANT `P` becomes the property `AG P`.
- A PROPERTY becomes an LTL formula.  The fairness conditions of the
  SPECIFICATION are assumptions: the property checked is
  `Fairness => Property`.  `WF_v(A)` becomes
  `<>[] ENABLED <<A>>_v => []<> <<A>>_v`, and `SF_v(A)` becomes
  `[]<> ENABLED <<A>>_v => []<> <<A>>_v`.  An auxiliary state bit records
  whether the last step was an `<<A>>_v` step.  `[][A]_v` uses an
  auxiliary bit in the same way.  In `ENABLED <<A>>_v`, a variable that
  `A` does not assign may change, as in the TLA+ semantics.  Use
  `--buechi` for properties with `<>` or `~>`; with BMC, liveness
  results are bounded.
- Evaluation errors in action properties (e.g., an out-of-domain
  application in `[][A]_v`) set an auxiliary bit after the step and are
  reported by `well_defined`.
- `REFUTED` means that ebmc found a counterexample.  For an invariant,
  this is a finite path; for an LTL property, an infinite (lasso)
  counterexample, which matches TLC's notion of a liveness violation.
- `PROVED up to bound k` (BMC) is not a proof.  Only `PROVED` from an
  unbounded engine (`--k-induction`, `--ic3`, `--old-ic3`, `--bdd`) is.
  For liveness, only BMC (`--buechi --bound k`) is usable: k-induction
  and IC3 do not support LTL, `--old-ic3` aborts when the configuration has a
  PROPERTY, and `--buechi --bdd` gives wrong results for fairness
  implications (KNOWNBUG tests in `regression/tla/engines`).
- The netlist engines (`--ic3`, `--old-ic3`, `--bdd`) mishandle `mod` in
  properties; the front-end avoids it for small ranges
  (`regression/tla/engines/netlist_mod_property1.smv`).
