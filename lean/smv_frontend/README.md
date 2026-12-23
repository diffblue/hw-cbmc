# SMV front end in Lean

An executable SMV front end — lexer, parser, type checker — written in
Lean 4 (core only, no Mathlib), together with a formal semantics of the
type-checked models and an explicit-state model checker, which decides LTL
with the verified LTL-to-Büchi translator of [`../ltl2tgba`](../ltl2tgba)
(a lake dependency), in the style
described in [`doc/LEAN-FOR-EBMC.md`](../../doc/LEAN-FOR-EBMC.md).

It is a reference implementation of `src/smvlang`: it follows the C++
function by function, so that the two can be compared, and it is run
against ebmc over the regression suite (technique (B) of the notes, with
ebmc's verdicts as the oracle).  Where the C++ has a known bug, it
implements the behaviour the regression suite specifies instead, and says
so.

Modelled C++: `src/smvlang/scanner.l`, `parser.y`, `smv_typecheck.cpp`,
`smv_range.h`, `smv_types.cpp`, at commit `ebf2adbb`.  To check that a
function has not changed since, use for example

    git log --oneline -L :convert_expr_to:src/smvlang/smv_typecheck.cpp ebf2adbb..HEAD

## Layout

| File | Contents |
|---|---|
| `SmvFrontend/Syntax/Lexer.lean` | the scanner (`scanner.l`) |
| `SmvFrontend/Syntax/Ast.lean` | the parse tree (`smv_parse_tree.h`); operators are enumerations, not irep ids |
| `SmvFrontend/Syntax/Parser.lean` | the grammar (`parser.y`), as precedence climbing with Bison's precedence levels |
| `SmvFrontend/Spec/Types.lean` | types and values |
| `SmvFrontend/Spec/Core.lean` | typed expressions, the output of the type checker |
| `SmvFrontend/Spec/Eval.lean` | what a typed expression evaluates to |
| `SmvFrontend/Spec/Logic.lean` | models, CTL and LTL over infinite paths, and what `PROVED` means |
| `SmvFrontend/Impl/Typecheck.lean` | the type checker (`smv_typecheckt`), with a table mapping C++ functions to Lean ones |
| `SmvFrontend/Impl/Range.lean` | the range arithmetic (`smv_ranget`, and the type of `abs`) |
| `SmvFrontend/Impl/Explicit.lean` | an explicit-state checker for `Property.Proved` |
| `SmvFrontend/Impl/Product.lean` | LTL by the product of the graph with a Büchi automaton |
| `SmvFrontend/Impl/Trace.lean` | counterexamples for the explicit-state checker |
| `SmvFrontend/Impl/Print.lean` | printing of typed expressions |
| `SmvFrontend/Proof/Range.lean` | soundness of the range arithmetic |
| `SmvFrontend/Proof/Trace.lean` | soundness of the counterexamples on the graph |
| `SmvFrontend/Proof/Explicit.lean` | the checker computes CTL on the graph (`check_iff`) |
| `SmvFrontend/Proof/Model.lean` | the graph is the model's (`graphOf_ok`, `gsat_iff`) |
| `SmvFrontend/Proof/Verdict.lean` | soundness of `PROVED` and `REFUTED` for CTL |
| `SmvFrontend/Proof/Product.lean` | soundness of `PROVED` and `REFUTED` for LTL, and of `smv-lean`'s verdicts |
| `Main.lean` | the `smv-lean` executable |
| `differential.sh` | the comparison with ebmc |

`Spec/` says what a model and a property mean and models no C++;
`Impl/` and `Syntax/` model the C++; `Proof/` connects the two.

## Building and running

    lake build
    .lake/build/bin/smv-lean file.smv              # check the properties
    .lake/build/bin/smv-lean --show-model file.smv # the type-checked model
    .lake/build/bin/smv-lean --typecheck file.smv  # front end only
    make -C ../../regression/smv smv-lean          # the tests not tagged broken-smv-lean
    ./differential.sh                              # compare with ebmc
    lake env lean Axioms.lean

`--trace` and `--numbered-trace` print a counterexample for a refuted
property, in ebmc's two formats.  It is the shortest path of at most 30
states, found by enumerating at most 200000 paths, that is a bad prefix of
the formula or a lasso (`Impl/Trace.lean`).  It is printed only for LTL
formulas and for `AG`, `AF`, `AX`, `A[. U .]` and `A[. R .]` of state
formulas, and the verdict does not depend on it.

`Proof/Trace.lean` proves `counterexample_sound`: the path is a path of the
explicit graph, through live states from a live initial state, and the LTL
formula is false either on every infinite continuation of the path or on
the lasso that the path closes.  It builds on `nnf_sat` (negation normal
form preserves the meaning, with `U` and `R` dual), `weakAt_sound` and
`lassoAt_sound`.  `counterexample_refutes` (`Proof/Verdict.lean`) turns
it into a refutation on the model.  Not proved: that a CTL property and its
LTL formula have the same counterexamples, and that the path is the
shortest.

## Soundness of the verdicts

`smv-lean` decides a CTL property with the fixed points of `check`
(`Impl/Explicit.lean`) and an LTL property with the product of the graph
with a Büchi automaton for the negation (`Impl/Product.lean`).
`Proof/Product.lean` proves, for a model that `build` turns into a graph,
that is well formed (`Model.WellFormed`: the variables have distinct names,
and `INVAR`, `INIT` and `TRANS` read only variables of the model), and for
a property whose formula reads only variables of the model:

* `verdictOf_proved_sound`: `PROVED` implies `Property.Proved`;
* `verdictOf_refuted_sound`: `REFUTED` implies that it is not proved.

CTL (`Proof/Verdict.lean`) has three layers.  `check_iff`
(`Proof/Explicit.lean`): `check` computes `GSat`, the semantics of CTL read
on the graph; the fixed points are exact because a monotone function on
subsets of `n` states reaches its fixed point within `n + 1` iterations.
`gsat_iff` (`Proof/Model.lean`): `GSat` on the graph is `CTL.Sat` on the
model, because the graph's states are the model's states that satisfy
`INVAR`, with the model's initial states, transitions and inputs
(`exists_rep`, `lift_initial`, `trans_iff`, `mem_cls`).  The verdict
theorems combine the two.

LTL: the atoms of the formula become atomic propositions (`toSpot_sat`), and
`Ltl2tgba.translate` gives a state-based Büchi automaton that accepts
exactly the words that violate the formula (`Ltl2tgba.translate_correct`,
the only fact about the translator that is used).  The product runs it in
lockstep with the graph.  `PROVED` means that no initial product state is
in `fair`, which contains every state from which an accepting path starts
(`fair_complete`); `REFUTED` needs a lasso of the product that
`checkLasso` accepts (`lasso_path`).  Unlike CTL's, the path quantifier is
exact: a path starts in the initial state with its inputs, so an input
constrained by `INIT` is handled right (`ivar/ivar_init_ltl1`).  Past
operators are not supported.

`verdict` (`Impl/Explicit.lean`) also decides LTL, through the CTL formula
`universal` makes of it; its `PROVED` is sound (`verdict_proved_sound`),
but it is no longer what `smv-lean` uses.  `counterexample_refutes`: a
counterexample that `--trace` prints for an LTL property implies that it is
not proved.

Options: `--top M` (the top module, default `main`), `--property P` (check
only the property named `P`), `--limit N` (the
largest state space the checker enumerates, default 4096).  The exit status
is ebmc's: 0 if nothing is refuted, 10 if a property is refuted, 1 for a
parse error, 2 for a type error.  `Axioms.lean` must report only
`propext`, `Classical.choice` and `Quot.sound`.

## Semantics

* A state assigns each `VAR` and `IVAR` a value of its type: a variable of
  type `0..3` never holds `4`.  States are the valuations that satisfy
  every `INVAR`.
* An `IVAR` is the input of the step that leaves the state.  A path
  quantifier of CTL (`EX`, `EU`, `EG`, …) and the test whether a state has
  an infinite path choose the inputs of the state they start in, so
  `IVAR i : boolean; ASSIGN next(v) := i; SPEC EX v` holds, as in NuSMV and
  ebmc's BDD engine.  An LTL formula sees the input of each step of the
  path.  NuSMV does not allow inputs in CTL formulas; here they are those of
  the state in which the formula is evaluated.
* `DEFINE`s are not part of the state; a define evaluates to its body.
  The C++ instead makes a define a state variable constrained by an
  `INVAR`.
* As in the C++, `ASSIGN x := e` is a transition constraint, `ASSIGN
  init(x)` an initial-state constraint.
* Integer arithmetic is exact, word arithmetic modulo `2^width`, with C
  semantics for signed `/` and `mod`.
* An expression can be *undefined*: an index out of bounds, a `case`
  without a branch that applies, division by zero.  A constraint holds
  only if it evaluates to `TRUE`, so an undefined constraint does not hold.
  NuSMV reports an error at run time; ebmc lets the value be anything.
* CTL and LTL are interpreted over infinite paths.  A CTL property is
  checked in the initial states from which an infinite path starts, which
  is what NuSMV does ("fair initial states") and what ebmc's BDD engine
  agrees with on the regression suite.

## What is proved

`Proof/Range.lean`, about the range types of integer expressions:

* `add_sound`, `sub_sound`, `mul_sound`, `neg_sound`, `abs_sound`: the
  value of `a + b`, `a - b`, `a * b`, `-a` or `abs(a)` lies in the range
  computed by the type checker when the operands lie in theirs;
* `add_typed_sound` and friends: the same, for the value `eval` computes
  for the typed expression;
* `cppSub_unsound`, `cppAbs_unsound`: the rules of the C++ for `-`
  (`smv_ranget::operator-`) and for `abs` before
  https://github.com/diffblue/hw-cbmc/pull/2745 are unsound.  The
  tests are `range-type/range_subtraction1` and
  `expressions/abs_negative_range1`.

The lexer, parser and type checker are not proved correct; the
explicit-state checker is (see above).  They are total functions (no `partial def`), which the CI job
for the Lean proofs requires: structural or well-founded recursion where the
recursion is over a term (`shiftNext`, `rename`, `convertExpr`, …) and fuel
where it is not.  The fuel is the size of the input for the lexer (one unit
per character) and the parser (four per token), the number of defines for
`typecheckDefine`, and a limit for the depth of an expression
(`exprDepthLimit`, 10000) and the size of an instantiated model
(`flattenLimit`, 100000 elements); running out is an error, not a wrong
answer.  The fixed points of the explicit-state checker take at most
`n + 1` iterations on `n` states, which `iterate_up` and `iterate_down`
prove.  The front end is tested by `differential.sh`.

## Differential testing

`differential.sh` compares, for every `.smv` file under `regression/smv`
and `examples` (214 files):

1. whether the file is accepted, or rejected with a parse error (exit 1) or
   a type error (exit 2), against `ebmc --show-properties`;
2. for files both accept, the verdict of every property that both decide,
   against `ebmc --bdd`.

At commit `ebf2adbb`:

| | agree | differ | decided by one side only |
|---|---|---|---|
| front end (files) | 207 | 7 | — |
| properties | 247 | 4 | 59 |

All 11 differences are KNOWNBUG tests, and in each the Lean front end gives
the answer the test expects.  Of the 59 properties decided by one side
only, most are LTL formulas that neither the BDD engine nor `universal`
(`Impl/Explicit.lean`) handles; two are in models with more than 4096
states.

## Deliberate differences from the C++

Each is marked `DIFFERENCE` in the source.

| What | C++ | here | KNOWNBUG |
|---|---|---|---|
| bare `TRANS`, `INIT`, `SPEC`, … | an empty section | syntax error | `syntax-errors/bare_section_headers1` |
| enumeration constant named like a variable of another module | captures the variable | error | `soundness/enum_name_shadowing1` |
| array index of non-integer type | not checked | error | `typecheck-errors/array_index_type1` |
| bit-select beyond the width | not checked | error | `typecheck-errors/bit_select_out_of_range1` |
| invalid digit in a word constant | not checked | error | `typecheck-errors/invalid_word_digit1` |
| word constant too large for its width | silently wrapped | error | `word/word_constant_out_of_range1`, `2` |
| non-constant `uwconst`/`swconst`/`resize`/`extend` argument | `PRECONDITION` fails | error | `typecheck-errors/uwconst_nonconstant1` |
| `a.b` on a non-identifier, `a[i]:=` on an array element, … | `PRECONDITION`/`DATA_INVARIANT` fails | error | — |
| `next(d)` for a define `d` that uses `next` | accepted (two states ahead) | error | — |
| `case` with sets on the right of an assignment | `cond_exprt::lower` ignores the last condition | no branch applying is undefined | — |

Not implemented, as in the C++: `FAIRNESS`, `process`, `self`,
`FROZENVAR`, `CONSTANTS`, `COMPUTE`, `ISA`, bounded `H`/`O`, numbers as
enumeration elements (`range-type/range_is_enum1`), negative bounds of a
range type (`range-type/range_type10`), sets on the left of `in`
(`expressions/smv_in1`).  Error messages are not Bison's.

## Findings in the C++

Found while writing and testing the model, and not covered by an existing
test:

* `smv_ranget(mp_integer _from, mp_integer _to)` (`smv_range.h`) moves
  its arguments into the members and then checks
  `PRECONDITION(_from <= _to)` on the moved-from parameters, which
  `BigInt`'s move constructor leaves as `0`.  The precondition can never
  fail, which is why the empty ranges that `operator-` produces go
  unnoticed.  Fixed, together with `operator-`, in
  https://github.com/diffblue/hw-cbmc/pull/2745.
* `set_to_predicate` lowers `case … esac` via `cond_exprt::lower()`, which
  drops the condition of the last case: `next(x) := case c : {1, 2};
  esac` is the same as `next(x) := {1, 2}`, where NuSMV reports an error
  when `c` is false.  Without sets, a `case` with no applicable branch has
  an unconstrained value of the encoding of its type: `next(x) := case c :
  1; esac` with `x : 0..3` reaches `x = 2` (the range `1..1` is encoded
  in one bit with offset 1), the missing range constraint of
  `range-type/range_type11`.
* `array/array_of_boolean1` (KNOWNBUG, expects "does not typecheck") now
  type checks, and `ebmc --bound 5` reports `AG !array_of_boolean[index]`
  as `PROVED up to bound 5`, although `array_of_boolean[1]` is
  unconstrained in the second state.  Smaller models with arrays abort
  BMC and the BDD engine with invariant violations.  The BMC part is
  fixed in https://github.com/diffblue/hw-cbmc/pull/2746.
* `LTL-buechi/GFp2` (KNOWNBUG) expects `G (in_valid -> F valid)` to be
  `REFUTED`, but with `next(valid) := in_valid` it holds on every path;
  ebmc (BDD and BMC) and the Lean checker report `PROVED`.
* `enums/enum6` (KNOWNBUG, "crashes when generating the trace") no longer
  crashes with BMC, but expects `EXIT=0` for a property that is refuted.
  `ebmc --bdd` still aborts on it.
* `CTL/smv_ctlspec_AFAG1.bdd.desc` and `expressions/smv_set3.desc` name
  input files that do not exist.
* `ebmc --bdd` aborts with "non-AND BDD already done" (`build_BDDs`) on
  `enums/enum4.smv`, a CORE test that only runs with BMC.
* `expr2smv` cannot print `typecast`: properties whose type checking
  inserts one are reported with an irep dump in place of the formula.
* `ebmc --show-parse` aborts on `identifiers/complex_identifier1.smv`
  (`to_smv_identifier_expr`).
