# SMV front end in Lean

An executable SMV front end — lexer, parser, type checker — written in
Lean 4 (core only, no Mathlib), together with a formal semantics of the
type-checked models and an explicit-state model checker, in the style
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
| `SmvFrontend/Spec/Trace.lean` | lassos, and what a counterexample for an invariant is |
| `SmvFrontend/Impl/Typecheck.lean` | the type checker (`smv_typecheckt`), with a table mapping C++ functions to Lean ones |
| `SmvFrontend/Impl/Range.lean` | the range arithmetic (`smv_ranget`, and the type of `abs`) |
| `SmvFrontend/Impl/Explicit.lean` | an explicit-state checker for `Property.Proved` |
| `SmvFrontend/Impl/Trace.lean` | counterexamples for refuted invariants, printed as ebmc's `--trace` and `--numbered-trace` |
| `SmvFrontend/Impl/Print.lean` | printing of typed expressions |
| `SmvFrontend/Proof/Range.lean` | soundness of the range arithmetic |
| `SmvFrontend/Proof/Trace.lean` | the printed counterexamples refute the property |
| `Main.lean` | the `smv-lean` executable |
| `differential.sh` | the comparison with ebmc |

`Spec/` says what a model and a property mean and models no C++;
`Impl/` and `Syntax/` model the C++; `Proof/` connects the two.

## Building and running

    lake build
    .lake/build/bin/smv-lean file.smv              # check the properties
    .lake/build/bin/smv-lean --numbered-trace file.smv # … with counterexamples
    .lake/build/bin/smv-lean --show-model file.smv # the type-checked model
    .lake/build/bin/smv-lean --typecheck file.smv  # front end only
    ./differential.sh                              # compare with ebmc
    LEAN_PATH=.lake/build/lib/lean lean Axioms.lean

Options: `--top M` (the top module, default `main`), `--limit N` (the
largest state space the checker enumerates, default 4096), `--trace` and
`--numbered-trace` (print a counterexample for each refuted invariant,
`AG p` or `G p` with a state formula `p`, in the format of the same
options of ebmc).  The exit status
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
  (`smv_ranget::operator-`, before
  https://github.com/diffblue/hw-cbmc/pull/2745) and for `abs` are unsound.  These are the
  KNOWNBUGs `soundness/range_subtraction1` and
  `soundness/abs_negative_range1`.

The lexer, parser, type checker and explicit-state checker are not proved
correct.  They are total functions (no `partial def`), which the CI job
for the Lean proofs requires: structural or well-founded recursion where the
recursion is over a term (`shiftNext`, `rename`, `convertExpr`, …) and fuel
where it is not.  The fuel is the size of the input for the lexer (one unit
per character) and the parser (four per token), the number of defines for
`typecheckDefine`, and a limit for the depth of an expression
(`exprDepthLimit`, 10000) and the size of an instantiated model
(`flattenLimit`, 100000 elements); running out is an error, not a wrong
answer.  The fixed points of the explicit-state checker take at most
`n + 1` iterations on `n` states.  They are tested by `differential.sh`.

`Proof/Trace.lean`, about counterexamples:

* `Lasso.path_isPath`: a lasso whose steps are transitions of the model is
  an infinite path; `Lasso.idx_eq`: the path starts with the states of the
  list, in order, so the states that are printed are a prefix of it;
* `refutes_AG`, `refutes_G`: a counterexample for `e` (`Refutes`: a lasso
  from an initial state on which `e` fails) refutes `AG e` and `G e` in the
  sense of `Property.Proved`;
* `checkRefutes_sound`: `checkRefutes` accepts only counterexamples.

The search for a counterexample (`Impl/Trace.lean`) is not proved
correct; `smv-lean` checks each counterexample with `checkRefutes` before
it prints it, so a printed one is a counterexample.  The search may fail,
which is then reported as `no counterexample: …`; this does not happen
on the regression suite.

## Differential testing

`differential.sh` compares, for every `.smv` file under `regression/smv`
and `examples` (214 files):

1. whether the file is accepted, or rejected with a parse error (exit 1) or
   a type error (exit 2), against `ebmc --show-properties`;
2. for files both accept, the verdict of every property that both decide,
   against `ebmc --bdd`;
3. for the invariants that both refute with a counterexample, the number
   of its states, against `ebmc --bdd --numbered-trace`.  Both search for
   a shortest one.  The values are not compared, as a shortest
   counterexample need not be unique.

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

The comparison of counterexamples was added later: at commit
`23d54df7`, all 20 that both print have the same number of states.

## Deliberate differences from the C++

Each is marked `DIFFERENCE` in the source.

| What | C++ | here | KNOWNBUG |
|---|---|---|---|
| bare `TRANS`, `INIT`, `SPEC`, … | an empty section | syntax error | `syntax-errors/bare_section_headers1` |
| type of `a - b` | `smv_ranget::operator-` | correct range | `soundness/range_subtraction1` |
| type of `abs(a)` | `abs(lo)..abs(hi)` | correct range | `soundness/abs_negative_range1` |
| arguments of a nested instance | resolved in the top module | resolved in the instantiating module | `modules/nested_parameter_scope1` |
| enumeration constant named like a variable of another module | captures the variable | error | `soundness/enum_name_shadowing1` |
| array index of non-integer type | not checked | error | `typecheck-errors/array_index_type1` |
| bit-select beyond the width | not checked | error | `typecheck-errors/bit_select_out_of_range1` |
| invalid digit in a word constant | not checked | error | `typecheck-errors/invalid_word_digit1` |
| word constant too large for its width | silently wrapped | error | `word/word_constant_out_of_range1`, `2` |
| non-constant `uwconst`/`swconst`/`resize`/`extend` argument | `PRECONDITION` fails | error | `typecheck-errors/uwconst_nonconstant1` |
| `a.b` on a non-identifier, `a[i]:=` on an array element, … | `PRECONDITION`/`DATA_INVARIANT` fails | error | — |
| `next(d)` for a define `d` that uses `next` | accepted (two states ahead) | error | — |
| `case` with sets on the right of an assignment | `cond_exprt::lower` ignores the last condition | no branch applying is undefined | — |
| `DEFINE`s in a trace | printed, as they are state variables | not printed | — |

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
  `ebmc --bdd` still aborts on it.  Fixed in a2a06059, which also makes
  `expr2smv` print the values of an enumeration type in traces.
* `expr2smv` cannot print array values: in a trace (`--trace`,
  `--numbered-trace`), an array variable is printed as an irep dump.
* `CTL/smv_ctlspec_AFAG1.bdd.desc` and `expressions/smv_set3.desc` name
  input files that do not exist.
* `ebmc --bdd` aborts with "non-AND BDD already done" (`build_BDDs`) on
  `enums/enum4.smv`, a CORE test that only runs with BMC.
* `expr2smv` cannot print `typecast`: properties whose type checking
  inserts one are reported with an irep dump in place of the formula.
* `ebmc --show-parse` aborts on `identifiers/complex_identifier1.smv`
  (`to_smv_identifier_expr`).
