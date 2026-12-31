# SystemVerilog in Lean 4

A front end, simulator and partial synthesis for IEEE 1800-2023
SystemVerilog, written in Lean 4 (core and Std only). It reads source text
and produces a parse tree with type annotations. Parts of the typing rules are proven correct, and
`svtype` checks the rest at run time on every expression it produces.

```
lake build
.lake/build/bin/svtype [options] [-E] [--parse-only] [--show-parse] [--stats] [--show-types] [--quiet] FILE...
.lake/build/bin/svsim  [options] [-E] [--show-modules] [--top NAME] [--max-time T] [--coverage] FILE...
.lake/build/bin/svsynth [options] [--top NAME] [--json] [--stats] [--quiet] [--sim FILE] FILE...
```

The files on the command line form a single compilation unit (3.12.1).
The options common to the tools follow EBMC:

| Option | Meaning |
|---|---|
| `-I DIR`, `--incdir DIR`, `+incdir+DIR[+DIR...]` | include directory (22.4) |
| `-D NAME[=VAL]`, `--define NAME[=VAL]`, `+define+NAME[=VAL][+...]` | macro definition (22.5.1) |
| `--1800-2023`, `--1800-2017`, `--1800-2012`, `--1800-2009`, `--1800-2005` | SystemVerilog standard |
| `--1364-2005`, `--1364-2001`, `--1364-2001-noconfig`, `--1364-1995` | Verilog standard |
| `--systemverilog` | 1800-2017 |
| `-P [TOP.]NAME=VALUE`, `--parameter [TOP.]NAME=VALUE` | override a parameter of the top-level module(s) (23.10) |

The standard selects the reserved keywords (22.14) and rejects constructs
that the standard does not have (for example, `` `__LINE__ `` before
1800-2009, `'1` in Verilog). Without a standard option, each file gets
the standard of its extension, as in EBMC: `.sv` and `.svh` files are
1800-2017, all others 1364-2005. At most one standard option may be given.
`-P` takes a constant expression or a type, e.g. `-P WIDTH=2*8`,
`-P top.T=byte`, `-P R=2.5`, `-P "X=4'b1x0z"`; without `TOP.`, it applies
to every top-level module that has the parameter.

Constant expressions (parameters, ranges, replication counts, generate
conditions, case labels) are evaluated with the bit lengths of 11.6 and
4-state values, including `real` values and calls of constant functions
(13.4.3), also of static class methods `C#(...)::f(...)` (13.8); see
`elaboration/README.md`.

Bind directives (23.11) add their instances to the elaborated design for
all three tools, with the placement, visibility, defparam and naming
rules of 23.11; see "Bind directives" in `elaboration/README.md`.

## Layout

| Directory | Stage | Spec |
|---|---|---|
| `preprocessor/` | compiler directives: macros, conditionals, includes; emits `` `line `` | 22 |
| `lexer/` | tokens with source positions | 5, Annex B |
| `parser/` | AST, generic in the annotation; parser → `SourceText Pos` | Annex A (subset), 16, 19 |
| `elaboration/` | types, type checking, SVA, classes, covergroups, interfaces, hierarchy, defparams and bind directives → `SourceText Ann`; proofs; `svtype` | 6–13, 16, 19, 23, 25, 27 |
| `simulation/` | design hierarchy, 4-state values, event-driven scheduler, assertions, covergroups, strengths, gates, switches, UDPs; `svsim` | 4, 6.6, 9–13, 16, 19, 21, 28, 29 |
| `synthesis/` | partial synthesis into a flattened word-level RTL netlist; netlist evaluator; `svsynth` | 1364.1, 6–13, 23, 28 |
| `bridge/` | the C interface for EBMC (`ebmc --lean-frontend`) | |
| `tests/` | `svtype` regression tests (`tests/run.sh`) | |

Each directory has a README with details.

## svtype

`svtype` prints the typed tree. Each expression node is shown as
`node : self ⇒ final`, where `self` is the self-determined type (Table
11-21) and `final` is the type after context propagation (11.8.2).

Exit codes:

- 0: the input is accepted;
- 1: preprocessor, syntax or type error;
- 2: usage error;
- 3: translation validation failed (internal error).

`-E` prints the preprocessed text.  `--show-parse` prints the parse tree
before elaboration in a canonical S-expression form (see
`parser/README.md`).  `--show-types` prints, instead of the annotated
tree, the types of the expressions and the values of the parameters with
their source positions, one line each (see `elaboration/README.md`).
`--quiet` prints no tree (nor the lines of `--show-types`): only the
errors are reported, and the exit code tells whether the input is
accepted.  The trees are written to the output as they are printed, not
built as one string first: the memory needed is linear in the size of
the tree, while the text itself is quadratic in the nesting depth (the
indentation), e.g. for a long `else if` chain.

Every error carries the position in the original file, also through
`` `include `` and macros:

```
tests/errors/modport_input.sv:6:11: type error in module 'user': assignment to 'a', an input of modport 'simple_if.rd' (25.5)
```

## Proofs

`elaboration/SelfSpec.lean`, `Spec.lean`, `NoTrunc.lean` and `Check.lean`
contain no `sorry`.  They prove:

- that the operator typing functions of the elaborator agree with
  `SelfRule`, a specification of the self-determined types written from
  Table 11-21 and 11.8.1 (and 11.3.1, 11.4, 11.5.1, 11.7, 6.24.1, 5.7);
- `propagate_sound`: context propagation follows 11.8.2;
- `propagate_self` and `erase_propagate`: propagation preserves the self
  types and the shape of the tree;
- `no_truncation` (11.6.2): if the self types follow `SelfRule`, no
  operand is ever evaluated narrower than its self-determined width.

`synthesis/Rtl.lean` proves that the netlist operators produce values of
the width of their node (`evalOp_lt`) and that the well-formedness checker
of netlists is sound (`checkNodes_sound`); `svsynth` runs the checker on
every netlist it produces.

`simulation/SolveProof.lean` proves that the constraint solver of
`randomize` is correct (`solve_sat`, `solve_unsat`), and
`simulation/CircuitProof.lean` that the circuits that it solves compute
the operators; see "Proofs about the constraint solver" in
`simulation/README.md`.

`svtype`, `svsim` and `svsynth` check `SelfRule`, `PropRule`, no truncation and the
declared types of identifiers and calls on every expression the
elaborator produces, including the labels of case statements (exit code 3
on a failure; `--no-validate` skips the check).  See
`elaboration/README.md` for what exactly is proved and checked.

## Testing

```
tests/run.sh               # svtype: accepted inputs and expected error messages
simulation/tests/run.sh    # svsim: expected output, exit codes, warnings and run-time errors
synthesis/tests/run.sh     # svsynth: expected netlists, diagnostics, evaluator output
preprocessor/tests/README.md
```

On the EBMC regression corpus (`regression/verilog-*` and `regression/ebmc`,
1354 files, each run with the standard, `-I` and `-D` options of its
test), `svtype` accepts 1005 files, and no file fails translation
validation. 51 accepted files are tests that EBMC is expected to reject
(most for constructs that EBMC does not support).
Three files that EBMC accepts write a variable with both a continuous and
a procedural assignment (a variable initialization) or with two output
ports, and are rejected (6.5).
Most of the rejections are one of:

- EBMC extensions that are not in 1800-2023 or 1364-2005 (for example,
  `assert` in `.v` files);
- constructs that are not supported (see the READMEs).
