# The TLA+ front-end in Lean

A Lean 4 version of the scanner, the parser and the scope check of ebmc's
TLA+ front-end (`src/tlalang`), with proofs of properties of each.  It is
executable: `tlafe` behaves exactly like the C++ on every input (the same
tokens, the same parse tree with locations, the same accept/reject and the
same error message and location), which `test/diff.py` checks against the
C++.  Lean core only (no Mathlib); no `sorry`, `axiom`, `partial def` or
`native_decide`.

| C++ | Lean |
|---|---|
| `tla_scanner.l`, `tla_scanner.h` (`tla_scan`, `tla_scan_expression`) | `Impl/Scanner.lean`, `Impl/Bytes.lean` |
| `tla_parser.cpp` (`tla_parse`) | `Impl/Parser*.lean`, `Impl/Precedence.lean` |
| `tla_parse_tree.h/.cpp` (tree and `--show-parse` output) | `Syntax/Tree.lean` |
| `tla_scope.cpp` (`tla_check_scopes`) | `Impl/Scope.lean` |
| `tla_load.cpp` (`tla_load_modules`) | `Impl/Load.lean` (IO, not verified) |

The audited C++ is that of the commit that adds this directory; the
differential test in CI (`.github/workflows/tla-lean.yaml`) keeps the two in
step.

## Layout

| Directory | Contents |
|---|---|
| `TlaFrontend/Syntax/` | Tokens and parse trees, mirroring the C++ types one to one, and the `--show-parse` printer. |
| `TlaFrontend/Spec/` | What is claimed, stated without reference to the implementation: `Scanner.lean` (token properties and the column convention), `Parser.lean` and `ParserProps.lean` (totality, precedence, bulleted lists), `Scope.lean` (a declarative visibility judgement following Specifying Systems, ch. 17). |
| `TlaFrontend/Impl/` | The executable model, with the C++ cited per function, and the command line (`*Cli.lean`). |
| `TlaFrontend/Proof/` | The proofs. |
| `test/` | `diff.py` (the differential test), `cpp/` (the C++ reference tools it uses), `inputs/` (targeted inputs), `gen_targeted.py`, `gen_random.py`. |

## What is proved

Scanner (`Proof/Scanner.lean`):

* `scanBytes_total`: the scanner never runs out of fuel (the fuel is the
  input length plus one; every rule consumes input).
* `scanBytes_props` (and `scan_props`, `scanExpression_props`): the token
  positions are strictly increasing in (line, column) order; END_OF_FILE is
  last and unique; every KEYWORD is a reserved word; an IDENT is a reserved
  word only directly after `WF_`/`SF_`; and the text of every IDENT occurs in
  the input at its position (except `ℕ`, `ℤ`, `ℝ`, which become `Nat`, `Int`,
  `Real`).
* `identsNotReserved_false`, `identTextsAt_false`: the stronger forms of the
  last two properties are false for the C++ (`WF_IF` scans as `WF_` and the
  IDENT `IF`; `ℕ` as `Nat`), so they are not what the scanner guarantees.

Parser (`Proof/Parser.lean`, statements in `Spec/Parser.lean`):

* `parser_total`: the parser terminates on every token array (it is defined
  by well-founded recursion, without fuel) and fails only with exit code 1
  (syntax error) or 2 (unsupported).
* `parser_left_precedence`, `parser_operand_precedence`: in every parse,
  an unparenthesized operand of an operator binds tighter than the
  operator (its precedence range lies strictly above), as the SANY rule that
  overlapping ranges need parentheses implies.  This holds for inputs with
  labels, too: the tree has no node for a label `l :: e`, and the parser
  rejects a label whose removal would change the parse, as SANY does
  (`a = l :: b = c`); where SANY does not check this (`e` with outermost
  `\X`, or a labelled `e`) the parser marks `e` as parenthesized.  The
  examples `label1Old_not_parsed` and `label3Old_not_parsed` show that the
  theorem rules out the trees of the earlier parser, which ignored labels.
* `parser_bullet_columns`: every node inside an item of a bulleted `/\` or
  `\/` list starts right of the bullet's column.

Scope check (`Proof/Scope.lean`, specification `Spec/Scope.lean`):

* `checkScopes_ok_iff`: `checkScopes ms = .ok () ↔ WellScoped ms`; the
  checker accepts exactly the module lists that the declarative specification
  calls well scoped.
* `checkScopes_error_violation`: every reported error is genuine according
  to the specification, with the exact location and message: a name that is
  not visible at the reported node (also an operator that refers to itself),
  a bound identifier, parameter or LET definition with the name of a visible
  symbol, a declaration or definition that conflicts with a visible symbol
  (also a user-defined one), conflicting imports of two EXTENDS modules or of
  an unnamed INSTANCE, or a WITH substitution of an INSTANCE that is not for
  a CONSTANT or VARIABLE of the instantiated module, is repeated, or is
  missing while no symbol of that name is visible.
* `wellScoped_iff_no_violation`; examples of accepted and rejected modules,
  one per error message, some proved directly from the specification.

`Axioms.lean` prints the axioms of these theorems; only `propext`,
`Classical.choice` and `Quot.sound` occur.

## Assumptions and limits

* The equivalence of the Lean and the C++ code is checked by testing, not
  proved: there is no C++ semantics in Lean.  `test/diff.py` compares them
  on the regression tests and `test/inputs` in CI; it was also run on the
  tlaplus/Examples corpus, the TLA+ files of InVeil and the 29542 inputs of
  the parser fuzz corpus (`src/tlalang/fuzz`), with no differences.
* Files are read as bytes.  Bytes that are not part of well-formed UTF-8 are
  carried in `String`s as the characters U+10FF00 + byte (`Impl/Bytes.lean`)
  and written back as the bytes.
* The specification of the scope check describes the C++, which follows
  SANY (shadowing, self-reference, INSTANCE substitutions, redefinitions)
  except for corner cases after SANY warnings and the locations of some
  errors; `Spec/Scope.lean` lists the deviations.
* Not covered: the lowering (`tla_lowering.cpp` and friends) and the TLC
  configuration parser.

## Building and testing

    lake build
    lake env lean Axioms.lean

    make -C ../../src                # ebmc, and the objects test/cpp links
    make -C test/cpp
    python3 test/diff.py             # test/inputs and regression/tla
    python3 test/diff.py DIR @LIST   # other inputs

`tlafe --show-parse FILE` prints what `ebmc --show-parse FILE` prints;
`tlafe --check FILE` loads, parses and scope-checks a module and its imports.
