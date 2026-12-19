# Preprocessor tests

Each `X.sv` comes with `X.sv.expected`.  For inputs that preprocess
successfully, the expected file holds the exact output of `SV.preprocessFile`.
For the `err_*.sv` inputs, it holds the error message.

Every input is run from this directory with:

```lean
{ includeDirs := ["inc"], defines := [("FROM_CMDLINE", "42")] }
```

| Input | Covers |
|---|---|
| `macros.sv` | `define` with and without arguments, defaults, empty actuals, `` `" ``, `` `\`" ``, ` `` `, multi-line macro text with comments, macros inside strings (not expanded), nested macro uses in actuals, commas inside `{}` / `[]` / strings, `` `__LINE__ `` (22.5.1, 22.13) |
| `conditionals.sv` | `ifdef`/`ifndef`/`elsif`/`else`/`endif`, nested, macro expressions with `!`, `&&`, `\|\|`, `->`; `` `endif `` inside a string or comment; inline `ifdef`; `undef`; a command-line define (22.6) |
| `include_top.sv`, `inc/defs.svh`, `inc/sub.svh` | `include` with a quoted name, `include` of a macro-generated name found via the include directory, include guards, `timescale` pass-through, `` `__FILE__ ``/`` `__LINE__ `` inside and after includes, `` `line `` output (22.4, 22.12, 22.13) |
| `spec_22_5_1.sv` | all examples of 22.5.1 that are legal, with the documented expansions in comments (`err_D_*.sv`, `err_MACRO*.sv`, `err_split_string.sv`: the illegal ones) |
| `continuation.sv` | backslash-newline in macro text becomes a newline; in a string literal and in a `` `" `` region both characters are dropped, in a `` `""" `` region only the backslash; `` `line `` after a multi-line expansion so that the rest of the source line keeps its line number; escaped identifiers and `//` comments before a backslash-newline |
| `stringify.sv` | the string literal made by `` `" `` / `` `""" `` is not scanned again for macro usages, also when passed through arguments or a nested `` `define ``; macros written in the region are expanded |
| `whitespace.sv` | trailing white space of macro text is kept (visible with ` `` ` and `` `" ``), except before a `//` comment that ends the text and a CR before the final newline; actual arguments are trimmed |
| `brackets.sv` | unmatched `]`, `}` and `)` inside `[]`/`{}` in actual arguments and defaults are plain text |
| `lazy.sv` | arguments and defaults are expanded only when substituted (unused ones may contain undefined macros); pasting an argument that is a macro usage; `` `TOP `` example |
| `err_recursive.sv` | recursive macro error |
| `err_undefined.sv` | use of an undefined macro |
| `directives_valid.sv` | legal `` `timescale ``, `` `default_nettype `` (all values, one given by a macro), `` `unconnected_drive ``, `` `pragma `` directives |
| `err_timescale_*.sv`, `err_default_nettype.sv`, `err_unconnected_drive.sv`, `err_pragma_name.sv`, `err_line_level.sv`, `err_line_zero.sv` | illegal arguments of `` `timescale `` (22.7), `` `default_nettype `` (22.8), `` `unconnected_drive `` (22.9), `` `pragma `` (22.11), `` `line `` (22.12) |

To run all tests, after `lake build`:

```sh
preprocessor/tests/run.sh       # from lean/systemverilog (or from anywhere)
preprocessor/tests/run.sh -u    # rewrite the .expected files
```

`run.sh` runs a small Lean script (embedded in `run.sh`) with
`lean --run` and the `LEAN_PATH` of `lake env`; the script writes the
output of `SV.preprocessFile` for every `*.sv` in this directory, and
`run.sh` compares it with the `.expected` file.  After `-u`, review each
changed `.expected` file against the standard.
