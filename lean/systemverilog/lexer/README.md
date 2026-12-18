# Lexer

Lexical analysis of IEEE 1800-2023 SystemVerilog (Clause 5, keywords from
Annex B).

- `Token.lean` (`lexer.Token`): source positions `Pos {file, line, col}`
  (printed as `file:line:col`), integer literal representation (`Base`,
  `IntLit`) and tokens `Token {tok, pos}`.
- `Standard.lean` (`lexer.Standard`): the standards of 22.14
  (`1364-1995` … `1800-2023`), their reserved keywords (22.14.2–22.14.8;
  the 1800-2023 set is Table B.1), and the default standard of a file by
  extension (`.sv`: 1800-2017, otherwise 1364-2005, as in EBMC).
- `Lexer.lean` (`lexer.Lexer`): `SV.lex (src : String) (file := "")
  (std := .sv2023) : Except String (Array Token)`. Each token records the
  standard in effect at its position.

Covered: white space and comments (5.3, 5.4), all operators of 5.5
including the SVA operators `|->`, `|=>`, `##`, `#-#`, `#=#`, `[*`, `[=`,
`[->`, `[+`; simple and escaped identifiers, keywords and system names
(5.6); integer, real, time and unbased unsized literals (5.7, 5.8),
including the time literal `1step` (SystemVerilog only); string and
triple-quoted string literals with escapes (5.9). Attribute instances
(5.12) are delimited by the tokens `(*` and `*)`; `(*)` (as in `@(*)`) is
a single token. The parser checks where attribute instances may occur.

The lexer expects preprocessed text. It honors `` `line N "file" level ``
(22.12), which the preprocessor emits so that every token carries the
position in the original file, including inside `` `include `` files and
macro expansions. `` `timescale ``, `` `default_nettype ``, `` `resetall ``,
`` `celldefine `` and `` `endcelldefine `` are skipped; any other directive
is an error.  The first `` `resetall ``, `` `default_nettype ``,
`` `begin_keywords `` or `` `end_keywords `` before a token is recorded
in it with its position (`Token.directive`), so that the parser can
reject these directives inside a design element (22.3, 22.8, 22.14).
Every token carries the `` `default_nettype `` in effect
(`Token.nettype`: a net type or `none`, `wire` at the start and after
`` `resetall ``, 22.8); an invalid value is an error.  The time unit and
precision of the last `` `timescale `` (22.7), until a `` `resetall ``,
are recorded in every token that follows it (`Token.timescale`); the
parser stores the one in effect at a module, interface, program or
package declaration (`Module.timescale`, `Package.timescale`, 3.14.2.3).

In string literals, `\x` needs one or two hexadecimal digits (Table
5-1).

`` `begin_keywords "spec" `` and `` `end_keywords `` (22.14) change the
standard, and with it the reserved keywords, for a region of the text; for
example, `logic` is an identifier in 1364-2005. Unbased unsized literals
(`'0`, `'1`, `'x`, `'z`) require SystemVerilog, and triple-quoted strings
require 1800-2023.

Errors: `file:line:col: lexical error: message`.

## Termination

All functions are total (no `partial def`).  `takeWhile` is well founded
on the remaining input.  The other loops (white space and comments,
string literals, the token loop) use `loop`, which runs a step function
until it returns a result and is well founded on the remaining input: it
checks that every step that continues the loop has consumed input.  All
steps do; a step that did not would be reported as `lexical error:
internal error: no progress` (it would otherwise loop forever).  There is
no new limit.
