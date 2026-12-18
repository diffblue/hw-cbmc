# SystemVerilog preprocessor

A preprocessor for the compiler directives of IEEE 1800-2023 Clause 22,
written in Lean 4 (core + Std only).  It turns SystemVerilog source text
into plain text for the lexer (`lexer/Lexer.lean`): macros are expanded,
conditional compilation is resolved and include files are inlined.
`` `line `` directives (22.12) are inserted so that the positions the lexer
reports refer to the original files and lines.

Modules:

- `preprocessor/Preprocessor.lean` (`preprocessor.Preprocessor`): the
  preprocessor and its API.
- `preprocessor/IfdefExpr.lean` (`preprocessor.IfdefExpr`): parser and
  evaluator for `ifdef` macro expressions (22.6).

## API (namespace `SV`)

```lean
structure PPConfig where
  includeDirs : List String := []
  defines : List (String × String) := []   -- -D NAME=TEXT
  maxIncludeDepth : Nat := 64
  standard : Standard := .sv2023           -- --1800-2017 etc. (22.14)

/-- An input file: whole (`text`) or in chunks (`more` gives the next
chunk, "" at the end).  `hasFFFF`: the text contains U+FFFF. -/
structure Source where
  text : String
  more : Option (IO String) := none
  hasFFFF : Bool := false
def Source.ofString (s : String) : Source

/-- Core entry point.  The only IO is done by `openFile` (include files;
`none` if a file cannot be read) and `write`, which receives the output
in chunks (64 KiB) as it is produced. -/
def preprocessWith (openFile : String → IO (Option Source))
    (write : String → IO Unit) (cfg : PPConfig) (file : String) (src : Source) :
    IO (Except String Unit)

/-- Preprocess `src`, reading includes from disk; the output goes to `write`. -/
def preprocessTo (write : String → IO Unit) (cfg : PPConfig) (file : String)
    (src : String) : IO (Except String Unit)

/-- Preprocess source text `src` named `file`.  Reads includes from disk. -/
def preprocess (cfg : PPConfig) (file : String) (src : String) : IO (Except String String)

/-- Preprocess the file at `path`. -/
def preprocessFile (cfg : PPConfig) (path : String) : IO (Except String String)

/-- Like `preprocess`, with an in-memory file system (`readFile`). -/
def preprocessStrings (readFile : String → IO (Option String)) (cfg : PPConfig)
    (file : String) (src : String) : IO (Except String String)

/-- Collect the output of `k write` in one string. -/
def collectOutput (k : (String → IO Unit) → IO (Except String Unit)) : IO (Except String String)

/-- Open a file from disk (`ppReadFile` reads one whole). -/
def ppOpenFile (path : String) : IO (Option Source)
```

`preprocessWith` takes the file opener and the output sink as parameters,
so it can be tested with an in-memory file system, and its output can be
streamed (`svtype -E` writes it to stdout as it is produced; on an error,
the output written so far is incomplete).  `preprocess` and
`preprocessFile` collect the output in one string, as needed by the
parser (`elaboration/Options.lean`, `runFrontEnd`).  Errors look like
`FILE:LINE:COL: preprocessor error: MESSAGE`.  The position is that of the
directive or macro usage, in the original file.

A `defines` entry `(NAME, TEXT)` works like `` `define NAME TEXT ``.  `NAME`
can include formal arguments, for example `("MAX(a,b)", "((a)>(b)?(a):(b))")`.

## Standards

`PPConfig.standard` (and `` `begin_keywords ``) select the standard. The
following are rejected when the standard is older than the one that
introduced them, with an error such as
`` FILE:LINE:COL: preprocessor error: `__LINE__ requires 1800-2009 or later ``:

| Construct | Since |
|---|---|
| `` `" ``, `` `\`" ``, ` `` ` in macro text | 1800-2005 |
| `` `__FILE__ ``, `` `__LINE__ ``, `` `undefineall `` | 1800-2009 |
| `` `""" `` in macro text; macro expressions in `` `ifdef `` | 1800-2023 |

## Spec coverage

| Section | Directive | Support |
|---|---|---|
| 22.3 | `` `resetall `` | passed through to the lexer; the parser rejects it inside a design element |
| 22.4 | `` `include "f" ``, `` `include <f> `` | yes (see search order below); the rest of the line is macro-expanded first, so `` `include `MACRO(x) `` works; depth limit `maxIncludeDepth` (default 64) |
| 22.5.1 | `` `define `` | with and without formals, default arguments, empty defaults, escaped-identifier macro names, multi-line text with backslash-newline (a newline in the expansion; dropped together with the backslash inside a string literal or `` `" `` region; only the backslash is dropped inside a `` `""" `` region), comments removed from macro text, triple-quoted strings spanning lines, `` `" ``, `` `""" ``, `` `\`" ``, ` `` ` |
| 22.5.1 | macro usage | `` `NAME ``, `` `NAME(actuals) ``; white space (including newlines) is allowed before `(`; commas inside `()`, `[]`, `{}`, strings and escaped identifiers do not separate arguments, and a closing bracket that does not match the innermost open one is plain text; empty actuals; argument-count checks; nested uses in macro text, defaults and actuals; arguments are expanded only when substituted; the string literal made by `` `" ``/`` `""" `` is not scanned again; recursion is an error |
| 22.5.2 | `` `undef `` | yes |
| 22.5.3 | `` `undefineall `` | yes (also removes command-line macros, but not the predefined ones) |
| 40.3.1 | predefined macros | the coverage constants `` `SV_COV_START `` ... `` `SV_COV_PARTIAL `` |
| 22.6 | `` `ifdef ``, `` `ifndef ``, `` `elsif ``, `` `else ``, `` `endif `` | yes, nested, with the 1800-2023 macro expressions `( ... )` using `!`, `&&`, `\|\|`, `->`, `<->` (`->`/`<->` have the lowest precedence and are right-associative) |
| 22.7, 22.8, 22.10 | `` `timescale ``, `` `default_nettype ``, `` `celldefine ``, `` `endcelldefine `` | passed through on a line of their own, with macros in their arguments expanded; the `` `timescale `` arguments are checked (1, 10 or 100 and a unit; the precision no longer than the unit, 22.7); the `` `default_nettype `` value is a net type other than `supply0`/`supply1`, or `none` (22.8) |
| 22.9 | `` `unconnected_drive ``, `` `nounconnected_drive `` | consumed (dropped); `` `unconnected_drive `` takes `pull0` or `pull1` |
| 22.11 | `` `pragma `` | consumed (dropped) up to the end of the line; a pragma name is required |
| 22.12 | `` `line `` | the line number is positive, the level is 0, 1 or 2; user-written ones update the current file and line; the output gets its own `` `line `` directives |
| 22.13 | `` `__FILE__ ``, `` `__LINE__ `` | yes; within a macro they give the position of the outermost macro usage |
| 22.14 | `` `begin_keywords ``, `` `end_keywords `` | change the standard up to the matching `` `end_keywords `` and are passed on to the lexer, which changes the keyword set |

Comments and string literals (including `"""` strings) are never scanned
for directives or macro uses.  Escaped identifiers (5.6.1) are copied
unchanged, so `` \a`b `` stays one identifier.  In skipped conditional
blocks, comments, strings and `` `define `` texts are still recognized, so a
`` `endif `` inside them does not end the block.

## Design

- The input is a stack of frames (`PP.Frame`).  A frame is either a source
  file (it tracks file, line and column) or the text of a macro expansion
  (it remembers where the macro was used).  The main loop (`PP.run`) reads
  characters from the top frame.  When a frame runs out, it is popped, so a
  macro whose text ends with the name of another macro can take that macro's
  arguments from the text that follows.
- Expanding a macro (`PP.expandMacro`) works in two steps:
  1. Read the actual arguments (trimmed; an empty one is replaced by the
     default).
  2. Substitute the formals in the macro text (`PP.subst`) and push the
     result as a new frame, which is then scanned again.  An argument is
     macro-expanded in the caller's context (`PP.expandText`) when its
     formal is substituted for the first time; the result is cached for
     further uses.  An argument whose formal does not occur in the macro
     text is never expanded, so `` `H(`NOPE) `` with `` `define H(a) x ``
     gives `x` (22.5.1: macro usages in actuals and defaults are expanded
     only after substitution).

  `` `" `` and `` `""" `` regions are substituted and expanded when the
  macro is used, then wrapped in quotes.  The result is a finished string
  literal (22.5.1): it is delimited in the frame text by the character
  U+FFFF (`PP.verbMark`, which the preprocessor rejects in source text)
  and copied verbatim when it is scanned again, also when it is passed
  on through macro arguments or a `` `define `` inside an expansion.  So
  `` `W("s `x") `` with `` `define W(p) `"p x`" `` gives `""s `x" x"`.
  Formals are not substituted inside ordinary string literals.  A macro
  without formals, `` `" ``, `` `\`" `` and ` `` ` (`Macro.plain`) skips
  substitution: its text, stored as an array at definition time, is pushed
  as it is.
- `PP.expandText` runs the same main loop over a separate text and captures
  its output.  A "floor" stops it from reading the frames underneath.
- Recursion guard (22.5.1): it is an error to use a macro whose expansion
  frame is still on the stack.  Arguments are expanded before the macro's own
  frame is pushed, so `` `TOP(`TOP(b,1), `TOP(42,a)) `` works and gives
  `b + 1 + 42 + a`.
- White space (22.5.1): the white space between the macro name (or the
  formal list) and the macro text is not part of the text.  Trailing white
  space is kept, including newlines from backslash-newline, except the
  blanks before a `//` comment that ends the definition (one blank is
  kept after an escaped identifier, which it terminates, 5.6.1) and a
  carriage return before the final newline.  A block comment in macro
  text or in an actual argument is removed; a blank replaces it only
  where it separates two tokens (`a/**/b` gives `a b`).  Actual arguments and defaults are
  trimmed, as in the examples of 22.5.1 (`` `D( "msg1" , "msg2" ) ``
  expands to `initial $display("start", "msg1" , "msg2", "end");`, where
  the blank before the first comma comes from the macro text).  The
  visible effects are in ` `` ` and `` `" ``: with `` `define SP x `` (one
  trailing blank) and `` `define P(a) a``_s ``, `` `P(`SP) `` gives `x _s`.
- Input: a frame's text is a `String` with a byte position
  (`String.Pos.Raw`), so there is no per-character copy of the input.
  `ppOpenFile` reads a file in chunks of 64 KiB (split at UTF-8 character
  boundaries): a file of one chunk is read whole; for a larger one, a first
  pass checks that the file is valid UTF-8 (otherwise it counts as
  unreadable, as with `IO.FS.readFile`, so the next include candidate is
  tried) and looks for U+FFFF, and then the frame reads the file chunk by
  chunk as it is processed (`PP.refill`: the unconsumed rest of the chunk
  followed by the next chunk; the lookahead is at most a few characters).
  Memory is bounded by the chunks of the open include files.  Macro bodies
  are strings; `PP.subst` works on byte positions.
- Output: at the top level the output is collected in `State.out` and
  passed to `Ctx.write` in chunks of 64 KiB (`PP.flush`), so memory does not
  grow with the output when it is streamed; isolated expansions
  (`PP.expandText`, `` `" `` strings, macro arguments) capture their output
  in their own buffer.  All buffers grow with amortized O(1)
  `String.push`/`++` on uniquely referenced strings.  Runs of characters
  without special meaning are copied (`PP.copyRun`) or skipped
  (`PP.skipRun`) at once.  Run time is linear in the input: about 0.4 s
  for 13.5 MB of plain text (20 MB max RSS with `svtype -E`), 3.2 s for
  108 MB (22 MB streamed; 165 MB when collected in a string).
- Line mapping: at the start of each output line, the output line is
  compared with the current source position.  A small forward gap (up to
  8 lines) is filled with blank lines; otherwise
  `` `line N "file" level `` is emitted, with level 1 after entering an
  include file and 2 after leaving one.  The first output line always
  carries a `` `line ``.  Skipped conditional blocks and directives therefore
  keep line numbers exact.  When a macro expansion that contains newlines
  ends within a source line, the rest of the line starts a new output line
  with a `` `line ``, so its tokens keep their line number; an expansion
  that starts an output line while the output is ahead of the source gets
  a `` `line `` for its usage line.

## Limitations / choices

- Comments are removed.  Outside macro text and arguments, block comments
  become blanks, so newlines and the columns of the tokens after them are
  kept.  Line comments are dropped.  The `/*` of a block comment is not
  part of its `*/`, so `/*/` does not close the comment (5.4).
- When `svtype` and `svsim` read the output (not with `-E`), the
  preprocessor also marks where a macro expansion starts and ends in a
  source line (U+FFFE marks, `PPConfig.columnMarks`).  The lexer reports
  every token of the expansion at the column of the macro usage, and
  the tokens after it at their source columns, so error positions after
  a macro usage on the same line, and inside macro arguments (which are
  reported at the macro usage), point into the source line.
- The white space between the macro name and the macro text is dropped,
  including backslash-newlines (`` `define M(a) \ `` followed by the text
  on the next line gives an expansion without a leading newline; EBMC
  keeps the newline).
- Tokens inside an expansion are reported at the usage line, or at the
  following lines when the expansion has newlines.  (EBMC emits no
  `` `line `` after a multi-line expansion, so its positions for the rest of
  the source line differ.)
- An argument is expanded on its own when it is substituted, not as part
  of the rescanned macro text.  The result is the same as rescanning,
  except for pasting (` `` `) a macro-usage argument onto other text:
  with `` `define P(a) a``_x ``, `` `P(`A) `` pastes the expansion of
  `` `A `` (`foo_x`), not the name (`` `A_x ``), as EBMC does.  Likewise an
  argument cannot take its own macro arguments from the macro text
  (`` `define CALL(m) m(1) `` with `` `CALL(`F) `` is an error; use
  `` `m(1) `` with `` `CALL(F) ``).
- Closing brackets: 22.5.1 only says that commas and `)` inside matched
  pairs do not end an argument.  Here a closing bracket counts only if it
  matches the innermost open bracket; otherwise it is plain text.  So
  `` `M(a]) `` has the argument `a]`, and in `` `M([a), b]) `` the `)` is
  inside `[]` (one argument `[a), b]`).
- A backslash-newline inside a `` `" `` region is dropped together with the
  newline (the region becomes a string literal, 5.9); EBMC keeps both.
- The character U+FFFF is not allowed in source text (it marks finished
  string literals in expansions).  An include file that contains it is
  rejected when it is opened, before any of its text is processed.
- An unknown directive is treated as a macro usage, so it gives "macro
  `` `X `` is not defined".
- A formal argument name that appears right after a grave accent
  (`` `x ``) is substituted.  This allows macros like
  `` `define CALL(m) `m(1) ``.
- `` `include <file> `` only searches the include directories.
  `` `include "file" `` searches, in order: the directory of the including
  file, the include directories, then the current working directory.
- `` `define `` and `` `line `` text ends at the end of the frame it starts
  in.  A `` `define `` produced by a macro expansion cannot continue into
  the text after the macro usage.
- `` `pragma `` has no effect.  `` `resetall ``
  does not reset anything in the preprocessor; it is only passed on.
- If `__FILE__` or `` `line `` file names contain `"`, they are not escaped.

## Termination

All functions are total (no `partial def`), so that they can be reasoned
about in Lean.

- Loops over a string that is in memory (the scan of ordinary
  characters, `scanRun`, and the copying of string literals, escaped
  identifiers, verbatim regions and words in macro text, `subst`) are
  well founded on the remaining bytes.  The `ifdef` expression parser
  (`IfdefExpr.lean`) is well founded on the remaining tokens.
- The other loops read the input through `peekL`/`peek`, which may read
  the next chunk of a file (`Source.more`), so the input is a stream whose
  length is not known to the logic.  These loops, and the main loop with
  the functions it calls recursively (`run`, `directive`, `expandMacro`,
  `expandText`, `subst`, ...), take a fuel argument: each loop runs for at
  most `PP.ppFuel` = 2^62 steps, and each chain of nested calls is at most
  that deep.  No real input comes near this (at 10^9 steps per second it
  would take more than a century).  When the fuel is exhausted, the
  preprocessor stops with `FILE:LINE:COL: preprocessor error: internal
  step limit (4611686018427387904) exceeded`; it never returns a
  truncated result.
- `ppChunkReader` reads again when a read ends inside a UTF-8 character;
  at most 3 bytes are carried over, so 4 reads always complete one (its
  fuel is 8).  The first pass of `ppOpenFile` over the chunks of a file is
  bounded by `PP.ppFuel` chunks.
- The existing limits are unchanged: macro expansion nesting depth 10000
  ("macro expansion nested too deeply") and include depth
  `maxIncludeDepth` (default 64).

## Tests

`preprocessor/tests/run.sh` (after `lake build`) runs all preprocessor
tests; see `tests/README.md`.
