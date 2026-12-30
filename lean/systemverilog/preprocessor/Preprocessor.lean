/-
  SystemVerilog preprocessor: compiler directives of IEEE 1800-2023
  Clause 22 (text macros, conditional compilation, file inclusion).

  The output is plain text for `lexer.Lexer`: macros are expanded,
  conditionals resolved and includes inlined; comments are removed
  (block comments are replaced by a space plus the newlines they
  contained); `` `line `` directives (22.12) are emitted so that token
  positions refer to the original files.  See `preprocessor/README.md`.
-/
import lexer.Token
import preprocessor.IfdefExpr
import Std.Data.HashMap

namespace SV

/-- Preprocessor configuration (command-line options). -/
structure PPConfig where
  /-- Directories searched by `` `include `` (22.4), after the directory
  of the including file. -/
  includeDirs : List String := []
  /-- Predefined macros, as with `-D NAME=TEXT`.  `NAME` may carry a
  formal argument list, e.g. `("MAX(a,b)", "((a)>(b)?(a):(b))")`. -/
  defines : List (String × String) := []
  /-- Maximum nesting depth of include files (22.4 requires >= 15). -/
  maxIncludeDepth : Nat := 64
  /-- The standard; directives and macro operators that a later standard
  introduced are rejected.  `` `begin_keywords `` changes it for a region
  (22.14). -/
  standard : Standard := .sv2023
  /-- Mark the columns of macro expansions for the lexer (`colMark`): the
  tokens of an expansion get the column of the macro usage, and the text
  after it its own column.  Off for `-E`. -/
  columnMarks : Bool := false
  deriving Inhabited

/-- An input file, as returned by the file opener of `preprocessWith`.
A file can be given whole (`text`) or read in chunks (`more`), so that
large files are not held in memory. -/
structure Source where
  /-- The text, or its first chunk. -/
  text : String
  /-- Returns the next chunk of the text, "" at the end; `none` if `text`
  is the whole text.  Chunks are arbitrary (a construct may span them). -/
  more : Option (IO String) := none
  /-- The text contains the character U+FFFF, which is not allowed in
  source text (it is `PP.verbMark`); the preprocessor rejects the file. -/
  hasFFFF : Bool := false

/-- A source given as a string. -/
def Source.ofString (s : String) : Source :=
  { text := s, hasFFFF := s.any (· == '\uFFFF') }

namespace PP

/-- A text macro (22.5.1).  `formals = none` means that the macro was
defined without a parenthesized formal argument list. -/
structure Macro where
  formals : Option (Array (String × Option String))
  body : String
  /-- No formals and no `` `" ``, `` `\`" `` or ` `` `: the expansion is
  `body` itself. -/
  plain : Bool := formals.isNone && !(body.splitOn "`\"").length > 1 &&
    !(body.splitOn "``").length > 1 && !(body.splitOn "`\\`\"").length > 1
  deriving Inhabited

/-- An input frame: a source file or the text of a macro expansion.
For macro frames, `file`/`line`/`col` are the position of the macro
usage and do not advance.  `text` is the text (for a file read in chunks,
the part read so far that has not been consumed yet) and `pos` the byte
position of the next character in it. -/
structure Frame where
  text : String
  pos : String.Pos.Raw := 0
  /-- Reads the next chunk of a file ("" at the end); `none` when the
  whole text is in `text`. -/
  more : Option (IO String) := none
  /-- Path by which the file was opened (for include search). -/
  path : String := ""
  /-- Name reported in positions and by `` `__FILE__ `` (22.13). -/
  file : String
  line : Nat
  col : Nat
  isFile : Bool
  /-- Name of the expanded macro ("" for files and macro arguments);
  used by the recursion guard (22.5.1). -/
  macroName : String := ""
  deriving Inhabited

/-- One level of conditional compilation (22.6). -/
structure Cond where
  /-- The current block of text is processed. -/
  active : Bool
  /-- The enclosing text is processed. -/
  parentActive : Bool
  /-- A branch has been selected already. -/
  taken : Bool
  sawElse : Bool := false
  pos : Pos

structure State where
  cur : Frame
  saved : Array Frame := #[]
  /-- Frames with index `< floor` in `saved` are invisible (used while
  expanding a macro argument in isolation). -/
  floor : Nat := 0
  out : String := ""
  /-- Nesting depth of isolated expansions; `` `line `` sync only at 0. -/
  nest : Nat := 0
  outFile : String := ""
  outLine : Nat := 0
  atLineStart : Bool := true
  /-- Level for the next emitted `` `line `` (1 = entered include,
  2 = returned from include). -/
  pendingLevel : Nat := 0
  macros : Std.HashMap String Macro := {}
  /-- the predefined macros (`predefinedMacros`), which `` `undefineall ``
  keeps -/
  predef : Std.HashMap String Macro := {}
  conds : Array Cond := #[]
  emitting : Bool := true
  /-- The standard in effect and those of enclosing `` `begin_keywords ``
  regions (22.14). -/
  std : Standard := .sv2023
  stds : List Standard := []
  /-- A macro expansion with newlines ended in the middle of a source
  line: before the next character of that line, start a new output line
  (with a `` `line ``), so that the rest of the line keeps its position. -/
  resync : Bool := false
  /-- A macro expansion was pushed and nothing has been emitted since: if
  it starts an output line, that line is synced with the usage line. -/
  fresh : Bool := false
  /-- Emit column marks (`PPConfig.columnMarks`). -/
  marks : Bool := false
  /-- A column mark to emit before the next output character. -/
  pendingMark : String := ""

structure Ctx where
  includeDirs : List String
  maxIncludeDepth : Nat
  openFile : String → IO (Option Source)
  /-- Receives the output, in chunks. -/
  write : String → IO Unit

abbrev M := ReaderT Ctx (StateT State (ExceptT String IO))

instance : Inhabited (M α) := ⟨throw "unreachable"⟩

/-- Directive names; these shall not be used as macro names (22.5.1). -/
def directiveNames : List String :=
  ["define", "undef", "undefineall", "ifdef", "ifndef", "elsif", "else",
   "endif", "include", "line", "__FILE__", "__LINE__", "resetall",
   "timescale", "default_nettype", "celldefine", "endcelldefine", "pragma",
   "begin_keywords", "end_keywords", "unconnected_drive",
   "nounconnected_drive"]

/-- The values of `` `default_nettype `` (22.8, Syntax 22-7). -/
def defaultNettypeValues : List String :=
  ["wire", "tri", "tri0", "tri1", "wand", "triand", "wor", "trior", "trireg", "uwire", "none"]

/-- Directives passed through to the lexer unchanged. -/
def passThroughNames : List String :=
  ["timescale", "default_nettype", "resetall", "celldefine", "endcelldefine"]

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$'
def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0c'
def isBlank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\x0c'

def trim (s : String) : String := s.trimAscii.toString

/-- Does the last word of `t` start with a backslash (an escaped
identifier, 5.6.1)? -/
def lastWordIsEsc (t : String) : Bool :=
  let pre := (t.dropEndWhile (fun c => !isWs c)).toString
  (t.drop pre.length).toString.startsWith "\\"

/-- Append the replacement of a removed comment: nothing, or a blank if it
is needed to separate tokens (the comment is not part of the text,
22.5.1, but it does separate tokens, 5.4). -/
def commentSep (acc : String) (next : Option Char) : String :=
  if acc.isEmpty || isWs acc.back then acc else
  match next with
  | some c => if isWs c then acc else acc.push ' '
  | none => acc

/-- Delimits a verbatim region in the text of a macro expansion: the
string literal made by `` `" ... `" `` or `` `""" ... `""" ``.  Such a
region is finished text (22.5.1) and is copied without looking for macro
usages when the text is scanned again.  The character U+FFFF cannot occur
in source text (`preprocessWith` rejects it). -/
@[inline] def verbMark : Char := '\uFFFF'

/-- A column mark for the lexer (22.12 tracks lines only): U+FFFE,
`f` (the following tokens are at column `c`, the column of a macro
usage) or `u` (the next character is at column `c` again), the decimal
column, and U+FFFE.  The lexer does not count the mark as characters. -/
def colMark (freeze : Bool) (c : Nat) : String :=
  "\uFFFE" ++ (if freeze then "f" else "u") ++ toString c ++ "\uFFFE"

def stripMarks (s : String) : String :=
  if s.any (· == verbMark) then s.foldl (fun a c => if c == verbMark then a else a.push c) ""
  else s

/-! ## Low-level reading -/

def curPos : M Pos := do
  let f := (← get).cur
  return ⟨f.file, f.line, f.col⟩

def errorAt (p : Pos) (msg : String) : M α :=
  throw s!"{p}: preprocessor error: {msg}"

def error (msg : String) : M α := do errorAt (← curPos) msg

/-- The fuel of the loops of the preprocessor: each loop (and each chain
of nested calls in the main loop) runs for at most this many steps.  The
input is read as a stream (`Source.more`), so its size is not known in
advance; no real input comes near this bound (2^62 steps).  See
`preprocessor/README.md`.  Not inlined: the literal would be converted
from its decimal digits at every use. -/
@[noinline] def ppFuel : Nat := 4611686018427387904

/-- The error when a loop has run out of fuel (`ppFuel`). -/
def outOfFuel : M α := error s!"internal step limit ({ppFuel}) exceeded"

/-- Reject `what` unless the standard in effect is `s` or later. -/
def requireStd (p : Pos) (s : Standard) (what : String) : M Unit := do
  unless s ≤ (← get).std do
    errorAt p s!"{what} requires {s} or later (the standard is {(← get).std})"

/-- Is the byte position `p` before the end of `s`? -/
@[inline] def inText (s : String) (p : String.Pos.Raw) : Bool :=
  !String.Pos.Raw.atEnd s p

/-- The character at byte position `p` of `s`. -/
@[inline] def charAt0? (s : String) (p : String.Pos.Raw) : Option Char :=
  if h : String.Pos.Raw.atEnd s p then none else some (String.Pos.Raw.get' s p h)

/-- The character `k` characters after byte position `p` of `s`. -/
def charAt? (s : String) (p : String.Pos.Raw) : Nat → Option Char
  | 0 => charAt0? s p
  | k + 1 =>
    if h : String.Pos.Raw.atEnd s p then none
    else charAt? s (String.Pos.Raw.next' s p h) k

/-- Read the next chunk of the current frame (a file read in chunks):
the unconsumed rest of `text` followed by the chunk.  Returns false at
the end of the file. -/
def refill : M Bool := do
  let st ← get
  let f := st.cur
  let some nx := f.more | return false
  let chunk? ← liftM (m := IO) (try some <$> nx catch _ => pure none)
  let some chunk := chunk? | errorAt ⟨f.file, f.line, f.col⟩ s!"cannot read file '{f.path}'"
  if chunk.isEmpty then
    set { st with cur := { f with more := none } }
    return false
  let rest := String.Pos.Raw.extract f.text f.pos f.text.rawEndPos
  let text := if rest.isEmpty then chunk else rest ++ chunk
  set { st with cur := { f with text, pos := 0 } }
  return true

/-- `peekL` beyond the text read so far. -/
def peekMore (k : Nat) (fuel : Nat := ppFuel) : M (Option Char) :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  if ← refill then
    let f := (← get).cur
    match charAt? f.text f.pos k with
    | some c => return some c
    | none => peekMore k fuel
  else return none

/-- Look ahead `k` characters in the current frame. -/
@[inline] def peekL (k : Nat := 0) : M (Option Char) := do
  let f := (← get).cur
  let c? := if k == 0 then charAt0? f.text f.pos else charAt? f.text f.pos k
  match c? with
  | some c => return some c
  | none => if f.more.isSome then peekMore k else return none

/-- Advance by one character in the current frame (after a `peekL`). -/
def adv : M Unit := modify fun st =>
  let f := st.cur
  if h : String.Pos.Raw.atEnd f.text f.pos then st else
    let c := String.Pos.Raw.get' f.text f.pos h
    let pos := String.Pos.Raw.next' f.text f.pos h
    if f.isFile then
      if c == '\n' then { st with cur := { f with pos, line := f.line + 1, col := 1 } }
      else { st with cur := { f with pos, col := f.col + 1 } }
    else { st with cur := { f with pos } }

def advN : Nat → M Unit
  | 0 => pure ()
  | n + 1 => do adv; advN n

/-- Does the current frame continue with `s`? -/
def lookingAt (s : String) (fuel : Nat := ppFuel) : M Bool :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  let f := (← get).cur
  let n := s.utf8ByteSize
  if String.Pos.Raw.substrEq f.text f.pos s 0 n then return true
  -- `s` may continue in the next chunk
  if f.more.isSome && f.pos.byteIdx + n > f.text.utf8ByteSize &&
      String.Pos.Raw.substrEq f.text f.pos s 0 (f.text.utf8ByteSize - f.pos.byteIdx) then
    if ← refill then lookingAt s fuel else return false
  else return false

/-! ## Output -/

/-- Size of the output chunks passed to `Ctx.write`. -/
def flushSize : Nat := 65536

/-- At the top level, pass the output collected so far to `Ctx.write`
once it is `flushSize` bytes or more (`force`: if it is not empty). -/
def flush (force : Bool := false) : M Unit := do
  let st ← get
  if st.nest == 0 && (st.out.utf8ByteSize >= flushSize || (force && !st.out.isEmpty)) then
    let o := st.out
    set { st with out := "" }
    liftM (m := IO) ((← read).write o)

def emitRaw (c : Char) : M Unit := modify fun st =>
  { st with out := st.out.push c, atLineStart := c == '\n',
            outLine := if c == '\n' then st.outLine + 1 else st.outLine }

def emitStrRaw (s : String) : M Unit := modify fun st =>
  let nl := s.foldl (fun n c => if c == '\n' then n + 1 else n) 0
  if s.isEmpty then st else
  { st with out := st.out ++ s, outLine := st.outLine + nl,
            atLineStart := s.back == '\n' }

/-- Keep output lines in sync with the source (22.12): at the start of
an output line, if the current source position differs from the output
position, emit blank lines (small forward gaps) or a `` `line ``. -/
def syncLines : M Unit := do
  let st ← get
  -- fast path: in the middle of an output line
  if st.nest != 0 || !(st.atLineStart || st.resync || st.fresh) then return
  let fresh := st.fresh
  let st ← if st.resync || fresh then do
      set { st with resync := false, fresh := false }
      if st.resync && !st.atLineStart then emitRaw '\n'
      get
    else pure st
  if !st.atLineStart then return
  let f := st.cur
  let l := f.line
  if f.file == st.outFile then
    if f.isFile && l == st.outLine then return
    -- the later lines of a multi-line expansion continue its output lines
    if !f.isFile && (l == st.outLine || (l < st.outLine && !fresh)) then return
    if l > st.outLine && l - st.outLine <= 8 then
      for _ in [0:l - st.outLine] do emitRaw '\n'
      return
  emitStrRaw s!"`line {l} \"{f.file}\" {st.pendingLevel}\n"
  modify fun st => { st with outFile := f.file, outLine := l, pendingLevel := 0 }

/-- `syncLines`, then the pending column mark. -/
def sync : M Unit := do
  syncLines
  let st ← get
  if st.pendingMark.isEmpty || st.nest != 0 then return
  set { st with out := st.out ++ st.pendingMark, pendingMark := "" }

def emit (c : Char) : M Unit := do
  if c == '\n' then
    let st ← get
    if st.nest == 0 then
      -- a newline ends the output line anyway; the next line is synced
      if st.resync then set { st with resync := false }
      -- an empty line while the output is ahead of the source: the next
      -- line needs a `line anyway
      if st.atLineStart && st.cur.line < st.outLine && st.cur.isFile &&
          st.cur.file == st.outFile then
        emitRaw c; return
  sync; emitRaw c

def emitStr (s : String) : M Unit := do
  if s.isEmpty then return
  sync; emitStrRaw s

/-- Characters that `stepEmit` and `stepSkip` treat specially (or, for
`\n`, `emit` and `adv`). -/
@[inline] def isSpecial (c : Char) : Bool :=
  c == '"' || c == '/' || c == '\\' || c == '`' || c == '\n' || c == verbMark

/-- The end of the run of non-special characters at `p` in `s`, and the
number of characters in it (from `n`). -/
def scanRun (s : String) (p : String.Pos.Raw) (n : Nat) :
    String.Pos.Raw × Nat :=
  if h : String.Pos.Raw.atEnd s p then (p, n) else
  if isSpecial (String.Pos.Raw.get' s p h) then (p, n)
  else scanRun s (String.Pos.Raw.next' s p h) (n + 1)
termination_by s.utf8ByteSize - p.byteIdx
decreasing_by
  have := Char.utf8Size_pos (String.Pos.Raw.get s p)
  simp [String.Pos.Raw.atEnd] at h
  simp only [String.Pos.Raw.next', String.Pos.Raw.byteIdx_add_char]
  omega

/-- Fast path of the main loop in processed text, after an ordinary
character has been emitted: copy the ordinary characters that follow it
in the current frame to the output.  This is the same as `emit c; adv`
for each of them, since the output is in the middle of a line (`sync`
has nothing to do). -/
def copyRun : M Unit := modify fun st =>
  if st.nest == 0 && (st.atLineStart || st.resync || st.fresh || !st.pendingMark.isEmpty) then st else
  let f := st.cur
  let (q, n) := scanRun f.text f.pos 0
  if n == 0 then st else
  { st with out := st.out ++ String.Pos.Raw.extract f.text f.pos q,
            cur := { f with pos := q, col := if f.isFile then f.col + n else f.col } }

/-- Fast path of the main loop in skipped text: skip the characters that
`stepSkip` would only `adv` over (up to a newline). -/
def skipRun : M Unit := modify fun st =>
  let f := st.cur
  let (q, n) := scanRun f.text f.pos 0
  if n == 0 then st else
  { st with cur := { f with pos := q, col := if f.isFile then f.col + n else f.col } }

def ensureLineStart : M Unit := do
  unless (← get).atLineStart do emitRaw '\n'

/-- Pop exhausted frames (above the floor). -/
def normalize (fuel : Nat := ppFuel) : M Unit :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  let st ← get
  if inText st.cur.text st.cur.pos then return
  if st.cur.more.isSome then
    if ← refill then return
  let st ← get
  if st.saved.size > st.floor then
    let wasFile := st.cur.isFile
    let next := st.saved.back!
    set { st with cur := next, saved := st.saved.pop }
    -- back in the source text after a macro expansion: its own columns
    if st.marks && !wasFile && next.isFile && st.nest == 0 then
      modify fun st => { st with pendingMark := colMark false next.col }
    if wasFile then
      -- leaving an include file (22.4, 22.12 level 2)
      ensureLineStart
      modify fun st => { st with pendingLevel := 2 }
    else if next.isFile && st.nest == 0 && !st.atLineStart &&
        (st.outFile != next.file || st.outLine != next.line) then
      -- a macro expansion with newlines ended within a source line
      modify fun st => { st with resync := true }
    normalize fuel

/-- Look ahead, crossing into enclosing frames when the current one is
exhausted. -/
def peek : M (Option Char) := do normalize; peekL

/-! ## Lexical helpers (local to the current frame) -/

def readIdent (acc : String := "") (fuel : Nat := ppFuel) : M String :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  match ← peekL with
  | some c =>
    if (acc.isEmpty && isIdStart c) || (!acc.isEmpty && isIdChar c) then
      adv; readIdent (acc.push c) fuel
    else return acc
  | none => return acc

/-- Read an escaped identifier (5.6.1) including the backslash, up to
(not including) the terminating white space. -/
def readEscId (acc : String := "") (fuel : Nat := ppFuel) : M String :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  match ← peekL with
  | some c =>
    if isWs c || c == verbMark then return acc else adv; readEscId (acc.push c) fuel
  | none => return acc

/-- Read a simple or escaped macro name; escaped names are returned
without the backslash (`\foo` and `foo` are the same identifier). -/
def readMacroName : M String := do
  if (← peekL) == some '\\' then
    adv; readEscId
  else readIdent

def skipBlanks (fuel : Nat := ppFuel) : M Unit :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  match ← peekL with
  | some c => if isBlank c then adv; skipBlanks fuel
  | none => pure ()

/-- The error for a newline in a string literal in macro text (22.5.1). -/
def splitStringMsg : String :=
  "macro text shall not be split across string literals"

/-- Read a string literal (5.9) starting at `"` or `"""`, returning its
text.  If `omitCont`, a backslash-newline is dropped (22.5.1);
`strict` makes an unterminated literal an error; `newlineMsg` is the error
message for a newline in the literal. -/
def readStringLit (omitCont strict : Bool)
    (newlineMsg : String := "newline in string literal") : M String := do
  let triple ← lookingAt "\"\"\""
  let p ← curPos
  if triple then advN 3 else adv
  let rec go (acc : String) (fuel : Nat := ppFuel) : M String :=
    match fuel with
    | 0 => outOfFuel
    | fuel + 1 => do
    match ← peekL with
    | none =>
      if strict then errorAt p "unterminated string literal" else return acc
    | some '\\' =>
      match ← peekL 1, ← peekL 2 with
      | some '\n', _ =>
        advN 2; go (if omitCont then acc else acc ++ "\\\n") fuel
      | some '\r', some '\n' =>
        advN 3; go (if omitCont then acc else acc ++ "\\\r\n") fuel
      | some d, _ => advN 2; go ((acc.push '\\').push d) fuel
      | none, _ => adv; go (acc.push '\\') fuel
    | some '"' =>
      if triple then
        if ← lookingAt "\"\"\"" then advN 3; return acc ++ "\"\"\""
        else adv; go (acc.push '"') fuel
      else adv; return acc.push '"'
    | some '\n' =>
      if triple then adv; go (acc.push '\n') fuel
      else if strict then errorAt p newlineMsg
      else return acc
    | some c => adv; go (acc.push c) fuel
  go (if triple then "\"\"\"" else "\"")

/-- Skip a `//` comment up to (not including) the newline.  Returns true
if the comment ends with a backslash (macro text continues, 22.5.1). -/
def skipLineComment : M Bool := do
  let rec go (last : Char) (fuel : Nat := ppFuel) : M Bool :=
    match fuel with
    | 0 => outOfFuel
    | fuel + 1 => do
    match ← peekL with
    | none => return false
    | some '\n' => return last == '\\'
    | some c => adv; go (if c == '\r' then last else c) fuel
  advN 2; go ' '

/-- Skip a block comment; returns the number of newlines in it. -/
def skipBlockComment : M Nat := do
  let p ← curPos
  let rec go (n : Nat) (fuel : Nat := ppFuel) : M Nat :=
    match fuel with
    | 0 => outOfFuel
    | fuel + 1 => do
    match ← peekL, ← peekL 1 with
    | some '*', some '/' => advN 2; return n
    | some c, _ => adv; go (if c == '\n' then n + 1 else n) fuel
    | none, _ => errorAt p "unterminated block comment"
  advN 2; go 0

/-- Rest of the current line in the current frame (newline not consumed). -/
def readRestOfLine (acc : String := "") (fuel : Nat := ppFuel) : M String :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  match ← peekL with
  | none | some '\n' => return acc
  | some c => adv; readRestOfLine (acc.push c) fuel

/-- At a `verbMark`: read the verbatim region, including both marks. -/
def readVerbatim : M String := do
  adv
  let rec go (acc : String) (fuel : Nat := ppFuel) : M String :=
    match fuel with
    | 0 => outOfFuel
    | fuel + 1 => do
    match ← peekL with
    | none => return acc
    | some c => adv; if c == verbMark then return acc.push c else go (acc.push c) fuel
  go (String.singleton verbMark)

/-- The nesting of brackets in actual arguments and defaults (22.5.1):
`stk` holds the expected closing brackets, innermost first.  A closing
bracket closes the innermost open bracket of its kind; open brackets of
other kinds inside that one are unmatched and no longer count.  A
closing bracket without an open one of its kind is plain text and does
not change the nesting (a `)` without an open `(` ends the argument
list instead, see `closesList`). -/
def nestStep (stk : List Char) (c : Char) : List Char :=
  if c == '(' then ')' :: stk
  else if c == '[' then ']' :: stk
  else if c == '{' then '}' :: stk
  else if (c == ')' || c == ']' || c == '}') && stk.contains c then
    (stk.dropWhile (· != c)).drop 1
  else stk

/-- Does `)` end the argument list (or a default) at nesting `stk`? -/
def closesList (stk : List Char) : Bool := !stk.contains ')'

/-! ## `define (22.5.1) -/

/-- Read balanced text (default text of a formal) up to `,` or `)` at
nesting depth 0. -/
def readDefaultText (acc : String) (stk : List Char) (fuel : Nat := ppFuel) : M String :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  match ← peekL with
  | none | some '\n' => error "unterminated formal argument list"
  | some '"' => let s ← readStringLit true true splitStringMsg; readDefaultText (acc ++ s) stk fuel
  | some '\\' =>
    if (← peekL 1) == some '\n' then advN 2; readDefaultText (acc.push '\n') stk fuel
    else let s ← readEscId; readDefaultText (acc ++ s) stk fuel
  | some c =>
    if c == verbMark then
      let s ← readVerbatim; readDefaultText (acc ++ s) stk fuel
    else if (stk.isEmpty && c == ',') || (c == ')' && closesList stk) then return acc
    else adv; readDefaultText (acc.push c) (nestStep stk c) fuel

/-- Skip blanks and backslash-newlines inside a `define header. -/
def skipDefWs (fuel : Nat := ppFuel) : M Unit :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  match ← peekL with
  | some c =>
    if isBlank c then adv; skipDefWs fuel
    else if c == '\\' && (← peekL 1) == some '\n' then advN 2; skipDefWs fuel
  | none => pure ()

/-- Formal argument list, after the `(`. -/
def readFormals (acc : Array (String × Option String)) (fuel : Nat := ppFuel) :
    M (Array (String × Option String)) :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  skipDefWs
  if acc.isEmpty && (← peekL) == some ')' then adv; return acc
  let n ← readIdent
  if n.isEmpty then error "expected formal argument name in `define"
  skipDefWs
  let d ← if (← peekL) == some '=' then
      adv; pure (some (trim (← readDefaultText "" [])))
    else pure none
  skipDefWs
  let acc := acc.push (n, d)
  match ← peekL with
  | some ',' => adv; readFormals acc fuel
  | some ')' => adv; return acc
  | _ => error "expected ',' or ')' in formal argument list"

/-- Drop trailing blanks (not newlines), but keep one after an escaped
identifier. -/
def dropTrailingBlanks (s : String) : String :=
  let t := (s.dropEndWhile isBlank).toString
  if t.utf8ByteSize != s.utf8ByteSize && lastWordIsEsc t then t.push ' ' else t

/-- Macro text up to an unescaped newline (22.5.1): backslash-newline
becomes newline, comments are removed, string literals (including
triple-quoted, which may span lines) are copied.  `region` is the
`` `" `` or `` `""" `` region the text is in ("" if none).  Inside a
string literal or a `` `" `` region (which becomes a string literal), a
backslash-newline is removed altogether; inside a `` `""" `` region only
the backslash is (22.5.1).  Inside a region a backslash escapes the next
character (5.9.1).  Blanks before a `//` comment that ends the text are
dropped, as is a carriage return before the final newline. -/
def readMacroText (acc : String) (region : String := "") (fuel : Nat := ppFuel) :
    M String :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  match ← peekL with
  | none => return acc
  | some '\n' =>
    return if acc.back == '\r' then (acc.dropEnd 1).toString else acc
  | some '\\' =>
    match ← peekL 1, ← peekL 2 with
    | some '\n', _ =>
      advN 2; readMacroText (if region == "`\"" then acc else acc.push '\n') region fuel
    | some '\r', some '\n' =>
      advN 3; readMacroText (if region == "`\"" then acc else acc.push '\n') region fuel
    | some d, _ =>
      if !region.isEmpty then
        advN 2; readMacroText ((acc.push '\\').push d) region fuel
      else
        -- escaped identifier (5.6.1); a backslash-newline still continues
        -- the macro text
        let rec esc (acc : String) (fuel : Nat := ppFuel) : M String :=
          match fuel with
          | 0 => outOfFuel
          | fuel + 1 => do
          match ← peekL, ← peekL 1 with
          | some '\\', some '\n' => return acc
          | some '\\', some '\r' => return acc
          | some c, _ =>
            if isWs c || c == verbMark then return acc else adv; esc (acc.push c) fuel
          | none, _ => return acc
        adv
        let acc ← esc (acc.push '\\')
        readMacroText acc region fuel
    | none, _ => adv; readMacroText (acc.push '\\') region fuel
  | some '/' =>
    match ← peekL 1 with
    | some '/' =>
      if ← skipLineComment then adv; readMacroText (acc.push '\n') region fuel
      else return dropTrailingBlanks acc
    | some '*' =>
      let _ ← skipBlockComment; readMacroText (commentSep acc (← peekL)) region fuel
    | _ => adv; readMacroText (acc.push '/') region fuel
  | some '"' => let s ← readStringLit true true splitStringMsg; readMacroText (acc ++ s) region fuel
  | some '`' =>
    -- `" `""" `\`" are not string delimiters in macro text
    if ← lookingAt "`\"\"\"" then
      advN 4
      let region := if region.isEmpty then "`\"\"\"" else
        if region == "`\"\"\"" then "" else region
      readMacroText (acc ++ "`\"\"\"") region fuel
    else if ← lookingAt "`\"" then
      advN 2
      let region := if region.isEmpty then "`\"" else
        if region == "`\"" then "" else region
      readMacroText (acc ++ "`\"") region fuel
    else if ← lookingAt "`\\`\"" then advN 4; readMacroText (acc ++ "`\\`\"") region fuel
    else adv; readMacroText (acc.push '`') region fuel
  | some c =>
    if c == verbMark then let s ← readVerbatim; readMacroText (acc ++ s) region fuel
    else adv; readMacroText (acc.push c) region fuel

/-- Parse a `define after the directive name; returns name and macro. -/
def parseDefine : M (String × Macro) := do
  skipBlanks
  let p ← curPos
  let escaped := (← peekL) == some '\\'
  let name ← readMacroName
  if name.isEmpty then errorAt p "expected macro name after `define"
  if directiveNames.contains name then
    errorAt p s!"compiler directive `{name} cannot be redefined as a macro"
  -- formals: `(` immediately after a simple name, or after the single
  -- white space character terminating an escaped name
  let hasFormals ←
    if escaped then do
      match ← peekL, ← peekL 1 with
      | some c, some '(' => if isBlank c then advN 2; pure true else pure false
      | _, _ => pure false
    else if (← peekL) == some '(' then adv; pure true
    else pure false
  let formals ← if hasFormals then some <$> readFormals #[] else pure none
  -- the white space separating the name (or the formals) from the text
  -- is not part of it; trailing white space is (22.5.1)
  skipDefWs
  let body ← readMacroText ""
  return (name, { formals, body := (body.trimAsciiStart).toString })

/-! ## Expansion -/

def isActiveMacro (name : String) : M Bool := do
  let st ← get
  return st.cur.macroName == name || st.saved.any (·.macroName == name)

def pushFrame (f : Frame) : M Unit := modify fun st =>
  { st with saved := st.saved.push st.cur, cur := f }

def setEmitting : M Unit := modify fun st =>
  { st with emitting := (st.conds.back?.map (·.active)).getD true }

/-- Nearest enclosing file frame (for include search). -/
def curFilePath : M String := do
  let st ← get
  if st.cur.isFile then return st.cur.path
  match st.saved.reverse.find? (·.isFile) with
  | some f => return f.path
  | none => return ""

def fileDepth : M Nat := do
  let st ← get
  return (st.saved.filter (·.isFile)).size + (if st.cur.isFile then 1 else 0)

/-- `ifdef_condition` (22.6), evaluated. -/
def parseCond : M Bool := do
  skipBlanks
  let p ← curPos
  let defined (n : String) : M Bool := do return (← get).macros.contains n
  if (← peekL) == some '(' then
    requireStd p .sv2023 "a Boolean expression in `ifdef"
    let rec go (acc : String) (d : Nat) (fuel : Nat := ppFuel) : M String :=
      match fuel with
      | 0 => outOfFuel
      | fuel + 1 => do
      match ← peekL with
      | none | some '\n' => errorAt p "unterminated `ifdef expression"
      | some '(' => adv; go (acc.push '(') (d + 1) fuel
      | some ')' => adv; if d == 1 then return acc.push ')' else go (acc.push ')') (d - 1) fuel
      | some c => adv; go (acc.push c) d fuel
    let txt ← go "" 0
    match parseIfdefExpr txt with
    | .error e => errorAt p e
    | .ok e =>
      let ms := (← get).macros
      return e.eval ms.contains
  else
    let n ← readMacroName
    if n.isEmpty then errorAt p "expected macro name or '(' after conditional directive"
    defined n

/-- Conditional compilation directives (22.6). -/
def condDirective (name : String) (p : Pos) : M Unit := do
  match name with
  | "ifdef" | "ifndef" =>
    if (← get).emitting then
      let v ← parseCond
      let v := if name == "ifndef" then !v else v
      let c : Cond := { active := v, parentActive := true, taken := v, pos := p }
      modify fun st => { st with conds := st.conds.push c }
    else
      let c : Cond := { active := false, parentActive := false, taken := true, pos := p }
      modify fun st => { st with conds := st.conds.push c }
  | "elsif" =>
    let some top := (← get).conds.back? | errorAt p "`elsif without `ifdef"
    if top.sawElse then errorAt p "`elsif after `else"
    let top ←
      if top.parentActive && !top.taken then do
        let v ← parseCond
        pure { top with active := v, taken := v }
      else pure { top with active := false }
    modify fun st => { st with conds := st.conds.pop.push top }
  | "else" =>
    let some top := (← get).conds.back? | errorAt p "`else without `ifdef"
    if top.sawElse then errorAt p "duplicate `else"
    let top := { top with active := top.parentActive && !top.taken,
                          taken := true, sawElse := true }
    modify fun st => { st with conds := st.conds.pop.push top }
  | _ => -- endif
    if (← get).conds.isEmpty then errorAt p "`endif without `ifdef"
    modify fun st => { st with conds := st.conds.pop }
  setEmitting

def isCondName (n : String) : Bool :=
  n == "ifdef" || n == "ifndef" || n == "elsif" || n == "else" || n == "endif"

/-- Read the actual arguments of a macro usage, after `(` (22.5.1).
Commas and right parentheses inside matched (), [], {}, string literals
and escaped identifiers do not end an argument (see `nestStep` for
closing brackets without a matching open one).  Comments are
removed.  May cross frame boundaries. -/
def readActuals (p : Pos) (acc : Array String) (arg : String)
    (stk : List Char) (fuel : Nat := ppFuel) : M (Array String) :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  match ← peek with
  | none => errorAt p "unterminated macro argument list"
  | some '"' =>
    let s ← readStringLit false true; readActuals p acc (arg ++ s) stk fuel
  | some '\\' => let s ← readEscId; readActuals p acc (arg ++ s) stk fuel
  | some '/' =>
    match ← peekL 1 with
    | some '/' => let _ ← skipLineComment; readActuals p acc arg stk fuel
    | some '*' =>
      let _ ← skipBlockComment; readActuals p acc (commentSep arg (← peekL)) stk fuel
    | _ => adv; readActuals p acc (arg.push '/') stk fuel
  | some c =>
    if c == verbMark then
      let s ← readVerbatim; readActuals p acc (arg ++ s) stk fuel
    else
      adv
      if c == ')' && closesList stk then return acc.push arg
      else if stk.isEmpty && c == ',' then readActuals p (acc.push arg) "" stk fuel
      else readActuals p acc (arg.push c) (nestStep stk c) fuel

/-- An actual argument (or default) of a macro usage: its text, or its
macro expansion once it has been substituted (22.5.1). -/
inductive Arg where
  | text (s : String)
  | expanded (s : String)

/-- The arguments `time_unit / time_precision` of `timescale (22.7):
each is 1, 10 or 100 and a unit s, ms, us, ns, ps or fs, and the
precision is at least as precise as the unit. -/
def checkTimescale (p : Pos) (args : String) : M Unit := do
  let units := ["s", "ms", "us", "ns", "ps", "fs"]
  -- the power of ten of a time value, in fs
  let value (s : String) : Option Nat := do
    let s := String.ofList (s.toList.filter (· != ' '))
    let digits := String.ofList (s.toList.takeWhile Char.isDigit)
    let unit := (s.drop digits.length).toString
    let k ← ["1", "10", "100"].idxOf? digits
    let u ← units.idxOf? unit
    return (5 - u) * 3 + k
  match args.splitOn "/" with
  | [u, pr] =>
    match value u, value pr with
    | some a, some b =>
      if b > a then
        errorAt p "`timescale: the time precision cannot be longer than the time unit (22.7)"
    | _, _ =>
      errorAt p "`timescale: expected 1, 10 or 100 and a unit s, ms, us, ns, ps or fs (22.7)"
  | _ => errorAt p "`timescale: expected time_unit / time_precision (22.7)"

/-- The rest of a block comment in processed text, after the `/*`
(started at `p`): replaced by blanks, keeping newlines and columns. -/
def emitBlockComment (p : Pos) (fuel : Nat := ppFuel) : M Unit :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  match ← peekL, ← peekL 1 with
  | some '*', some '/' => advN 2; emitStrRaw "  "
  | some c, _ => adv; emitRaw (if c == '\n' then '\n' else ' '); emitBlockComment p fuel
  | none, _ => errorAt p "unterminated block comment"

/-- Open the first of the candidate files `cs` that can be opened. -/
def tryOpenAll (openFile : String → IO (Option Source)) :
    List String → M (Option (String × Source))
  | [] => pure none
  | c :: cs => do
    match ← liftM (m := IO) (openFile c) with
    | some s => pure (some (c, s))
    | none => tryOpenAll openFile cs

/-- Skip white space, crossing frame boundaries. -/
def skipWsFrames (fuel : Nat := ppFuel) : M Unit :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  match ← peek with
  | some c => if isWs c then adv; skipWsFrames fuel
  | none => pure ()

theorem inText_lt {s : String} {p : String.Pos.Raw} (h : inText s p = true) :
    p.byteIdx < s.utf8ByteSize := by
  simp [inText, String.Pos.Raw.atEnd] at h; omega

/-- Copy a string literal in macro text, from `j` (after the opening
quote(s)) up to and including the closing quote(s). -/
def copyStrLit (b : String) (triple : Bool) (j : String.Pos.Raw) (acc : String) :
    String × String.Pos.Raw :=
  if _h : inText b j then
    let d := String.Pos.Raw.get b j
    if d == '\\' then
      match String.Pos.Raw.get? b ⟨j.byteIdx + 1⟩ with
      | some e => copyStrLit b triple ((⟨j.byteIdx + 1⟩ : String.Pos.Raw) + e) ((acc.push d).push e)
      | none => (acc.push d, ⟨j.byteIdx + 1⟩)
    else if d == '"' then
      if !triple then (acc.push d, ⟨j.byteIdx + 1⟩)
      else if String.Pos.Raw.substrEq b j "\"\"\"" 0 3 then
        (acc ++ "\"\"\"", ⟨j.byteIdx + 3⟩)
      else copyStrLit b triple ⟨j.byteIdx + 1⟩ (acc.push d)
    else copyStrLit b triple (j + d) (acc.push d)
  else (acc, j)
termination_by b.utf8ByteSize - j.byteIdx
decreasing_by
  all_goals
    have := inText_lt _h
    have := Char.utf8Size_pos (String.Pos.Raw.get b j)
    try simp only [String.Pos.Raw.byteIdx_add_char]
    try have := Char.utf8Size_pos e
    omega

/-- Copy the rest of an escaped identifier in macro text, from `j`. -/
def copyEscId (b : String) (j : String.Pos.Raw) (acc : String) : String × String.Pos.Raw :=
  if _h : inText b j then
    let d := String.Pos.Raw.get b j
    if isWs d || d == verbMark then (acc, j)
    else copyEscId b (j + d) (acc.push d)
  else (acc, j)
termination_by b.utf8ByteSize - j.byteIdx
decreasing_by
  have := inText_lt _h
  have := Char.utf8Size_pos (String.Pos.Raw.get b j)
  simp only [String.Pos.Raw.byteIdx_add_char]
  omega

/-- Copy the rest of a verbatim region in macro text, from `j`, up to and
including the closing `verbMark`. -/
def copyVerbatim (b : String) (j : String.Pos.Raw) (acc : String) :
    String × String.Pos.Raw :=
  if _h : inText b j then
    let d := String.Pos.Raw.get b j
    if d == verbMark then (acc.push verbMark, j + d)
    else copyVerbatim b (j + d) (acc.push d)
  else (acc, j)
termination_by b.utf8ByteSize - j.byteIdx
decreasing_by
  have := inText_lt _h
  have := Char.utf8Size_pos (String.Pos.Raw.get b j)
  simp only [String.Pos.Raw.byteIdx_add_char]
  omega

/-- The end of the word (identifier characters) at `j` in `b`. -/
def wordEnd (b : String) (j : String.Pos.Raw) : String.Pos.Raw :=
  if _h : inText b j then
    let d := String.Pos.Raw.get b j
    if isIdChar d then wordEnd b (j + d) else j
  else j
termination_by b.utf8ByteSize - j.byteIdx
decreasing_by
  have := inText_lt _h
  have := Char.utf8Size_pos (String.Pos.Raw.get b j)
  simp only [String.Pos.Raw.byteIdx_add_char]
  omega

/-- One step in an ignored block of text: only conditional directives
and `define (whose text hides directives) are recognized; comments and
strings are skipped (22.6). -/
def stepSkip (c : Char) : M Unit := do
  match c with
  | '"' => let _ ← readStringLit false false
  | '/' =>
    match ← peekL 1 with
    | some '/' => let _ ← skipLineComment
    | some '*' => let _ ← skipBlockComment
    | _ => adv
  | '\\' => let _ ← readEscId
  | '`' =>
    let p ← curPos
    adv
    let name ← readIdent
    if isCondName name then condDirective name p
    else if name == "define" then let _ ← parseDefine
  | _ =>
    if c == verbMark then let _ ← readVerbatim
    else
      adv
      skipRun

mutual

/-- Main loop: process the input until the frames above the floor are
exhausted. -/
def run (fuel : Nat := ppFuel) : M Unit :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  let st ← get
  if st.nest == 0 && st.out.utf8ByteSize >= flushSize then flush
  normalize
  let st ← get
  let f := st.cur
  if h : !String.Pos.Raw.atEnd f.text f.pos then
    let c := String.Pos.Raw.get' f.text f.pos (by simpa using h)
    if st.emitting then stepEmit c fuel else stepSkip c
    run fuel

/-- One step in a processed block of text. -/
def stepEmit (c : Char) (fuel : Nat := ppFuel) : M Unit :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  match c with
  | '"' =>
    sync
    let s ← readStringLit false false
    emitStrRaw s
  | '/' =>
    match ← peekL 1 with
    | some '/' => let _ ← skipLineComment
    | some '*' =>
      -- replaced by blanks, keeping newlines and columns
      sync
      let p ← curPos
      -- the opening `/*` is not part of the closing `*/` (5.4): `/*/`
      -- does not end the comment
      advN 2; emitStrRaw "  "
      emitBlockComment p
    | _ => emit c; adv
  | '\\' => sync; let s ← readEscId; emitStrRaw s
  | '`' => directive fuel
  | _ =>
    if c == verbMark then
      -- a finished string literal from `" or `""" (22.5.1): not scanned
      let s ← readVerbatim
      if (← get).nest == 0 then sync; emitStrRaw (stripMarks s)
      else emitStrRaw s
    else
      emit c; adv
      if c != '\n' then copyRun

/-- A directive or macro usage, at the grave accent. -/
def directive (fuel : Nat := ppFuel) : M Unit :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  let p ← curPos
  adv
  let c? ← peekL
  if c? == some '"' || (← lookingAt "\\`\"") then
    errorAt p "`\" and `\\`\" are only allowed in macro text"
  let name ← match c? with
    | some '\\' => adv; readEscId
    | some c => if isIdStart c then readIdent else pure ""
    | none => pure ""
  if name.isEmpty then errorAt p "expected directive or macro name after `"
  if isCondName name then condDirective name p
  else match name with
  | "define" =>
    let (n, m) ← parseDefine
    modify fun st => { st with macros := st.macros.insert n m }
  | "undef" =>
    skipBlanks
    let n ← readMacroName
    if n.isEmpty then errorAt p "expected macro name after `undef"
    modify fun st => { st with macros := st.macros.erase n }
  | "undefineall" =>
    requireStd p .sv2009 "`undefineall"
    modify fun st => { st with macros := st.predef }
  | "include" => includeDirective p fuel
  | "line" => lineDirective p fuel
  | "__FILE__" => requireStd p .sv2009 "`__FILE__"; emitStr s!"\"{p.file}\""
  | "__LINE__" => requireStd p .sv2009 "`__LINE__"; emitStr (toString p.line)
  | "pragma" =>
    -- a pragma_name follows `pragma (22.11)
    skipBlanks
    if (← readIdent).isEmpty then errorAt p "`pragma: expected a pragma name (22.11)"
    let _ ← readRestOfLine
  | "begin_keywords" =>
    -- 22.14: changes the keywords (and here, the standard) up to the
    -- matching `end_keywords; passed on to the lexer
    skipBlanks
    unless (← peekL) == some '"' do
      errorAt p "`begin_keywords: expected a version specifier string"
    let lit ← readStringLit false true
    let spec := ((lit.drop 1).toString.dropEnd 1).toString
    let some std := Standard.ofSpec? spec
      | errorAt p s!"`begin_keywords: unknown version specifier \"{spec}\" (22.14)"
    modify fun st => { st with stds := st.std :: st.stds, std }
    ensureLineStart
    emitStr s!"`begin_keywords \"{spec}\""
    emitRaw '\n'
    if (← peekL) == some '\n' then adv
  | "end_keywords" =>
    match (← get).stds with
    | std :: rest => modify fun st => { st with stds := rest, std }
    | [] => errorAt p "`end_keywords without `begin_keywords (22.14)"
    ensureLineStart
    emitStr "`end_keywords"
    emitRaw '\n'
    if (← peekL) == some '\n' then adv
  | "nounconnected_drive" => pure ()
  | "unconnected_drive" =>
    skipBlanks
    let a ← readIdent
    unless a == "pull0" || a == "pull1" do
      errorAt p "`unconnected_drive: expected pull0 or pull1 (22.9)"
  | _ =>
    if passThroughNames.contains name then passThrough name p fuel
    else expandMacro name p fuel

/-- `timescale, `default_nettype, `resetall, `celldefine and
`endcelldefine are emitted on a line of their own (macros in the
arguments expanded) for the lexer, which skips them. -/
def passThrough (name : String) (p : Pos) (fuel : Nat := ppFuel) : M Unit :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  ensureLineStart
  emitStr s!"`{name}"
  if name == "timescale" || name == "default_nettype" then
    let rest ← readRestOfLine
    let rest ← expandText rest p fuel
    let rest := trim (stripMarks rest)
    if name == "timescale" then checkTimescale p rest
    if name == "default_nettype" && !defaultNettypeValues.contains rest then
      errorAt p s!"`default_nettype: expected wire, tri, tri0, tri1, wand, triand, wor, trior, trireg, uwire or none, not '{rest}' (22.8)"
    emitStrRaw (" " ++ rest)
  emitRaw '\n'
  if (← peekL) == some '\n' then adv

/-- `` `line number "filename" level `` (22.12): sets the file and line
of the following line. -/
def lineDirective (p : Pos) (fuel : Nat := ppFuel) : M Unit :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  let rest ← expandText (← readRestOfLine) p fuel
  let parts := (trim (stripMarks rest)).splitOn " " |>.filter (· != "")
  match parts with
  | [n, f, lvl] =>
    match n.toNat? with
    | some 0 => errorAt p "`line: the line number shall be a positive integer (22.12)"
    | some n =>
      unless lvl == "0" || lvl == "1" || lvl == "2" do
        errorAt p "`line: the level shall be 0, 1 or 2 (22.12)"
      if f.length < 2 || !f.startsWith "\"" || f.back != '"' then
        errorAt p "`line: expected a quoted file name"
      let f := (f.drop 1).toString.dropEnd 1 |>.toString
      modify fun st =>
        if st.cur.isFile then
          { st with cur := { st.cur with file := f, line := n - 1 } }
        else st
    | none => errorAt p "`line: expected a line number"
  | _ => errorAt p "`line: expected number \"filename\" level"

/-- `` `include "file" `` / `` `include <file> `` (22.4).  The rest of the
line is macro-expanded first, so `` `include `MACRO `` works. -/
def includeDirective (p : Pos) (fuel : Nat := ppFuel) : M Unit :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  let rest ← expandText (← readRestOfLine) p fuel
  let rest := trim (stripMarks rest)
  let (name, quoted, tail) ←
    if rest.startsWith "\"" then
      let s := (rest.drop 1).toString
      match s.splitOn "\"" with
      | n :: r => pure (n, true, "\"".intercalate r)
      | [] => errorAt p "`include: bad file name"
    else if rest.startsWith "<" then
      let s := (rest.drop 1).toString
      match s.splitOn ">" with
      | n :: r@(_ :: _) => pure (n, false, ">".intercalate r)
      | _ => errorAt p "`include: missing '>'"
    else errorAt p "`include: expected \"filename\" or <filename>"
  if name.isEmpty then errorAt p "`include: empty file name"
  unless (trim tail).isEmpty do
    errorAt p "`include: only white space or a comment may follow the file name"
  let ctx ← read
  if (← fileDepth) >= ctx.maxIncludeDepth then
    errorAt p s!"`include nested too deeply (limit {ctx.maxIncludeDepth})"
  let fp : System.FilePath := name
  let incs := ctx.includeDirs.map (fun d => (System.FilePath.mk d / name).toString)
  -- "file": directory of the including file, include dirs, then the
  -- current working directory; <file>: include dirs only
  let cands ← if fp.isAbsolute then pure [name]
    else if !quoted then pure incs
    else do
      let cur ← curFilePath
      let here := match (cur : System.FilePath).parent with
        | some d => if d.toString.isEmpty then name else (d / name).toString
        | none => name
      pure (here :: incs ++ [name])
  match ← tryOpenAll ctx.openFile cands.eraseDups with
  | none => errorAt p s!"include file `{name}' not found"
  | some (path, src) =>
    ensureLineStart
    modify fun st => { st with pendingLevel := 1 }
    if src.hasFFFF then
      errorAt p s!"include file '{path}' contains the character U+FFFF"
    pushFrame { text := src.text, more := src.more, path, file := path,
                line := 1, col := 1, isFile := true }

/-- Expand `text` in isolation (macro arguments, `" strings, directive
arguments): the frames below are invisible and output is captured. -/
def expandText (text : String) (p : Pos) (fuel : Nat := ppFuel) : M String :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  if !text.any (fun c => c == '`' || c == '/') then return text
  let st ← get
  let oldFloor := st.floor
  let oldOut := st.out
  let oldLine := st.outLine
  let oldAt := st.atLineStart
  let nConds := st.conds.size
  let floor := st.saved.size + 1
  set { st with saved := st.saved.push st.cur,
                cur := { text, file := p.file,
                         line := p.line, col := p.col, isFile := false },
                floor, out := "", nest := st.nest + 1 }
  run fuel
  let st ← get
  if st.conds.size != nConds then
    errorAt p "unbalanced conditional directives in macro text or argument"
  let res := st.out
  set { st with cur := st.saved.back!, saved := st.saved.pop, floor := oldFloor,
                out := oldOut, nest := st.nest - 1, outLine := oldLine,
                atLineStart := oldAt }
  return res

/-- Substitute formal arguments in macro text and process `` `" ``,
`` `""" ``, `` `\`" `` and ` `` ` (22.5.1).  `stop` is the closing
delimiter of the enclosing `` `" ``/`` `""" `` region, if any.  An
actual argument is macro-expanded (in the context of the macro usage)
when its formal is first substituted, so an unused argument is never
expanded; `args` caches the expansions. -/
def subst (b : String) (args : Std.HashMap String Arg)
    (p : Pos) (i : String.Pos.Raw) (acc : String) (stop : String) (fuel : Nat := ppFuel) :
    M (String × String.Pos.Raw × Std.HashMap String Arg) :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  -- `i` is a byte position in `b`; the delimiters below are ASCII
  let at_ (s : String) : Bool := String.Pos.Raw.substrEq b i s 0 s.utf8ByteSize
  let off (j : String.Pos.Raw) (n : Nat) : String.Pos.Raw := ⟨j.byteIdx + n⟩
  if inText b i then
    let c := String.Pos.Raw.get b i
    if c == '`' then
      if at_ "`\\`\"" then requireStd p .sv2005 "`\\`\""
      if at_ "`\"\"\"" then requireStd p .sv2023 "`\"\"\""
      else if at_ "`\"" then requireStd p .sv2005 "`\""
      if at_ "``" then requireStd p .sv2005 "``"
      if at_ "`\\`\"" then subst b args p (off i 4) (acc ++ "\\\"") stop fuel
      else if at_ "`\"\"\"" then
        if stop == "`\"\"\"" then return (acc, off i 4, args)
        let (inner, j, args) ← subst b args p (off i 4) "" "`\"\"\"" fuel
        let e := stripMarks (← expandText inner p fuel)
        subst b args p j
          ((acc.push verbMark ++ "\"\"\"" ++ e ++ "\"\"\"").push verbMark) stop fuel
      else if at_ "`\"" then
        if stop == "`\"" then return (acc, off i 2, args)
        let (inner, j, args) ← subst b args p (off i 2) "" "`\"" fuel
        let e := stripMarks (← expandText inner p fuel)
        subst b args p j
          ((acc.push verbMark ++ "\"" ++ e ++ "\"").push verbMark) stop fuel
      else if at_ "``" then subst b args p (off i 2) acc stop fuel
      else subst b args p (off i 1) (acc.push '`') stop fuel
    else if c == '"' then
      -- string literal: no substitution (22.5.1)
      let triple := at_ "\"\"\""
      let (acc, j) := if triple then copyStrLit b triple (off i 3) (acc ++ "\"\"\"")
                      else copyStrLit b triple (off i 1) (acc.push '"')
      subst b args p j acc stop fuel
    else if c == '\\' then
      if !stop.isEmpty then
        -- inside a region (a string literal to be): an escape sequence
        match String.Pos.Raw.get? b (off i 1) with
        | some d => subst b args p (off i 1 + d) ((acc.push c).push d) stop fuel
        | none => subst b args p (off i 1) (acc.push c) stop fuel
      else
        let (acc, j) := copyEscId b (off i 1) (acc.push '\\')
        subst b args p j acc stop fuel
    else if c == verbMark then
      -- a verbatim region (from a `define inside a macro expansion)
      let (acc, j) := copyVerbatim b (i + c) (acc.push verbMark)
      subst b args p j acc stop fuel
    else if isIdStart c || c.isDigit then
      let j := wordEnd b (off i 1)
      let w := String.Pos.Raw.extract b i j
      if c.isDigit then subst b args p j (acc ++ w) stop fuel else
      match args[w]? with
      | some (.expanded a) => subst b args p j (acc ++ a) stop fuel
      | some (.text t) =>
        let a ← expandText t p fuel
        subst b (args.insert w (.expanded a)) p j (acc ++ a) stop fuel
      | none => subst b args p j (acc ++ w) stop fuel
    else subst b args p (i + c) (acc.push c) stop fuel
  else
    if !stop.isEmpty then errorAt p s!"unterminated {stop} in macro text"
    return (acc, i, args)

/-- A text macro usage `` `NAME `` or `` `NAME(actuals) `` (22.5.1). -/
def expandMacro (name : String) (p : Pos) (fuel : Nat := ppFuel) : M Unit :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => do
  let some m := (← get).macros[name]?
    | errorAt p s!"macro `{name} is not defined"
  if ← isActiveMacro name then
    errorAt p s!"recursive use of macro `{name}"
  if (← get).saved.size > 10000 then
    errorAt p "macro expansion nested too deeply"
  let args ← match m.formals with
    | none => pure {}
    | some fs => do
      -- white space is allowed between the name and `(`
      skipWsFrames
      unless (← peek) == some '(' do
        errorAt p s!"macro `{name} requires an argument list"
      adv
      let acts ← readActuals p #[] "" []
      let acts := acts.map trim
      let acts := if fs.isEmpty && acts == #[""] then #[] else acts
      if acts.size > fs.size then
        errorAt p s!"too many arguments for macro `{name} ({acts.size} given, {fs.size} expected)"
      let mut args : Std.HashMap String Arg := {}
      for h : k in [0:fs.size] do
        let (fn, dflt) := fs[k]
        let a? := acts[k]?
        let txt ← match a?, dflt with
          | some a, some d => pure (if a.isEmpty then d else a)
          | some a, none => pure a
          | none, some d => pure d
          | none, none =>
            errorAt p s!"missing argument '{fn}' for macro `{name}"
        args := args.insert fn (.text txt)
      pure args
  let text ← if m.plain then pure m.body else do
    let (body, _) ← subst m.body args p 0 "" "" fuel
    pure body
  if text.isEmpty then return
  let f : Frame := { text, file := p.file, line := p.line,
                     col := p.col, isFile := false, macroName := name }
  -- the tokens of the expansion are at the column of the usage
  if (← get).marks && (← get).nest == 0 && (← get).cur.isFile then
    modify fun st => { st with pendingMark := colMark true p.col }
  modify fun st => { st with saved := st.saved.push st.cur, cur := f,
                             fresh := st.fresh || st.nest == 0 }

end

/-- The predefined coverage constants (40.3.1). -/
def predefinedMacros : List (String × String) :=
  [("SV_COV_START", "0"), ("SV_COV_STOP", "1"), ("SV_COV_RESET", "2"), ("SV_COV_CHECK", "3"),
   ("SV_COV_MODULE", "10"), ("SV_COV_HIER", "11"),
   ("SV_COV_ASSERTION", "20"), ("SV_COV_FSM_STATE", "21"), ("SV_COV_STATEMENT", "22"),
   ("SV_COV_TOGGLE", "23"),
   ("SV_COV_OVERFLOW", "-2"), ("SV_COV_ERROR", "-1"), ("SV_COV_NOCOV", "0"), ("SV_COV_OK", "1"),
   ("SV_COV_PARTIAL", "2")]

/-- Run the preprocessor on `src` named `file`; the output goes to
`Ctx.write`. -/
def runAll (defines : List (String × String)) (file : String) (src : Source) : M Unit := do
  modify fun st => { st with
    macros := predefinedMacros.foldl (fun ms (n, t) =>
      ms.insert n { formals := none, body := t }) st.macros }
  modify fun st => { st with predef := st.macros }
  for (n, t) in defines do
    let txt := "`define " ++ n ++ " " ++ t
    let f : Frame := { text := txt, file := "<command line>",
                       line := 1, col := 1, isFile := false }
    modify fun st => { st with cur := f }
    run
  if src.hasFFFF || defines.any (fun (n, t) => (n ++ t).any (· == verbMark)) then
    throw s!"{file}: preprocessor error: the character U+FFFF is not allowed in source text"
  let f : Frame := { text := src.text, more := src.more, path := file, file,
                     line := 1, col := 1, isFile := true }
  modify fun st => { st with cur := f }
  run
  let st ← get
  if let some c := st.conds.back? then
    errorAt c.pos "missing `endif"
  flush (force := true)

end PP

/-- Preprocess `src` named `file`; the core entry point.  Include files
are opened with `openFile` (`none` if the file cannot be read), and the
output is passed to `write` in chunks as it is produced.  It does no IO
except through these two functions.  On an error, the output written so
far is incomplete. -/
def preprocessWith (openFile : String → IO (Option Source))
    (write : String → IO Unit) (cfg : PPConfig) (file : String) (src : Source) :
    IO (Except String Unit) := do
  let ctx : PP.Ctx := { includeDirs := cfg.includeDirs,
                        maxIncludeDepth := cfg.maxIncludeDepth, openFile, write }
  let init : PP.State := { cur := { text := "", file, line := 1, col := 1, isFile := false },
                           std := cfg.standard, marks := cfg.columnMarks }
  match ← ((PP.runAll cfg.defines file src).run ctx |>.run' init).run with
  | .ok () => return .ok ()
  | .error e => return .error e

/-- Run `k` with a `write` function that collects the output in a
string. -/
def collectOutput (k : (String → IO Unit) → IO (Except String Unit)) :
    IO (Except String String) := do
  let buf ← IO.mkRef ""
  match ← k (fun s => buf.modify (· ++ s)) with
  | .ok () => return .ok (← buf.swap "")
  | .error e => return .error e

/-- Preprocess `src` named `file`, reading include files with
`readFile` (which returns `none` for unreadable files), and return the
output.  For tests with an in-memory file system. -/
def preprocessStrings (readFile : String → IO (Option String)) (cfg : PPConfig)
    (file : String) (src : String) : IO (Except String String) :=
  let openFile (path : String) : IO (Option Source) :=
    return (← readFile path).map Source.ofString
  collectOutput fun write => preprocessWith openFile write cfg file (.ofString src)

/-- Size of the chunks in which files are read. -/
def ppChunkSize : Nat := 65536

/-- Number of leading bytes of `b` that do not end inside a UTF-8
sequence (the bytes after them are the start of an incomplete one). -/
def utf8CompletePrefix (b : ByteArray) : Nat := Id.run do
  let n := b.size
  for k in [1:5] do
    if k > n then return n
    let x := b[n - k]!
    if x &&& 0xC0 != 0x80 then
      -- a lead byte: its sequence has `len` bytes
      let len := if x < 0x80 then 1 else if x &&& 0xE0 == 0xC0 then 2
        else if x &&& 0xF0 == 0xE0 then 3 else if x &&& 0xF8 == 0xF0 then 4 else 1
      return if len > k then n - k else n
  return n

/-- Read the file at `path` in chunks of complete UTF-8 characters: the
returned action gives the next chunk, "" at the end of the file, or
`none` if the file is not valid UTF-8.  A read that ends inside a
character is followed by another one: the carried bytes are at most 3,
so 4 reads always complete a character (`next` gets fuel 8). -/
def ppChunkReader (path : String) : IO (IO (Option String)) := do
  let h ← IO.FS.Handle.mk path .read
  let carry ← IO.mkRef ByteArray.empty
  let rec next : Nat → IO (Option String)
  | 0 => throw (IO.userError s!"{path}: internal error: incomplete UTF-8 character")
  | fuel + 1 => do
    let new ← h.read ppChunkSize.toUSize
    let data := (← carry.swap .empty) ++ new
    if new.isEmpty then
      -- end of the file: an incomplete character is an error
      return if data.isEmpty then some "" else none
    let n := utf8CompletePrefix data
    carry.set (data.extract n data.size)
    -- only the start of a character: read on
    if n == 0 then next fuel
    else return String.fromUTF8? (data.extract 0 n)
  return next 8

/-- Read the remaining chunks of `rd` (`ppChunkReader`): whether one of
them, or `acc`, contains U+FFFF; `none` if the file is not valid UTF-8.
Every chunk but the last ("") has at least one byte, so the fuel
(`PP.ppFuel` chunks) is never exhausted. -/
def scanChunks (rd : IO (Option String)) (acc : Bool) : (fuel : Nat := PP.ppFuel) →
    IO (Option Bool)
  | 0 => throw (IO.userError "internal error: too many chunks")
  | fuel + 1 => do
    let some c ← rd | return none
    if c.isEmpty then return some acc
    scanChunks rd (acc || c.any (· == PP.verbMark)) fuel

/-- Open the file at `path` for the preprocessor, `none` if it cannot be
read (it does not exist, is a directory, or is not valid UTF-8, as with
`IO.FS.readFile`).  A file of one chunk is read whole; a larger one is
checked in a first pass and then read in chunks as it is processed. -/
def ppOpenFile (path : String) : IO (Option Source) := do
  try
    unless ← System.FilePath.pathExists path do return none
    if ← System.FilePath.isDir path then return none
    let rd ← ppChunkReader path
    let some first ← rd | return none
    let some second ← rd | return none
    if second.isEmpty then return some (.ofString first)
    -- first pass: validate the whole file and look for U+FFFF
    let hasFFFF := first.any (· == PP.verbMark) || second.any (· == PP.verbMark)
    let some hasFFFF ← scanChunks rd hasFFFF | return none
    let rd ← ppChunkReader path
    let more : IO String := do
      match ← rd with
      | some s => return s
      | none => throw (IO.userError s!"{path}: not valid UTF-8")
    return some { text := "", more, hasFFFF }
  catch _ => return none

/-- Read a file from the file system, `none` if it cannot be read. -/
def ppReadFile (path : String) : IO (Option String) := do
  try
    if ← System.FilePath.pathExists path then
      if ← System.FilePath.isDir path then return none
      return some (← IO.FS.readFile path)
    else return none
  catch _ => return none

/-- Preprocess source text `src` named `file`, reading includes from
disk, and pass the output to `write` in chunks. -/
def preprocessTo (write : String → IO Unit) (cfg : PPConfig) (file : String)
    (src : String) : IO (Except String Unit) :=
  preprocessWith ppOpenFile write cfg file (.ofString src)

/-- Preprocess source text `src` named `file`. Reads includes via IO. -/
def preprocess (cfg : PPConfig) (file : String) (src : String) :
    IO (Except String String) :=
  collectOutput fun write => preprocessTo write cfg file src

/-- Preprocess the file at `path`. -/
def preprocessFile (cfg : PPConfig) (path : String) : IO (Except String String) := do
  match ← ppOpenFile path with
  | some src => collectOutput fun write => preprocessWith ppOpenFile write cfg path src
  | none => return .error s!"{path}: preprocessor error: cannot open file"

end SV
