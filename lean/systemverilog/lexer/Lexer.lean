/-
  Lexical analysis following IEEE 1800-2023 Clause 5 and A.9.

  * white space and comments (5.3, 5.4)
  * operators (5.5)
  * simple and escaped identifiers, keywords, system names (5.6)
  * integer, real, and time literals (5.7, 5.8), unbased unsized literals
  * quoted and triple-quoted string literals with escapes (5.9)

  Attribute instances `(* ... *)` (5.12) are delimited by the tokens
  `(*` and `*)`; `(*)` (as in `@(*)`, 9.4.2.2) is a single token.  The input is
  expected to be the output of the preprocessor (preprocessor/): the
  directives `line (22.12), which set the reported positions,
  `begin_keywords/`end_keywords (22.14), which change the standard,
  `default_nettype (22.8), whose value each token records, and
  `timescale, `resetall, `celldefine and `endcelldefine, which are skipped
  up to the end of the line, are the only ones accepted.
  The time unit and precision of the last `timescale (reset by
  `resetall) are recorded in the tokens that follow it (22.7).
-/
import lexer.Token
import Std.Data.HashSet

namespace SV

/-- Reserved keywords of 1800-2023, Table B.1 (Annex B); the keywords of
each standard are in `lexer/Standard.lean` (22.14). -/
def keywords : List String := [
  "accept_on", "alias", "always", "always_comb", "always_ff", "always_latch",
  "and", "assert", "assign", "assume", "automatic", "before", "begin", "bind",
  "bins", "binsof", "bit", "break", "buf", "bufif0", "bufif1", "byte", "case",
  "casex", "casez", "cell", "chandle", "checker", "class", "clocking", "cmos",
  "config", "const", "constraint", "context", "continue", "cover",
  "covergroup", "coverpoint", "cross", "deassign", "default", "defparam",
  "design", "disable", "dist", "do", "edge", "else", "end", "endcase",
  "endchecker", "endclass", "endclocking", "endconfig", "endfunction",
  "endgenerate", "endgroup", "endinterface", "endmodule", "endpackage",
  "endprimitive", "endprogram", "endproperty", "endspecify", "endsequence",
  "endtable", "endtask", "enum", "event", "eventually", "expect", "export",
  "extends", "extern", "final", "first_match", "for", "force", "foreach",
  "forever", "fork", "forkjoin", "function", "generate", "genvar", "global",
  "highz0", "highz1", "if", "iff", "ifnone", "ignore_bins", "illegal_bins",
  "implements", "implies", "import", "incdir", "include", "initial", "inout",
  "input", "inside", "instance", "int", "integer", "interconnect",
  "interface", "intersect", "join", "join_any", "join_none", "large", "let",
  "liblist", "library", "local", "localparam", "logic", "longint",
  "macromodule", "matches", "medium", "modport", "module", "nand", "negedge",
  "nettype", "new", "nexttime", "nmos", "nor", "noshowcancelled", "not",
  "notif0", "notif1", "null", "or", "output", "package", "packed",
  "parameter", "pmos", "posedge", "primitive", "priority", "program",
  "property", "protected", "pull0", "pull1", "pulldown", "pullup",
  "pulsestyle_ondetect", "pulsestyle_onevent", "pure", "rand", "randc",
  "randcase", "randsequence", "rcmos", "real", "realtime", "ref", "reg",
  "reject_on", "release", "repeat", "restrict", "return", "rnmos", "rpmos",
  "rtran", "rtranif0", "rtranif1", "s_always", "s_eventually", "s_nexttime",
  "s_until", "s_until_with", "scalared", "sequence", "shortint", "shortreal",
  "showcancelled", "signed", "small", "soft", "solve", "specify", "specparam",
  "static", "string", "strong", "strong0", "strong1", "struct", "super",
  "supply0", "supply1", "sync_accept_on", "sync_reject_on", "table",
  "tagged", "task", "this", "throughout", "time", "timeprecision", "timeunit",
  "tran", "tranif0", "tranif1", "tri", "tri0", "tri1", "triand", "trior",
  "trireg", "type", "typedef", "union", "unique", "unique0", "unsigned",
  "until", "until_with", "untyped", "use", "uwire", "var", "vectored",
  "virtual", "void", "wait", "wait_order", "wand", "weak", "weak0", "weak1",
  "while", "wildcard", "wire", "with", "within", "wor", "xnor", "xor"]

/-- Operators and punctuation (5.5, Table 11-1), longest first. -/
def operators : List String := [
  "<<<=", ">>>=",
  "===", "!==", "==?", "!=?", "<<<", ">>>", "<->", "<<=", ">>=", "->>",
  "|->", "|=>", "#-#", "#=#", "&&&", "+/-", "+%-",
  "==", "!=", "&&", "||", "**", "<=", ">=", "<<", ">>", "~&", "~|", "~^",
  "^~", "++", "--", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "->",
  "+:", "-:", "::", ".*", "'{", "##", "@*",
  "+", "-", "*", "/", "%", "!", "~", "&", "|", "^", "<", ">", "=", "?", ":",
  ";", ",", ".", "(", ")", "[", "]", "{", "}", "#", "@", "'"]

/-- Directives that are skipped to the end of the line. -/
def skippedDirectives : List String :=
  ["timescale", "resetall", "celldefine", "endcelldefine"]

/-- The values of `` `default_nettype `` (22.8). -/
def defaultNettypes : List String :=
  ["wire", "tri", "tri0", "tri1", "wand", "triand", "wor", "trior", "trireg", "uwire", "none"]

private structure LexState where
  input : Array Char
  pos   : Nat := 0
  file  : String := ""
  line  : Nat := 1
  col   : Nat := 1
  /-- The standard in effect, and those of the enclosing
  `` `begin_keywords `` regions (22.14). -/
  std   : Standard := .sv2023
  stds  : List Standard := []
  kws   : Std.HashSet String := {}
  /-- the first `` `resetall ``, `` `default_nettype ``,
  `` `begin_keywords `` or `` `end_keywords `` since the last token, with
  its position (22.3, 22.8, 22.14) -/
  directive : Option (String × Pos) := none
  /-- the `` `default_nettype `` in effect (22.8) -/
  nettype : String := "wire"
  /-- the time unit and precision of the last `` `timescale `` (22.7),
  until a `` `resetall `` -/
  timescale : Option (Int × Int) := none
  /-- in a macro expansion: the column of the macro usage, which the
  tokens get (see `PP.colMark`) -/
  frozen : Option Nat := none

private abbrev LexM := StateT LexState (Except String)

private def peekAt (k : Nat) : LexM (Option Char) := do
  let s ← get
  return s.input[s.pos + k]?

private def peek : LexM (Option Char) := peekAt 0

private def advance : LexM Unit :=
  modify fun s =>
    match s.input[s.pos]? with
    | some '\n' => { s with pos := s.pos + 1, line := s.line + 1, col := 1 }
    | some _ => { s with pos := s.pos + 1, col := s.col + 1 }
    | none => s

private def lexError (msg : String) : LexM α := do
  let s ← get
  throw s!"{Pos.mk s.file s.line (s.frozen.getD s.col)}: lexical error: {msg}"

private def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
private def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$'
private def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0c'

/-- `takeWhile` on an explicit state. -/
private def takeWhileAux (p : Char → Bool) (acc : String) (s : LexState) :
    String × LexState :=
  if h : s.pos < s.input.size then
    let c := s.input[s.pos]
    if p c then
      takeWhileAux p (acc.push c)
        { s with pos := s.pos + 1,
                 line := if c == '\n' then s.line + 1 else s.line,
                 col := if c == '\n' then 1 else s.col + 1 }
    else (acc, s)
  else (acc, s)
termination_by s.input.size - s.pos

/-- Consume characters while `p` holds. -/
private def takeWhile (p : Char → Bool) (acc : String := "") : LexM String :=
  fun s => .ok (takeWhileAux p acc s)

/-- Run `step` until it returns `.inr`.  Each `.inl` step must consume
input, which is checked: the loops are well founded on the remaining
input.  A step that does not is an internal error (it would loop
forever). -/
@[specialize] private def loop (step : α → LexM (α ⊕ β)) (a : α) (s : LexState) :
    Except String (β × LexState) :=
  match step a s with
  | .error e => .error e
  | .ok (.inr b, s') => .ok (b, s')
  | .ok (.inl a', s') =>
    if s.pos < s'.pos ∧ s.pos < s.input.size ∧ s'.input.size = s.input.size then
      loop step a' s'
    else
      .error s!"{Pos.mk s'.file s'.line (s'.frozen.getD s'.col)}: lexical error: internal error: no progress"
termination_by s.input.size - s.pos

/-- Consume a column mark of the preprocessor (`PP.colMark`) at the
current position (which holds U+FFFE). -/
private def colMark : LexM Unit := do
  let s ← get
  let mark := (s.input.extract (s.pos + 1) (s.pos + 24)).toList
  let kind := mark.headD ' '
  let digits := (mark.drop 1).takeWhile Char.isDigit
  if (kind == 'f' || kind == 'u') && !digits.isEmpty &&
      mark[digits.length + 1]? == some '\uFFFE' then
    let c := (String.ofList digits).toNat!
    set { s with pos := s.pos + digits.length + 3,
                 frozen := if kind == 'f' then some c else none,
                 col := if kind == 'u' then c else s.col }
  else lexError "unexpected character U+FFFE"

/-- Skip blanks and tabs, and column marks between them (the white space
allowed inside a based number, 5.7.1). -/
private def skipBlanks : LexM Unit := loop (β := Unit) (fun () => do
  match ← peek with
  | some ' ' | some '\t' => advance; return .inl ()
  | some '\uFFFE' => colMark; return .inl ()
  | _ => return .inr ()) ()

/-- Skip white space, comments and skipped directives. -/
private def skipTrivia : LexM Unit := loop (β := Unit) (fun () => do
  match ← peek, ← peekAt 1 with
  | some c, _ =>
    if isWs c then advance; return .inl ()
    else if c == '\uFFFE' then
      colMark; return .inl ()
    else if c == '/' then
      match ← peekAt 1 with
      | some '/' => let _ ← takeWhile (· != '\n'); return .inl ()
      | some '*' =>
        advance; advance
        loop (β := Unit) (fun () => do
          match ← peek, ← peekAt 1 with
          | some '*', some '/' => advance; advance; return .inr ()
          | some _, _ => advance; return .inl ()
          | none, _ => lexError "unterminated block comment") ()
        return .inl ()
      | _ => return .inr ()
    else if c == '`' then
      let save ← get
      advance
      let name ← takeWhile isIdChar
      if ["resetall", "default_nettype", "begin_keywords", "end_keywords"].contains name then
        let p : Pos := ⟨save.file, save.line, save.frozen.getD save.col⟩
        modify fun st => { st with directive := st.directive <|> some (name, p) }
      if name == "default_nettype" then
        -- `default_nettype value (22.8)
        let _ ← takeWhile (fun c => c == ' ' || c == '\t')
        let v ← takeWhile isIdChar
        unless defaultNettypes.contains v do
          lexError s!"`default_nettype: expected wire, tri, tri0, tri1, wand, triand, wor, trior, trireg, uwire or none, not '{v}' (22.8)"
        modify fun st => { st with nettype := v }
        let _ ← takeWhile (· != '\n'); return .inl ()
      else if skippedDirectives.contains name then
        -- `resetall sets the default net type to wire and removes the
        -- time scale (22.3, 22.7, 22.8)
        if name == "resetall" then
          modify fun st => { st with nettype := "wire", timescale := none }
        let rest ← takeWhile (· != '\n')
        if name == "timescale" then
          -- the preprocessor has checked the arguments
          modify fun st => { st with timescale := timescaleArgs? rest }
        return .inl ()
      else if name == "begin_keywords" then
        -- `begin_keywords "spec" (22.14)
        let _ ← takeWhile (fun c => c == ' ' || c == '\t')
        unless (← peek) == some '"' do lexError "`begin_keywords: expected a version specifier"
        advance
        let spec ← takeWhile (· != '"')
        advance
        let some std := Standard.ofSpec? spec
          | lexError s!"`begin_keywords: unknown version specifier \"{spec}\" (22.14)"
        modify fun st => { st with stds := st.std :: st.stds, std,
                                   kws := Std.HashSet.ofList std.keywords }
        return .inl ()
      else if name == "end_keywords" then
        match (← get).stds with
        | std :: rest =>
          modify fun st => { st with stds := rest, std, kws := Std.HashSet.ofList std.keywords }
          return .inl ()
        | [] => lexError "`end_keywords without `begin_keywords (22.14)"
      else if name == "line" then
        -- `line number "filename" level (22.12): the next line has the
        -- given number in the given file
        let _ ← takeWhile (fun c => c == ' ' || c == '\t')
        let n ← takeWhile Char.isDigit
        let _ ← takeWhile (fun c => c == ' ' || c == '\t')
        unless (← peek) == some '"' do lexError "`line: expected a file name"
        advance
        let f ← takeWhile (· != '"')
        advance
        let _ ← takeWhile (· != '\n')
        advance
        modify fun st => { st with file := f, line := n.toNat!, col := 1 }
        return .inl ()
      else
        set save
        lexError s!"compiler directive `{name} requires a preprocessor"
    else return .inr ()
  | none, _ => return .inr ()) ()

private def normDigit (c : Char) : Char :=
  if c == '?' then 'z' else c.toLower

private def isBaseDigit (b : Base) (c : Char) : Bool :=
  let c := c.toLower
  c == 'x' || c == 'z' || c == '?' ||
  match b with
  | .bin => c == '0' || c == '1'
  | .oct => '0' ≤ c && c ≤ '7'
  | .dec => c.isDigit
  | .hex => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- Try to lex a base specifier `'[s]b` at the current position (the
apostrophe not yet consumed).  Returns `(signed, base)`. -/
private def tryBase : LexM (Option (Bool × Base)) := do
  match ← peek with
  | some '\'' =>
    let (signed, k) ← do
      match ← peekAt 1 with
      | some 's' | some 'S' => pure (true, 2)
      | _ => pure (false, 1)
    match ← peekAt k with
    | some c =>
      let b? := match c.toLower with
        | 'd' => some Base.dec | 'b' => some .bin | 'o' => some .oct
        | 'h' => some .hex | _ => none
      match b? with
      | some b =>
        for _ in [0:k+1] do advance
        return some (signed, b)
      | none => return none
    | none => return none
  | _ => return none

/-- Lex the value part of a based number (whitespace allowed before it,
5.7.1).  Returns `digits` and `raw` of `IntLit`. -/
private def lexBasedValue (b : Base) : LexM (String × String) := do
  skipBlanks
  match ← peek with
  | some c =>
    if isBaseDigit b c then
      let s ← takeWhile (fun c => isBaseDigit b c || c == '_')
      let written := s.toList.filter (· != '_')
      let raw := if written.contains '?' then String.ofList (written.map Char.toLower) else ""
      let s := String.ofList (written.map normDigit)
      if b == .dec && s.length > 1 && s.any (fun c => c == 'x' || c == 'z') then
        lexError "decimal number with x/z digits must have a single digit"
      return (s, raw)
    else lexError "missing digits after base specifier"
  | none => lexError "missing digits after base specifier"

private def timeUnits : List String := ["s", "ms", "us", "ns", "ps", "fs"]

/-- Lex a number starting with a decimal digit. -/
private def lexNumber : LexM Tok := do
  let digits ← takeWhile (fun c => c.isDigit || c == '_')
  let mut text := digits
  let mut isReal := false
  -- fractional part
  if (← peek) == some '.' then
    if let some d ← peekAt 1 then
      if d.isDigit then
        advance
        let frac ← takeWhile (fun c => c.isDigit || c == '_')
        text := text ++ "." ++ frac
        isReal := true
  -- exponent
  if let some e ← peek then
    if e == 'e' || e == 'E' then
      let k := if (← peekAt 1) == some '+' || (← peekAt 1) == some '-' then 2 else 1
      if let some d ← peekAt k then
        if d.isDigit then
          let mut t := text.push e
          advance
          if k == 2 then
            if let some sgn ← peek then t := t.push sgn
            advance
          let ex ← takeWhile (fun c => c.isDigit || c == '_')
          text := t ++ ex
          isReal := true
  -- time literal: no white space before the unit (5.8)
  let save ← get
  let unit ← takeWhile Char.isAlpha
  if timeUnits.contains unit || (unit == "step" && text == "1" && (← get).std.isSV) then
    if let some c ← peek then
      if isIdChar c then set save; return (← finish text isReal)
    -- `1step` (A.8.4) is a time literal of one time precision step
    return .time (text ++ unit)
  set save
  finish text isReal
where
  finish (text : String) (isReal : Bool) : LexM Tok := do
    if isReal then return .real (String.ofList (text.toList.filter (· != '_')))
    let n := (String.ofList (text.toList.filter (· != '_'))).toNat!
    -- a size followed by a base: `8'hff`, `5 'D 3` (5.7.1)
    let save ← get
    skipBlanks
    match ← tryBase with
    | some (signed, b) =>
      if n == 0 then lexError "size of an integer literal must be nonzero"
      let (digits, raw) ← lexBasedValue b
      return .int { size := some n, based := true, signed, base := b, digits, raw }
    | none =>
      set save
      let raw := String.ofList (text.toList.filter (· != '_'))
      return .int { size := none, based := false, signed := true, base := .dec,
                    digits := toString n, raw := if raw == toString n then "" else raw }

/-- Lex a string literal; the opening quote(s) are already consumed. -/
private def lexString (triple : Bool) (acc : String := "") : LexM String := loop (fun acc => do
  match ← peek with
  | none => lexError "unterminated string literal"
  | some '"' =>
    if !triple then advance; return .inr acc
    if (← peekAt 1) == some '"' && (← peekAt 2) == some '"' then
      advance; advance; advance; return .inr acc
    advance; return .inl (acc.push '"')
  | some '\n' =>
    if triple then advance; return .inl (acc.push '\n')
    else lexError "newline in string literal"
  | some '\\' =>
    advance
    match ← peek with
    | none => lexError "unterminated string literal"
    | some c =>
      advance
      match c with
      | 'n' => return .inl (acc.push '\n')
      | 't' => return .inl (acc.push '\t')
      | '\\' => return .inl (acc.push '\\')
      | '"' => return .inl (acc.push '"')
      | 'v' => return .inl (acc.push '\x0b')
      | 'f' => return .inl (acc.push '\x0c')
      | 'a' => return .inl (acc.push '\x07')
      | '\n' => return .inl acc  -- line continuation
      | 'x' =>
        -- `\xdd`: one or two hexadecimal digits (Table 5-1)
        let mut v := 0
        let mut k := 0
        for _ in [0:2] do
          if let some d ← peek then
            if d.isDigit || ('a' ≤ d.toLower && d.toLower ≤ 'f') then
              advance
              k := k + 1
              v := v * 16 + (if d.isDigit then d.toNat - '0'.toNat
                             else d.toLower.toNat - 'a'.toNat + 10)
        if k == 0 then
          lexError "'\\x' in a string literal must be followed by one or two hexadecimal digits (Table 5-1)"
        return .inl (acc.push (Char.ofNat v))
      | c =>
        if '0' ≤ c && c ≤ '7' then
          let mut v := c.toNat - '0'.toNat
          for _ in [0:2] do
            if let some d ← peek then
              if '0' ≤ d && d ≤ '7' then
                advance; v := v * 8 + (d.toNat - '0'.toNat)
          return .inl (acc.push (Char.ofNat (v % 256)))
        else return .inl (acc.push c)
  | some c => advance; return .inl (acc.push c)) acc

/-- Lex one token (trivia already skipped). -/
private def lexToken : LexM Tok := do
  match ← peek with
  | none => return .eof
  | some c =>
    if isIdStart c then
      let s ← takeWhile isIdChar
      return if (← get).kws.contains s then .kw s else .ident s
    if c == '\\' then
      -- escaped identifier (5.6.1); the backslash is not part of the name
      advance
      let s ← takeWhile (fun c => !isWs c)
      if s.isEmpty then lexError "empty escaped identifier"
      return .ident s
    if c == '$' then
      match ← peekAt 1 with
      | some d =>
        if isIdChar d then
          advance
          let s ← takeWhile isIdChar
          return .sysIdent ("$" ++ s)
      | none => pure ()
      advance; return .op "$"
    if c.isDigit then return (← lexNumber)
    if c == '"' then
      advance
      if (← peek) == some '"' && (← peekAt 1) == some '"' then
        unless Standard.sv2023 ≤ (← get).std do
          lexError "triple-quoted string literals require SystemVerilog 2023 (5.9)"
        advance; advance; return .str (← lexString true)
      return .str (← lexString false)
    if c == '\'' then
      -- based number without size, unbased unsized literal, `'{`, or cast
      match ← tryBase with
      | some (signed, b) =>
        let (digits, raw) ← lexBasedValue b
        return .int { size := none, based := true, signed, base := b, digits, raw }
      | none =>
        match ← peekAt 1 with
        | some d =>
          let d' := d.toLower
          if d' == '0' || d' == '1' || d' == 'x' || d' == 'z' then
            let follows ← peekAt 2
            if follows.all (fun c => !isIdChar c) then
              unless (← get).std.isSV do
                lexError "unbased unsized literal requires SystemVerilog"
              advance; advance; return .unbased d'
        | none => pure ()
    if c == '(' && (← peekAt 1) == some '*' then
      advance; advance
      if (← peek) == some ')' then advance; return .op "(*)"
      return .op "(*"
    if c == '*' && (← peekAt 1) == some ')' then
      advance; advance; return .op "*)"
    -- operators: longest match
    let s ← get
    for o in operators do
      let n := o.length
      if (s.input.extract s.pos (s.pos + n)).toList == o.toList then
        for _ in [0:n] do advance
        return .op o
    lexError s!"unexpected character '{c}'"

private def lexAll (acc : Array Token) : LexM (Array Token) := loop (fun acc => do
  skipTrivia
  let s ← get
  let t ← lexToken
  let tok := { tok := t, pos := ⟨s.file, s.line, s.frozen.getD s.col⟩, std := (← get).std,
               directive := s.directive, nettype := s.nettype,
               timescale := s.timescale : Token }
  modify fun st => { st with directive := none }
  if t == .eof then
    -- the end of the text may lie in the driver text after the last file
    -- (`<command line>`): the end of file is reported at the last token
    if let some last := acc.back? then
      if last.pos.file != s.file then return .inr (acc.push { tok with pos := last.pos })
    return .inr (acc.push tok)
  return .inl (acc.push tok)) acc

/-- Tokenize SystemVerilog source text; `file` names the source for
positions (and is overridden by `` `line `` directives). -/
def lex (src : String) (file : String := "") (std : Standard := .sv2023) :
    Except String (Array Token) :=
  (lexAll #[]).run' { input := src.toList.toArray, file, std,
                      kws := Std.HashSet.ofList std.keywords }

end SV
