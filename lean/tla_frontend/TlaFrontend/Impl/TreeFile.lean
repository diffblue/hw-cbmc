import TlaFrontend.Syntax.Tree

/-!
# Reader of the parse-tree dump

Reads the output of `lean-tools/parsedump FILE` (the C++ parse tree with
locations, see the comment at the top of `parsedump.cpp`) into a `Module`, so
that the scope check can be tested on the trees of the C++ parser.  The
format is

    MODULE@L name
      EXTENDS e
      INSTANCE@L:C M [(local)] (a <- node)...
      (def@L:C K name [local] (params) node... [INSTANCE M (a <- node)...])
      CONSTANT@L:C name
      VARIABLE@L:C name "annotation"
      ASSUME@L:C name == node
      (def@L:C K name ...)

where a node is `(kind@L:C[p] [text] def... node...)`, `K` is 0 (operator),
1 (function) or 2 (instance), and the text of a string node is quoted with
`\"`, `\\`, `\n`, `\t` escaped.  A definition of kind 2 is a named instance;
the others are definitions (the C++ keeps them in two lists).
-/

namespace TlaFrontend.TreeFile

/-- The parser state: the characters and the position. -/
abbrev P := StateT Nat (ReaderT (Array Char) (Except String))

/-- The current character, or `none` at the end. -/
def peek? : P (Option Char) := do
  let s ← read
  let i ← get
  pure s[i]?

/-- The character at offset `k`. -/
def peekAt? (k : Nat) : P (Option Char) := do
  let s ← read
  let i ← get
  pure s[i + k]?

/-- Whether the string `w` follows at offset `k`. -/
def lookingAt (k : Nat) (w : String) : P Bool := do
  let s ← read
  let i ← get
  let cs := w.toList
  pure ((List.range cs.length).all fun j => s[i + k + j]? == cs[j]?)

/-- The bound for loops over the input (each iteration consumes input). -/
def loopBound : P Nat := do
  pure ((← read).size + 1)

/-- Fails with the position. -/
def fail {α : Type} (msg : String) : P α := do
  let i ← get
  throw s!"tree file, offset {i}: {msg}"

/-- Skips one character. -/
def advance : P Unit := modify (· + 1)

/-- Expects the character `c`. -/
def expectChar (c : Char) : P Unit := do
  match ← peek? with
  | some d => if d == c then advance else fail s!"expected '{c}', got '{d}'"
  | none => fail s!"expected '{c}', got end of file"

/-- Expects the string `w`. -/
def expectStr (w : String) : P Unit :=
  w.toList.forM expectChar

/-- Reads characters while `p` holds (at most `n` of them). -/
def takeWhileP (p : Char → Bool) : P String := do
  let s ← read
  let i ← get
  let mut j := i
  let mut out := ""
  for _ in [i:s.size] do
    match s[j]? with
    | some c => if p c then out := out.push c; j := j + 1 else break
    | none => break
  set j
  pure out

/-- A decimal number. -/
def nat : P Nat := do
  let d ← takeWhileP Char.isDigit
  if d.isEmpty then fail "expected a number" else pure d.toNat!

/-- `@L:C`. -/
def loc : P (Nat × Nat) := do
  expectChar '@'
  let l ← nat
  expectChar ':'
  let c ← nat
  pure (l, c)

/-- A word: everything up to a space, a newline or the end. -/
def word : P String := takeWhileP (fun c => c != ' ' && c != '\n')

/-- A quoted, escaped string. -/
def quoted : P String := do
  expectChar '"'
  let s ← read
  let i ← get
  let mut j := i
  let mut out := ""
  let mut closed := false
  for _ in [i:s.size] do
    match s[j]? with
    | none => break
    | some '"' => j := j + 1; closed := true; break
    | some '\\' =>
      match s[j + 1]? with
      | some 'n' => out := out.push '\n'
      | some 't' => out := out.push '\t'
      | some c => out := out.push c
      | none => pure ()
      j := j + 2
    | some c => out := out.push c; j := j + 1
  set j
  if closed then pure out else fail "unterminated string"

/-- The node kinds by their names in the dump. -/
def kindOfName : String → Option NodeKind
  | "ident" => some .ident | "number" => some .number | "string" => some .string
  | "at" => some .at | "infix" => some .infix | "prefix" => some .pre
  | "postfix" => some .post | "bullets" => some .bullets
  | "set-enum" => some .setEnum | "set-filter" => some .setFilter
  | "set-map" => some .setMap | "bound" => some .bound
  | "function" => some .funConstr | "function-set" => some .funSet
  | "record" => some .record | "record-set" => some .recordSet
  | "field" => some .field | "except" => some .except
  | "update" => some .exceptUpdate | "index" => some .exceptIndex
  | "dot" => some .exceptField | "action-box" => some .actionBox
  | "action-angle" => some .actionAngle | "tuple" => some .tuple
  | "if" => some .ite | "case" => some .case | "arm" => some .caseArm
  | "other" => some .caseOther | "let" => some .letIn | "quant" => some .quant
  | "choose" => some .choose | "apply" => some .funApply
  | "field-access" => some .fieldAccess | "fairness" => some .fairness
  | "instance-ref" => some .instanceRef | "lambda" => some .lambda
  | _ => none

/-- Whether a node or definition starts at offset `k`: `(` followed by
lower-case letters and dashes and `@`. -/
def startsChild (k : Nat) : P Bool := do
  if (← peekAt? k) != some '(' then return false
  let s ← read
  let i ← get
  let mut j := i + k + 1
  let mut n := 0
  for _ in [j:s.size] do
    match s[j]? with
    | some c => if c.isLower || c == '-' then j := j + 1; n := n + 1 else break
    | none => break
  pure (n > 0 && s[j]? == some '@')

/-- The text of a non-string node: up to a space, or up to a `)` that closes
the node (parentheses inside the text, as in `(+)`, are balanced). -/
def nodeText : P String := do
  let s ← read
  let i ← get
  let mut j := i
  let mut depth := 0
  let mut out := ""
  for _ in [i:s.size] do
    match s[j]? with
    | none => break
    | some c =>
      if c == ' ' || c == '\n' then break
      if c == ')' then
        if depth == 0 then break
        depth := depth - 1
      if c == '(' then depth := depth + 1
      out := out.push c
      j := j + 1
  set j
  pure out

/-- The WITH substitutions ` (a <- node)`. -/
def substs (node : P Node) : P (List (String × Node)) := do
  let mut out := #[]
  for _ in [0:← loopBound] do
    if (← peek?) == some ' ' && (← peekAt? 1) == some '(' && !(← startsChild 1) then
      advance; advance
      let a ← takeWhileP (· != ' ')
      expectStr " <- "
      let e ← node
      expectChar ')'
      out := out.push (a, e)
    else break
  pure out.toList

mutual
/-- A node; `fuel` bounds the nesting. -/
def node : Nat → P Node
  | 0 => fail "nesting too deep"
  | fuel + 1 => do
    expectChar '('
    let name ← takeWhileP (fun c => c.isLower || c == '-')
    let some kind := kindOfName name | fail s!"unknown node kind {name}"
    let (l, c) ← loc
    let par ← if (← peek?) == some 'p' then advance; pure true else pure false
    let mut text := ""
    if (← peek?) == some ' ' && !(← startsChild 1) then
      advance
      text ← if kind == .string then quoted else nodeText
    let mut defs := #[]
    let mut ops := #[]
    for _ in [0:← loopBound] do
      if (← peek?) == some ' ' && (← startsChild 1) then
        advance
        if ← lookingAt 0 "(def@" then
          defs := defs.push (← definition fuel)
        else
          ops := ops.push (← node fuel)
      else break
    expectChar ')'
    pure (.mk kind text ops.toList l c par defs.toList)

/-- A definition `(def@L:C K name [local] (params) node... [INSTANCE ...])`. -/
def definition : Nat → P Definition
  | 0 => fail "nesting too deep"
  | fuel + 1 => do
    expectStr "(def"
    let (l, c) ← loc
    expectChar ' '
    let k ← nat
    let kind ← match k with
      | 0 => pure DefKind.operator | 1 => pure .function | 2 => pure .inst
      | _ => fail "unknown definition kind"
    expectChar ' '
    let name ← takeWhileP (· != ' ')
    let mut isLocal := false
    if ← lookingAt 0 " local" then
      expectStr " local"
      isLocal := true
    expectStr " ("
    let ps ← takeWhileP (· != ')')
    expectChar ')'
    let params := if ps.isEmpty then [] else ps.splitOn " "
    let mut nodes := #[]
    for _ in [0:← loopBound] do
      if (← peek?) == some ' ' && (← startsChild 1) then
        advance
        nodes := nodes.push (← node fuel)
      else break
    let mut instModule := ""
    let mut subs := []
    if kind == .inst then
      expectStr " INSTANCE "
      instModule ← takeWhileP (fun c => c != ' ' && c != ')')
      subs ← substs (node fuel)
    expectChar ')'
    let (bounds, body) :=
      if kind == .inst then (nodes.toList, [])
      else (nodes.toList.dropLast, nodes.toList.getLast?.toList)
    pure (.mk kind name params bounds body isLocal l c instModule subs)
end

/-- The rest of the line. -/
def restOfLine : P String := takeWhileP (· != '\n')

/-- The end of a line. -/
def eol : P Unit := expectChar '\n'

/-- The module of the dump; `file` is the module's file name. -/
def module (file : String) (fuel : Nat) : P Module := do
  expectStr "MODULE@"
  let line ← nat
  expectChar ' '
  let name ← restOfLine
  eol
  let mut m : Module := { name, file, line }
  for _ in [0:← loopBound] do
    if (← peek?) == none then break
    expectStr "  "
    match ← peek? with
    | some 'E' =>
      expectStr "EXTENDS "
      let e ← restOfLine
      m := { m with extends_ := m.extends_ ++ [e] }
    | some 'I' =>
      expectStr "INSTANCE"
      let (l, c) ← loc
      expectChar ' '
      let mod ← takeWhileP (fun ch => ch != ' ' && ch != '\n')
      let mut isLocal := false
      if ← lookingAt 0 " (local)" then
        expectStr " (local)"
        isLocal := true
      let subs ← substs (node fuel)
      m := { m with instances := m.instances ++
        [{ module := mod, isLocal, line := l, column := c, substitutions := subs }] }
    | some 'C' =>
      expectStr "CONSTANT"
      let (l, c) ← loc
      expectChar ' '
      let n ← restOfLine
      m := { m with constants := m.constants ++ [{ name := n, line := l, column := c }] }
    | some 'V' =>
      expectStr "VARIABLE"
      let (l, c) ← loc
      expectChar ' '
      let n ← takeWhileP (· != ' ')
      expectChar ' '
      let a ← quoted
      m := { m with variables := m.variables ++
        [{ name := n, line := l, column := c, typeAnnotation := a }] }
    | some 'A' =>
      expectStr "ASSUME"
      let (l, c) ← loc
      expectChar ' '
      let n ← takeWhileP (· != ' ')
      expectStr " == "
      let e ← node fuel
      m := { m with assumptions := m.assumptions ++
        [{ name := n, expr := e, line := l, column := c }] }
    | some '(' =>
      let d ← definition fuel
      if d.kind == .inst then
        m := { m with namedInstances := m.namedInstances ++ [d] }
      else
        m := { m with definitions := m.definitions ++ [d] }
    | _ => fail "unexpected line"
    eol
  pure m

/-- Decodes the bytes as UTF-8, or byte by byte if they are not valid UTF-8
(only the contents of strings can be affected, which the scope check
ignores). -/
def decode (b : ByteArray) : String :=
  match String.fromUTF8? b with
  | some s => s
  | none => b.foldl (fun s c => s.push (Char.ofNat c.toNat)) ""

/-- Parses a dump; `file` is the module's file name. -/
def parse (file : String) (b : ByteArray) : Except String Module :=
  let chars := (decode b).toList.toArray
  (module file (chars.size + 1) |>.run' 0 |>.run chars)

end TlaFrontend.TreeFile
