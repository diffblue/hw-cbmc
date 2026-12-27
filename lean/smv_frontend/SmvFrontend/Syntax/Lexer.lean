/-
Module: SMV lexer

Models `src/smvlang/scanner.l`.  Flex picks the longest match and, among
matches of equal length, the first rule; keywords come before the
identifier rule, so `E` is a keyword and `Ex` an identifier.

Points of the scanner that are easy to get wrong, and are reproduced here:

* identifiers may contain `-`, `#` and `$` after the first character, so
  `x-1` is one identifier;
* `--`, `//` and `#` start a comment that runs to the end of the line;
* only space, tab and newline are white space: a carriage return is an
  unknown character, which the parser rejects;
* the `[us]` of a word constant is lower case only, the base letter is
  either case;
* a string literal may span lines.
-/

namespace Smv

inductive Tok where
  | kw (s : String)
  | ident (s : String)
  /-- `\name`; the backslash is kept, as in the scanner -/
  | qident (s : String)
  | number (s : String)
  | word (s : String)
  | str (s : String)
  /-- operators and punctuation; `~` is reported as `!` -/
  | sym (s : String)
  | eof
deriving Repr, BEq, Inhabited

structure Token where
  tok : Tok
  line : Nat
deriving Repr, Inhabited

def Tok.describe : Tok → String
  | .kw s => s
  | .ident s => s!"identifier '{s}'"
  | .qident s => s!"quoted identifier '{s}'"
  | .number s => s!"number '{s}'"
  | .word s => s!"word constant '{s}'"
  | .str s => s!"quoted string \"{s}\""
  | .sym s => s!"'{s}'"
  | .eof => "end of file"

/-- The keywords of `scanner.l`, in its order. -/
def keywords : List String :=
  [ "MODULE", "DEFINE", "MDEFINE", "CONSTANTS", "VAR", "IVAR", "FROZENVAR",
    "INIT", "TRANS", "INVAR", "SPEC", "CTLSPEC", "LTLSPEC", "PSLSPEC",
    "COMPUTE", "NAME", "INVARSPEC", "FAIRNESS", "JUSTICE", "COMPASSION",
    "ISA", "ASSIGN", "CONSTRAINT", "SIMPWFF", "CTLWFF", "LTLWFF", "PSLWFF",
    "COMPWFF", "MIN", "MAX", "MIRROR", "PRED", "PREDICATES",
    "process", "array", "of", "boolean", "integer", "real", "word", "word1",
    "bool", "signed", "unsigned", "extend", "resize", "sizeof", "toint",
    "uwconst", "swconst",
    "EX", "AX", "EF", "AF", "EG", "AG", "E", "F", "O", "G", "H", "X", "Y",
    "Z", "A", "U", "S", "V", "T", "BU", "EBF", "ABF", "EBG", "ABG",
    "case", "esac", "mod", "next", "init", "union", "in", "xor", "xnor",
    "self", "TRUE", "FALSE", "count", "abs", "max", "min",
    "R" ]

private def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_' || c == '$'

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '$' || c == '#' || c == '-'

private def isHex (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- Length of the longest match of
`0[us]?[bBoOdDhH][0-9]*_[0-9a-fA-F][_0-9a-fA-F]*` at position `i`, if any. -/
private def matchWord (s : Array Char) (i : Nat) : Option Nat := Id.run do
  let get (k : Nat) : Char := s.getD k ' '
  if get i != '0' then return none
  let mut j := i + 1
  if get j == 'u' || get j == 's' then j := j + 1
  if !"bBoOdDhH".contains (get j) then return none
  j := j + 1
  while j < s.size && (get j).isDigit do j := j + 1
  if get j != '_' then return none
  j := j + 1
  if !(isHex (get j)) then return none
  j := j + 1
  while j < s.size && (isHex (get j) || get j == '_') do j := j + 1
  return some (j - i)

private def threeCharSyms : List String := ["<->"]
private def twoCharSyms : List String :=
  ["->", ">>", "<<", "<=", ">=", "!=", ":=", "..", "::"]

structure LexError where
  line : Nat
  msg : String

private def countNewlines (s : Array Char) (i j : Nat) : Nat := Id.run do
  let mut n := 0
  for k in [i:j] do
    if s.getD k ' ' == '\n' then n := n + 1
  return n

private def substr (s : Array Char) (i j : Nat) : String :=
  String.ofList ((s.extract i j).toList)

/-- the end of the comment that starts at `j`, and the line there -/
def skipComment (s : Array Char) (j line : Nat) : Except LexError (Nat × Nat) :=
  if h : j + 1 < s.size then
    if s.getD j ' ' == '*' && s.getD (j + 1) ' ' == '/' then
      .ok (j + 2, line)
    else
      skipComment s (j + 1) (if s.getD j ' ' == '\n' then line + 1 else line)
  else .error ⟨line, "EOF in comment"⟩
termination_by s.size - j

/-- the end of the line -/
def skipLine (s : Array Char) (j : Nat) : Nat :=
  if h : j < s.size then
    if s.getD j ' ' != '\n' then skipLine s (j + 1) else j
  else j
termination_by s.size - j

/-- the first position from `j` at which `p` does not hold -/
def skipWhile (s : Array Char) (p : Char → Bool) (j : Nat) : Nat :=
  if h : j < s.size then
    if p (s.getD j ' ') then skipWhile s p (j + 1) else j
  else j
termination_by s.size - j

/-- the position of the next `"` from `j` -/
def findQuote (s : Array Char) (j : Nat) : Option Nat :=
  if h : j < s.size then
    if s.getD j ' ' == '"' then some j else findQuote s (j + 1)
  else none
termination_by s.size - j

/-- Tokenise a whole file.  Every iteration of `go` consumes at least one
character, so `s.size + 1` is enough fuel. -/
def lex (input : String) : Except LexError (Array Token) :=
  let s := input.toList.toArray
  let rec go (fuel : Nat) (i : Nat) (line : Nat) (acc : Array Token) :
      Except LexError (Array Token) :=
    match fuel with
    | 0 => .ok (acc.push ⟨.eof, line⟩)
    | fuel + 1 =>
    if h : i < s.size then
      let c := s[i]
      let next := s.getD (i + 1) ' '
      -- white space
      if c == ' ' || c == '\t' || c == '\n' then
        go fuel (i + 1) (if c == '\n' then line + 1 else line) acc
      -- comments
      else if c == '/' && next == '*' then
        -- look for the end of the comment
        match skipComment s (i + 2) line with
        | .ok (j, line') => go fuel j line' acc
        | .error e => .error e
      else if (c == '/' && next == '/') || (c == '-' && next == '-') ||
              c == '#' then
        go fuel (skipLine s i) line acc
      -- identifiers and keywords
      else if isIdentStart c then
        let j := skipWhile s isIdentChar (i + 1)
        let text := substr s i j
        let tok := if keywords.contains text then Tok.kw text else Tok.ident text
        go fuel j line (acc.push ⟨tok, line⟩)
      else if c == '\\' then
        let j := skipWhile s (fun d => d.isAlphanum || d == '_' || d == '$' ||
                                       d == '#' || d == '-') (i + 1)
        go fuel j line (acc.push ⟨.qident (substr s i j), line⟩)
      -- numbers and word constants
      else if c.isDigit then
        match matchWord s i with
        | some n => go fuel (i + n) line (acc.push ⟨.word (substr s i (i + n)), line⟩)
        | none =>
          let j := skipWhile s Char.isDigit (i + 1)
          go fuel j line (acc.push ⟨.number (substr s i j), line⟩)
      -- string literals; may span lines
      else if c == '"' then
        match findQuote s (i + 1) with
        | some j =>
          go fuel (j + 1) (line + countNewlines s i j)
            (acc.push ⟨.str (substr s (i + 1) j), line⟩)
        | none => go fuel (i + 1) line (acc.push ⟨.sym "\"", line⟩)
      -- operators, longest match first
      else
        let three := substr s i (i + 3)
        let two := substr s i (i + 2)
        if threeCharSyms.contains three then
          go fuel (i + 3) line (acc.push ⟨.sym three, line⟩)
        else if twoCharSyms.contains two then
          go fuel (i + 2) line (acc.push ⟨.sym two, line⟩)
        else
          let one := if c == '~' then "!" else c.toString
          go fuel (i + 1) line (acc.push ⟨.sym one, line⟩)
    else
      .ok (acc.push ⟨.eof, line⟩)
  go (s.size + 1) 0 1 #[]

end Smv
