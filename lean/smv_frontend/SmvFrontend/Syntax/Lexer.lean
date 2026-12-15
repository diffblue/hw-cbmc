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

/-- Tokenise a whole file.  `partial`: the position strictly increases in
every iteration, but nothing is proved about the lexer. -/
partial def lex (input : String) : Except LexError (Array Token) :=
  let s := input.toList.toArray
  let rec go (i : Nat) (line : Nat) (acc : Array Token) :
      Except LexError (Array Token) :=
    if h : i < s.size then
      let c := s[i]
      let next := s.getD (i + 1) ' '
      -- white space
      if c == ' ' || c == '\t' || c == '\n' then
        go (i + 1) (if c == '\n' then line + 1 else line) acc
      -- comments
      else if c == '/' && next == '*' then
        -- look for the end of the comment
        let rec skip (j : Nat) (line : Nat) : Except LexError (Nat × Nat) :=
          if j + 1 < s.size then
            if s.getD j ' ' == '*' && s.getD (j + 1) ' ' == '/' then
              .ok (j + 2, line)
            else
              skip (j + 1) (if s.getD j ' ' == '\n' then line + 1 else line)
          else .error ⟨line, "EOF in comment"⟩
        match skip (i + 2) line with
        | .ok (j, line') => go j line' acc
        | .error e => .error e
      else if (c == '/' && next == '/') || (c == '-' && next == '-') ||
              c == '#' then
        let rec eol (j : Nat) : Nat :=
          if j < s.size && s.getD j ' ' != '\n' then eol (j + 1) else j
        go (eol i) line acc
      -- identifiers and keywords
      else if isIdentStart c then
        let rec stop (j : Nat) : Nat :=
          if j < s.size && isIdentChar (s.getD j ' ') then stop (j + 1) else j
        let j := stop (i + 1)
        let text := substr s i j
        let tok := if keywords.contains text then Tok.kw text else Tok.ident text
        go j line (acc.push ⟨tok, line⟩)
      else if c == '\\' then
        let rec stopQ (j : Nat) : Nat :=
          if j < s.size && (let d := s.getD j ' '
                            d.isAlphanum || d == '_' || d == '$' || d == '#' ||
                            d == '-') then stopQ (j + 1) else j
        let j := stopQ (i + 1)
        go j line (acc.push ⟨.qident (substr s i j), line⟩)
      -- numbers and word constants
      else if c.isDigit then
        match matchWord s i with
        | some n => go (i + n) line (acc.push ⟨.word (substr s i (i + n)), line⟩)
        | none =>
          let rec stopN (j : Nat) : Nat :=
            if j < s.size && (s.getD j ' ').isDigit then stopN (j + 1) else j
          let j := stopN (i + 1)
          go j line (acc.push ⟨.number (substr s i j), line⟩)
      -- string literals; may span lines
      else if c == '"' then
        let rec close (j : Nat) : Option Nat :=
          if j < s.size then
            if s.getD j ' ' == '"' then some j else close (j + 1)
          else none
        match close (i + 1) with
        | some j =>
          go (j + 1) (line + countNewlines s i j)
            (acc.push ⟨.str (substr s (i + 1) j), line⟩)
        | none => go (i + 1) line (acc.push ⟨.sym "\"", line⟩)
      -- operators, longest match first
      else
        let three := substr s i (i + 3)
        let two := substr s i (i + 2)
        if threeCharSyms.contains three then
          go (i + 3) line (acc.push ⟨.sym three, line⟩)
        else if twoCharSyms.contains two then
          go (i + 2) line (acc.push ⟨.sym two, line⟩)
        else
          let one := if c == '~' then "!" else c.toString
          go (i + 1) line (acc.push ⟨.sym one, line⟩)
    else
      .ok (acc.push ⟨.eof, line⟩)
  go 0 1 #[]

end Smv
