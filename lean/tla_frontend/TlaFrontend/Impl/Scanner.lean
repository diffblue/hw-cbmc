/-
Module: TLA+ scanner

An executable model of the C++ TLA+ scanner, `src/tlalang/tla_scanner.l`
(flex) and `tla_scanner.h`.  It behaves exactly like the C++ (same tokens,
locations, annotations, errors); this is checked by `test/scanner_diff.py`
against `tokdump`.

The flex scanner is reproduced as a loop over the input bytes.  Each
iteration matches one flex rule at the current offset in the current start
condition (`Mode`), with flex's disambiguation (longest match, then the
earliest rule), and runs the rule's action (`Action`).  `yyless` (the C++
`LESS(n)`) is modelled by matching the shortened text directly, which has the
same effect on the position and the next match.

Positions (`tla_flex_scannert::advance`):

    void advance(const char *text, std::size_t length)
    {
      for(std::size_t i = 0; i < length; i++)
      {
        if(text[i] == '\n')
        {
          line++;
          column = 1;
        }
        // UTF-8 continuation bytes do not occupy a column
        else if((static_cast<unsigned char>(text[i]) & 0xc0) != 0x80)
          column++;
      }
    }

so columns count characters (every byte that is not a UTF-8 continuation
byte, including a tab, `\r` and an invalid byte, is one column).  A token is
at the position of the first byte of its match (`start_token`).

The rules, by start condition:

    <PROLOGUE>"----"-*[ \t]*"MODULE"   LESS(number of dashes); BEGIN INITIAL;
                                       DASHES "----"
    <PROLOGUE>[^-]+  ;    <PROLOGUE>"-"+  ;
    <PROLOGUE><<EOF>>  error "no `---- MODULE' header found" at the end

    [ \t\n\r\f]+    ;
    "\\*"[^\n]*     annotation_in_comment
    "(*"            BEGIN COMMENT (depth 1), remember its position and text
    <COMMENT>"(*"   depth++        <COMMENT>"*)"  depth--; at 0: BEGIN INITIAL,
                                   annotation_in_comment of the whole comment
    <COMMENT>[^(*]+ | "(" | "*"    ;
    <COMMENT><<EOF>>  error "unterminated comment" at the comment's "(*"
    "----"-*        DASHES "----"
    "===="=*        in module mode: MODULE_END "====" and yyterminate;
                    otherwise LESS(2) and OP "=="
    \"([^"\\\n]|\\.)*(\"|\\)?        string_literal
    "<"([0-9]+|"*"|"+")">"[A-Za-z0-9_]*"."*   PROOF_STEP (the text)
    [0-9]+ | [0-9]+"."[0-9]+         NUMBER (the text)
    [0-9]+[A-Za-z_][A-Za-z0-9_]*     IDENT (the text)
    "ASSUME" | ... | "ONLY"          KEYWORD (the text), see `keywords`
    [A-Za-z][A-Za-z0-9_]* | "_"[A-Za-z0-9_][A-Za-z0-9_]*   identifier
    "\\/"           OP "\/"
    "\\"[A-Za-z][A-Za-z0-9]*   radix_number (\b \o \h), otherwise
                    LESS(1 + leading letters) and backslash_operator
    "\\"            OP "\"
    "\xe2\x88\xa7" ... "\xe2\x84\x9d"   OP / IDENT, see `unicodeTable`
    [\xc0-\xdf][\x80-\xbf] | [\xe0-\xef][\x80-\xbf]{2} |
    [\xf0-\xf7][\x80-\xbf]{3}       error "unexpected character `TEXT'"
    [\x80-\xff]     error "unexpected character"
    "=<"            OP "<="        "/="  OP "#"
    "-+->" | ... | "##" | [-=<>+*/^%~'()\[\]{},:.!@|&$?_;#]   OP (the text),
                    see `opTable`
    .               error "unexpected character `C'"

At the end, `tla_scan_text` appends END_OF_FILE "end of file" at the final
position (after the `====` in module mode).  All errors have exit code 1.
-/

import TlaFrontend.Syntax.Token
import TlaFrontend.Impl.Bytes

namespace TlaFrontend

namespace Scanner

/-! ## Character classes -/

/-- `[ \t\n\r\f]`. -/
def isSpace (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13 || b == 12

/-- `[0-9]`. -/
def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

/-- `[A-Za-z]`. -/
def isLetter (b : UInt8) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

/-- `[A-Za-z0-9]`. -/
def isAlnum (b : UInt8) : Bool := isLetter b || isDigit b

/-- `[A-Za-z0-9_]`. -/
def isWordChar (b : UInt8) : Bool := isAlnum b || b == 95

/-! ## Matching helpers -/

/-- The byte at offset `i`, if any. -/
def byteAt (a : Array UInt8) (i : Nat) : Option UInt8 := a[i]?

/-- Does the byte at offset `i` exist and satisfy `p`? -/
def satAt (a : Array UInt8) (i : Nat) (p : UInt8 → Bool) : Bool :=
  match a[i]? with
  | some b => p b
  | none => false

/-- `spanEnd`, with fuel. -/
def spanEndAux (p : UInt8 → Bool) (a : Array UInt8) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i => if satAt a i p then spanEndAux p a fuel (i + 1) else i

/-- The end of the longest run of bytes satisfying `p` from offset `i`. -/
def spanEnd (p : UInt8 → Bool) (a : Array UInt8) (i : Nat) : Nat :=
  spanEndAux p a a.size i

/-- Is `s` at offset `i`? -/
def prefixAt (a : Array UInt8) : Nat → List UInt8 → Bool
  | _, [] => true
  | i, b :: s => a[i]? == some b && prefixAt a (i + 1) s

/-- The bytes of an ASCII string literal. -/
def bytesOf (s : String) : List UInt8 := s.toList.map fun c => c.toNat.toUInt8

/-! ## Tables -/

/-- The keywords (the rules `"ASSUME" | ... | "ONLY"`). -/
def keywords : List String :=
  ["ASSUME", "ASSUMPTION", "AXIOM", "BOOLEAN", "CASE", "CHOOSE", "CONSTANT",
   "CONSTANTS", "DOMAIN", "ELSE", "ENABLED", "EXCEPT", "EXTENDS", "FALSE",
   "IF", "IN", "INSTANCE", "LET", "LOCAL", "MODULE", "OTHER", "STRING",
   "SUBSET", "THEN", "THEOREM", "TRUE", "UNCHANGED", "UNION", "VARIABLE",
   "VARIABLES", "WITH", "LAMBDA", "RECURSIVE", "LEMMA", "PROPOSITION",
   "COROLLARY", "PROOF", "BY", "OBVIOUS", "OMITTED", "QED", "USE", "HIDE",
   "DEF", "DEFS", "DEFINE", "HAVE", "PICK", "PROVE", "SUFFICES", "TAKE",
   "WITNESS", "NEW", "ACTION", "STATE", "TEMPORAL", "ONLY"]

/-- The ASCII operators: the matched text and the token text.  The
multi-character ones are the rules from `"=<"` to `"##"`, the single
characters the class `[-=<>+*/^%~'()\[\]{},:.!@|&$?_;#]`. -/
def opTable : List (String × String) :=
  [("=<", "<="), ("/=", "#")] ++
  (["-+->", "<=>", "|->", "...", "::=", "(+)", "(-)", "(.)", "(/)", "(\\X)",
    "=>", "<=", ">=", "<<", ">>", "<>", "[]", "/\\", "->", "==", "~>", "..",
    ":=", "::", ":>", "<:", "@@", "^+", "^*", "^#", "++", "--", "**", "//",
    "^^", "||", "&&", "|-", "|=", "-|", "=|", "%%", "$$", "??", "!!", "##",
    "-", "=", "<", ">", "+", "*", "/", "^", "%", "~", "'", "(", ")", "[",
    "]", "{", "}", ",", ":", ".", "!", "@", "|", "&", "$", "?", "_", ";",
    "#"].map fun s => (s, s))

/-- The Unicode operators and identifiers (the rules from `"\xe2\x88\xa7"` to
`"\xe2\x84\x9d"`): the bytes, the token kind and the token text. -/
def unicodeTable : List (List UInt8 × TokenKind × String) :=
  let op (b1 b2 b3 : UInt8) (s : String) := ([b1, b2, b3], TokenKind.op, s)
  [op 0xe2 0x88 0xa7 "/\\", op 0xe2 0x88 0xa8 "\\/",
   ([0xc2, 0xac], .op, "~"),
   op 0xe2 0x88 0x88 "\\in", op 0xe2 0x88 0x89 "\\notin",
   op 0xe2 0x87 0x92 "=>", op 0xe2 0x89 0x9c "==", op 0xe2 0x89 0xa0 "#",
   op 0xe2 0x89 0xa4 "<=", op 0xe2 0x89 0xa5 ">=", op 0xe2 0x88 0x80 "\\A",
   op 0xe2 0x88 0x83 "\\E", op 0xe2 0x88 0xaa "\\cup",
   op 0xe2 0x88 0xa9 "\\cap", op 0xe2 0x8a 0x86 "\\subseteq",
   op 0xe2 0x8a 0x82 "\\subset", op 0xe2 0x96 0xa1 "[]",
   op 0xe2 0x97 0x87 "<>", op 0xe2 0x9f 0xa8 "<<", op 0xe2 0x9f 0xa9 ">>",
   op 0xe2 0x80 0xb2 "'",
   ([0xc3, 0x97], .op, "\\X"),
   op 0xe2 0x86 0xa6 "|->", op 0xe2 0x86 0x92 "->", op 0xe2 0x87 0x94 "<=>",
   op 0xe2 0x89 0xa1 "<=>", op 0xe2 0x89 0x85 "\\cong",
   op 0xe2 0x86 0x9d "~>", op 0xe2 0x88 0x98 "\\circ", op 0xe2 0x88 0x96 "\\",
   op 0xe2 0x80 0xa5 "..", op 0xe2 0x86 0x90 "<-", op 0xe2 0x8a 0xa2 "|-",
   op 0xe2 0x8a 0xa8 "|=", op 0xe2 0x8a 0xa3 "-|", op 0xe2 0xab 0xa4 "=|",
   op 0xe2 0x8a 0x87 "\\supseteq", op 0xe2 0x8a 0x83 "\\supset",
   op 0xe2 0x8a 0x8f "\\sqsubset", op 0xe2 0x8a 0x91 "\\sqsubseteq",
   op 0xe2 0x8a 0x90 "\\sqsupset", op 0xe2 0x8a 0x92 "\\sqsupseteq",
   op 0xe2 0x8a 0x93 "\\sqcap", op 0xe2 0x8a 0x94 "\\sqcup",
   op 0xe2 0x8a 0x8e "\\uplus", op 0xe2 0x89 0x80 "\\wr",
   op 0xe2 0x88 0x9d "\\propto", op 0xe2 0x89 0xaa "\\ll",
   op 0xe2 0x89 0xab "\\gg", op 0xe2 0x89 0xba "\\prec",
   op 0xe2 0x89 0xbc "\\preceq", op 0xe2 0x89 0xbb "\\succ",
   op 0xe2 0x89 0xbd "\\succeq", op 0xe2 0x88 0xbc "\\sim",
   op 0xe2 0x89 0x83 "\\simeq", op 0xe2 0x89 0x88 "\\approx",
   op 0xe2 0x89 0x8d "\\asymp", op 0xe2 0x89 0x90 "\\doteq",
   op 0xe2 0x8a 0x95 "\\oplus", op 0xe2 0x8a 0x96 "\\ominus",
   op 0xe2 0x8a 0x99 "\\odot", op 0xe2 0x8a 0x97 "\\otimes",
   op 0xe2 0x8a 0x98 "\\oslash", op 0xe2 0x80 0xa2 "\\bullet",
   op 0xe2 0x8b 0x86 "\\star", op 0xe2 0x97 0xaf "\\bigcirc",
   op 0xe2 0x8b 0x85 "\\cdot", op 0xe2 0x87 0xb8 "-+->",
   op 0xe2 0x80 0xa6 "...", op 0xe2 0x88 0xb7 "::", op 0xe2 0x89 0x94 ":=",
   op 0xe2 0xa9 0xb4 "::=", op 0xe2 0x9f 0xbc "|->",
   ([0xe2, 0x84, 0x95], .ident, "Nat"), ([0xe2, 0x84, 0xa4], .ident, "Int"),
   ([0xe2, 0x84, 0x9d], .ident, "Real")]

/-- The synonyms of `backslash_operator`. -/
def backslashSynonyms : List (String × String) :=
  [("\\land", "/\\"), ("\\lor", "\\/"), ("\\lnot", "~"), ("\\neg", "~"),
   ("\\union", "\\cup"), ("\\intersect", "\\cap"), ("\\leq", "<="),
   ("\\geq", ">="), ("\\times", "\\X"), ("\\exists", "\\E"),
   ("\\forall", "\\A"), ("\\equiv", "<=>"), ("\\o", "\\circ")]

/-- `backslash_operator`: the token text of a backslash word. -/
def backslashOperator (word : String) : String :=
  match backslashSynonyms.find? (fun p => p.1 == word) with
  | some p => p.2
  | none => word

/-! ## Rule actions -/

/-- The action of the matched rule. -/
inductive Action where
  /-- No token (white space, skipped prologue, comment contents). -/
  | skip
  /-- One token with the given kind and text. -/
  | tok (kind : TokenKind) (text : String)
  /-- `identifier`: an identifier word, which may be `WF_`/`SF_` followed by a
  subscript. -/
  | ident
  /-- A `\*` comment: `annotation_in_comment` of the match. -/
  | lineComment
  /-- A string literal: `string_literal` of the match. -/
  | string
  /-- `====` in module mode: MODULE_END, then the rest is ignored. -/
  | moduleEnd
  /-- The module header in the prologue: DASHES, then BEGIN INITIAL. -/
  | header
  /-- `(*` outside a comment. -/
  | commentOpen
  /-- `(*` inside a comment. -/
  | commentNest
  /-- `*)` inside a comment. -/
  | commentClose
  /-- A lexical error at the start of the match. -/
  | error (message : String)
  deriving Inhabited

/-- The start conditions, with the nesting depth of a comment. -/
inductive Mode where
  | prologue
  | initial
  | comment (depth : Nat)
  deriving Inhabited, DecidableEq

/-! ## Matching one rule -/

/-- One step of `matchOp`: the longer of `best` and the entry `e`, if `e`
is at offset `i`. -/
def opStep (a : Array UInt8) (i : Nat) (best : Option (Nat × String))
    (e : String × String) : Option (Nat × String) :=
  if prefixAt a i (bytesOf e.1) then
    match best with
    | some (m, _) => if e.1.length > m then some (e.1.length, e.2) else best
    | none => some (e.1.length, e.2)
  else best

/-- The longest ASCII operator at offset `i`: its length and token text. -/
def matchOp (a : Array UInt8) (i : Nat) : Option (Nat × String) :=
  opTable.foldl (opStep a i) none

/-- The length of the match of `"<"([0-9]+|"*"|"+")">"[A-Za-z0-9_]*"."*` at
offset `i` (where there is a `<`), if it matches. -/
def matchProofStep (a : Array UInt8) (i : Nat) : Option Nat :=
  let j :=
    if satAt a (i + 1) isDigit then spanEnd isDigit a (i + 1)
    else if satAt a (i + 1) (fun b => b == 42 || b == 43) then i + 2
    else i + 1
  if j > i + 1 && satAt a j (· == 62) then
    let k := spanEnd isWordChar a (j + 1)
    some (spanEnd (· == 46) a k - i)
  else none

/-- The length of the match of `\"([^"\\\n]|\\.)*(\"|\\)?` from offset `i`,
`fuel` bounding the number of steps. -/
def stringEndAux (a : Array UInt8) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    match a[i]? with
    | none => i
    | some 34 => i + 1
    | some 10 => i
    | some 92 =>
      match a[i + 1]? with
      | none => i + 1
      | some 10 => i + 1
      | some _ => stringEndAux a fuel (i + 2)
    | some _ => stringEndAux a fuel (i + 1)

/-- The byte offsets of the decimal number or digit identifier at `i`
(`[0-9]+`, `[0-9]+"."[0-9]+`, `[0-9]+[A-Za-z_][A-Za-z0-9_]*`): the end and
whether it is an identifier. -/
def matchDigits (a : Array UInt8) (i : Nat) : Nat × Bool :=
  let d := spanEnd isDigit a i
  if satAt a d (· == 46) && satAt a (d + 1) isDigit then
    (spanEnd isDigit a (d + 1), false)
  else if satAt a d (fun b => isLetter b || b == 95) then
    (spanEnd isWordChar a (d + 1), true)
  else (d, false)

/-- `radix_number`: the decimal value of a `\b`, `\o` or `\h` number (the
word after the backslash), if the word is one. -/
def radixNumber (word : List UInt8) : Option String :=
  match word with
  | w0 :: ds@(_ :: _) =>
    let radix : Nat :=
      if (w0 == 98 || w0 == 66) && ds.all (fun d => d == 48 || d == 49) then 2
      else if (w0 == 111 || w0 == 79) && ds.all (fun d => 48 ≤ d && d ≤ 55) then 8
      else if (w0 == 104 || w0 == 72) && ds.all (fun d => isDigit d ||
          (97 ≤ d && d ≤ 102) || (65 ≤ d && d ≤ 70)) then 16
      else 0
    if radix == 0 then none
    else
      let value := ds.foldl (fun v d =>
        let x := d.toNat
        v * radix + (if isDigit d then x - 48 else (x ||| 32) - 97 + 10)) 0
      some (toString value)
  | _ => none

/-- The Unicode rules at offset `i`, where the byte `b ≥ 0x80` is. -/
def matchUnicode (a : Array UInt8) (i : Nat) (b : UInt8) : Nat × Action :=
  let n :=
    if 0xc0 ≤ b && b ≤ 0xdf && satAt a (i + 1) isContByte then 2
    else if 0xe0 ≤ b && b ≤ 0xef && satAt a (i + 1) isContByte &&
        satAt a (i + 2) isContByte then 3
    else if 0xf0 ≤ b && b ≤ 0xf7 && satAt a (i + 1) isContByte &&
        satAt a (i + 2) isContByte && satAt a (i + 3) isContByte then 4
    else 1
  if n == 1 then (1, .error "unexpected character")
  else
    let seq := (a.extract i (i + n)).toList
    match unicodeTable.find? (fun e => e.1 == seq) with
    | some (_, k, s) => (n, .tok k s)
    | none => (n, .error ("unexpected character `" ++ decodeBytes seq ++ "'"))

/-- The matched rule in INITIAL at offset `i`, where the byte `b` is: the
length of the match and the action.  `inModule` selects the `====` rule. -/
def matchInitial (a : Array UInt8) (inModule : Bool) (i : Nat) (b : UInt8) :
    Nat × Action :=
  if isSpace b then (spanEnd isSpace a i - i, .skip)
  else if b == 92 then -- backslash
    if satAt a (i + 1) (· == 42) then
      (spanEnd (· != 10) a i - i, .lineComment)
    else if satAt a (i + 1) (· == 47) then (2, .tok .op "\\/")
    else if satAt a (i + 1) isLetter then
      let e := spanEnd isAlnum a (i + 1)
      let word := (a.extract (i + 1) e).toList
      match radixNumber word with
      | some v => (e - i, .tok .number v)
      | none =>
        let l := spanEnd isLetter a (i + 1)
        (l - i, .tok .op (backslashOperator (asciiString
          (a.extract i l).toList)))
    else (1, .tok .op "\\")
  else if b == 40 && satAt a (i + 1) (· == 42) then (2, .commentOpen)
  else if b == 45 && spanEnd (· == 45) a i ≥ i + 4 then
    (spanEnd (· == 45) a i - i, .tok .dashes "----")
  else if b == 61 && spanEnd (· == 61) a i ≥ i + 4 then
    if inModule then (spanEnd (· == 61) a i - i, .moduleEnd)
    else (2, .tok .op "==")
  else if b == 34 then (stringEndAux a a.size (i + 1) - i, .string)
  else if b == 60 && (matchProofStep a i).isSome then
    let n := (matchProofStep a i).getD 1
    (n, .tok .proofStep (asciiString (a.extract i (i + n)).toList))
  else if isDigit b then
    let (e, isIdent) := matchDigits a i
    let s := asciiString (a.extract i e).toList
    (e - i, if isIdent then .tok .ident s else .tok .number s)
  else if isLetter b then
    let e := spanEnd isWordChar a i
    let s := asciiString (a.extract i e).toList
    (e - i, if keywords.contains s then .tok .keyword s else .ident)
  else if b == 95 && satAt a (i + 1) isWordChar then
    (spanEnd isWordChar a (i + 1) - i, .ident)
  else if b ≥ 0x80 then matchUnicode a i b
  else
    match matchOp a i with
    | some (n, s) => (n, .tok .op s)
    | none => (1, .error ("unexpected character `" ++
        (Char.ofNat b.toNat).toString ++ "'"))

/-- The matched rule in PROLOGUE at offset `i`, where the byte `b` is. -/
def matchPrologue (a : Array UInt8) (i : Nat) (b : UInt8) : Nat × Action :=
  if b == 45 then
    let d := spanEnd (· == 45) a i
    let s := spanEnd (fun c => c == 32 || c == 9) a d
    if d ≥ i + 4 && prefixAt a s (bytesOf "MODULE") then (d - i, .header)
    else (d - i, .skip)
  else (spanEnd (· != 45) a i - i, .skip)

/-- The matched rule in COMMENT at offset `i`, where the byte `b` is. -/
def matchComment (a : Array UInt8) (i : Nat) (b : UInt8) : Nat × Action :=
  if b == 40 && satAt a (i + 1) (· == 42) then (2, .commentNest)
  else if b == 42 && satAt a (i + 1) (· == 41) then (2, .commentClose)
  else if b == 40 || b == 42 then (1, .skip)
  else (spanEnd (fun c => c != 40 && c != 42) a i - i, .skip)

/-- The matched rule at offset `i` in mode `m`, where the byte `b` is. -/
def matchRule (a : Array UInt8) (inModule : Bool) (m : Mode) (i : Nat)
    (b : UInt8) : Nat × Action :=
  match m with
  | .prologue => matchPrologue a i b
  | .initial => matchInitial a inModule i b
  | .comment _ => matchComment a i b

/-! ## Actions -/

/-- `tla_flex_scannert::advance` of one byte. -/
def advanceByte (p : Nat × Nat) (b : UInt8) : Nat × Nat :=
  if b == 10 then (p.1 + 1, 1)
  else if isContByte b then p
  else (p.1, p.2 + 1)

/-- `tla_flex_scannert::advance`. -/
def advance (p : Nat × Nat) (l : List UInt8) : Nat × Nat :=
  l.foldl advanceByte p

/-- The first offset at or after `i` at which `pat` occurs in `l`, if any. -/
def findSub (l : List UInt8) (pat : List UInt8) : Nat → List UInt8 → Option Nat
  | i, rest@(_ :: rest') =>
    if pat.isPrefixOf rest then some i else findSub l pat (i + 1) rest'
  | i, [] => if pat.isEmpty then some i else none

/-- `annotation_in_comment`: `none` if the comment has no `@type:` (the
pending annotation is kept), otherwise the new pending annotation. -/
def annotationInComment (c : List UInt8) : Option String :=
  match findSub c (bytesOf "@type:") 0 c with
  | none => none
  | some p =>
    let rest := c.drop (p + 6)
    let body := rest.takeWhile (· != 59)
    let body := body.map fun ch => if ch == 10 || ch == 13 || ch == 9 then 32 else ch
    let body := body.dropWhile (· == 32)
    let body := (body.reverse.dropWhile (· == 32)).reverse
    some (decodeBytes body)

/-- The result of `string_literal` on the bytes after the opening quote:
the value, or an error message with the column (`none`: at the token). -/
def stringBody : List UInt8 → Nat → Array UInt8 →
    Except (String × Option Nat) (Array UInt8)
  | [], _, _ => .error ("unterminated string", none)
  | 34 :: _, _, acc => .ok acc
  | [92], c, _ => .error ("invalid escape sequence in string", some c)
  | 92 :: e :: rest, c, acc =>
    let v : Option UInt8 :=
      match e with
      | 34 => some 34
      | 92 => some 92
      | 110 => some 10
      | 116 => some 9
      | 114 => some 13
      | 102 => some 12
      | _ => none
    match v with
    | none => .error ("invalid escape sequence in string", some c)
    | some v => stringBody rest (c + 2) (acc.push v)
  | ch :: rest, c, acc =>
    stringBody rest (if isContByte ch then c else c + 1) (acc.push ch)

/-- The scanner state. -/
structure State where
  /-- The offset of the next byte. -/
  off : Nat
  /-- The position of the next byte. -/
  line : Nat
  /-- The column of the next byte. -/
  column : Nat
  /-- The start condition. -/
  mode : Mode
  /-- The tokens so far. -/
  tokens : Array Token
  /-- The annotation for the next token. -/
  pending : String
  /-- The offset of the `(*` of the current comment. -/
  commentOff : Nat
  /-- The line of the `(*` of the current comment. -/
  commentLine : Nat
  /-- The column of the `(*` of the current comment. -/
  commentColumn : Nat
  deriving Inhabited

/-- `tla_flex_scannert::add`: appends a token with the pending annotation. -/
def State.add (st : State) (k : TokenKind) (s : String) (line col : Nat) :
    State :=
  { st with
    tokens := st.tokens.push { kind := k, text := s, line, column := col,
                               annotation := st.pending }
    pending := "" }

/-- An error of the scanner. -/
def mkError (file : String) (line col : Nat) (msg : String) : Error :=
  { file, line, column := col, message := msg, exitCode := 1 }

/-- The outcome of one step. -/
inductive StepResult where
  /-- Continue with this state. -/
  | next (st : State)
  /-- `yyterminate()` after MODULE_END. -/
  | stop (st : State)
  /-- A lexical error. -/
  | error (e : Error)

/-- `identifier`, for a token at `line`, `col`. -/
def State.identifier (st : State) (w : List UInt8) (line col : Nat) : State :=
  match w with
  | w0 :: 70 :: 95 :: rest =>
    if w0 == 87 || w0 == 83 then
      let st := st.add .keyword (asciiString [w0, 70, 95]) line col
      if rest.isEmpty then st else st.add .ident (asciiString rest) line (col + 3)
    else st.add .ident (asciiString w) line col
  | _ => st.add .ident (asciiString w) line col

/-- Runs the action `act` for the match `m` (the bytes from `st.off`), with
the position after the match `p` and the offset after the match `e`. -/
def runAction (a : Array UInt8) (file : String) (st : State) (act : Action)
    (m : List UInt8)
    (e : Nat) (p : Nat × Nat) : StepResult :=
  let line := st.line
  let col := st.column
  let st' := { st with off := e, line := p.1, column := p.2 }
  match act with
  | .skip => .next st'
  | .tok k s => .next (st'.add k s line col)
  | .ident => .next (st'.identifier m line col)
  | .lineComment =>
    match annotationInComment m with
    | some s => .next { st' with pending := s }
    | none => .next st'
  | .string =>
    match stringBody (m.drop 1) (col + 1) #[] with
    | .ok v => .next (st'.add .string (decodeBytes v.toList) line col)
    | .error (msg, c) => .error (mkError file line (c.getD col) msg)
  | .moduleEnd => .stop (st'.add .moduleEnd "====" line col)
  | .header => .next ({ st'.add .dashes "----" line col with mode := .initial })
  | .commentOpen =>
    .next { st' with mode := .comment 1, commentOff := st.off,
                     commentLine := line, commentColumn := col }
  | .commentNest =>
    match st.mode with
    | .comment d => .next { st' with mode := .comment (d + 1) }
    | _ => .next st'
  | .commentClose =>
    match st.mode with
    | .comment (d + 2) => .next { st' with mode := .comment (d + 1) }
    | _ =>
      let st'' := { st' with mode := .initial }
      match annotationInComment (a.extract st.commentOff e).toList with
      | some s => .next { st'' with pending := s }
      | none => .next st''
  | .error msg => .error (mkError file line col msg)

/-- One iteration of the flex loop at `st.off`, where the byte `b` is: match
a rule and run its action. -/
def step (a : Array UInt8) (file : String) (inModule : Bool) (st : State)
    (b : UInt8) : StepResult :=
  let (n, act) := matchRule a inModule st.mode st.off b
  let m := (a.extract st.off (st.off + n)).toList
  runAction a file st act m (st.off + n) (advance (st.line, st.column) m)

/-- The outcome of the loop. -/
inductive LoopResult where
  /-- The end of the input (or of the module) was reached. -/
  | done (st : State)
  /-- A lexical error. -/
  | error (e : Error)
  /-- The fuel ran out (never happens, see `Proof/Scanner.lean`). -/
  | outOfFuel

/-- The flex loop, with fuel: one iteration per match, then the `<<EOF>>`
rules. -/
def loop (a : Array UInt8) (file : String) (inModule : Bool) :
    Nat → State → LoopResult
  | 0, _ => .outOfFuel
  | fuel + 1, st =>
    match a[st.off]? with
    | some b =>
      match step a file inModule st b with
      | .next st' => loop a file inModule fuel st'
      | .stop st' => .done st'
      | .error e => .error e
    | none =>
      match st.mode with
      | .prologue =>
        .error (mkError file st.line st.column "no `---- MODULE' header found")
      | .comment _ =>
        .error (mkError file st.commentLine st.commentColumn
          "unterminated comment")
      | .initial => .done st

/-- The fuel for the loop: one iteration per byte, plus one for the end. -/
def fuelFor (a : Array UInt8) : Nat := a.size + 1

/-- The initial state (`skip_prologue` is set in module mode). -/
def initState (inModule : Bool) (line column : Nat) : State :=
  { off := 0, line, column, mode := if inModule then .prologue else .initial,
    tokens := #[], pending := "", commentOff := 0, commentLine := 0,
    commentColumn := 0 }

/-- The END_OF_FILE token at the final position. -/
def eofToken (st : State) : Token :=
  { kind := .endOfFile, text := "end of file", line := st.line,
    column := st.column }

/-- `tla_scan_text`, on a byte array. -/
def scanArray (a : Array UInt8) (file : String) (inModule : Bool)
    (line column : Nat) : Except Error (Array Token) :=
  match loop a file inModule (fuelFor a) (initState inModule line column) with
  | .done st => .ok (st.tokens.push (eofToken st))
  | .error e => .error e
  | .outOfFuel => .error (mkError file line column "scanner: out of fuel")

end Scanner

/-- `tla_scan_text` in `tla_scanner.l`: the tokens of `text`; in module mode
(`inModule`) the text before the first `---- MODULE` and after the matching
`====` is skipped.  `line`, `column` is the position of the first byte. -/
def scanBytes (text : ByteArray) (file : String) (inModule : Bool)
    (line column : Nat) : Except Error (Array Token) :=
  Scanner.scanArray text.data file inModule line column

/-- `tla_scan`: the tokens of a module file. -/
def scan (text : ByteArray) (file : String) : Except Error (Array Token) :=
  scanBytes text file true 1 1

/-- `tla_scan_expression`: the tokens of an expression (without module
header) that starts at `line`, `column`. -/
def scanExpression (text : ByteArray) (file : String) (line column : Nat) :
    Except Error (Array Token) :=
  scanBytes text file false line column

end TlaFrontend
