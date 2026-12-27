/-
Module: Front end — the LTL scanner

A port of the LTL part of Spot's flex scanner `spot/parsetl/scantl.ll`
(Spot 2.16.3).  Like flex, it takes the longest match among the rules
active in the current start condition and, on a tie, the rule listed
first.  The start conditions are `INITIAL`, `not_prop` (after an atomic
proposition or `)`, where propositions may not start with an operator
letter) and `sqbracket` (inside `X[`, `F[`, `G[`).

Quantifiers (`∃`, `∀`) are recognised so that they produce an
"unsupported" error rather than a misleading syntax error.

The scanner is not verified; it is tested against Spot's `ltlfilt`.
-/

namespace Ltl2tgba
namespace Front

/-- Tokens of the LTL grammar. -/
inductive Tok where
  | lpar | rpar
  | tt | ff
  | not | or | and | shortAnd | star | xor | implies | equiv
  | F | G | X | strongX | U | R | W | M
  | xrep | frep | grep
  | sqClose | sqStrongClose | sqNum (n : Nat) | sqSep | sqUnbounded
  | postNeg | postPos
  | braceOpen | braceClose | braceBangClose
  | uconcat | econcat | uconcatNono | econcatNono
  | concat | fusion
  | bstar | plus | starOpen | bfstar | fplus | fstarOpen | equalOpen | gotoOpen
  | delayN (n : Nat) | delayPlus | delayStar | delayOpen
  | firstMatch
  | ap (name : String)
  | eof
  | other (c : Char)
  | unsupported (what : String)
  deriving Repr, Inhabited, DecidableEq

/-- Readable token names, for error messages. -/
def Tok.describe : Tok → String
  | .lpar => "opening parenthesis"
  | .rpar => "closing parenthesis"
  | .tt => "constant true"
  | .ff => "constant false"
  | .not => "not operator"
  | .or => "or operator"
  | .and => "and operator"
  | .shortAnd => "short and operator"
  | .star => "star operator"
  | .xor => "xor operator"
  | .implies => "implication operator"
  | .equiv => "equivalent operator"
  | .F => "sometimes operator"
  | .G => "always operator"
  | .X => "next operator"
  | .strongX => "strong next operator"
  | .U => "until operator"
  | .R => "release operator"
  | .W => "weak until operator"
  | .M => "strong release operator"
  | .xrep => "X[.] operator"
  | .frep => "F[.] operator"
  | .grep => "G[.] operator"
  | .sqClose => "closing bracket"
  | .sqStrongClose => "closing !]"
  | .sqNum _ => "number for square bracket operator"
  | .sqSep => "separator for square bracket operator"
  | .sqUnbounded => "unbounded mark"
  | .postNeg => "negative suffix"
  | .postPos => "positive suffix"
  | .braceOpen => "opening brace"
  | .braceClose => "closing brace"
  | .braceBangClose => "closing brace-bang"
  | .uconcat => "universal concat operator"
  | .econcat => "existential concat operator"
  | .uconcatNono => "universal non-overlapping concat operator"
  | .econcatNono => "existential non-overlapping concat operator"
  | .concat => "concat operator"
  | .fusion => "fusion operator"
  | .bstar => "bracket star operator"
  | .plus => "plus operator"
  | .starOpen => "opening bracket for star operator"
  | .bfstar => "bracket fusion-star operator"
  | .fplus => "fusion-plus operator"
  | .fstarOpen => "opening bracket for fusion-star operator"
  | .equalOpen => "opening bracket for equal operator"
  | .gotoOpen => "opening bracket for goto operator"
  | .delayN _ => "SVA delay operator"
  | .delayPlus => "##[+] operator"
  | .delayStar => "##[*] operator"
  | .delayOpen => "opening bracket for SVA delay operator"
  | .firstMatch => "first_match"
  | .ap _ => "atomic proposition"
  | .eof => "end of formula"
  | .other c => s!"'{c}'"
  | .unsupported w => w

/-- Flex start conditions. -/
inductive Mode where
  | initial | notProp | sqbracket
  deriving DecidableEq, Inhabited

/-- A token, with the character offset where it starts. -/
structure PTok where
  tok : Tok
  pos : Nat
  deriving Inhabited

/-- A candidate match: matched length (for the longest-match rule),
consumed length (differs only for flex's `yyless`), token, new mode. -/
structure Cand where
  len : Nat
  consumed : Nat
  tok : Tok
  mode : Mode

/-- `s` is a prefix of `cs`. -/
def isPrefix (s : List Char) (cs : List Char) : Bool :=
  match s, cs with
  | [], _ => true
  | _, [] => false
  | a :: s', c :: cs' => a == c && isPrefix s' cs'

/-- The longest of the literals `ss` (as character lists) that prefixes
`cs`. -/
def litMatch (ss : List (List Char)) (cs : List Char) : Option Nat :=
  ss.foldl (fun best l =>
    if isPrefix l cs then
      match best with
      | some b => if l.length > b then some l.length else best
      | none => some l.length
    else best) none

/-- `s` prefixes `cs`, ignoring the case of ASCII letters. -/
def isPrefixCI (s : List Char) (cs : List Char) : Bool :=
  match s, cs with
  | [], _ => true
  | _, [] => false
  | a :: s', c :: cs' => a.toLower == c.toLower && isPrefixCI s' cs'

def boxes : List String := ["[]", "□", "⬜", "◻"]
def diamonds : List String := ["<>", "◇", "⋄", "♢"]
def arrowsL : List String := ["->", "-->", "→", "⟶"]
def darrowsL : List String := ["=>", "⇒", "⟹"]

/-- All concatenations of a string from `a` with one from `b`. -/
def concatAll (a b : List String) : List String :=
  a.flatMap fun x => b.map fun y => x ++ y

def isAlnum (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.'

/-- Length of the longest prefix of characters satisfying `p`. -/
def spanLen (p : Char → Bool) : List Char → Nat
  | [] => 0
  | c :: cs => if p c then spanLen p cs + 1 else 0

/-- The scanner's whitespace class `[ \t\n\r]`. -/
def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- `L` followed by optional whitespace and then `rest`; the matched length. -/
def opBracket (L : Char) (rest : List Char) (cs : List Char) : Option Nat :=
  match cs with
  | c :: cs' =>
      if c == L then
        let w := spanLen isWs cs'
        if isPrefix rest (cs'.drop w) then some (1 + w + rest.length)
        else none
      else none
  | [] => none

/-- Atomic propositions in `INITIAL`:
`[a-zA-EH-WYZ_.][a-zA-Z0-9_.]* | [FGX][0-9][a-zA-Z0-9_.]*`. -/
def apInitial (cs : List Char) : Option Nat :=
  match cs with
  | c :: rest =>
      if (c.isAlpha || c == '_' || c == '.') && c != 'F' && c != 'G' && c != 'X' then
        some (1 + spanLen isAlnum rest)
      else if c == 'F' || c == 'G' || c == 'X' then
        match rest with
        | d :: rest' => if d.isDigit then some (2 + spanLen isAlnum rest') else none
        | [] => none
      else none
  | [] => none

/-- Atomic propositions in `not_prop`: they may not start with `F G X M U R
V W`, and their second character may not be `F G X`. -/
def apNotProp (cs : List Char) : Option Nat :=
  let first (c : Char) := (c.isAlpha || c == '_' || c == '.') &&
    !("FGXMURVW".toList.contains c)
  let second (c : Char) := isAlnum c && !("FGX".toList.contains c)
  match cs with
  | c :: rest =>
      if first c then
        match rest with
        | d :: rest' => if second d then some (2 + spanLen isAlnum rest') else some 1
        | [] => some 1
      else none
  | [] => none

/-- Literal rules, in the order of `scantl.ll`: strings, token, new mode. -/
def literalRules : List (List String × Tok × Mode) :=
  [ (["("], .lpar, .initial),
    ([")"], .rpar, .notProp),
    (["{"], .braceOpen, .initial),
    (["}"], .braceClose, .notProp),
    ([","], .other ',', .initial),
    (["!", "~", "¬"], .not, .initial),
    (["first_match"], .firstMatch, .initial),
    (["##[+]"], .delayPlus, .initial),
    (["##[*]"], .delayStar, .initial),
    (["##["], .delayOpen, .sqbracket),
    (concatAll boxes arrowsL ++ ["|->", "|-->", "|→", "|⟶", "↦"], .uconcat, .initial),
    (concatAll diamonds arrowsL, .econcat, .initial),
    (concatAll boxes darrowsL ++ ["|=>", "|⇒", "|⟹", "⤇"], .uconcatNono, .initial),
    (concatAll diamonds darrowsL, .econcatNono, .initial),
    ([";"], .concat, .initial),
    ([":"], .fusion, .initial),
    (["*"], .star, .initial),
    (["[*]"], .bstar, .initial),
    (["[+]"], .plus, .initial),
    (["[*"], .starOpen, .sqbracket),
    (["[:*]"], .bfstar, .initial),
    (["[:+]"], .fplus, .initial),
    (["[:*"], .fstarOpen, .sqbracket),
    (["[="], .equalOpen, .sqbracket),
    (arrowsL.map ("[" ++ ·), .gotoOpen, .sqbracket),
    (["||", "|", "+", "\\/", "∨", "∪"], .or, .initial),
    (["&&", "/\\", "∧", "∩"], .and, .initial),
    (["&"], .shortAnd, .initial),
    (["^", "xor", "⊕"], .xor, .initial),
    (arrowsL ++ darrowsL, .implies, .initial),
    (["<->", "<-->", "↔", "<=>", "⇔"], .equiv, .initial)
  ]

/-- The later literal rules (after `X[`-style rules). -/
def literalRules2 : List (List String × Tok × Mode) :=
  [ (["F"] ++ diamonds, .F, .initial),
    (["G"] ++ boxes, .G, .initial),
    (["U"], .U, .initial),
    (["R", "V"], .R, .initial),
    (["X", "()", "○", "◯"], .X, .initial),
    (["Ⓧ"], .strongX, .initial),
    (["W"], .W, .initial),
    (["M"], .M, .initial),
    (["∃", "\\exists", "∀", "\\forall"], .unsupported "quantifier", .initial)
  ]

/-- The literal rules with their strings as character lists, computed
once rather than on every token. -/
def charRules (rules : List (List String × Tok × Mode)) : List (List (List Char) × Tok × Mode) :=
  rules.map fun (ss, t, m) => (ss.map String.toList, t, m)

/-- `literalRules` as character lists. -/
def literalChars : List (List (List Char) × Tok × Mode) := charRules literalRules

/-- `literalRules2` as character lists. -/
def literalChars2 : List (List (List Char) × Tok × Mode) := charRules literalRules2

/-- Candidates in `INITIAL` and `not_prop`, in rule order. -/
def candidates (mode : Mode) (cs : List Char) : List Cand :=
  let lits (rules : List (List (List Char) × Tok × Mode)) : List Cand :=
    rules.filterMap fun (ss, t, m) =>
      (litMatch ss cs).map fun n => ⟨n, n, t, m⟩
  let constT : List Cand :=
    (if isPrefix "1".toList cs then [⟨1, 1, .tt, .initial⟩] else []) ++
    (if isPrefixCI "true".toList cs then [⟨4, 4, .tt, .initial⟩] else [])
  let constF : List Cand :=
    (if isPrefix "0".toList cs then [⟨1, 1, .ff, .initial⟩] else []) ++
    (if isPrefixCI "false".toList cs then [⟨5, 5, .ff, .initial⟩] else [])
  let yyless (L : Char) (t : Tok) : List Cand :=
    match opBracket L "[]".toList cs with
    | some n => [⟨n, 1, t, .initial⟩]
    | none => []
  let rep (L : Char) (t : Tok) : List Cand :=
    match opBracket L "[".toList cs with
    | some n => [⟨n, n, t, .sqbracket⟩]
    | none => []
  let post : List Cand :=
    (match litMatch (["=0", "\u0305", "\u0304"].map String.toList) cs with
     | some n => [⟨n, n, .postNeg, mode⟩]
     | none => []) ++
    (if isPrefix "=1".toList cs then [⟨2, 2, .postPos, mode⟩] else [])
  let braceBang : List Cand :=
    match cs with
    | '}' :: rest =>
        let w := spanLen (fun c => c == ' ' || c == '\t') rest
        match rest.drop w with
        | '!' :: _ => [⟨w + 2, w + 2, .braceBangClose, .notProp⟩]
        | _ => []
    | _ => []
  let delay : List Cand :=
    match cs with
    | '#' :: '#' :: rest =>
        let n := spanLen Char.isDigit rest
        if n > 0 then
          let v := (rest.take n).foldl (fun acc d => acc * 10 + (d.toNat - '0'.toNat)) 0
          [⟨n + 2, n + 2, .delayN v, mode⟩]
        else []
    | _ => []
  let ap : List Cand :=
    let m := if mode == .initial then apInitial cs else apNotProp cs
    match m with
    | some n => [⟨n, n, .ap (String.ofList (cs.take n)), .notProp⟩]
    | none => []
  let any : List Cand :=
    match cs with
    | c :: _ => [⟨1, 1, .other c, mode⟩]
    | [] => []
  -- `ap` must come before the catch-all, after every operator rule
  lits (literalChars.take 2) ++ braceBang ++ constT ++ constF ++ lits (literalChars.drop 2) ++
    delay ++
    yyless 'X' .X ++ yyless 'F' .F ++ yyless 'G' .G ++
    rep 'X' .xrep ++ rep 'F' .frep ++ rep 'G' .grep ++
    lits literalChars2 ++ post ++ ap ++ any

/-- Candidates in `sqbracket`. -/
def sqCandidates (cs : List Char) : List Cand :=
  let lit (ss : List String) (t : Tok) (m : Mode) : List Cand :=
    match litMatch (ss.map String.toList) cs with
    | some n => [⟨n, n, t, m⟩]
    | none => []
  let num : List Cand :=
    let n := spanLen Char.isDigit cs
    if n > 0 then
      let v := (cs.take n).foldl (fun acc d => acc * 10 + (d.toNat - '0'.toNat)) 0
      [⟨n, n, .sqNum v, .sqbracket⟩]
    else []
  let any : List Cand :=
    match cs with
    | c :: _ => [⟨1, 1, .other c, .sqbracket⟩]
    | [] => []
  lit ["]"] .sqClose .initial ++ lit ["!]"] .sqStrongClose .initial ++ num ++
    lit [",", "..", ":", "to"] .sqSep .sqbracket ++
    lit ["$", "inf"] .sqUnbounded .sqbracket ++ any

/-- The longest candidate; the first one on a tie. -/
def best : List Cand → Option Cand
  | [] => none
  | c :: cs =>
      match best cs with
      | some b => if b.len > c.len then some b else some c
      | none => some c

/-- Skip a (nested) comment whose opening `/*` has been consumed; returns
the remaining input and the number of characters skipped, or `none` for an
unclosed comment. -/
def skipComment : Nat → Nat → List Char → Option (List Char × Nat)
  | _, _, [] => none
  | 0, _, _ => none
  | fuel + 1, level, cs =>
      if isPrefix "/*".toList cs then
        (skipComment fuel (level + 1) (cs.drop 2)).map fun (r, n) => (r, n + 2)
      else if isPrefix "*/".toList cs then
        if level ≤ 1 then some (cs.drop 2, 2)
        else (skipComment fuel (level - 1) (cs.drop 2)).map fun (r, n) => (r, n + 2)
      else
        (skipComment fuel level (cs.drop 1)).map fun (r, n) => (r, n + 1)

/-- Read a double-quoted proposition whose opening quote has been consumed;
`\c` stands for `c`.  Returns the name, the rest and the characters
consumed, or `none` if the string is not closed. -/
def readString : List Char → Option (String × List Char × Nat)
  | [] => none
  | '"' :: rest => some ("", rest, 1)
  | '\\' :: c :: rest =>
      (readString rest).map fun (s, r, n) => (String.singleton c ++ s, r, n + 2)
  | c :: rest =>
      (readString rest).map fun (s, r, n) => (String.singleton c ++ s, r, n + 1)

/-- An error message with the offset it refers to. -/
structure LexError where
  pos : Nat
  msg : String

/-- Scan a whole formula. -/
def scan (input : String) : Except LexError (List PTok) :=
  go input.toList input.length 0 .initial []
where
  go (cs : List Char) (fuel pos : Nat) (mode : Mode) (acc : List PTok) :
      Except LexError (List PTok) :=
    match fuel with
    | 0 => .ok (acc.reverse ++ [⟨.eof, pos⟩])
    | fuel + 1 =>
      match cs with
      | [] => .ok (acc.reverse ++ [⟨.eof, pos⟩])
      | c :: rest =>
        if isWs c then go rest fuel (pos + 1) mode acc
        else if isPrefix "/*".toList cs then
          match skipComment (cs.length + 1) 1 (cs.drop 2) with
          | some (r, n) => go r fuel (pos + 2 + n) mode acc
          | none => .error ⟨pos, "unclosed comment"⟩
        else if c == '"' && mode != .sqbracket then
          match readString rest with
          | some (s, r, n) => go r fuel (pos + 1 + n) .notProp (⟨.ap s, pos⟩ :: acc)
          | none => .error ⟨pos, "unclosed string"⟩
        else
          let cands := if mode == .sqbracket then sqCandidates cs else candidates mode cs
          match best cands with
          | some b =>
              if b.consumed = 0 then .error ⟨pos, "internal scanner error"⟩
              else go (cs.drop b.consumed) fuel (pos + b.consumed) b.mode (⟨b.tok, pos⟩ :: acc)
          | none => .error ⟨pos, "internal scanner error"⟩

end Front
end Ltl2tgba
