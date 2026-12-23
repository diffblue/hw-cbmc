/-
  A matcher for POSIX extended regular expressions (`regcomp` with
  `REG_EXTENDED`, as called by the DPI library of the UVM), used for the
  built-in DPI imports `uvm_re_match` and `uvm_dpi_regexec` (35.5).

  Supported: literals, `.`, bracket expressions (ranges, negation,
  `[:class:]`), anchors `^` and `$`, grouping `( )`, alternation `|`, the
  repetitions `*`, `+`, `?`, `{m}`, `{m,}`, `{m,n}`, and the escapes
  `\w \W \s \S \b \B \< \>` (as in glibc); any other escaped character
  stands for itself.  As in glibc, a repetition without a preceding
  expression is an error and an unmatched `)` is an ordinary character.
  Not supported: back-references, equivalence classes and collating
  symbols in brackets (these are errors), and the leftmost-longest rule
  (only whether a match exists is computed, as `regexec` with no
  sub-matches does).  Matching computes the set of positions where a
  match from a given position can end, so it needs no backtracking.
-/
namespace SV.Sim

/-- An item of a bracket expression. -/
inductive ReItem where
  | ch (c : Char)
  | rng (lo hi : Char)
  | cls (name : String)
  deriving Inhabited

inductive Re where
  | empty
  | chr (c : Char)
  | any
  | set (neg : Bool) (items : List ReItem)
  | bol
  | eol
  /-- `\w \W \s \S` -/
  | esc (c : Char)
  /-- `\b \B \< \>` -/
  | wordb (c : Char)
  | cat (rs : List Re)
  | alt (rs : List Re)
  /-- repetition between `lo` and `hi` (`none`: unbounded) times -/
  | rep (r : Re) (lo : Nat) (hi : Option Nat)
  deriving Inhabited

/-- Error codes of glibc's `regcomp`. -/
def reBadPat : Nat := 2
def reECollate : Nat := 3
def reECType : Nat := 4
def reEEscape : Nat := 5
def reEBrack : Nat := 7
def reEParen : Nat := 8
def reEBrace : Nat := 9
def reBadBr : Nat := 10
def reERange : Nat := 11
def reBadRpt : Nat := 13
def reESize : Nat := 15

def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_'

def classMatch (n : String) (c : Char) : Bool :=
  match n with
  | "alpha" => c.isAlpha
  | "digit" => c.isDigit
  | "alnum" => c.isAlphanum
  | "upper" => c.isUpper
  | "lower" => c.isLower
  | "space" => c == ' ' || (c.toNat ≥ 9 && c.toNat ≤ 13)
  | "blank" => c == ' ' || c == '\t'
  | "punct" => c.toNat > 32 && c.toNat < 127 && !c.isAlphanum
  | "print" => c.toNat ≥ 32 && c.toNat < 127
  | "graph" => c.toNat > 32 && c.toNat < 127
  | "cntrl" => c.toNat < 32 || c.toNat == 127
  | "xdigit" => c.isDigit || (c ≥ 'a' && c ≤ 'f') || (c ≥ 'A' && c ≤ 'F')
  | _ => false

def validClass (n : String) : Bool :=
  ["alpha", "digit", "alnum", "upper", "lower", "space", "blank", "punct", "print",
   "graph", "cntrl", "xdigit"].contains n

/-- Parse a bracket expression; `i` is the index after `[`.  Returns the
expression and the index after `]`.  Each item takes at least one
character, so `s.size + 1` steps suffice. -/
def parseBracket (s : Array Char) (i : Nat) : Except Nat (Re × Nat) := do
  let mut i := i
  let mut neg := false
  if s[i]? == some '^' then
    neg := true
    i := i + 1
  let mut items : Array ReItem := #[]
  let mut first := true
  for _ in [0:s.size + 1] do
    let some c := s[i]? | throw reEBrack
    if c == ']' && !first then
      return (.set neg items.toList, i + 1)
    first := false
    if c == '[' && (s[i + 1]? == some ':' || s[i + 1]? == some '.' || s[i + 1]? == some '=') then
      let d := s[i + 1]!
      -- find the closing `d]`
      let mut j := i + 2
      let mut name := ""
      let mut found := false
      for _ in [0:s.size] do
        if j + 1 ≥ s.size then break
        if s[j]! == d && s[j + 1]! == ']' then
          found := true
          break
        name := name.push s[j]!
        j := j + 1
      if !found then throw reEBrack
      if d != ':' then throw reECollate
      if !validClass name then throw reECType
      items := items.push (.cls name)
      i := j + 2
      continue
    -- a range `c-d`, unless the `-` is last
    if s[i + 1]? == some '-' && s[i + 2]? != some ']' && s[i + 2]?.isSome then
      let hi := s[i + 2]!
      if hi.toNat < c.toNat then throw reERange
      items := items.push (.rng c hi)
      i := i + 3
    else
      items := items.push (.ch c)
      i := i + 1
  throw reEBrack

/-- Parse a decimal number at `i`: the value and the index after it. -/
def parseNum (s : Array Char) (i : Nat) : Option (Nat × Nat) := Id.run do
  let mut j := i
  let mut n := 0
  for _ in [0:s.size] do
    if j < s.size && s[j]!.isDigit then
      n := n * 10 + (s[j]!.toNat - 48)
      j := j + 1
    else break
  if j == i then none else some (n, j)

/-- Parse an interval `{m}`, `{m,}`, `{m,n}` after the `{` at index `i-1`:
the bounds and the index after `}`; `none` if it is not an interval. -/
def parseInterval (s : Array Char) (i : Nat) : Option (Nat × Option Nat × Nat) := do
  let (lo, j) ← parseNum s i
  match s[j]? with
  | some '}' => some (lo, some lo, j + 1)
  | some ',' =>
    match s[j + 1]? with
    | some '}' => some (lo, none, j + 2)
    | _ =>
      let (hi, k) ← parseNum s (j + 1)
      if s[k]? == some '}' then some (lo, some hi, k + 1) else none
  | _ => none

/-! The parser is recursive descent; the first argument is fuel.  A
group costs three levels (`parseAlt`, `parseBranch`, `parseAtom`) and
takes at least one character, so `reParseFuel` levels suffice and the
fuel never runs out. -/

def reParseFuel (s : Array Char) : Nat := 3 * (s.size + 2)

mutual
def parseAlt : Nat → Array Char → Nat → Nat → Except Nat (Re × Nat)
  | 0, _, _, _ => throw reESize
  | f + 1, s, i, depth => do
    let (b, i) ← parseBranch f s i depth
    let mut bs := #[b]
    let mut i := i
    for _ in [0:s.size] do
      if s[i]? != some '|' then break
      let (b, j) ← parseBranch f s (i + 1) depth
      bs := bs.push b
      i := j
    return (if bs.size == 1 then bs[0]! else .alt bs.toList, i)

def parseBranch : Nat → Array Char → Nat → Nat → Except Nat (Re × Nat)
  | 0, _, _, _ => throw reESize
  | f + 1, s, i, depth => do
    let mut i := i
    let mut ps : Array Re := #[]
    -- each atom and each repetition operator takes at least one character
    for _ in [0:s.size + 1] do
      match s[i]? with
      | none => break
      | some '|' => break
      | some ')' => if depth > 0 then break
      | _ => pure ()
      let (a, j) ← parseAtom f s i depth
      i := j
      let mut a := a
      -- repetitions
      for _ in [0:s.size + 1] do
        match s[i]? with
        | some '*' => a := .rep a 0 none; i := i + 1
        | some '+' => a := .rep a 1 none; i := i + 1
        | some '?' => a := .rep a 0 (some 1); i := i + 1
        | some '{' =>
          match parseInterval s (i + 1) with
          | some (lo, hi, j) =>
            if lo > 255 || hi.any (· > 255) then throw reESize
            if hi.any (· < lo) then throw reBadBr
            a := .rep a lo hi
            i := j
          | none => break
        | _ => break
      ps := ps.push a
    return (if ps.size == 1 then ps[0]! else if ps.isEmpty then .empty else .cat ps.toList, i)

def parseAtom : Nat → Array Char → Nat → Nat → Except Nat (Re × Nat)
  | 0, _, _, _ => throw reESize
  | f + 1, s, i, depth => do
    let some c := s[i]? | throw reBadPat
    match c with
    | '*' | '+' | '?' => throw reBadRpt
    | '(' =>
      let (r, j) ← parseAlt f s (i + 1) (depth + 1)
      if s[j]? != some ')' then throw reEParen
      return (r, j + 1)
    | '[' => parseBracket s (i + 1)
    | '.' => return (.any, i + 1)
    | '^' => return (.bol, i + 1)
    | '$' => return (.eol, i + 1)
    | '\\' =>
      let some d := s[i + 1]? | throw reEEscape
      if d == 'w' || d == 'W' || d == 's' || d == 'S' then return (.esc d, i + 2)
      if d == 'b' || d == 'B' || d == '<' || d == '>' then return (.wordb d, i + 2)
      if d.isDigit && d != '0' then throw reBadPat  -- back-references
      return (.chr d, i + 2)
    | c => return (.chr c, i + 1)
end

/-- Compile an extended regular expression; the error is a glibc error
code of `regcomp`. -/
def Re.compile (p : String) : Except Nat Re := do
  let s := p.toList.toArray
  let (r, i) ← parseAlt (reParseFuel s) s 0 0
  -- the parser stops at an unmatched `)` only at depth > 0
  if i < s.size then throw reEParen
  return r

def itemMatch (c : Char) : ReItem → Bool
  | .ch d => c == d
  | .rng lo hi => lo ≤ c && c ≤ hi
  | .cls n => classMatch n c

/-- The positions in `ps`, without duplicates. -/
def reDedup (ps : List Nat) : List Nat := ps.eraseDups

/-- The union of `acc` with the positions that one more iteration
reaches from it, `k` times. -/
def reClosure (step : List Nat → List Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | k + 1, acc => reClosure step k (reDedup (acc ++ step acc))

/-- `step` applied `n` times. -/
def reIter (step : List Nat → List Nat) : Nat → List Nat → List Nat
  | 0, ps => ps
  | n + 1, ps => reIter step n (step ps)

/-- A single-character item at position `i`: `[i + 1]` if it matches. -/
def reOne (s : Array Char) (i : Nat) (p : Char → Bool) : List Nat :=
  match s[i]? with
  | some c => if p c then [i + 1] else []
  | none => []

mutual
/-- The positions where a match of `r` from position `i` of `s` can
end. -/
def reEnds (s : Array Char) : Re → Nat → List Nat
  | .empty, i => [i]
  | .chr c, i => reOne s i (· == c)
  | .any, i => if i < s.size then [i + 1] else []
  | .set neg items, i => reOne s i fun c => items.any (itemMatch c) != neg
  | .esc d, i => reOne s i fun c =>
    match d with
    | 'w' => isWordChar c
    | 'W' => !isWordChar c
    | 's' => classMatch "space" c
    | _ => !classMatch "space" c
  | .bol, i => if i == 0 then [i] else []
  | .eol, i => if i == s.size then [i] else []
  | .wordb d, i =>
    let before := i > 0 && isWordChar s[i - 1]!
    let after := i < s.size && isWordChar s[i]!
    let ok := match d with
      | 'b' => before != after
      | 'B' => before == after
      | '<' => !before && after
      | _ => before && !after
    if ok then [i] else []
  | .cat rs, i => reEndsCat s rs [i]
  | .alt rs, i => reDedup (reEndsAlt s rs i)
  | .rep r lo hi, i =>
    let step (ps : List Nat) : List Nat := reDedup (ps.flatMap (reEnds s r))
    -- the ends after exactly `lo` iterations, then the union with the
    -- ends of more iterations: up to `hi`, or until nothing new is
    -- reached (at most `s.size + 1` positions)
    let atLo := reIter step lo [i]
    let more := match hi with
      | some h => min (h - lo) (s.size + 1)
      | none => s.size + 1
    reClosure step more atLo

/-- The ends of the concatenation `rs` from the positions `ps`. -/
def reEndsCat (s : Array Char) : List Re → List Nat → List Nat
  | [], ps => ps
  | r :: rest, ps => reEndsCat s rest (reDedup (ps.flatMap (reEnds s r)))

/-- The ends of the alternatives `rs` from position `i`. -/
def reEndsAlt (s : Array Char) : List Re → Nat → List Nat
  | [], _ => []
  | r :: rest, i => reEnds s r i ++ reEndsAlt s rest i
end

/-- Does `r` match somewhere in `str` (as `regexec` does)? -/
def Re.search (r : Re) (str : String) : Bool :=
  let s := str.toList.toArray
  (List.range (s.size + 1)).any fun i => !(reEnds s r i).isEmpty

end SV.Sim
