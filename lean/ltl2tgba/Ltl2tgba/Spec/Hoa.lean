/-
Module: Specification — reading HOA text

What a text in the HOA format (https://adl.github.io/hoaf/, version 1,
and `HOA: v1.1`) denotes, for the part of the format that describes an
`Aut` of `Spec/Omega.lean`: one start state, explicit transition labels,
acceptance marks on states or edges, and an Emerson-Lei acceptance
condition.  `Hoa.read` is a reader for that part, written after the
grammar of the format and independently of our printer
(`Front/Print.lean`); `Proof/HoaPrint.lean` proves that it reads the
printed text of an automaton back as that automaton.

The reader works in two steps, as the format is defined:

* `lex` splits the text into the format's tokens: header names (`AP:`),
  identifiers, the Booleans `t` and `f`, integers, double-quoted strings
  (`\c` stands for `c`), the punctuation `( ) [ ] { } ! & |`, and
  `--BODY--`, `--END--`, `--ABORT--`.  White space and (nested) `/* */`
  comments separate tokens.  Identifiers may contain `.`, which is
  needed for the version `v1.1`.
* `parse` reads the token list: the header items up to `--BODY--` (each
  item is a header name and the tokens up to the next header name), then
  the states up to `--END--`.  It requires the items `HOA:` (first),
  `States:`, one `Start:` with one state, `AP:` with as many names as it
  announces, and `Acceptance:`; it reads `name:` and `properties:`
  (several `properties:` items add up); it checks the arguments of
  `acc-name:` against the grammar and otherwise ignores it (the
  condition is given by `Acceptance:`); it ignores other items whose name
  starts with a lowercase letter and rejects any other item.  A state is
  `State: n`, an optional name string, an optional mark set `{i j …}`,
  then its edges `[label] dst {i j …}`, the mark set being optional.
  Label expressions and acceptance conditions are read with the
  precedence of the format: `!` binds tighter than `&`, which binds
  tighter than `|`; `Inf(!i)` and `Fin(!i)` are not supported.
  States not listed have no edges; listing a state twice is an error, as
  are a start state, edge destination or state number not below
  `States:`, and a mark or acceptance set not below the number of sets of
  `Acceptance:`.

The reader rejects the rest of the format (aliases, implicit labels,
state labels, several start states, universal branching), which our
printer never writes.

`PropHolds` is what each property of the `properties:` line claims, for
the properties the format specifies and that our printer may write;
every other property claims `False`.
-/

import Ltl2tgba.Spec.Omega

namespace Ltl2tgba
namespace Hoa

/-! ## Tokens -/

/-- The tokens of the HOA format. -/
inductive Token where
  /-- A header name such as `States:` (without the colon). -/
  | header (name : String)
  | ident (s : String)
  | bool (b : Bool)
  | int (n : Nat)
  /-- A double-quoted string, after removing the escapes. -/
  | str (s : String)
  | lparen | rparen | lbrack | rbrack | lbrace | rbrace
  | not | and | or
  | body | «end» | abort
  deriving DecidableEq, Repr, Inhabited

/-- White space. -/
def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- The first character of an identifier or header name. -/
def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'

/-- The other characters of an identifier or header name. -/
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '-' || c == '.'

/-- A word read as an identifier: `t` and `f` are the Booleans. -/
def word (w : List Char) : Token :=
  if w = ['t'] then .bool true else if w = ['f'] then .bool false else .ident (String.ofList w)

/-- The characters of a double-quoted string up to its closing quote (the
opening one already read), with `\c` read as `c`, and the text after it. -/
def takeString : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: r => some ([], r)
  | '\\' :: c :: r => (takeString r).map fun (s, r') => (c :: s, r')
  | c :: r => (takeString r).map fun (s, r') => (c :: s, r')

/-- The text after a comment whose opening `/*` is already read, at
nesting depth `d + 1`. -/
def skipComment : Nat → List Char → Option (List Char)
  | 0, '*' :: '/' :: r => some r
  | d + 1, '*' :: '/' :: r => skipComment d r
  | d, '/' :: '*' :: r => skipComment (d + 1) r
  | d, _ :: r => skipComment d r
  | _, [] => none

theorem takeString_length {cs s r : List Char} (h : takeString cs = some (s, r)) :
    r.length < cs.length + 1 := by
  fun_induction takeString cs generalizing s r with
  | case1 => simp at h
  | case2 r' => simp at h; obtain ⟨-, rfl⟩ := h; simp; omega
  | case3 c r' ih =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨s', r''⟩, h1, h2⟩ := h
    cases h2; have := ih h1; simp; omega
  | case4 c r' _ _ ih =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨s', r''⟩, h1, h2⟩ := h
    cases h2; have := ih h1; simp; omega

theorem skipComment_length {d : Nat} {cs r : List Char} (h : skipComment d cs = some r) :
    r.length < cs.length := by
  fun_induction skipComment d cs
  all_goals first
    | (simp at h; subst h; simp; omega)
    | (rename_i ih; have := ih h; simp; omega)
    | simp at h

theorem dropWhile_length (p : Char → Bool) (cs : List Char) :
    (cs.dropWhile p).length ≤ cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih => rw [List.dropWhile_cons]; split <;> simp <;> omega

/-- The tokens of a text, or `none` if it contains a character that
starts no token. -/
def lex (cs : List Char) : Option (List Token) :=
  match cs with
  | [] => some []
  | c :: cs =>
    if isSpace c then lex cs
    else if c.isDigit then
      (.int (Nat.ofDigitChars 10 (c :: cs.takeWhile Char.isDigit) 0) :: ·) <$>
        lex (cs.dropWhile Char.isDigit)
    else if isIdStart c then
      -- an identifier immediately followed by `:` is a header name
      match _h : cs.dropWhile isIdChar with
      | ':' :: r => (.header (String.ofList (c :: cs.takeWhile isIdChar)) :: ·) <$> lex r
      | r => (word (c :: cs.takeWhile isIdChar) :: ·) <$> lex r
    else if c = '"' then
      match _h : takeString cs with
      | some (s, r) => (.str (String.ofList s) :: ·) <$> lex r
      | none => none
    else if c = '/' ∧ cs.head? = some '*' then
      match _h : skipComment 0 cs.tail with
      | some r => lex r
      | none => none
    else if c = '-' then
      if "-BODY--".toList.isPrefixOf cs then (.body :: ·) <$> lex (cs.drop 7)
      else if "-END--".toList.isPrefixOf cs then (.end :: ·) <$> lex (cs.drop 6)
      else if "-ABORT--".toList.isPrefixOf cs then (.abort :: ·) <$> lex (cs.drop 8)
      else none
    else
      let punct : Option Token :=
        if c = '(' then some .lparen else if c = ')' then some .rparen
        else if c = '[' then some .lbrack else if c = ']' then some .rbrack
        else if c = '{' then some .lbrace else if c = '}' then some .rbrace
        else if c = '!' then some .not else if c = '&' then some .and
        else if c = '|' then some .or else none
      match punct with
      | some t => (t :: ·) <$> lex cs
      | none => none
termination_by cs.length
decreasing_by
  all_goals first
    | (simp <;> omega)
    | (have := dropWhile_length isIdChar cs; simp_all <;> omega)
    | (have := dropWhile_length Char.isDigit cs; simp <;> omega)
    | (have := takeString_length (by assumption); simp <;> omega)
    | (have := skipComment_length (by assumption); have := List.length_tail (l := cs); simp <;> omega)

/-! ## Expressions -/

/-- How to read the expressions of one kind (labels, acceptance
conditions): the atoms other than parentheses and negation, the
operators, and the negation if the kind has one. -/
structure ExprSyntax (α : Type) where
  atom : List Token → Option (α × List Token)
  and : α → α → α
  or : α → α → α
  neg : Option (α → α)

section
variable {α : Type} (S : ExprSyntax α)

mutual
/-- An atom: `(e)`, `!a` when the kind has negation, or `S.atom`.  The
fuel bounds the depth of the recursion; it can only make reading fail. -/
def pAtom : Nat → List Token → Option (α × List Token)
  | 0, _ => none
  | n + 1, .lparen :: ts =>
    match pDisj n ts with
    | some (e, .rparen :: r) => some (e, r)
    | _ => none
  | n + 1, .not :: ts =>
    match S.neg with
    | some f => (pAtom n ts).map fun (e, r) => (f e, r)
    | none => none
  | _ + 1, ts => S.atom ts

/-- Atoms separated by `&`. -/
def pConj : Nat → List Token → Option (α × List Token)
  | 0, _ => none
  | n + 1, ts =>
    match pAtom n ts with
    | some (e, .and :: r) => (pConj n r).map fun (f, r') => (S.and e f, r')
    | some (e, r) => some (e, r)
    | none => none

/-- Conjunctions separated by `|`. -/
def pDisj : Nat → List Token → Option (α × List Token)
  | 0, _ => none
  | n + 1, ts =>
    match pConj n ts with
    | some (e, .or :: r) => (pDisj n r).map fun (f, r') => (S.or e f, r')
    | some (e, r) => some (e, r)
    | none => none
end

/-- An expression that is the whole token list.  The fuel suffices for
every expression (each level of the recursion reads a token, or passes
from `pDisj` to `pConj` to `pAtom`). -/
def parseExpr (ts : List Token) : Option α :=
  match pDisj S (3 * ts.length + 2) ts with
  | some (e, []) => some e
  | _ => none

end

/-- Label expressions: integers are propositions, `t` and `f`. -/
def labelSyntax : ExprSyntax Label where
  atom
    | .int i :: r => some (.ap i, r)
    | .bool true :: r => some (.tt, r)
    | .bool false :: r => some (.ff, r)
    | _ => none
  and := .and
  or := .or
  neg := some .not

/-- Acceptance conditions: `Inf(i)`, `Fin(i)`, `t` and `f`. -/
def accSyntax : ExprSyntax AccCond where
  atom
    | .ident "Inf" :: .lparen :: .int i :: .rparen :: r => some (.inf i, r)
    | .ident "Fin" :: .lparen :: .int i :: .rparen :: r => some (.fin i, r)
    | .bool true :: r => some (.t, r)
    | .bool false :: r => some (.f, r)
    | _ => none
  and := .and
  or := .or
  neg := none

/-! ## Structure -/

/-- Split a token list before every token satisfying `p`: the tokens
before the first such token, and the groups that start with one. -/
def groups (p : Token → Bool) : List Token → List Token × List (List Token)
  | [] => ([], [])
  | t :: ts =>
    let (pre, gs) := groups p ts
    if p t then ([], (t :: pre) :: gs) else (t :: pre, gs)

/-- Whether a token is a header name. -/
def Token.isHeader : Token → Bool
  | .header _ => true
  | _ => false

/-- The header items (or the states of the body): each header name with
the tokens up to the next one; `none` if tokens precede the first. -/
def items (ts : List Token) : Option (List (String × List Token)) :=
  match groups Token.isHeader ts with
  | ([], gs) => gs.mapM fun
      | .header h :: args => some (h, args)
      | _ => none
  | _ => none

/-- The arguments of the only item named `h`. -/
def theItem (its : List (String × List Token)) (h : String) : Option (List Token) :=
  match its.filter (·.1 == h) with
  | [(_, args)] => some args
  | _ => none

/-- An integer token list `[n]`. -/
def theInt : List Token → Option Nat
  | [.int n] => some n
  | _ => none

/-- A mark set `{i j …}`, or nothing (no marks): the whole token list. -/
def accSig : List Token → Option (List Nat)
  | [] => some []
  | .lbrace :: ts =>
    match ts.reverse with
    | .rbrace :: ms => ms.reverse.mapM fun | .int i => some i | _ => none
    | _ => none
  | _ => none

/-- An edge `[label] dst {marks}`, the whole token list. -/
def edge (ts : List Token) : Option Edge :=
  match ts with
  | .lbrack :: ts =>
    match ts.dropWhile (· != .rbrack) with
    | .rbrack :: .int d :: sig => do
      let l ← parseExpr labelSyntax (ts.takeWhile (· != .rbrack))
      let ms ← accSig sig
      pure { dst := d, label := l, marks := ms }
    | _ => none
  | _ => none

/-- The arguments of a `State:` item: the number, an optional name, the
optional marks of the state, then the edges, each starting with `[`. -/
def stateItem (args : List Token) : Option (Nat × List Nat × List Edge) :=
  match groups (· == .lbrack) args with
  | (.int q :: pre, es) => do
    let pre := match pre with
      | .str _ :: r => r
      | r => r
    let ms ← accSig pre
    let es ← es.mapM edge
    pure (q, ms, es)
  | _ => none

/-- The header names this reader knows. -/
def known : List String :=
  ["HOA", "States", "Start", "AP", "Acceptance", "acc-name", "name", "properties"]

/-- Whether a header item may be ignored: known, or its name starts with
a lowercase letter. -/
def itemOk (it : String × List Token) : Bool :=
  known.contains it.1 || (it.1.toList.head?.map Char.isLower).getD false

/-- The arguments of `acc-name:`: an identifier, then identifiers,
Booleans and integers. -/
def accNameOk : List Token → Bool
  | .ident _ :: ps => ps.all fun
      | .ident _ | .int _ | .bool _ => true
      | _ => false
  | _ => false

/-- What the header says. -/
structure Header where
  version : String
  name : Option String
  numStates : Nat
  start : Nat
  aps : List String
  numSets : Nat
  acc : AccCond
  properties : List String

/-- Read the header items. -/
def parseHeader (hdr : List Token) : Option Header := do
  let its ← items hdr
  let version ← match its with
    | ("HOA", [.ident v]) :: _ => some v
    | _ => none
  guard ((its.filter (·.1 == "HOA")).length == 1)
  guard (its.all itemOk)
  let numStates ← theInt (← theItem its "States")
  let start ← theInt (← theItem its "Start")
  let aps ← match ← theItem its "AP" with
    | .int k :: names => do
      let names ← names.mapM fun | .str s => some s | _ => none
      guard (names.length == k)
      pure names
    | _ => none
  let (numSets, acc) ← match ← theItem its "Acceptance" with
    | .int m :: cond => do pure (m, ← parseExpr accSyntax cond)
    | _ => none
  let name ← match its.filter (·.1 == "name") with
    | [] => some none
    | [(_, [.str s])] => some (some s)
    | _ => none
  guard ((its.filter (·.1 == "acc-name")).all fun it => accNameOk it.2)
  let properties ← (its.filter (·.1 == "properties")).flatMap (·.2) |>.mapM fun
    | .ident p => some p
    | _ => none
  pure { version, name, numStates, start, aps, numSets, acc, properties }

/-- Read the states of the body: number, marks and edges of each. -/
def parseBody (bdy : List Token) : Option (List (Nat × List Nat × List Edge)) := do
  let sts ← items bdy
  guard (sts.all (·.1 == "State"))
  sts.mapM fun it => stateItem it.2

/-- The automaton of a header and the states of a body: state `q` has the
marks and edges of the state numbered `q`, if listed. -/
def toAut (h : Header) (states : List (Nat × List Nat × List Edge)) : Aut :=
  let find (q : Nat) := states.find? (·.1 == q)
  { aps := h.aps, start := h.start, numSets := h.numSets, acc := h.acc
    edges := (List.range h.numStates).map fun q => ((find q).map (·.2.2)).getD []
    stateMarks := (List.range h.numStates).map fun q => ((find q).map (·.2.1)).getD []
    stateBased := h.properties.contains "state-acc" }

/-- The bounds the format requires: the start state, edge destinations
and state numbers below `States:`, marks and acceptance sets below the
number of sets. -/
def boundsOk (A : Aut) : Bool :=
  decide (A.start < A.numStates) &&
  A.edges.all (·.all fun e => decide (e.dst < A.numStates) && e.marks.all (· < A.numSets)) &&
  A.stateMarks.all (·.all (· < A.numSets)) &&
  A.acc.sets.all (· < A.numSets)

/-- The contents of a HOA text. -/
structure File where
  /-- The identifier after `HOA:`. -/
  version : String
  /-- The `name:`, if given. -/
  name : Option String
  /-- The properties of the `properties:` items, in order. -/
  properties : List String
  /-- The automaton; it has acceptance on states (`stateBased`) when the
  properties include `state-acc`. -/
  aut : Aut

/-- Read a token list: the header up to `--BODY--`, the body up to
`--END--`, nothing after it, and no `--ABORT--`. -/
def parse (ts : List Token) : Option File := do
  guard (!ts.contains .abort)
  let rest ← match ts.dropWhile (· != .body) with
    | .body :: r => some r
    | _ => none
  guard (rest.dropWhile (· != .end) == [.end])
  let h ← parseHeader (ts.takeWhile (· != .body))
  let states ← parseBody (rest.takeWhile (· != .end))
  guard (states.all (·.1 < h.numStates))
  guard ((states.map (·.1)).Nodup)
  let A := toAut h states
  guard (boundsOk A)
  pure { version := h.version, name := h.name, properties := h.properties, aut := A }

/-- Read a HOA text. -/
def read (text : String) : Option File := do
  parse (← lex text.toList)

/-! ## Properties -/

/-- What a property of the `properties:` line claims about the automaton
read.  `trans-labels` and `explicit-labels` hold by the way the reader
works (it only reads explicit transition labels); the properties the
format specifies but our printer never writes, and unknown ones, claim
`False` here. -/
def PropHolds (A : Aut) : String → Prop
  | "trans-labels" | "explicit-labels" => True
  | "state-acc" => ∀ q, q < A.numStates → ∀ e, e ∈ A.out q → e.marks = []
  | "trans-acc" => ∀ q, q < A.numStates → A.marksOf q = []
  | "complete" => A.Complete
  | "deterministic" => A.Deterministic
  | "colored" => A.Colored
  | _ => False

end Hoa
end Ltl2tgba
