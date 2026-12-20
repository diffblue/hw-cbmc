/-
Module: Plusargs

Command-line plusargs (IEEE 1800-2023 21.6): `$test$plusargs` and
`$value$plusargs`.
-/
import simulation.Value

namespace SV.Sim

/-- The text of a string argument (a string literal may be a bit vector). -/
def valStr : Val → String
  | .str s => s
  | .bv b => b.toStr
  | _ => ""

/-- The result of `$test$plusargs` and `$value$plusargs`. -/
def plusResult (b : Bool) : Val := .bv (BV.ofNat 32 (if b then 1 else 0))

/-- `$test$plusargs` (21.6): some plusarg `+ARG` starts with the text of
`s`. -/
def testPlusargs (args : List String) (s : Val) : Val :=
  plusResult (args.any fun a => a.startsWith "+" && (a.drop 1).toString.startsWith (valStr s))

/-- The conversion of a `$value$plusargs` format. -/
structure PlusFmt where
  pfx : String
  width : Nat
  conv : Char

/-- Split `"PREFIX%[0][width]c"`; the format specification ends the string. -/
def parsePlusFmt (f : String) : Option PlusFmt :=
  match f.splitOn "%" with
  | [pfx, spec] =>
    let cs := spec.toList
    let ds := cs.takeWhile Char.isDigit
    match cs.drop ds.length with
    | [c] =>
      if "dobhxefgsDOBHXEFGS".contains c then
        some { pfx, width := (String.ofList ds).toNat?.getD 0, conv := c.toLower }
      else none
    | _ => none
  | _ => none

private def digitVal? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

/-- Convert the text after the matched prefix.  The result is the value and
its type (`signed`, width); `w` is the width of the destination, at least
64.  `none`: the text is not valid for the conversion. -/
def plusConvert (f : PlusFmt) (txt : String) (w : Nat) : Option (Val × Ty) :=
  let cs0 := txt.toList
  let cs := if f.width > 0 then cs0.take f.width else cs0
  let intTy := Ty.bv w false true
  match f.conv with
  | 's' => some (.str (String.ofList cs), Ty.string)
  | 'd' =>
    let (neg, body) := match cs with
      | '-' :: r => (true, r) | '+' :: r => (false, r) | r => (false, r)
    let body := body.filter (· != '_')
    match body with
    | [c] =>
      if c == 'x' || c == 'X' then some (.bv (BV.allX w), intTy)
      else if c == 'z' || c == 'Z' || c == '?' then some (.bv (BV.allZ w), intTy)
      else (digitVal? c).bind fun v => if v < 10 then
        some (.bv (BV.ofInt w (if neg then -(v : Int) else v)), Ty.bv w true true) else none
    | _ =>
      let ds := body.takeWhile Char.isDigit
      if ds.isEmpty then none else
      let n := ds.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) 0
      some (.bv (BV.ofInt w (if neg then -(n : Int) else n)), Ty.bv w true true)
  | 'b' | 'o' | 'h' | 'x' =>
    let sh := match f.conv with | 'b' => 1 | 'o' => 3 | _ => 4
    let base := 2 ^ sh
    let body := cs.filter (· != '_')
    let ok (c : Char) : Bool :=
      "xXzZ?".contains c || (digitVal? c).any (· < base)
    let ds := body.takeWhile ok
    if ds.isEmpty then none else
    let (a, b) := ds.foldl (fun (a, b) c =>
      let m := base - 1
      if c == 'x' || c == 'X' then ((a <<< sh) ||| m, (b <<< sh) ||| m)
      else if "zZ?".contains c then (a <<< sh, (b <<< sh) ||| m)
      else ((a <<< sh) ||| (digitVal? c).getD 0, b <<< sh)) (0, 0)
    some (.bv ⟨w, a % 2 ^ w, b % 2 ^ w⟩, intTy)
  | _ =>
    -- e, f, g: sign, digits, fraction, exponent
    let (neg, body) := match cs with
      | '-' :: r => (true, r) | '+' :: r => (false, r) | r => (false, r)
    let rec span : List Char → Bool → List Char
      | [], _ => []
      | c :: r, afterE =>
        if c.isDigit || c == '.' || c == '_' then c :: span r false
        else if c == 'e' || c == 'E' then c :: span r true
        else if (c == '+' || c == '-') && afterE then c :: span r false
        else []
    let tok := span body false
    if !(tok.any Char.isDigit) || !(tok.head?.any fun c => c.isDigit || c == '.') then none else
    let (m, sc) := parseRealParts (String.ofList tok)
    let r := sciToFloat m sc
    some (.real (if neg then -r else r), Ty.real .real)

/-- `$value$plusargs` (21.6): the value of the first plusarg that starts
with the prefix of the format `fmt`, converted to the type `t` of the
destination.  `none`: no plusarg matches, the format is not supported, or
the text of the first match is not valid for the conversion. -/
def valuePlusargs (args : List String) (fmt : Val) (t : Ty) : Option Val := do
  let f ← parsePlusFmt (valStr fmt)
  let p := "+" ++ f.pfx
  let a ← args.find? (·.startsWith p)
  let (v, vt) ← plusConvert f (a.drop p.length).toString (max 64 t.width)
  return convert v vt t

end SV.Sim
