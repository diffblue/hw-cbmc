/-
Module: Token files

Reads the token stream printed by `lean-tools/tokdump` (the C++ scanner
`tla_scan`), one token per line:

    KIND<TAB>line<TAB>column<TAB>text<TAB>annotation

with `\` (as `\\`), tab (as `\t`) and newline (as `\n`) escaped in the text
and the annotation, or a single line

    ERROR<TAB>line<TAB>column<TAB>exit<TAB>message

for a scanner error.

The C++ works on bytes.  A file that is valid UTF-8 is decoded as UTF-8;
otherwise every byte becomes the character with that code (Latin-1), so
that no byte is lost.  `encode` reverses the decoding, for output.
-/
import TlaFrontend.Syntax.Token

namespace TlaFrontend.TokenFile

/-- The result of reading a token file. -/
inductive Result where
  /-- The tokens. -/
  | tokens (toks : Array Token)
  /-- The scanner reported an error; the line is the ERROR line. -/
  | scanError (line : String)
  /-- The file is not a token dump. -/
  | malformed (msg : String)

/-- Decodes bytes as UTF-8 if valid, otherwise as Latin-1; the flag says
which. -/
def decode (b : ByteArray) : String × Bool :=
  match String.fromUTF8? b with
  | some s => (s, true)
  | none => (b.foldl (fun s x => s.push (Char.ofNat x.toNat)) "", false)

/-- Encodes a string as `decode` decoded it. -/
def encode (s : String) (utf8 : Bool) : ByteArray :=
  if utf8 then s.toUTF8
  else s.foldl (fun b ch => b.push ch.toNat.toUInt8) ByteArray.empty

/-- Undoes the escapes `\\`, `\t` and `\n` of `tokdump`. -/
def unescape (s : String) : String :=
  let rec go : List Char → String → String
    | '\\' :: '\\' :: rest, acc => go rest (acc.push '\\')
    | '\\' :: 't' :: rest, acc => go rest (acc.push '\t')
    | '\\' :: 'n' :: rest, acc => go rest (acc.push '\n')
    | ch :: rest, acc => go rest (acc.push ch)
    | [], acc => acc
  go s.toList ""

/-- The token kind of a `tokdump` kind name. -/
def kindOf : String → Option TokenKind
  | "IDENT" => some .ident
  | "KEYWORD" => some .keyword
  | "NUMBER" => some .number
  | "STRING" => some .string
  | "OP" => some .op
  | "DASHES" => some .dashes
  | "MODULE_END" => some .moduleEnd
  | "PROOF_STEP" => some .proofStep
  | "END_OF_FILE" => some .endOfFile
  | _ => none

/-- Parses one token line. -/
def parseLine (line : String) : Except String Token :=
  match line.splitOn "\t" with
  | [k, l, c, text, ann] =>
    match kindOf k, l.toNat?, c.toNat? with
    | some kind, some ln, some col =>
      .ok { kind, text := unescape text, line := ln, column := col,
            annotation := unescape ann }
    | _, _, _ => .error s!"malformed token line: {line}"
  | _ => .error s!"malformed token line: {line}"

/-- Parses the text of a token file. -/
def parse (text : String) : Result :=
  let lines := (text.splitOn "\n").filter (· ≠ "")
  match lines with
  | first :: _ =>
    if first.startsWith "ERROR\t" then .scanError first
    else
      match lines.mapM parseLine with
      | .ok toks => .tokens toks.toArray
      | .error msg => .malformed msg
  | [] => .malformed "empty token file"

end TlaFrontend.TokenFile
