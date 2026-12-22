/-
Module: Byte-preserving strings

The C++ scanner works on bytes (`std::string`), and the text of a STRING
token, of a `@type:` annotation or of an error message may contain bytes that
are not valid UTF-8 (`"\xff"`).  A Lean `String` is always valid UTF-8, so
such texts are represented as follows (the "byte-preserving" decoding):

* every maximal well-formed UTF-8 sequence of a scalar value outside the
  range U+10FF00..U+10FFFF is the character it encodes;
* every other byte `b` (a byte that does not start a well-formed sequence, or
  a byte of the encoding of a character in U+10FF00..U+10FFFF) is the single
  character U+10FF00 + `b`.

`encodeChar` inverts this decoding (the encoding of the characters of
`decodeBytes l` is `l`; not proved, but exercised by the differential test,
whose inputs include invalid UTF-8); the token dump writes the encoding of
each text, so it is byte-identical to the C++ one.  Texts that are valid UTF-8 without
characters in U+10FF00..U+10FFFF (all the TLA+ inputs in practice) are
decoded to the string they encode.
-/

namespace TlaFrontend

/-- The character that stands for the raw byte `b`. -/
def rawByteChar (b : UInt8) : Char :=
  Char.ofNat (0x10FF00 + b.toNat)

/-- Is `b` a UTF-8 continuation byte (`10xxxxxx`)? -/
def isContByte (b : UInt8) : Bool :=
  0x80 ≤ b && b < 0xc0

/-- A scalar value that is decoded as itself. -/
def decodableScalar (n : Nat) : Bool :=
  n < 0x10FF00 && !(0xD800 ≤ n && n ≤ 0xDFFF)

/-- The decoding of the well-formed UTF-8 sequence at the start of `l`, as the
character and the remaining bytes, if any. -/
def decodeOne : List UInt8 → Option (Char × List UInt8)
  | b0 :: rest =>
    let n0 := b0.toNat
    if n0 < 0x80 then some (Char.ofNat n0, rest)
    else if 0xC2 ≤ n0 && n0 ≤ 0xDF then
      match rest with
      | b1 :: rest' =>
        if isContByte b1 then
          some (Char.ofNat ((n0 % 32) * 64 + b1.toNat % 64), rest')
        else none
      | _ => none
    else if 0xE0 ≤ n0 && n0 ≤ 0xEF then
      match rest with
      | b1 :: b2 :: rest' =>
        let n := (n0 % 16) * 4096 + (b1.toNat % 64) * 64 + b2.toNat % 64
        if isContByte b1 && isContByte b2 && 0x800 ≤ n && decodableScalar n then
          some (Char.ofNat n, rest')
        else none
      | _ => none
    else if 0xF0 ≤ n0 && n0 ≤ 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: rest' =>
        let n := (n0 % 8) * 262144 + (b1.toNat % 64) * 4096 +
          (b2.toNat % 64) * 64 + b3.toNat % 64
        if isContByte b1 && isContByte b2 && isContByte b3 && 0x10000 ≤ n &&
            decodableScalar n then
          some (Char.ofNat n, rest')
        else none
      | _ => none
    else none
  | [] => none

/-- `decodeBytes`, with an accumulator; `fuel` is at least the length. -/
def decodeAux : Nat → List UInt8 → String → String
  | 0, _, acc => acc
  | _ + 1, [], acc => acc
  | fuel + 1, b :: rest, acc =>
    match decodeOne (b :: rest) with
    | some (c, rest') => decodeAux fuel rest' (acc.push c)
    | none => decodeAux fuel rest (acc.push (rawByteChar b))

/-- The byte-preserving decoding of a byte list (see the module header). -/
def decodeBytes (l : List UInt8) : String :=
  decodeAux l.length l ""

/-- The inverse of `decodeBytes`: raw-byte characters are the byte, all other
characters their UTF-8 encoding. -/
def encodeChar (c : Char) : List UInt8 :=
  if 0x10FF00 ≤ c.toNat then [(c.toNat - 0x10FF00).toUInt8]
  else String.utf8EncodeChar c

/-- `encodeChar` of every character, appended to a byte array. -/
def encodeBytes (s : String) : ByteArray :=
  s.toList.foldl (fun acc c => (encodeChar c).foldl ByteArray.push acc)
    ByteArray.empty

/-- The string of ASCII bytes `l`, one character per byte.  Used for the
texts of identifiers, keywords, numbers and operators, which are ASCII. -/
def asciiString (l : List UInt8) : String :=
  String.ofList (l.map fun b => Char.ofNat b.toNat)

end TlaFrontend
