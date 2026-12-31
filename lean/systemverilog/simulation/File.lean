/-
  File input and output (21.3) and the text of memory files (21.4, 21.5):
  open files, the operations on them, and the formatted input of `$fscanf`
  and `$sscanf` (21.3.4.3).  The system tasks and functions that use them
  are in `Exec.lean`.

  A character of a string stands for one byte; a character that is not in
  0 to 255 is written in UTF-8.  A file that is only read is read in
  chunks, one that is read and written is held in memory, and one that is
  only written is not kept.  The handles of Lean cannot seek, so a write
  that is not at the end of the file writes the whole file again.
-/
import simulation.Value

namespace SV.Sim

open SV

/-! ## Characters and bytes -/

def strBytes (s : String) : ByteArray :=
  s.foldl (init := .empty) fun b c =>
    if c.toNat < 256 then b.push c.toNat.toUInt8 else b ++ (String.singleton c).toUTF8

/-- A string never contains the character `\0` (6.16). -/
def bytesStr (b : ByteArray) : String :=
  b.foldl (init := "") fun s x => if x == 0 then s else s.push (Char.ofNat x.toNat)

/-! ## Open files -/

/-- An error of a file operation (`$ferror`, 21.3.7): the error number of
the operating system and its description. -/
abbrev FErr := Nat × String

def ioErr (e : IO.Error) : FErr :=
  match e with
  | .alreadyExists _ c d | .otherError c d | .resourceBusy c d | .resourceVanished c d
  | .unsupportedOperation c d | .hardwareFault c d | .unsatisfiedConstraints c d
  | .illegalOperation c d | .protocolError c d | .timeExpired c d | .interrupted _ c d
  | .noFileOrDirectory _ c d | .invalidArgument _ c d | .permissionDenied _ c d
  | .resourceExhausted _ c d | .inappropriateType _ c d | .noSuchThing _ c d =>
    (max 1 c.toNat, if d.isEmpty then toString e else d)
  | .unexpectedEof => (5, "Unexpected end of file")
  | .userError m => (5, m)

def badFd : FErr := (9, "Bad file descriptor")
def invalidArg : FErr := (22, "Invalid argument")

/-- An open file, or the string that `$sscanf` reads. -/
structure File where
  /-- `none`: a string -/
  handle   : Option IO.FS.Handle := none
  /-- standard input, read byte by byte -/
  stdin    : Bool := false
  path     : String := ""
  readable : Bool := false
  writable : Bool := false
  /-- every write is at the end of the file -/
  append   : Bool := false
  /-- the bytes from the beginning of the file that are held in memory -/
  data     : ByteArray := .empty
  /-- `data` is the whole file; otherwise the handle may have more -/
  whole    : Bool := false
  /-- the size of a file that can be written -/
  len      : Nat := 0
  pos      : Nat := 0
  /-- the characters of `$ungetc`, the next one first -/
  back     : List UInt8 := []
  /-- a read has found the end of the file (`$feof`) -/
  eof      : Bool := false
  /-- the error of the most recent operation (`$ferror`) -/
  err      : Option FErr := none
  deriving Inhabited

/-- Operations on an open file. -/
abbrev FileM := StateT File IO

namespace File

def ofString (s : String) : File := { readable := true, data := strBytes s, whole := true }

/-- Open the file `path`; `mode` is one of the types of Table 21-7 without
the `b` for binary files. -/
def openFile (path mode : String) : IO (Except FErr File) := do
  let get (m : IO.FS.Mode) := IO.FS.Handle.mk path m
  try
    match mode with
    | "r" => return .ok { handle := some (← get .read), path, readable := true }
    | "w" => return .ok { handle := some (← get .write), path, writable := true }
    | "a" =>
      let h ← get .append
      let len := (← System.FilePath.metadata path).byteSize.toNat
      return .ok { handle := some h, path, writable := true, append := true, len, pos := len }
    | "r+" | "w+" | "a+" =>
      -- create the file; "w+" also truncates it
      if mode == "w+" then discard (get .write)
      if mode == "a+" then discard (get .append)
      let h ← get .readWrite
      let data ← h.readBinToEnd
      return .ok { handle := some h, path, readable := true, writable := true, append := mode == "a+",
                   data, whole := true, len := data.size }
    | _ => return .error invalidArg
  catch e => return .error (ioErr e)

/-- Run an operation; an error of the operating system gives `dflt` and
is kept for `$ferror`. -/
def guarded (dflt : α) (m : FileM α) : FileM α := do
  modify fun f => { f with err := none }
  let f ← get
  try m catch e =>
    set { f with err := some (ioErr e) }
    return dflt

def fail (e : FErr) (dflt : α) : FileM α := do
  modify fun f => { f with err := some e }
  return dflt

/-- Read until more than `n` bytes are in memory (all, for `none`), or the
end of the file. -/
def fill (n : Option Nat) : FileM Unit := do
  let f ← get
  if f.whole then return
  if f.stdin then
    let chunk ← (← IO.getStdin).read 1
    modify fun f => { f with data := f.data ++ chunk }
    return
  let some h := f.handle | return
  match n with
  | none =>
    let rest ← h.readBinToEnd
    modify fun f => { f with data := f.data ++ rest, whole := true }
  | some n =>
    if n < f.data.size then return
    let chunk ← h.read (max 65536 (n + 1 - f.data.size)).toUSize
    modify fun f => { f with data := f.data ++ chunk }

/-- The next byte; `none` at the end of the file. -/
def getc : FileM (Option UInt8) := do
  match (← get).back with
  | c :: cs =>
    modify fun f => { f with back := cs }
    return some c
  | [] =>
    if !(← get).readable then return ← fail badFd none
    fill (some (← get).pos)
    let f ← get
    if h : f.pos < f.data.size then
      let c := f.data[f.pos]
      set { f with pos := f.pos + 1 }
      return some c
    set { f with eof := true }
    return none

def ungetc (c : UInt8) : FileM Unit := modify fun f => { f with back := c :: f.back, eof := false }

/-- The next byte, which is not consumed. -/
def peek : FileM (Option UInt8) := do
  let c ← getc
  if let some x := c then modify fun f => { f with back := x :: f.back }
  return c

/-- At most `n` bytes; with `line`, only up to the end of the line. -/
def readBytes (line : Bool) (n : Nat) : FileM ByteArray := go n .empty
where
  go : Nat → ByteArray → FileM ByteArray
  | 0, acc => return acc
  | n + 1, acc => do
    match ← getc with
    | none => return acc
    | some c =>
      let acc := acc.push c
      if line && c == 10 then return acc
      go n acc

def tell (f : File) : Nat := f.pos - f.back.length

def write (bs : ByteArray) : FileM Unit := do
  let f ← get
  let some h := f.handle | return ← fail badFd ()
  if !f.writable then return ← fail badFd ()
  let p := if f.append then f.len else f.tell
  modify fun f => { f with back := [] }
  if p == f.len then
    h.write bs
    modify fun f => { f with data := if f.whole then f.data ++ bs else f.data,
                             len := p + bs.size, pos := p + bs.size }
  else
    -- not at the end: write the whole file again
    h.flush
    let old ← if f.whole then pure f.data else IO.FS.readBinFile f.path
    let d := old ++ ByteArray.mk (Array.replicate (p - old.size) 0)
    let d := d.extract 0 p ++ bs ++ d.extract (p + bs.size) d.size
    h.rewind
    h.truncate
    h.write d
    modify fun f => { f with data := if f.whole then d else f.data, len := d.size, pos := p + bs.size }

/-- `$fseek` (21.3.5): `op` is 0 for the beginning, 1 for the current
position, 2 for the end of the file.  Returns whether it succeeded. -/
def seek (off : Int) (op : Int) : FileM Bool := do
  let f ← get
  if f.stdin then return ← fail (29, "Illegal seek") false
  let base? : Option Nat ← match op with
    | 0 => pure (some 0)
    | 1 => pure (some f.tell)
    | 2 => do
      if f.writable then pure (some f.len)
      else
        fill none
        pure (some (← get).data.size)
    | _ => pure none
  let some base := base? | fail invalidArg false
  let p := (base : Int) + off
  if p < 0 then return ← fail invalidArg false
  modify fun f => { f with pos := p.toNat, back := [], eof := false }
  return true

def flush : FileM Unit := do
  if let some h := (← get).handle then
    if (← get).writable then h.flush

/-! ## Formatted input (21.3.4.3) -/

/-- An item of the format of `$fscanf`. -/
inductive Item where
  | space
  | char (c : UInt8)
  /-- `%*5d`: the conversion, whether the assignment is suppressed, and
  the maximum field width -/
  | conv (c : Char) (skip : Bool) (width : Option Nat)
  deriving Inhabited

def isSpace (c : UInt8) : Bool := c == 32 || (9 ≤ c && c ≤ 13)

def formatItems (s : String) : List Item := go (s.length + 1) s.toList
where
  go : Nat → List Char → List Item
  | 0, _ | _, [] => []
  | n + 1, '%' :: cs =>
    let skip := cs.head? == some '*'
    let cs := if skip then cs.drop 1 else cs
    let ds := cs.takeWhile Char.isDigit
    match cs.drop ds.length with
    | [] => []
    | '%' :: cs => .char 37 :: go n cs
    | c :: cs => .conv c.toLower skip (String.ofList ds).toNat? :: go n cs
  | n + 1, c :: cs =>
    let bs := (strBytes (String.singleton c)).toList
    (if bs.all isSpace then [.space] else bs.map .char) ++ go n cs

/-- The characters that satisfy `p`, at most `n`. -/
def takeWhile (p : Char → Bool) (n : Nat) : FileM String := go n ""
where
  go : Nat → String → FileM String
  | 0, acc => return acc
  | n + 1, acc => do
    match ← peek with
    | none => return acc
    | some c =>
      let ch := Char.ofNat c.toNat
      if !p ch then return acc
      discard getc
      go n (acc.push ch)

/-- The maximum length of a field without a width. -/
def maxField : Nat := 4294967295

def skipSpace : FileM Unit := discard (takeWhile (fun c => isSpace c.toNat.toUInt8) maxField)

/-- A sequence of digits of `k` bits, with `x`, `z`, `?` and `_`. -/
def digitsBV (k : Nat) (s : String) : BV :=
  s.foldl (init := BV.zero 0) fun v c =>
    let d : BV := match c.toLower with
      | 'x' => .allX k
      | 'z' | '?' => .allZ k
      | c =>
        let n := if c.isDigit then c.toNat - 48 else c.toNat - 87
        .ofNat k n
    if c == '_' then v else v.concat d

def isDigitOf (k : Nat) (c : Char) : Bool :=
  let c := c.toLower
  c == 'x' || c == 'z' || c == '?' || c == '_' ||
  (match k with
   | 1 => c == '0' || c == '1'
   | 3 => '0' ≤ c && c ≤ '7'
   | _ => c.isDigit || ('a' ≤ c && c ≤ 'f'))

/-- A sign, or nothing. -/
def takeSign (n : Nat) : FileM String := takeWhile (fun c => c == '+' || c == '-') (min n 1)

/-- A real number; `none` if there is no digit. -/
def takeReal (n : Nat) : FileM (Option Float) := do
  let sign ← takeSign n
  let mut n := n - sign.length
  let ip ← takeWhile Char.isDigit n
  n := n - ip.length
  let dot ← takeWhile (· == '.') (min n 1)
  n := n - dot.length
  let fp ← if dot.isEmpty then pure "" else takeWhile Char.isDigit n
  n := n - fp.length
  if ip.isEmpty && fp.isEmpty then return none
  let e ← takeWhile (fun c => c == 'e' || c == 'E') (min n 1)
  n := n - e.length
  let mut ex : Int := 0
  if !e.isEmpty then
    let es ← takeSign n
    let ds ← takeWhile Char.isDigit (n - es.length)
    ex := (ds.toNat?.getD 0 : Nat)
    if es == "-" then ex := -ex
  let f := sciToFloat (((ip ++ fp).toNat?).getD 0) (ex - fp.length)
  return some (if sign == "-" then -f else f)

/-- Unformatted data for a variable of `w` bits: 32-bit words, the least
significant one first, each in the byte order of the host (little endian).
With `four` (`%z`), each word is followed by one with the `bval` bits, as
in `s_vpi_vecval` (38.15); without (`%u`), the data is two-valued. -/
def takeWords (four : Bool) (w : Nat) : FileM (Option BV) := do
  let words := max 1 ((w + 31) / 32)
  let size := words * (if four then 8 else 4)
  let bs ← readBytes false size
  if bs.size < size then return none
  let word (i : Nat) : Nat :=
    (List.range 4).foldl (init := 0) fun v k => v + (bs.get! (4 * i + k)).toNat <<< (8 * k)
  let value (f : Nat → Nat) : Nat :=
    (List.range words).foldl (init := 0) fun v i => v + word (f i) <<< (32 * i)
  let v : BV := if four then ⟨32 * words, value (2 * ·), value (2 * · + 1)⟩
    else .ofNat (32 * words) (value id)
  return some (v.resize w false)

/-- The 4-state value of a signal strength as `%v` prints it (21.2.1.4): a
mnemonic or two digits for the strength, and the value, where `L` (0 or z)
and `H` (1 or z) are x. -/
def takeStrength : FileM (Option BV) := do
  let s ← takeWhile (fun c => !isSpace c.toNat.toUInt8) 3
  let strength := (s.take 2).toString
  let digit (c : Char) : Bool := '0' ≤ c && c ≤ '7'
  unless ["Su", "St", "Pu", "La", "We", "Me", "Sm", "Hi"].contains strength ||
      (strength.length == 2 && strength.all digit) do return none
  match (s.drop 2).toString with
  | "0" => return some (.ofNat 1 0)
  | "1" => return some (.ofNat 1 1)
  | "Z" => return some (.allZ 1)
  | "X" | "L" | "H" => return some (.allX 1)
  | _ => return none

/-- The value of a conversion with its type; `none` if the input does not
match.  `dest` is the width of the variable, for unformatted data. -/
def convItem (c : Char) (width : Option Nat) (dest : Nat) : FileM (Option (Val × Ty)) := do
  let n := match width with | some 0 | none => maxField | some n => n
  let radix (k : Nat) : FileM (Option (Val × Ty)) := do
    let s ← takeWhile (isDigitOf k) n
    if s.all (· == '_') then return none
    let v := digitsBV k s
    return some (.bv v, .bv v.w false true)
  match c with
  | 'b' => radix 1
  | 'o' => radix 3
  | 'h' | 'x' => radix 4
  | 'd' =>
    let sign ← takeSign n
    let n := n - sign.length
    -- a single x or z is the value of all bits
    let u ← if sign.isEmpty then takeWhile (fun c => "xXzZ?".contains c) (min n 1) else pure ""
    if !u.isEmpty then
      let v := if u.toLower == "x" then BV.allX 1 else BV.allZ 1
      return some (.bv v, .bv 1 true true)
    let s ← takeWhile (fun c => c.isDigit || c == '_') n
    let ds := s.replace "_" ""
    let some k := ds.toNat? | return none
    let w := max 64 (4 * ds.length + 1)
    return some (.bv (BV.ofInt w (if sign == "-" then -(k : Int) else k)), .bv w true false)
  | 'u' | 'z' => return (← takeWords (c == 'z') dest).map fun v => (.bv v, .bv v.w false true)
  | 'v' => return (← takeStrength).map fun v => (.bv v, .bv 1 false true)
  | 'f' | 'e' | 'g' | 't' => return (← takeReal n).map fun f => (.real f, .real .real)
  | 's' =>
    let s ← takeWhile (fun c => !isSpace c.toNat.toUInt8) n
    return if s.isEmpty then none else some (.str s, .string)
  | _ =>
    -- `%c`
    let bs ← readBytes false (match width with | some 0 | none => 1 | some n => n)
    if bs.isEmpty then return none
    if width.getD 1 ≤ 1 then return some (.bv (.ofNat 8 (bs.get! 0).toNat), .bv 8 false false)
    return some (.str (bytesStr bs), .string)

/-- Read the input for the format `items`: the values of the conversions
that are assigned, in order, and whether the input ended before the first
conversion or mismatch.  `dests` are the widths of the variables; without
one (`%*u`), unformatted data is one word.  The values of `%m` do not depend on the input:
they are `scope`. -/
def scan (scope : String) (dests : List Nat) (items : List Item) :
    FileM (Array (Val × Ty) × Bool) := go items #[] false
where
  go : List Item → Array (Val × Ty) → Bool → FileM (Array (Val × Ty) × Bool)
  | [], acc, _ => return (acc, false)
  | .space :: is, acc, conv => do
    skipSpace
    go is acc conv
  | .char c :: is, acc, conv => do
    match ← peek with
    | none => return (acc, !conv)
    | some x =>
      if x != c then return (acc, false)
      discard getc
      go is acc conv
  | .conv c skip width :: is, acc, conv => do
    if c == 'm' then return ← go is (if skip then acc else acc.push (.str scope, .string)) conv
    -- white space is part of characters and of unformatted data
    unless "cuz".contains c do skipSpace
    if (← peek).isNone then return (acc, !conv)
    match ← convItem c width (if skip then 32 else dests.getD acc.size 32) with
    | none => return (acc, false)
    | some v => go is (if skip then acc else acc.push v) true

end File

/-! ## Descriptors (21.3.1) -/

/-- The open files.  A file descriptor has bit 31 set and is an index of
`fds`, where 0 to 2 are the standard input, output and error; bit `i` of a
multichannel descriptor is the file `mcds[i]`, bit 0 is the standard
output. -/
structure Files where
  fds  : Array (Option File) := #[none, none, none]
  mcds : Array (Option File) := #[none]
  /-- the error of the most recent operation without an open file, e.g. a
  failed `$fopen` -/
  err  : Option FErr := none
  deriving Inhabited

def fdBit : Nat := 0x80000000

/-! ## Memory files (21.4) -/

inductive MemItem where
  | addr (a : Nat)
  | word (v : BV)
  deriving Inhabited

/-- The contents of a file of `$readmemb` (`k` = 1) or `$readmemh` (`k` =
4), up to the first error. -/
def memItems (k : Nat) (d : ByteArray) : Array MemItem × Option String := Id.run do
  let mut items := #[]
  let mut tok := ""
  -- 0: text, 1: a comment to the end of the line, 2: a block comment
  let mut mode := 0
  let mut skip := false
  let mut line := 1
  for i in [0:d.size + 1] do
    let c := if i < d.size then d.get! i else 10
    let nx := if i + 1 < d.size then d.get! (i + 1) else 0
    if skip then skip := false
    else if mode == 1 then
      if c == 10 then mode := 0
    else if mode == 2 then
      if c == 42 && nx == 47 then
        mode := 0
        skip := true
    else
      let comment := c == 47 && (nx == 47 || nx == 42)
      if File.isSpace c || comment then
        if !tok.isEmpty then
          let digits := (tok.drop 1).toString
          if tok.startsWith "@" then
            if digits.isEmpty || !digits.all (fun c => File.isDigitOf 4 c && !"xXzZ?".contains c) then
              return (items, some s!"line {line}: invalid address '{tok}'")
            items := items.push (.addr (File.digitsBV 4 digits).a)
          else if tok.all (File.isDigitOf k) && !tok.all (· == '_') then
            items := items.push (.word (File.digitsBV k tok))
          else return (items, some s!"line {line}: invalid number '{tok}'")
          tok := ""
        if comment then
          mode := if nx == 47 then 1 else 2
          skip := true
      else tok := tok.push (Char.ofNat c.toNat)
    if c == 10 then line := line + 1
  return (items, if mode == 2 then some "a comment is not closed" else none)

end SV.Sim
