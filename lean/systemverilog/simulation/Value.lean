/-
  Values for simulation: 4-state bit vectors of arbitrary width (6.3.1),
  reals (6.12), strings (6.16), and aggregates (unpacked arrays and
  structures, 7.2, 7.4), with the operators of Clause 11.

  A bit vector is a pair of bit patterns in the encoding of the VPI
  (`aval`/`bval`, 38.15): (a, b) = (0, 0) is 0, (1, 0) is 1, (0, 1) is z,
  (1, 1) is x.  Values carry no signedness: the evaluator takes the
  signedness from the type annotations (11.8.1).
-/
import elaboration.Types

namespace SV.Sim

open SV

def mask (w : Nat) : Nat := 2 ^ w - 1

/-- A 4-state bit vector. -/
structure BV where
  w : Nat
  a : Nat
  b : Nat
  deriving Inhabited, BEq, Repr

/-- Values. -/
inductive Val where
  | bv (v : BV)
  | real (r : Float)
  | str (s : String)
  /-- unpacked array, dynamic array, or queue; element 0 is the element
  at the left bound of a fixed-size array -/
  | arr (es : Array Val)
  /-- unpacked structure: members in declaration order -/
  | strct (fs : Array Val)
  /-- associative array: key/value pairs, in insertion order -/
  | assoc (kvs : Array (Val × Val))
  | null
  /-- handle of the class object with this index in `State.objs` (8.4);
  `null` is the null handle -/
  | obj (id : Nat)
  deriving Inhabited

theorem Val.sizeOf_lt_arr {x : Val} {xs : Array Val} (h : x ∈ xs.toList) :
    sizeOf x < sizeOf (Val.arr xs) := by
  cases xs with
  | mk l => have := List.sizeOf_lt_of_mem h; simp at this ⊢; omega

theorem Val.sizeOf_lt_strct {x : Val} {xs : Array Val} (h : x ∈ xs.toList) :
    sizeOf x < sizeOf (Val.strct xs) := by
  cases xs with
  | mk l => have := List.sizeOf_lt_of_mem h; simp at this ⊢; omega

theorem Val.sizeOf_lt_assoc {k v : Val} {xs : Array (Val × Val)} (h : (k, v) ∈ xs.toList) :
    sizeOf k < sizeOf (Val.assoc xs) ∧ sizeOf v < sizeOf (Val.assoc xs) := by
  cases xs with
  | mk l => have := List.sizeOf_lt_of_mem h; simp at this ⊢; omega

def Val.beq : Val → Val → Bool
  | .bv x, .bv y => x == y
  | .real x, .real y => x == y
  | .str x, .str y => x == y
  | .arr xs, .arr ys =>
    xs.size == ys.size && (xs.toList.attach.zip ys.toList).all fun (⟨x, _⟩, y) => Val.beq x y
  | .strct xs, .strct ys =>
    xs.size == ys.size && (xs.toList.attach.zip ys.toList).all fun (⟨x, _⟩, y) => Val.beq x y
  | .assoc xs, .assoc ys =>
    xs.size == ys.size && (xs.toList.attach.zip ys.toList).all fun (⟨(k, v), _⟩, (k', v')) =>
      Val.beq k k' && Val.beq v v'
  | .null, .null => true
  | .obj x, .obj y => x == y
  | _, _ => false
termination_by x => sizeOf x
decreasing_by
  all_goals first
    | exact Val.sizeOf_lt_arr ‹_›
    | exact Val.sizeOf_lt_strct ‹_›
    | exact (Val.sizeOf_lt_assoc ‹_›).1
    | exact (Val.sizeOf_lt_assoc ‹_›).2

instance : BEq Val := ⟨Val.beq⟩

/-- Three-valued truth (11.4.7). -/
inductive B3 where
  | f | t | x
  deriving BEq, Inhabited, Repr

namespace BV

def ofNat (w n : Nat) : BV := ⟨w, n % 2 ^ w, 0⟩

/-- The value of a gate of type `k` (`and`, ..., `notif1`; Tables 28-3 to
28-5) for the values of its input terminals (their least significant
bits).  An input z is x (28.4); without strengths, the results L and H of
the three-state gates (28.6) are x. -/
def gateOut (k : String) (ins : List BV) : BV :=
  -- 0, 1 or 2 (x)
  let bit (v : BV) : Nat := if v.b % 2 == 1 then 2 else v.a % 2
  let ofBit : Nat → BV
    | 0 => ⟨1, 0, 0⟩
    | 1 => ⟨1, 1, 0⟩
    | _ => ⟨1, 1, 1⟩
  let neg : Nat → Nat
    | 0 => 1
    | 1 => 0
    | _ => 2
  let bs := ins.map bit
  let and_ := if bs.contains 0 then 0 else if bs.all (· == 1) then 1 else 2
  let or_ := if bs.contains 1 then 1 else if bs.all (· == 0) then 0 else 2
  let xor_ := if bs.contains 2 then 2 else (bs.filter (· == 1)).length % 2
  let tri (en : Nat) (d : Nat) : BV :=
    match bs[1]? with
    | some c => if c == en then ofBit d else if c == 2 then ofBit 2 else ⟨1, 0, 1⟩
    | none => ofBit 2
  let d := (bs.headD 2)
  match k with
  | "and" => ofBit and_ | "nand" => ofBit (neg and_)
  | "or" => ofBit or_ | "nor" => ofBit (neg or_)
  | "xor" => ofBit xor_ | "xnor" => ofBit (neg xor_)
  | "buf" => ofBit (if d == 2 then 2 else d)
  | "not" => ofBit (neg d)
  | "bufif1" => tri 1 d | "bufif0" => tri 0 d
  | "notif1" => tri 1 (neg d) | "notif0" => tri 0 (neg d)
  | _ => ofBit 2
def ofInt (w : Nat) (i : Int) : BV := ⟨w, (i % (2 ^ w : Int)).toNat, 0⟩
def ofBool (b : Bool) : BV := ⟨1, if b then 1 else 0, 0⟩
def allX (w : Nat) : BV := ⟨w, mask w, mask w⟩
def allZ (w : Nat) : BV := ⟨w, 0, mask w⟩
def zero (w : Nat) : BV := ⟨w, 0, 0⟩
def ofB3 : B3 → BV
  | .t => ofBool true | .f => ofBool false | .x => allX 1

def known (v : BV) : Bool := v.b == 0
def ones (v : BV) : Nat := v.a &&& (mask v.w ^^^ v.b)
def zeros (v : BV) : Nat := mask v.w ^^^ (v.a ||| v.b)

/-- Build from the known-one and known-zero masks; other bits are x. -/
def mk3 (w ones zeros : Nat) : BV :=
  let unk := mask w ^^^ (ones ||| zeros)
  ⟨w, ones ||| unk, unk⟩

def toNat (v : BV) : Nat := v.a
/-- Two's complement value. -/
def toInt (v : BV) : Int :=
  if v.w > 0 && v.a ≥ 2 ^ (v.w - 1) then (v.a : Int) - 2 ^ v.w else v.a
def toIntS (v : BV) (signed : Bool) : Int := if signed then v.toInt else v.a

def bitA (v : BV) (i : Nat) : Bool := v.a.testBit i
def bitB (v : BV) (i : Nat) : Bool := v.b.testBit i

/-- Truncate or extend to width `w`; `sext` extends with the sign bit
(including an x/z sign bit), otherwise with zeros. -/
def resize (v : BV) (w : Nat) (sext : Bool) : BV :=
  if w ≤ v.w then ⟨w, v.a % 2 ^ w, v.b % 2 ^ w⟩
  else
    let ext := mask w ^^^ mask v.w
    if sext && v.w > 0 then
      let sa := v.bitA (v.w - 1)
      let sb := v.bitB (v.w - 1)
      ⟨w, v.a ||| (if sa then ext else 0), v.b ||| (if sb then ext else 0)⟩
    else ⟨w, v.a, v.b⟩

/-- Bits `[off, off+w)`, with x outside of the vector. -/
def extract (v : BV) (off : Int) (w : Nat) : BV :=
  if off ≥ 0 && off.toNat + w ≤ v.w then
    let o := off.toNat
    ⟨w, (v.a >>> o) % 2 ^ w, (v.b >>> o) % 2 ^ w⟩
  else
    -- partially or fully out of range: those bits are x (11.5.1)
    Id.run do
      let mut a := 0
      let mut b := 0
      for k in [0:w] do
        let i := off + k
        if i ≥ 0 && i.toNat < v.w then
          if v.bitA i.toNat then a := a ||| (1 <<< k)
          if v.bitB i.toNat then b := b ||| (1 <<< k)
        else
          a := a ||| (1 <<< k); b := b ||| (1 <<< k)
      return ⟨w, a, b⟩

/-- Replace bits `[off, off+x.w)` by `x`; bits outside of the vector are
dropped. -/
def insert (v : BV) (off : Int) (x : BV) : BV := Id.run do
  if off ≥ 0 && off.toNat + x.w ≤ v.w then
    let o := off.toNat
    let m := mask x.w <<< o
    let keep := mask v.w ^^^ m
    return ⟨v.w, (v.a &&& keep) ||| (x.a <<< o), (v.b &&& keep) ||| (x.b <<< o)⟩
  let mut r := v
  for k in [0:x.w] do
    let i := off + k
    if i ≥ 0 && i.toNat < v.w then
      let bit := 1 <<< i.toNat
      let keep := mask v.w ^^^ bit
      r := ⟨v.w, (r.a &&& keep) ||| (if x.bitA k then bit else 0),
                 (r.b &&& keep) ||| (if x.bitB k then bit else 0)⟩
  return r

/-- `{x, y}` -/
def concat (x y : BV) : BV := ⟨x.w + y.w, (x.a <<< y.w) ||| y.a, (x.b <<< y.w) ||| y.b⟩

def band (x y : BV) : BV := mk3 x.w (x.ones &&& y.ones) (x.zeros ||| y.zeros)
def bor (x y : BV) : BV := mk3 x.w (x.ones ||| y.ones) (x.zeros &&& y.zeros)
def bxor (x y : BV) : BV :=
  let unk := (x.b ||| y.b) &&& mask x.w
  let o := (x.a ^^^ y.a) &&& (mask x.w ^^^ unk)
  mk3 x.w o (mask x.w ^^^ (o ||| unk))
def bnot (x : BV) : BV := mk3 x.w x.zeros x.ones
def bxnor (x y : BV) : BV := bnot (bxor x y)

def redAnd (x : BV) : B3 := if x.zeros != 0 then .f else if x.b != 0 then .x else .t
def redOr (x : BV) : B3 := if x.ones != 0 then .t else if x.b != 0 then .x else .f
/-- The parity of the one bits of `n`, starting with `p`. -/
def parity (n : Nat) (p : Bool) : Bool :=
  if h : n > 0 then parity (n / 2) (if n % 2 == 1 then !p else p) else p
termination_by n
decreasing_by omega

def redXor (x : BV) : B3 :=
  if x.b != 0 then .x
  else if parity x.a false then .t else .f

def truth (x : BV) : B3 := redOr x

def popCount (n : Nat) : Nat := go n 0
where
  go (n c : Nat) : Nat :=
    if h : n > 0 then go (n / 2) (if n % 2 == 1 then c + 1 else c) else c
  termination_by n
  decreasing_by omega

/-- Arithmetic on known values; x if any operand bit is x/z (11.4.3). -/
def arith2 (x y : BV) (f : Nat → Nat → Option Int) : BV :=
  if x.b != 0 || y.b != 0 then allX x.w
  else match f x.a y.a with
    | some r => ofInt x.w r
    | none => allX x.w

def add (x y : BV) : BV := arith2 x y fun a b => some (a + b)
def sub (x y : BV) : BV := arith2 x y fun a b => some ((a : Int) - b)
def mul (x y : BV) : BV := arith2 x y fun a b => some (a * b)
def div (x y : BV) (signed : Bool) : BV :=
  if signed then arith2 x y fun _ _ => if y.toInt == 0 then none else some (x.toInt.tdiv y.toInt)
  else arith2 x y fun a b => if b == 0 then none else some (a / b)
def mod (x y : BV) (signed : Bool) : BV :=
  if signed then arith2 x y fun _ _ => if y.toInt == 0 then none else some (x.toInt.tmod y.toInt)
  else arith2 x y fun a b => if b == 0 then none else some (a % b)
def neg (x : BV) : BV := if x.b != 0 then allX x.w else ofInt x.w (-(x.a : Int))

def powMod (b e m : Nat) : Nat := go (1 % m) (b % m) e
where
  go (r b e : Nat) : Nat :=
    if h : e > 0 then
      go (if e % 2 == 1 then r * b % m else r) (b * b % m) (e / 2)
    else r
  termination_by e
  decreasing_by omega

/-- `x ** y` (11.4.3, Table 11-4); the result has the width of `x`. -/
def pow (x y : BV) (xs ys : Bool) : BV :=
  if x.b != 0 || y.b != 0 then allX x.w else
  let m := 2 ^ x.w
  let yi := y.toIntS ys
  if yi ≥ 0 then ⟨x.w, powMod x.a yi.toNat m, 0⟩
  else
    let xi := x.toIntS xs
    if xi == 0 then allX x.w
    else if xi == 1 then ofInt x.w 1
    else if xi == -1 then ofInt x.w (if yi % 2 == 0 then 1 else -1)
    else zero x.w

def shl (x : BV) (n : BV) : BV :=
  if n.b != 0 then allX x.w
  else if n.a ≥ x.w then zero x.w
  else ⟨x.w, (x.a <<< n.a) % 2 ^ x.w, (x.b <<< n.a) % 2 ^ x.w⟩

def shr (x : BV) (n : BV) (arith : Bool) : BV :=
  if n.b != 0 then allX x.w
  else
    let s := min n.a x.w
    let r : BV := ⟨x.w, x.a >>> s, x.b >>> s⟩
    if arith && x.w > 0 then
      let ext := mask x.w ^^^ mask (x.w - s)
      ⟨x.w, r.a ||| (if x.bitA (x.w - 1) then ext else 0), r.b ||| (if x.bitB (x.w - 1) then ext else 0)⟩
    else r

/-- `==`: 0 if some known bits differ, x if unknown bits make the result
ambiguous (11.4.5). -/
def eq (x y : BV) : B3 :=
  let unk := (x.b ||| y.b) &&& mask x.w
  let diff := (x.a ^^^ y.a) &&& (mask x.w ^^^ unk)
  if diff != 0 then .f else if unk != 0 then .x else .t

def caseEq (x y : BV) : Bool := x.a == y.a && x.b == y.b

/-- `==?`: x/z bits of the right operand are wildcards (11.4.6). -/
def wildEq (x y : BV) : B3 :=
  let care := mask x.w ^^^ y.b
  eq ⟨x.w, x.a &&& care, x.b &&& care⟩ ⟨x.w, y.a &&& care, 0⟩

def lt (x y : BV) (signed : Bool) : B3 :=
  if x.b != 0 || y.b != 0 then .x
  else if x.toIntS signed < y.toIntS signed then .t else .f

/-- Bitwise merge of the branches of `c ? t : e` when `c` is unknown
(11.4.11). -/
def merge (x y : BV) : BV :=
  let same := mask x.w ^^^ ((x.a ^^^ y.a) ||| x.b ||| y.b)
  mk3 x.w (x.ones &&& same) (x.zeros &&& same)

/-- Bytes of a vector, most significant first, without NUL bytes
(string conversion, 6.16). -/
def toStr (v : BV) : String := Id.run do
  let n := (v.w + 7) / 8
  let mut s := ""
  for i in [0:n] do
    let c := (v.a >>> (8 * (n - 1 - i))) % 256
    if c != 0 then s := s.push (Char.ofNat c)
  return s

def ofStr (s : String) : BV :=
  let w := 8 * s.length
  ⟨w, s.toList.foldl (fun v c => v * 256 + c.toNat % 256) 0, 0⟩

end BV

/-! ## Reals -/

def B3.ofBool (b : Bool) : B3 := if b then .t else .f
def B3.not : B3 → B3 | .t => .f | .f => .t | .x => .x
def B3.and : B3 → B3 → B3
  | .f, _ | _, .f => .f
  | .t, .t => .t
  | _, _ => .x
def B3.or : B3 → B3 → B3
  | .t, _ | _, .t => .t
  | .f, .f => .f
  | _, _ => .x

/-- Round to the nearest integer, away from zero on ties (6.12.2). -/
def floatToInt (f : Float) : Int :=
  let r := f.round
  if r.isNaN || r.isInf then 0
  else
    let a := r.abs
    -- `toUInt64` saturates: a magnitude of 2^64 or more is converted
    -- exactly from its mantissa and exponent (a = m * 2^e, 1/2 ≤ m < 1)
    let n : Nat :=
      if a < 18446744073709551616.0 then a.toUInt64.toNat
      else
        let (m, e) := a.frExp
        (m.scaleB 53).toUInt64.toNat * 2 ^ (e - 53).toNat
    if r < 0 then -(n : Int) else (n : Int)

def intToFloat (i : Int) : Float :=
  if i < 0 then -(Float.ofNat i.natAbs) else Float.ofNat i.toNat

/-- The digits and the decimal exponent of a real literal (5.7.2):
`2.75e1` is `(275, -1)`; the unit of a time literal (5.8) is not read. -/
def parseRealParts (s : String) : Nat × Int := Id.run do
  let s := s.toList.filter (· != '_')
  let mut mant : Nat := 0
  let mut scale : Int := 0
  let mut seenDot := false
  let mut i := 0
  let n := s.length
  let arr := s.toArray
  for _ in [0:n] do
    if !(i < n && (arr[i]!.isDigit || arr[i]! == '.')) then break
    let c := arr[i]!
    if c == '.' then seenDot := true
    else
      mant := mant * 10 + (c.toNat - '0'.toNat)
      if seenDot then scale := scale - 1
    i := i + 1
  if i < n && (arr[i]! == 'e' || arr[i]! == 'E') then
    i := i + 1
    let mut neg := false
    if i < n && (arr[i]! == '-' || arr[i]! == '+') then
      neg := arr[i]! == '-'; i := i + 1
    let mut e : Nat := 0
    for _ in [0:n] do
      if !(i < n && arr[i]!.isDigit) then break
      e := e * 10 + (arr[i]!.toNat - '0'.toNat); i := i + 1
    scale := scale + (if neg then -(e : Int) else e)
  return (mant, scale)

/-- `mant * 10^scale` as a real.  Exponents far outside the range of a
double (about 1e-324 to 1e308) are not computed: `mant < 10^(log2 mant + 1)`. -/
def sciToFloat (mant : Nat) (scale : Int) : Float :=
  if mant == 0 then 0
  else if scale > 400 then 1.0 / 0.0
  else if scale < -400 - (mant.log2 : Int) then 0
  else if scale ≥ 0 then Float.ofNat (mant * 10 ^ scale.toNat)
  else Float.ofScientific mant true scale.natAbs

/-- `$random` (20.14.1): `rtl_dist_uniform(seed, LONG_MIN, LONG_MAX)` of
Annex N with 32-bit `long`; the result and the new seed, both as 32-bit
two's complement values. -/
def rtlRandom (seed : Nat) : Int × Nat :=
  let s := seed % 2 ^ 32
  let s := if s == 0 then 259341593 else s
  let s := (69069 * s + 1) % 2 ^ 32
  -- the IEEE single with the high 23 bits of the seed as its fraction:
  -- 1 <= c < 2
  let c := 1.0 + Float.ofNat ((s >>> 9) % 2 ^ 23) / 8388608.0
  let c := c + c * 0.00000011920928955078125
  let a := -2147483648.0
  let b := 2147483647.0
  let c := (b - a) * (c - 1.0) + a
  let r := (c + 2147483648.0) / 4294967295.0
  let r := r * 4294967296.0 - 2147483648.0
  -- C's conversion to long truncates toward zero
  let trunc (x : Float) : Int :=
    if x < 0 then -(((-x).floor.toUInt64.toNat : Nat) : Int) else (x.floor.toUInt64.toNat : Int)
  let i := if r ≥ 0 then trunc r else trunc (r - 1.0)
  (i, s)

/-- Parse a real literal (5.7.2); a time literal's unit is ignored. -/
def parseReal (s : String) : Float :=
  let (mant, scale) := parseRealParts s
  sciToFloat mant scale

/-! ## Defaults and conversions -/

/-- The value of an integer literal (5.7.1) at its own width: a leftmost
x or z digit extends to the left. -/
def litValue (l : IntLit) : BV := Id.run do
  let w := l.width
  if l.base == .dec then
    match l.digitsValue? with
    | some v => return BV.ofNat w v
    | none => return if l.digits.contains 'z' then BV.allZ w else BV.allX w
  let k := l.base.bitsPerDigit
  let mut a := 0
  let mut b := 0
  for c in l.digits.toList do
    let (da, db) := if c == 'x' then (mask k, mask k) else if c == 'z' then (0, mask k)
      else (hexVal c, 0)
    a := (a <<< k) ||| da
    b := (b <<< k) ||| db
  let nd := k * l.digits.length
  let v : BV := ⟨max nd 1, a, b⟩
  if w ≤ nd then return v.resize w false
  -- extension: with x or z if the leftmost digit is x or z
  let first := l.digits.toList.headD '0'
  let ext := mask w ^^^ mask nd
  if first == 'x' then return ⟨w, a ||| ext, b ||| ext⟩
  if first == 'z' then return ⟨w, a, b ||| ext⟩
  return ⟨w, a, b⟩

/-- The value of an integer literal in a context of type `t`: an
unsized literal whose high-order bit is x or z is extended with x or z to
the width of the expression containing it (5.7.1). -/
def litValueIn (l : IntLit) (t : Ty) : BV :=
  let v := litValue l
  match l.size, t.intInfo? with
  | none, some fi =>
    if fi.width > v.w && v.w > 0 && v.bitB (v.w - 1) then v.resize fi.width true else v
  | _, _ => v

mutual
/-- Default (uninitialized) value of a type (6.8, Table 6-7): x for
4-state variables, z for 4-state nets, 0 for 2-state types. -/
def defaultVal (t : Ty) (isNet : Bool := false) : Val :=
  match t with
  | .real _ => .real 0
  | .string => .str ""
  | .event => .bv (BV.zero 32)
  | .unpacked e (.range r) => .arr (Array.replicate r.width (defaultVal e isNet))
  | .unpacked _ (.assoc _) => .assoc #[]
  | .unpacked _ _ => .arr #[]
  | .struct _ _ false _ ms => .strct (defaultVals ms isNet).toArray
  | .cls _ | .chandle | .null | .intf .. => .null
  | t =>
    match t.intInfo? with
    | some i => if !i.fs then .bv (BV.zero i.width) else if isNet then .bv (BV.allZ i.width) else .bv (BV.allX i.width)
    | none => .null

/-- The default values of the members, in order. -/
def defaultVals (ms : Members) (isNet : Bool) : List Val :=
  match ms with
  | .nil => []
  | .cons _ t r => defaultVal t isNet :: defaultVals r isNet
end

def Val.toBV (v : Val) (w : Nat) : BV :=
  match v with
  | .bv x => x
  | .real r => BV.ofInt w (floatToInt r)
  | .str s => BV.ofStr s
  | _ => BV.allX w

/-- The packed value of an assignment pattern (10.9.2) of the packed
structure or union `t` with the member values `vals`, where `ord` lists
the members in the order in which the pattern sets them.  A structure is
the concatenation of its members (7.2.1).  The members of a union share
the bits from the LSB (7.3.1), so a member set later overrides the ones
set before it. -/
def packedStructVal (t : Ty) (vals : Array Val) (ord : List Nat) : Val :=
  match t with
  | .struct _ .struct _ _ _ =>
    .bv (vals.foldl (fun acc v => acc.concat (v.toBV 0)) (BV.zero 0))
  | .struct _ _ _ _ ms =>
    let ws := ms.toList.map (·.2.width)
    let init := (defaultVal t).toBV t.width
    .bv (ord.foldl (fun acc j => acc.insert 0 ((vals.getD j .null).toBV (ws.getD j 0))) init)
  | _ => .bv (BV.zero 0)

def Val.toReal (v : Val) (signed : Bool) : Float :=
  match v with
  | .real r => r
  -- x and z bits are treated as 0 (6.12.1)
  | .bv x => intToFloat (BV.toIntS ⟨x.w, x.a &&& (mask x.w ^^^ x.b), 0⟩ signed)
  | _ => 0

/-- The value of the branch `v` (of type `branch`) of a conditional
operator of type `res`: an integral branch of a real conditional is
converted to real with its own signedness (11.8.2). -/
def condBranch (v : Val) (branch res : Ty) : Val :=
  match v with
  | .bv _ => if res.isReal then .real (v.toReal branch.signed) else v
  | v => v

/-- The result, of type `t`, of a conditional operator with an ambiguous
condition (11.4.11).  Integral values are combined bit by bit (Table
11-20).  For other types, the result is the value if both are equal.
Otherwise, unpacked arrays of the same size are combined element by
element, where an element that differs is the default value of the element
type (Table 7-1), and the result for all other types is the default value
of the type: `0.0` for a real, the empty string, `null`, an unpacked
structure of default values, and an empty array for arrays that differ in
size. -/
def condMerge (t : Ty) (x y : Val) : Val :=
  match x, y with
  | .bv x, .bv y => .bv (x.merge y)
  | x, y =>
    if x == y then x else
    match t, x, y with
    | .unpacked e _, .arr xs, .arr ys =>
      if xs.size == ys.size then
        .arr (xs.zipWith (fun a b => if a == b then a else defaultVal e) ys)
      else defaultVal t
    | _, _, _ => defaultVal t

/-- 2-state conversion: x and z become 0 (6.22.3). -/
def BV.to2 (v : BV) : BV := ⟨v.w, v.a &&& (mask v.w ^^^ v.b), 0⟩

/-- The value of a bit- or part-select of type `t`: an invalid index or
bits out of range read as x for a 4-state type and 0 for a 2-state one
(11.5.1). -/
def BV.selIn (v : BV) (t : Ty) : BV :=
  match t.intInfo? with
  | some ti => if ti.fs then v else v.to2
  | none => v

/-- Convert a value of type `src` as in an assignment to type `dst`
(10.7, 6.22.3, 6.24.1): integral values are truncated or extended
according to the signedness of the source; reals are rounded. -/
def convert (v : Val) (src dst : Ty) : Val :=
  match dst.intInfo? with
  | some di =>
    let r := match v with
      | .bv x => x.resize di.width src.signed
      | .real f => BV.ofInt di.width (floatToInt f)
      | .str s => (BV.ofStr s).resize di.width false
      | _ => BV.allX di.width
    .bv (if di.fs then r else r.to2)
  | none =>
    match dst with
    | .real k =>
      let f := v.toReal src.signed
      .real (if k == .shortreal then f.toFloat32.toFloat else f)
    | .string =>
      match v with
      | .bv x => .str x.toStr
      | v => v
    | .unpacked e _ =>
      match v, src with
      | .arr es, .unpacked se _ => .arr (es.map fun x => convert x se e)
      | v, _ => v
    | _ => v

/-! ## Array query functions (20.7) -/

/-- The packed and unpacked dimensions of an array or integral type, for
`queryDims`. -/
def arrayDims : Ty → List (Option Rng)
  | .unpacked e (.range r) => some r :: arrayDims e
  | .unpacked e _ => none :: arrayDims e
  | .logic _ _ ds => ds.map some
  | .packedArr e ds => ds.map some ++ arrayDims e
  | .enum _ b _ => arrayDims b
  | t => if t.isIntegral then [some ⟨(t.width : Int) - 1, 0⟩] else []

/-- The dimensions of a type for the array query functions (20.7),
dimension 1 (the slowest varying, unpacked before packed) first, with the
type definitions expanded; `none` for a dimension that is not fixed-size.
Their number is the value of `$dimensions`.

A scalar has no dimensions, an enum has those of its base type (6.19),
and an integer atom type and a packed structure or union have the
dimension `[n-1:0]`.  A `string` has one dimension, but it is not a
dimension of an array of strings.  The other types have none. -/
def queryDims (t : Ty) : List (Option Rng) :=
  if t matches .string then [none] else arrayDims t

/-- The value of `$unpacked_dimensions` (20.7). -/
def unpackedDimCount : Ty → Nat
  | .unpacked e _ => unpackedDimCount e + 1
  | _ => 0

/-- The value of the array query function `n` (20.7) for a fixed-size
dimension with range `r`. -/
def queryValue (n : String) (r : Rng) : Int :=
  if n == "$size" then (r.width : Int)
  else if n == "$left" then r.msb else if n == "$right" then r.lsb
  else if n == "$low" then min r.msb r.lsb else if n == "$high" then max r.msb r.lsb
  else if r.msb ≥ r.lsb then 1 else -1

/-- The value of the array query function `n` (20.7) for the dynamically
sized dimension `d` of the value `v`, `none` for `'x`.  A queue, a
dynamic array (and a string) of size `s` has `$left` 0, `$right` and
`$high` `s-1`, `$low` 0 and `$increment` -1, also when it is empty.  An
associative array with an integral index type has `$left` 0, `$right`
the highest index value of the type, `$low` and `$high` the lowest and
highest allocated index (`'x` if there is none), `$increment` -1; with
another index type, the result is `'x`. -/
def queryDynamic (n : String) (d : UDim) (v : Val) : Option Int :=
  match d, v with
  | .assoc k, v =>
    match k.intInfo? with
    | none => none
    | some ki =>
      let kvs := match v with
        | .assoc kvs => kvs.toList
        | _ => []
      let ks := kvs.map fun (key, _) => (key.toBV ki.width).toIntS ki.signed
      match n with
      | "$left" => some 0
      | "$right" => some (if ki.signed then 2 ^ (ki.width - 1) - 1 else 2 ^ ki.width - 1)
      | "$low" => ks.min?
      | "$high" => ks.max?
      | "$size" => some kvs.length
      | _ => some (-1)
  | _, v =>
    let s : Int := match v with
      | .arr es => es.size
      | .str s => s.length
      | _ => 0
    match n with
    | "$left" | "$low" => some 0
    | "$right" | "$high" => some (s - 1)
    | "$size" => some s
    | _ => some (-1)

/-! ## Set membership (11.4.13) -/

/-- Does the value `v` of the left operand of `inside` match the value
`iv` of a set element of type `t`, where `c` is the common type of the
comparisons?  Integral values are compared with `==?`, other values with
`==`.  An unpacked array element is traversed (11.4.13): it matches if
one of its elements does, which are converted to `c` first. -/
def insideItem (c : Ty) (v iv : Val) (t : Ty) (top : Bool := true) : B3 :=
  match t, iv with
  | .unpacked e _, .arr es =>
    es.foldl (fun r x => r.or (insideItem c v x e false)) .f
  | .unpacked e _, .assoc kvs =>
    kvs.foldl (fun r kv => r.or (insideItem c v kv.2 e false)) .f
  | t, iv =>
    -- an element of an array is at its own type
    let iv := if top then iv else convert iv t (if c.isReal && !t.isReal then t else c)
    match v, iv with
    | .bv xv, .bv y => BV.wildEq xv (y.resize xv.w false)
    | v, iv => .ofBool (v == iv)

/-! ## Assignment patterns (10.9) -/

/-- The type of the elements of the leading dimension of a packed array
type `t` whose elements have `ew` bits. -/
def packedElemTy (t : Ty) (ew : Nat) : Ty :=
  match t with
  | .logic fs _ (_ :: d :: ds) => .logic fs false (d :: ds)
  | .packedArr e [_] => e
  | .packedArr e (_ :: d :: ds) => .packedArr e (d :: ds)
  | t => Ty.bv ew false t.fs

/-- The value of an element or member of type `t` of an assignment
pattern that no index or member key sets (10.9.1, 10.9.2): the value of
the last type key `(type, value, type of the value)` for `t`; else, if
`t` is an unpacked array or unpacked structure and is not the type of
the `default` value, the keys are applied recursively to its elements or
members, also of packed structures and of packed arrays with more than
one dimension, which are not simple bit vector types (6.11.1); else the
`default` value `(value, type)` converted to `t`. -/
def patternFill (keys : List (Ty × Val × Ty)) (dflt : Option (Val × Ty)) (t : Ty) : Val :=
  match keys.reverse.find? (fun k => decide (k.1 = t)) with
  | some (_, v, vt) => convert v vt t
  | none =>
    let leaf := match dflt with
      | some (v, vt) => convert v vt t
      | none => defaultVal t
    if dflt.any (fun d => decide (d.2 = t)) then leaf
    else
      match t with
      | .unpacked e (.range r) => .arr (Array.replicate r.width (patternFill keys dflt e))
      -- a dynamically sized array: empty
      | .unpacked _ _ => defaultVal t
      | .struct _ _ false _ ms =>
        .strct (ms.toList.attach.map fun ⟨(_, mt), _⟩ => patternFill keys dflt mt).toArray
      | .struct _ .struct true _ ms =>
        .bv ((ms.toList.attach.map fun ⟨(_, mt), _⟩ =>
          (patternFill keys dflt mt).toBV mt.width).foldl BV.concat (BV.zero 0))
      | .logic fs _ (r :: d :: ds) =>
        let e := patternFill keys dflt (.logic fs false (d :: ds))
        .bv ((List.replicate r.width (e.toBV (dimsWidth (d :: ds)))).foldl BV.concat (BV.zero 0))
      | .packedArr el [r] =>
        let e := patternFill keys dflt el
        .bv ((List.replicate r.width (e.toBV el.width)).foldl BV.concat (BV.zero 0))
      | .packedArr el (r :: d :: ds) =>
        let e := patternFill keys dflt (.packedArr el (d :: ds))
        .bv ((List.replicate r.width (e.toBV (el.width * dimsWidth (d :: ds)))).foldl BV.concat
          (BV.zero 0))
      | _ => leaf
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have := Members.sizeOf_lt_of_mem_toList ‹_›; simp_all; omega)

/-- The members, of the types `ts`, that the `default` and the type keys of
an assignment pattern set, in the order in which they are set: all by the
`default`, then those of the type of each key (10.9.2).  A member set later
overrides the ones set before it in a packed union (`packedStructVal`). -/
def patternFillOrd (keys : List (Ty × Val × Ty)) (dflt : Option (Val × Ty)) (ts : List Ty) :
    Array Nat :=
  let js := List.range ts.length
  ((if dflt.isSome then js else []) ++
    keys.flatMap fun k => js.filter fun j => decide (ts[j]? = some k.1)).toArray

/-! ## Bit streams (6.24.3, 11.4.14) -/

/-- Order of the keys of an associative array with index type `k`
(index-sorted order, 7.8): signed for a signed index type. -/
def keyLt (k : Ty) : Val → Val → Bool
  | .bv x, .bv y => x.toIntS k.signed < y.toIntS k.signed
  | .str x, .str y => x < y
  | _, _ => false

mutual
/-- The bits of a value of a bit-stream type, element 0 or the first
member first (6.24.3, 11.4.14.1); `none` for class handles. -/
def packBits (v : Val) (t : Ty) : Option BV :=
  let cat (acc : Option BV) (x : Option BV) : Option BV := do pure ((← acc).concat (← x))
  match t, v with
  | .string, .str s => some (BV.ofStr s)
  | .unpacked e (.assoc k), .assoc kvs =>
    (kvs.qsort (fun p q => keyLt k p.1 q.1)).foldl (fun acc (_, x) => cat acc (packBits x e))
      (some (BV.zero 0))
  | .unpacked e _, .arr es => es.foldl (fun acc x => cat acc (packBits x e)) (some (BV.zero 0))
  | .struct _ .struct false _ ms, .strct fs => packMembers ms fs.toList (some (BV.zero 0))
  | .struct _ _ false _ ms, .strct fs =>
    match ms, fs.toList with
    | .cons _ mt _, x :: _ => packBits x mt
    | _, _ => some (BV.zero 0)
  | .cls _, _ | .chandle, _ | .null, _ | .event, _ => none
  | t, v => if t.isIntegral then some ((v.toBV t.width).resize t.width false) else none

/-- `packBits` of the members `fs` of a structure with members `ms`,
concatenated to `acc`, first member first. -/
def packMembers (ms : Members) (fs : List Val) (acc : Option BV) : Option BV :=
  match ms, fs with
  | .cons _ mt r, x :: xs =>
    packMembers r xs (do pure ((← acc).concat (← packBits x mt)))
  | _, _ => acc
end

/-- `w` bits of the stream `b` starting `pos` bits from its most
significant end; bits beyond the end are 0. -/
def streamTake (b : BV) (pos w : Nat) : BV :=
  if pos + w ≤ b.w then b.extract (b.w - pos - w : Nat) w
  else
    let avail := b.w - min pos b.w
    let part := if avail == 0 then BV.zero 0 else b.extract 0 avail
    part.concat (BV.zero (w - avail))

mutual
/-- Fill a value of type `t` from the stream `b`, starting `pos` bits from
its most significant end (6.24.3, 11.4.14.3); a dynamically sized array
takes all the remaining bits (greedy), rounded up to whole elements.
Returns the value and the number of bits consumed. -/
def unpackBits (t : Ty) (b : BV) (pos : Nat) : Val × Nat :=
  match t with
  | .string =>
    let n := (b.w - min pos b.w) / 8
    (.str (streamTake b pos (8 * n)).toStr, 8 * n)
  | .unpacked e (.range r) => Id.run do
    let mut es := #[]
    let mut p := pos
    for _ in [0:r.width] do
      let (v, k) := unpackBits e b p
      es := es.push v
      p := p + k
    return (.arr es, p - pos)
  | .unpacked _ (.assoc _) => (.assoc #[], 0)
  | .unpacked e _ => Id.run do
    let rest := b.w - min pos b.w
    let ew := (unpackBits e (BV.zero 0) 0).2
    if ew == 0 then return (.arr #[], 0)
    let n := (rest + ew - 1) / ew
    let mut es := #[]
    let mut p := pos
    for _ in [0:n] do
      let (v, k) := unpackBits e b p
      es := es.push v
      p := p + k
    return (.arr es, p - pos)
  | .struct _ .struct false _ ms =>
    let (fs, p) := unpackMembers ms b #[] pos
    (.strct fs, p - pos)
  | .struct _ _ false _ ms =>
    match ms with
    | .cons _ mt rest =>
      let (v, k) := unpackBits mt b pos
      (.strct (#[v] ++ (rest.toList.map fun (_, t) => defaultVal t).toArray), k)
    | .nil => (.strct #[], 0)
  | t =>
    match t.intInfo? with
    | some i =>
      let x := streamTake b pos i.width
      (.bv (if i.fs then x else x.to2), i.width)
    | none => (defaultVal t, 0)

/-- `unpackBits` of the members `ms`, pushed to `fs`, from position `p`;
returns the members and the end position. -/
def unpackMembers (ms : Members) (b : BV) (fs : Array Val) (p : Nat) : Array Val × Nat :=
  match ms with
  | .nil => (fs, p)
  | .cons _ mt r =>
    let (v, k) := unpackBits mt b p
    unpackMembers r b (fs.push v) (p + k)
end

/-! ## Formatting (21.2.1) -/

def padLeft (s : String) (n : Nat) (c : Char := ' ') : String :=
  if s.length ≥ n then s else "".pushn c (n - s.length) ++ s

def natDigits (n : Nat) : String := toString n

/-- Number of decimal digits needed for values of width `w`. -/
def decWidth (w : Nat) (signed : Bool) : Nat :=
  if signed && w > 0 then (natDigits (2 ^ (w - 1))).length + 1
  else (natDigits (mask w)).length

/-- `%d`: decimal; x/z if all bits are x/z, X/Z if some are (21.2.1.4). -/
def fmtDec (v : BV) (signed : Bool) (pad : Bool) : String :=
  let s :=
    if v.b != 0 then
      let allUnk := v.b == mask v.w
      let anyX := (v.a &&& v.b) != 0
      let allX := (v.a &&& v.b) == mask v.w
      let allZ := v.a &&& v.b == 0 && allUnk
      if allX then "x" else if allZ then "z" else if anyX then "X" else "Z"
    else toString (v.toIntS signed)
  if pad then padLeft s (decWidth v.w signed) else s

/-- `%b`, `%o`, `%h`: `k` bits per digit. -/
def fmtRadix (v : BV) (k : Nat) (pad : Bool) : String := Id.run do
  let n := max 1 ((v.w + k - 1) / k)
  let mut s := ""
  for i in [0:n] do
    let sh := k * (n - 1 - i)
    let bitsHere := min k (v.w - sh)
    let m := mask bitsHere
    let da := (v.a >>> sh) &&& m
    let db := (v.b >>> sh) &&& m
    let c :=
      if db == 0 then (Nat.toDigits 16 da).headD '0'
      else if db == m && da == m then 'x'
      else if db == m && da == 0 then 'z'
      else if da &&& db != 0 then 'X' else 'Z'
    s := s.push c
  if pad then return s
  -- without padding: drop leading zeros (keep one digit)
  let cs := s.toList
  let rest := cs.dropWhile (· == '0')
  return if rest.isEmpty then "0" else String.ofList rest

/-- A real as with `%g`: without trailing zeros. -/
def fmtRealG (f : Float) : String :=
  let s := f.toString
  if s.contains '.' && !s.contains 'e' then
    let cs := (s.toList.reverse.dropWhile (· == '0'))
    let cs := if cs.headD ' ' == '.' then cs.drop 1 else cs
    String.ofList cs.reverse
  else s

/-! ## Time units and precisions (3.14, 5.8) -/

/-- `10^k` as a real. -/
def pow10F (k : Int) : Float :=
  if k ≥ 0 then Float.ofNat (10 ^ k.toNat) else 1 / Float.ofNat (10 ^ k.natAbs)

/-- The value of the time literal `t` (5.8) in a scope with the time
unit `u` and the time precision `p`: scaled to the unit and rounded to
the precision.  `1step` is the global precision `pg` (3.14.3). -/
def timeLitValue (t : String) (u p pg : Int) : Float :=
  let (mant, scale) := parseRealParts t
  let unit := String.ofList (t.toList.reverse.takeWhile Char.isAlpha).reverse
  match timeUnitExp? unit with
  | some e =>
    -- `mant * 10^(scale + e - p)` steps of the precision
    let n := floatToInt (sciToFloat mant (scale + e - p))
    intToFloat n / pow10F (u - p)
  | none => pow10F (pg - u)

/-- The time unit and precision of a design element (3.14.2.3), as powers
of ten in seconds: those of its `timeunit` and `timeprecision`
declarations, else those of the `` `timescale `` in effect at its
declaration, else those of the compilation unit `cu`, else 1 s.  A
precision longer than the unit (of the default) is the unit. -/
def timeScaleOf (items : List (Item α)) (ts : Option (Int × Int))
    (cu : Option Int × Option Int) : Int × Int :=
  let decl := items.filterMap fun | .timeunits _ u p => some (u, p) | _ => none
  let du := decl.findSome? fun (u, _) => u.bind timeValueExp?
  let dp := decl.findSome? fun (_, p) => p.bind timeValueExp?
  let u := (du <|> ts.map (·.1) <|> cu.1).getD 0
  let p := (dp <|> ts.map (·.2) <|> cu.2).getD 0
  (u, min u p)

/-- The `timeunit` and `timeprecision` declared in the compilation unit
(3.14.2.3), given its items. -/
def cuTimeOf (items : List (Item α)) : Option Int × Option Int :=
  let decl := items.filterMap fun | .timeunits _ u p => some (u, p) | _ => none
  (decl.findSome? (·.1.bind timeValueExp?), decl.findSome? (·.2.bind timeValueExp?))

end SV.Sim
