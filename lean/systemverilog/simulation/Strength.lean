/-
  Strengths (28.11–28.15) and user-defined primitives (29): the pure
  parts.

  A strength value of one bit is a range of the scale of strengths of
  Figure 28-2, written as signed levels: `-7` (Su0) ... `-1` (Sm0), `0`
  (HiZ), `1` (Sm1) ... `7` (Su1).  An unambiguous signal is a range of
  one level; an ambiguous one (28.12.2) is the range `[lo, hi]` of all
  the levels it may have.  A value is encoded as the number
  `(lo + 7) * 15 + (hi + 7)` (a *strength code*).  The logic value of a
  code is 0 if all its levels are in the 0 part of the scale, 1 if all
  are in the 1 part, z for HiZ alone, and x otherwise (also for the
  ranges `L` = 0 or z and `H` = 1 or z of 28.6).

  The combination of two strength values (28.12) is computed pointwise:
  each pair of levels of the two ranges gives the stronger level, the
  common level of equal levels, or for equal strengths of opposite values
  the range of both (28.12.2), or for the wired net types the level of
  the value that wins the wired logic (28.12.4); the result is the
  smallest range that contains all these results (28.12.2, 28.12.3).
-/
import simulation.Value

namespace SV.Sim

open SV

/-! ## Strength codes -/

@[inline] def mkSC (lo hi : Int) : Nat := (lo + 7).toNat * 15 + (hi + 7).toNat
@[inline] def scLo (c : Nat) : Int := ((c / 15 : Nat) : Int) - 7
@[inline] def scHi (c : Nat) : Int := ((c % 15 : Nat) : Int) - 7

/-- HiZ -/
def scZ : Nat := 112
def scSt0 : Nat := mkSC (-6) (-6)
def scSt1 : Nat := mkSC 6 6
def scStX : Nat := mkSC (-6) 6

/-- The level (Table 28-7) of a drive strength keyword. -/
def lvlOf : StrengthLevel → Nat
  | .supply => 7 | .strong => 6 | .pull => 5 | .weak => 3 | .highz => 0

/-- The charge strength level of a `trireg` (`small`, `medium`, `large`;
28.15.2), medium by default. -/
def chargeLvl : Option String → Nat
  | some "small" => 1
  | some "large" => 4
  | _ => 2

/-- The logic value of a strength code: 0, 1, 2 (x) or 3 (z). -/
@[inline] def scBit (c : Nat) : Nat :=
  let lo := scLo c
  let hi := scHi c
  if hi < 0 then 0 else if lo > 0 then 1 else if lo == 0 && hi == 0 then 3 else 2

/-- The bit `i` of a vector as 0, 1, 2 (x) or 3 (z). -/
@[inline] def bvBit (v : BV) (i : Nat) : Nat :=
  match v.bitA i, v.bitB i with
  | false, false => 0
  | true, false => 1
  | true, true => 2
  | false, true => 3

/-- The code driven for the value `b` (0, 1, 2 = x, 3 = z, 4 = L, 5 = H)
with the strengths `s0` and `s1` (levels): `highz0` (`s0 = 0`) turns a
0 into z and an x into H, and similarly for `highz1` (28.3.2). -/
def scDrive (s0 s1 : Nat) (b : Nat) : Nat :=
  let s0 : Int := s0
  let s1 : Int := s1
  match b with
  | 0 => mkSC (-s0) (-s0)
  | 1 => mkSC s1 s1
  | 2 => mkSC (-s0) s1
  | 3 => scZ
  | 4 => mkSC (-s0) 0
  | _ => mkSC 0 s1

/-- The codes of a vector driven with strong strength (LSB first). -/
def codesOfBV (v : BV) : Array Nat := Id.run do
  let mut cs := Array.mkEmpty v.w
  for i in [0:v.w] do
    cs := cs.push (scDrive 6 6 (bvBit v i))
  return cs

/-- The codes of a vector driven with the strengths `s0`, `s1`. -/
def codesWith (s0 s1 : Nat) (v : BV) : Array Nat := Id.run do
  let mut cs := Array.mkEmpty v.w
  for i in [0:v.w] do
    cs := cs.push (scDrive s0 s1 (bvBit v i))
  return cs

/-- The logic values of codes. -/
def bvOfCodes (cs : Array Nat) : BV := Id.run do
  let mut a := 0
  let mut b := 0
  for i in [0:cs.size] do
    match scBit cs[i]! with
    | 0 => pure ()
    | 1 => a := a ||| (1 <<< i)
    | 3 => b := b ||| (1 <<< i)
    | _ => a := a ||| (1 <<< i); b := b ||| (1 <<< i)
  return ⟨cs.size, a, b⟩

/-- Combination of two strength values (28.12); `mode` 0 for `wire` and
`tri`, 1 for wired and (`wand`, `triand`), 2 for wired or (`wor`,
`trior`) (28.12.4). -/
def scComb (mode : Nat) (a b : Nat) : Nat := Id.run do
  if a == scZ then return b
  if b == scZ then return a
  if a == b then return a
  let a1 := scLo a
  let a2 := scHi a
  let b1 := scLo b
  let b2 := scHi b
  let minAbs (x1 x2 : Int) : Nat := if x1 ≤ 0 && 0 ≤ x2 then 0 else min x1.natAbs x2.natAbs
  let ma := minAbs a1 a2
  let mb := minAbs b1 b2
  let mut lo : Int := 8
  let mut hi : Int := -8
  -- the levels of one range against the other range
  for (x1, x2, y1, y2, my) in [(a1, a2, b1, b2, mb), (b1, b2, a1, a2, ma)] do
    let mut p := x1
    for _ in [0:(x2 - x1 + 1).toNat] do
      let ap := p.natAbs
      let tie := p != 0 && y1 ≤ -p && -p ≤ y2
      let wins := my < ap || (y1 ≤ p && p ≤ y2) ||
        (tie && ((mode == 1 && p < 0) || (mode == 2 && p > 0)))
      if wins then
        lo := min lo p; hi := max hi p
      if tie && mode == 0 then
        lo := min lo (-(ap : Int)); hi := max hi ap
      p := p + 1
  return mkSC lo hi

/-- Strength reduction by a nonresistive device (28.13): supply becomes
strong. -/
def scReduce (c : Nat) : Nat :=
  let f (l : Int) : Int := if l == 7 then 6 else if l == -7 then -6 else l
  mkSC (f (scLo c)) (f (scHi c))

/-- Strength reduction by a resistive device (Table 28-8). -/
def scReduceR (c : Nat) : Nat :=
  let t : Nat → Nat
    | 7 => 5 | 6 => 5 | 5 => 3 | 4 => 2 | 3 => 2 | 2 => 1 | 1 => 1 | _ => 0
  let f (l : Int) : Int := if l < 0 then -((t l.natAbs : Nat) : Int) else (t l.toNat : Nat)
  mkSC (f (scLo c)) (f (scHi c))

/-- The range of `c` joined with HiZ (a switch with an unknown control:
the results L and H, Table 28-6). -/
def scWithZ (c : Nat) : Nat := mkSC (min (scLo c) 0) (max (scHi c) 0)

/-- The three characters of `%v` (21.2.1.4). -/
def scFormat (c : Nat) : String :=
  let mn : Nat → String
    | 7 => "Su" | 6 => "St" | 5 => "Pu" | 4 => "La" | 3 => "We" | 2 => "Me" | 1 => "Sm"
    | _ => "Hi"
  let lo := scLo c
  let hi := scHi c
  if lo == 0 && hi == 0 then "HiZ"
  else if hi < 0 then
    if lo == hi then mn lo.natAbs ++ "0" else s!"{lo.natAbs}{hi.natAbs}0"
  else if lo > 0 then
    if lo == hi then mn hi.natAbs ++ "1" else s!"{hi.natAbs}{lo.natAbs}1"
  else if hi == 0 then mn lo.natAbs ++ "L"
  else if lo == 0 then mn hi.natAbs ++ "H"
  else if lo.natAbs == hi.natAbs then mn hi.natAbs ++ "X"
  else s!"{lo.natAbs}{hi.natAbs}X"

/-- A driven value: a vector driven with strong strength (the common
case, resolved bitwise), or the strength codes of each bit, LSB first. -/
inductive DV where
  | v (x : BV)
  | s (cs : Array Nat)
  deriving Inhabited, BEq

def DV.width : DV → Nat
  | .v x => x.w
  | .s cs => cs.size

def DV.codes : DV → Array Nat
  | .v x => codesOfBV x
  | .s cs => cs

/-- An undriven (z) value. -/
def DV.z (w : Nat) : DV := .v (BV.allZ w)

/-- Bitwise resolution of two vectors driven with the same strength
(Tables 6-2, 6-3, 6-4); `mode` as for `scComb`. -/
def resolveBV (mode : Nat) (x y : BV) : BV :=
  let m := mask x.w
  let zx := x.b &&& (m ^^^ x.a)
  let zy := y.b &&& (m ^^^ y.a)
  let nz := m ^^^ (zx ||| zy)
  -- both driven and different, or one of them x
  let diff := nz &&& ((x.a ^^^ y.a) ||| (x.b ^^^ y.b) ||| x.b ||| y.b)
  let same := nz ^^^ diff
  let base_a := (zx &&& y.a) ||| ((m ^^^ zx) &&& zy &&& x.a) ||| (same &&& x.a)
  let base_b := (zx &&& y.b) ||| ((m ^^^ zx) &&& zy &&& x.b) ||| (same &&& x.b)
  match mode with
  | 1 =>
    -- a 0 of either dominates
    let z0 := nz &&& ((m ^^^ (x.a ||| x.b)) ||| (m ^^^ (y.a ||| y.b)))
    let d := diff &&& (m ^^^ z0)
    ⟨x.w, base_a ||| d, base_b ||| d⟩
  | 2 =>
    let o1 := nz &&& ((x.a &&& (m ^^^ x.b)) ||| (y.a &&& (m ^^^ y.b)))
    let d := diff &&& (m ^^^ o1)
    ⟨x.w, base_a ||| d ||| (diff &&& o1), base_b ||| d⟩
  | _ => ⟨x.w, base_a ||| diff, base_b ||| diff⟩

/-! ## Gates with strengths -/

/-- The output of a gate (Tables 28-3 to 28-5) as 0, 1, 2 (x), 3 (z),
4 (L) or 5 (H); an input z is x. -/
def gateOut4 (k : String) (ins : List BV) : Nat :=
  let bit (v : BV) : Nat := if v.b % 2 == 1 then 2 else v.a % 2
  let neg : Nat → Nat
    | 0 => 1
    | 1 => 0
    | _ => 2
  let bs := ins.map bit
  let and_ := if bs.contains 0 then 0 else if bs.all (· == 1) then 1 else 2
  let or_ := if bs.contains 1 then 1 else if bs.all (· == 0) then 0 else 2
  let xor_ := if bs.contains 2 then 2 else (bs.filter (· == 1)).length % 2
  let tri (en : Nat) (d : Nat) : Nat :=
    match bs[1]? with
    | some c => if c == en then d else if c == 2 then (if d == 0 then 4 else if d == 1 then 5 else 2) else 3
    | none => 2
  let d := bs.headD 2
  match k with
  | "and" => and_ | "nand" => neg and_
  | "or" => or_ | "nor" => neg or_
  | "xor" => xor_ | "xnor" => neg xor_
  | "buf" => d
  | "not" => neg d
  | "bufif1" => tri 1 d | "bufif0" => tri 0 d
  | "notif1" => tri 1 (neg d) | "notif0" => tri 0 (neg d)
  | _ => 2

/-- The output of a MOS switch (28.7, Table 28-6) for the strength code
`d` of the data input and the control value `c` (0, 1, 2 = x, 3 = z);
`en` is the control value that turns the switch on (1 for `nmos`, 0 for
`pmos`), `res` for the resistive switches (28.13, 28.14). -/
def mosOut (en : Nat) (res : Bool) (d : Nat) (c : Nat) : Nat :=
  let d := if res then scReduceR d else scReduce d
  if c == en then d else if c == 1 - en then scZ else scWithZ d

/-! ## User-defined primitives (29) -/

/-- An entry of an input field of a compiled UDP table row: the set of
input values that a level entry matches (bit 0: 0, bit 1: 1, bit 2: x),
or the sets of the old and the new value of an edge (29.3.6). -/
structure UdpField where
  lv : Nat := 7
  edge : Option (Nat × Nat) := none
  deriving Inhabited

structure UdpRow where
  ins : Array UdpField
  /-- the input with an edge, if any -/
  edgeIn : Option Nat
  /-- the current state field (sequential UDPs) -/
  st : Nat := 7
  /-- 0, 1, 2 (x), or 3 (`-`: no change) -/
  out : Nat
  deriving Inhabited

structure UdpTbl where
  name : String
  sequential : Bool
  /-- 0, 1 or 2 (x) -/
  init : Nat
  nins : Nat
  rows : Array UdpRow
  deriving Inhabited

def udpLevel (s : String) : Nat :=
  match s with
  | "0" => 1 | "1" => 2 | "x" | "X" => 4 | "b" | "B" => 3 | _ => 7

def udpOutVal (s : String) : Nat :=
  match s with
  | "0" => 0 | "1" => 1 | "-" => 3 | _ => 2

/-- An input field: a level, an edge `(vw)` or an edge abbreviation
(Table 29-1). -/
def udpField (s : String) : UdpField :=
  match s with
  | "r" | "R" => { edge := some (1, 2) }
  | "f" | "F" => { edge := some (2, 1) }
  | "p" | "P" => { edge := some (5, 6) }
  | "n" | "N" => { edge := some (6, 5) }
  | "*" => { edge := some (7, 7) }
  | _ =>
    if s.startsWith "(" && s.length == 4 then
      let cs := s.toList
      { edge := some (udpLevel (cs[1]!).toString, udpLevel (cs[2]!).toString) }
    else { lv := udpLevel s }

def compileUdp (name : String) (sequential : Bool) (init : Option String)
    (rows : List (List String × Option String × String)) : UdpTbl :=
  let rs := rows.toArray.map fun (syms, cur, out) =>
    let ins := syms.toArray.map udpField
    let edgeIn := (List.range ins.size).find? fun i => ins[i]!.edge.isSome
    { ins, edgeIn, st := (cur.map udpLevel).getD 7, out := udpOutVal out : UdpRow }
  let init := match init with
    | some "0" => 0
    | some "1" => 1
    | _ => 2
  { name, sequential, init, nins := (rows.head?.map (·.1.length)).getD 0, rows := rs }

@[inline] def valMask (v : Nat) : Nat := 1 <<< (min v 2)

/-- Do the inputs `ins` (0, 1, 2) and the state match a row as a level
row (the edge entry, if any, is ignored for input `skip`)? -/
def udpLevelMatch (r : UdpRow) (ins : Array Nat) (st : Nat) (skip : Option Nat) : Bool := Id.run do
  if r.st &&& valMask st == 0 then return false
  for i in [0:r.ins.size] do
    if some i == skip then continue
    let f := r.ins[i]!
    if f.edge.isSome then return false
    if f.lv &&& valMask (ins[i]?.getD 2) == 0 then return false
  return true

/-- The output of a combinational UDP (29.4): the output of the first
row that matches, x if none does. -/
def udpComb (t : UdpTbl) (ins : Array Nat) : Nat :=
  match t.rows.find? (udpLevelMatch · ins 0 none) with
  | some r => r.out
  | none => 2

/-- The next state of a sequential UDP (29.5, 29.6) after input `i`
changed from `old` to the value in `ins`: a level row that matches
takes precedence over an edge row (29.9, 29.10); without a matching row
the next state is x. -/
def udpStep (t : UdpTbl) (st : Nat) (ins : Array Nat) (i : Nat) (old : Nat) : Nat := Id.run do
  let new := ins[i]?.getD 2
  let res (o : Nat) : Nat := if o == 3 then st else o
  for r in t.rows do
    if r.edgeIn.isNone && udpLevelMatch r ins st none then return res r.out
  for r in t.rows do
    if r.edgeIn == some i then
      let some (fm, tm) := r.ins[i]!.edge | continue
      if fm &&& valMask old != 0 && tm &&& valMask new != 0 && udpLevelMatch' r ins st i then
        return res r.out
  return 2
where
  udpLevelMatch' (r : UdpRow) (ins : Array Nat) (st : Nat) (i : Nat) : Bool := Id.run do
    if r.st &&& valMask st == 0 then return false
    for j in [0:r.ins.size] do
      if j == i then continue
      let f := r.ins[j]!
      if f.lv &&& valMask (ins[j]?.getD 2) == 0 then return false
    return true

end SV.Sim
