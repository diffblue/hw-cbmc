/-
  Functional coverage (Clause 19 of IEEE 1800-2017): the data of the
  covergroup instances of a simulation and the computations on them that
  need no evaluation of expressions: sets of values of bins, the
  distribution of values among bins (19.5.1), automatic bins (19.5.3),
  transitions (19.5.2), the bins of crosses (19.6) and the coverage
  numbers (19.11).  `CoverRun.lean` builds the instances and samples
  them.

  The values of a coverpoint of an integral type of width `M` are the
  integers of its type (`Dom`).  A set of values of bins (`VSet`) is a
  list of ranges of these values: the values of bins are resolved to the
  type of the coverpoint (19.5.7, `resolve`), and a value of bins with x
  or z bits is in no bin, unless the bins are wildcard bins, where these
  bits stand for 0 and 1 (19.5.4, `wildPatterns`).  A sampled value with
  x or z bits is in none of these sets.
-/
import simulation.Value
import elaboration.Cover
import Std.Data.HashMap

namespace SV.Sim
namespace Cov

open SV

/-- The values of a coverpoint: those of an integral type with this
width and signedness. -/
structure Dom where
  width  : Nat
  signed : Bool
  deriving Inhabited

/-- The lowest and the highest value (`$` in a range, 19.5.1). -/
def Dom.lo (d : Dom) : Int := if d.signed then -(2 ^ (d.width - 1) : Int) else 0
def Dom.hi (d : Dom) : Int :=
  if d.signed then (2 ^ (d.width - 1) : Int) - 1 else (2 ^ d.width : Int) - 1

/-- The value of the bits `a` of a 2-state value. -/
def Dom.ofRaw (d : Dom) (a : Nat) : Int :=
  if d.signed && a ≥ 2 ^ (d.width - 1) then (a : Int) - (2 ^ d.width : Int) else a

/-- A sampled value: its bits (`BV`), and its value if it has no x or z
bits. -/
structure SVal where
  a   : Nat
  b   : Nat
  int : Int
  deriving Inhabited

def SVal.known (v : SVal) : Bool := v.b == 0

def SVal.of (d : Dom) (x : BV) : SVal :=
  let x := x.resize d.width d.signed
  { a := x.a, b := x.b, int := d.ofRaw x.a }

/-- The bits of a 4-state value as binary digits. -/
def bits4 (w a b : Nat) : String :=
  String.ofList ((List.range w).reverse.map fun i =>
    match a.testBit i, b.testBit i with
    | false, false => '0' | true, false => '1' | true, true => 'x' | false, true => 'z')

/-- A sampled value in a message or in the name of a bin. -/
def SVal.text (d : Dom) (v : SVal) : String :=
  if v.known then toString v.int else s!"'b{bits4 d.width v.a v.b}"

/-- An element of the values of bins: the values `lo..hi` (`lo ≤ hi`). -/
structure VItem where
  lo : Int
  hi : Int
  deriving Inhabited, BEq

def VItem.count (x : VItem) : Nat := (x.hi - x.lo).toNat + 1

/-- A sampled value with x or z bits is in no range (19.5.3, 19.5.4,
19.5.7). -/
def VItem.has (v : SVal) (x : VItem) : Bool := v.b == 0 && x.lo ≤ v.int && v.int ≤ x.hi

def VItem.text (x : VItem) : String :=
  if x.lo == x.hi then toString x.lo else s!"{x.lo}:{x.hi}"

/-- The values of bins, in the order of their declaration (with
repetitions: the distribution of 19.5.1 counts them). -/
abbrev VSet := Array VItem

def VSet.has (s : VSet) (v : SVal) : Bool := s.any (·.has v)

def VSet.count (s : VSet) : Nat := s.foldl (fun n x => n + x.count) 0

/-- The ranges of `s`, sorted and merged. -/
def VSet.ranges (s : VSet) : Array (Int × Int) :=
  let rs := s.toList.map fun x => (x.lo, x.hi)
  (rs.mergeSort fun x y => x.1 ≤ y.1).foldl (fun acc (lo, hi) =>
    match acc.back? with
    | some (l, h) => if lo ≤ h + 1 then acc.pop.push (l, max h hi) else acc.push (lo, hi)
    | none => acc.push (lo, hi)) #[]

/-- The range `lo..hi` without the sorted and merged ranges `ig`. -/
def subRange (ig : Array (Int × Int)) (lo hi : Int) : Array (Int × Int) := Id.run do
  let mut out := #[]
  let mut cur := lo
  for (l, h) in ig do
    if h < cur then continue
    if l > hi then break
    if l > cur then out := out.push (cur, l - 1)
    cur := h + 1
  if cur ≤ hi then out := out.push (cur, hi)
  return out

/-- `s` without the values of the sorted and merged ranges `ig`: the
values of ignored and illegal bins are removed from the other bins
(19.5.5, 19.5.6). -/
def VSet.minus (s : VSet) (ig : Array (Int × Int)) : VSet :=
  s.flatMap fun x => (subRange ig x.lo x.hi).map fun (l, h) => ⟨l, h⟩

/-- Do `s` and `t` have a value in common? -/
def VSet.meets (s t : VSet) : Bool :=
  s.any fun x => t.any fun y => x.lo ≤ y.hi && y.lo ≤ x.hi

/-- The values of `s` one by one, in order, if there are at most `cap`. -/
def VSet.values (s : VSet) (cap : Nat) : Option VSet :=
  if s.count > cap then none else
  some (s.flatMap fun x =>
    ((List.range x.count).map fun (i : Nat) => (⟨x.lo + i, x.lo + i⟩ : VItem)).toArray)

/-- The distinct values of a list of single values, in the order of
their first occurrence. -/
def distinct (vs : VSet) : VSet := Id.run do
  let mut seen : Std.HashMap Int Unit := {}
  let mut out : VSet := #[]
  for v in vs do
    unless seen.contains v.lo do
      seen := seen.insert v.lo ()
      out := out.push v
  return out

/-- The first `k` values of `s`, and the others. -/
def takeVals (s : VSet) (k : Nat) : VSet × VSet := Id.run do
  let mut need := k
  let mut front : VSet := #[]
  let mut rest : VSet := #[]
  for it in s do
    if need == 0 then rest := rest.push it
    else
      let c := it.count
      if c ≤ need then
        front := front.push it
        need := need - c
      else
        front := front.push ⟨it.lo, it.lo + need - 1⟩
        rest := rest.push ⟨it.lo + need, it.hi⟩
        need := 0
  return (front, rest)

/-- The values `s` distributed among `n` bins `b[n]` (19.5.1): with
more values than bins, each bin gets `count / n` values, in order, and
the last bin the remaining ones; otherwise each value gets a bin, and
the other bins are empty. -/
def distribute (s : VSet) (n : Nat) : Array VSet := Id.run do
  let total := s.count
  let per := if total ≤ n then 1 else total / n
  let mut out : Array VSet := #[]
  let mut rest := s
  for i in [0:n] do
    if i + 1 == n && total > n then out := out.push rest
    else
      let (f, r) := takeVals rest per
      out := out.push f
      rest := r
  return out

/-! ### Value resolution (19.5.7) -/

/-- The values of a coverpoint with the values `d` that the values
`lo..hi` of bins are (19.5.7): a value of bins is cast to the type of
the coverpoint, and it is dropped (with a warning) if it is negative
and the coverpoint is unsigned, or if the cast changes it "under normal
comparison rules for `==`".  `signed` says that the values of bins are
signed: then the comparison is one of integers (with an unsigned
coverpoint, of the non-negative ones).  Otherwise the comparison is
unsigned: a value below `2^M` is kept, and it is the value of the
coverpoint with the same `M` bits, which is negative for a signed
coverpoint if the highest bit is 1.  The result has fewer values than
`lo..hi` if some were dropped. -/
def resolve (d : Dom) (signed : Bool) (lo hi : Int) : VSet :=
  let rng (l h : Int) : VSet := if l ≤ h then #[⟨l, h⟩] else #[]
  if signed then rng (max lo d.lo) (min hi d.hi)
  else
    -- negative values (a signed bound of a range with an unsigned one)
    let neg := if d.signed then rng (max lo d.lo) (min hi (-1)) else #[]
    let top : Int := (2 ^ d.width : Int) - 1
    neg ++ rng (max lo 0) (min hi d.hi) ++
      (if d.signed then
        (rng (max lo (d.hi + 1)) (min hi top)).map fun x => ⟨x.lo - (top + 1), x.hi - (top + 1)⟩
       else #[])

/-- The values of the pattern `a`, `b` of `d.width` bits of a wildcard
bin as ranges: the bits of `b` are x, z or `?` and stand for 0 and 1
(19.5.4).  `none` if there are more than 4096 ranges. -/
def wildRanges (d : Dom) (a b : Nat) : Option VSet :=
  let w := d.width
  let care := mask w ^^^ (b &&& mask w)
  let val := a &&& care
  -- the don't-care bits at the low end are a range
  let t := ((List.range w).takeWhile fun i => !care.testBit i).length
  if t == w then some #[⟨d.lo, d.hi⟩] else
  let hd := (List.range w).filter fun i => i ≥ t && !care.testBit i
  if hd.length > 12 then none else
  some ((List.range (2 ^ hd.length)).map fun (c : Nat) =>
    let hv := hd.zipIdx.foldl (fun v (bit, k) => if c.testBit k then v ||| (1 <<< bit) else v) val
    (⟨d.ofRaw hv, d.ofRaw (hv + 2 ^ t - 1)⟩ : VItem)).toArray

/-- The patterns of `d.width` bits of the values of the type of the
coverpoint that the wildcard value `x` stands for (19.5.7: its x and z
bits are "all possible 0 and 1 values" before the value is resolved),
and whether some of the values it stands for are dropped, as by
`resolve`.  A value that is wider than the coverpoint is one of its
values if the other bits are 0 (in a signed comparison: copies of the
sign bit); a narrower one is extended. -/
def wildPatterns (d : Dom) (x : BV) (signed : Bool) : Array (Nat × Nat) × Bool := Id.run do
  let w := d.width
  let isX (i : Nat) : Bool := x.b.testBit i
  let is1 (i : Nat) : Bool := x.a.testBit i && !x.b.testBit i
  let low (k : Nat) : Nat × Nat := (x.a &&& mask k, x.b &&& mask k)
  if x.w == 0 || w == 0 then return (#[], true)
  if signed && d.signed then
    -- the bits from `m` up are the sign, 0 or 1
    let m := min x.w w - 1
    let upper := (List.range (x.w - m)).map (· + m)
    let mut out := #[]
    for c in [false, true] do
      if upper.all fun i => isX i || is1 i == c then
        let (a, b) := low m
        out := out.push ((if c then a ||| (mask w ^^^ mask m) else a), b)
    return (out, upper.length > 1 && (upper.any isX || out.isEmpty))
  -- an unsigned comparison: the bits from `w` up are 0; a signed value
  -- is not negative
  let mut zero : List Nat := (List.range (x.w - min x.w w)).map (· + w)
  if signed && !d.signed && !zero.contains (x.w - 1) then zero := (x.w - 1) :: zero
  if zero.any is1 then return (#[], true)
  let (a, b) := low (min x.w w)
  let clear := zero.foldl (fun m i => if i < w then m ||| (1 <<< i) else m) 0
  return (#[(a &&& (mask w ^^^ clear), b &&& (mask w ^^^ clear))], zero.any isX)

/-- The automatic bins of a coverpoint without bins (19.5.3): `n` is
`auto_bin_max`.  With at most `n` values, a bin `auto[v]` for each value
`v`; otherwise `n` bins `auto[lo:hi]` of `2^M / n` values each, the last
with the remaining values. -/
def autoBins (d : Dom) (n : Nat) : Array (String × VSet) :=
  let size := 2 ^ d.width
  if size ≤ n then
    ((List.range size).map fun (i : Nat) =>
      let v := d.lo + i
      (s!"auto[{v}]", #[(⟨v, v⟩ : VItem)])).toArray
  else
    let per := size / n
    ((List.range n).map fun (i : Nat) =>
      let lo := d.lo + (i * per : Nat)
      let hi := if i + 1 == n then d.hi else lo + per - 1
      (s!"auto[{lo}:{hi}]", #[(⟨lo, hi⟩ : VItem)])).toArray

/-! ### Transitions (19.5.2) -/

/-- An element of a sequence of a transition bin: a sample with a value
of the set, or any number of samples with values that are not in the
set (the samples that a goto or nonconsecutive repetition passes). -/
inductive TAtom where
  | take (s : VSet)
  | skip (s : VSet)
  deriving Inhabited

def TAtom.isSkip : TAtom → Bool
  | .skip _ => true
  | _ => false

def TAtom.set : TAtom → VSet
  | .take s | .skip s => s

/-- A sequence without the samples it passes at its end: it is
complete with its last value. -/
def stripSkips (seq : Array TAtom) : Array TAtom :=
  seq.extract 0 (seq.size - (seq.toList.reverse.takeWhile TAtom.isSkip).length)

/-- The sequence `s` followed by the sequence `t` (`s => t`).  After a
nonconsecutive repetition (`s` ends with samples that it passes), the
next value "may occur after any number of sample points so long as the
repetition value does not occur again" (19.5.2): the samples passed have
neither the repeated value nor the next one, so that the transition is
complete with the first sample that has the next value (in the example
of 19.5.2, b7 is incremented on the 13th sample only). -/
def joinSeq (s t : Array TAtom) : Array TAtom :=
  match s.back?, t.find? (!·.isSkip) with
  | some (.skip r), some (.take n) =>
    s.pop.push (.skip (r ++ n)) ++
      (if (t[0]?.map TAtom.isSkip).getD false then t.extract 1 t.size else t)
  | _, _ => s ++ t

/-- The index of the first value of a sequence: the samples that it
passes before are not samples of a match. -/
def firstTake (seq : Array TAtom) : Nat := (seq.toList.takeWhile TAtom.isSkip).length

/-- The values of the last sample of a sequence (19.6.1.1: `binsof`
"uses the last value of the transition"). -/
def lastSet (seq : Array TAtom) : VSet :=
  match (stripSkips seq).back? with
  | some (.take s) => s
  | _ => #[]

/-- One sample of the sequence `seq`, the sample number `t`.  `act[p]`
is 0, or `1 +` the number of the first sample of a match of the elements
before `p` (the latest one, if there are several).  With `fresh`, the
sample may start a match.  Returns the new state and, if the sequence
is complete with this sample, `1 +` the number of the first sample of
the match (else 0). -/
def stepSeq (seq : Array TAtom) (act : Array Nat) (v : SVal) (t : Nat) (fresh : Bool := true) :
    Array Nat × Nat := Id.run do
  let n := seq.size
  let ft := firstTake seq
  let mut cur := if act.size == n then act else Array.replicate n 0
  if n == 0 then return (cur, 0)
  if fresh then cur := cur.set! 0 (t + 1)
  -- an element that passes samples may pass none
  for p in [0:n] do
    if cur[p]! != 0 && seq[p]!.isSkip && p + 1 < n then
      -- the samples passed before the first value are not in the match
      let s := if p < ft then t + 1 else cur[p]!
      cur := cur.set! (p + 1) (max cur[p + 1]! s)
  let mut next := Array.replicate n 0
  let mut done := 0
  for p in [0:n] do
    if cur[p]! != 0 then
      match seq[p]! with
      | .take s =>
        if s.has v then
          if p + 1 == n then done := max done cur[p]! else next := next.set! (p + 1) (max next[p + 1]! cur[p]!)
      | .skip s => if !s.has v then next := next.set! p (max next[p]! cur[p]!)
  return (next, done)

/-- Has the sequence `seq` a match that has no match of one of the
sequences `ign` (of single samples each) among its samples?  If not, it
"cannot be matched without also matching an ignored sequence" and is
removed (19.5.5, 19.5.6).  The samples are taken from `reps`, a value
of each class of values that the sets of the sequences do not tell
apart.  `none` if more than `cap` states are searched. -/
def cleanMatch (seq : Array TAtom) (ign : Array (Array VSet)) (reps : Array SVal) (cap : Nat) :
    Option Bool := Id.run do
  let n := seq.size
  let start := firstTake seq
  if start ≥ n then return some false
  let mut seen : Std.HashSet (Nat × List (Nat × Nat)) := {}
  let mut todo : Array (Nat × List (Nat × Nat)) := #[(start, [])]
  seen := seen.insert (start, [])
  for _ in [0:cap + 2] do
    if todo.isEmpty then return some false
    if seen.size > cap then return none
    let (p, prog) := todo.back!
    todo := todo.pop
    for v in reps do
      -- the matches of the ignored sequences that go on with `v`
      let mut prog' : List (Nat × Nat) := []
      let mut dirty := false
      for i in [0:ign.size] do
        let g := ign[i]!
        for j in (prog.filterMap fun (i', j) => if i' == i then some j else none) ++ [0] do
          if (g[j]?.map (·.has v)).getD false then
            if j + 1 == g.size then dirty := true
            else unless prog'.contains (i, j + 1) do prog' := (i, j + 1) :: prog'
      if dirty then continue
      let key := prog'.mergeSort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2)
      -- the positions of the sequence: an element that passes samples
      -- may pass none
      let mut q := p
      for _ in [0:n] do
        match seq[q]? with
        | some (.take s) =>
          if s.has v then
            if q + 1 == n then return some true
            unless seen.contains (q + 1, key) do
              seen := seen.insert (q + 1, key)
              todo := todo.push (q + 1, key)
          break
        | some (.skip s) =>
          if !s.has v then
            unless seen.contains (q, key) do
              seen := seen.insert (q, key)
              todo := todo.push (q, key)
          q := q + 1
        | none => break
  return none

/-- A value of each class of values of `d` that the sets `sets` do not
tell apart: the lowest value, the bounds of the ranges, and (`xz`, for
a 4-state coverpoint) a value with x or z bits, which is in no set. -/
def classReps (d : Dom) (sets : Array VSet) (xz : Bool) : Array SVal := Id.run do
  let mut cuts : Array Int := #[d.lo]
  for s in sets do
    for x in s do
      cuts := cuts.push x.lo
      if x.hi < d.hi then cuts := cuts.push (x.hi + 1)
  let sorted := cuts.toList.mergeSort (· ≤ ·)
  let mut out : Array SVal := #[]
  let mut last : Option Int := none
  for c in sorted do
    if last != some c && d.lo ≤ c && c ≤ d.hi then
      out := out.push { a := (c % (2 ^ d.width : Int)).toNat, b := 0, int := c }
      last := some c
  if xz then out := out.push { a := 0, b := 1, int := 0 }
  return out

/-! ### Bins, coverpoints and crosses of an instance -/

/-- The forms of `default` bins (19.5, A.2.11). -/
inductive DefaultKind where
  /-- `b = default`: the sampled values that are in no other bin -/
  | one
  /-- `b[] = default`: a bin for each of these values (19.5.1) -/
  | each
  /-- `b[n] = default`: one of `n` bins among which the values of the
  type that are in no other bin are distributed -/
  | part
  /-- `b = default sequence`: the transitions of no other bin (19.5.2) -/
  | seq
  deriving DecidableEq, Inhabited

/-- A bin of a coverpoint (19.5).  A bin of an array of bins `b[...]`
has the name `base` of its declaration; `seqs` are the sequences of a
transition bin, `act` their states (`stepSeq`); `sub` are the bins
`b[v]` of `b[] = default` that were hit, with their counts. -/
structure Bin where
  name      : String
  base      : String
  kind      : BinsKind
  pos       : Pos
  dflt      : Option DefaultKind := none
  set       : VSet := #[]
  seqs      : Array (Array TAtom) := #[]
  act       : Array (Array Nat) := #[]
  guard     : Option (Expr Ann) := none
  count     : Nat := 0
  sub       : Array (String × Nat) := #[]
  deriving Inhabited

def Bin.isTrans (b : Bin) : Bool := !b.seqs.isEmpty

def Bin.isDefault (b : Bin) : Bool := b.dflt.isSome

/-- The values of a bin in a bins selection of a cross (19.6.1): of a
bin with transitions, the last values of its transitions (19.6.1.1). -/
def Bin.vals (b : Bin) : VSet :=
  if b.isTrans then b.seqs.foldl (fun s q => s ++ lastSet q) #[] else b.set

/-- A bin that counts for the coverage and in crosses: not a default,
ignored or illegal bin (19.5.1, 19.5.5, 19.5.6). -/
def Bin.counts (b : Bin) : Bool := b.kind == .bins && !b.isDefault

/-- A coverpoint of an instance (19.5): `oid` is its object, `all` the
values of its bins (the others are those of a default bin), `hits` the
bins that the last sample hit (for the crosses).  `nsamp` is the number
of its samples, and `taint` is 0 or `1 +` the number of the first sample
of the latest match of a transition of an ignored or illegal bin: a
match of another transition that has this sample is not a hit (19.5.5,
19.5.6). -/
structure Point where
  name    : String
  oid     : Nat
  pos     : Pos
  e       : Expr Ann
  /-- the type of the coverpoint, to which the value of `e` is converted -/
  ty      : Ty
  dom     : Dom
  guard   : Option (Expr Ann)
  bins    : Array Bin := #[]
  all     : VSet := #[]
  /-- automatic bins, and the `auto_bin_max` they were made with -/
  auto    : Bool := false
  autoMax : Int := 0
  enabled : Bool := true
  hits    : Array Nat := #[]
  nsamp   : Nat := 0
  taint   : Nat := 0
  deriving Inhabited

/-- A selection of bins of a cross (19.6.1) on tuples of bins of its
coverpoints: the bins `ok` of item `item`, the tuples that a `with`
expression or a cross set expression selects (19.6.1.2, 19.6.1.4), and
their combinations. -/
inductive Sel where
  | all
  | bins (item : Nat) (ok : Array Bool)
  | tuples (s : Std.HashSet (List Nat))
  | not (s : Sel)
  | and (l r : Sel)
  | or (l r : Sel)
  deriving Inhabited

def Sel.eval (t : Array Nat) : Sel → Bool
  | .all => true
  | .bins i ok => (t[i]?.bind (ok[·]?)).getD false
  | .tuples s => s.contains t.toList
  | .not s => !s.eval t
  | .and l r => l.eval t && r.eval t
  | .or l r => l.eval t || r.eval t

/-- A user-defined bin of a cross (19.6.1); `size` is the number of
cross products it has (for `bins`: without the ignored and illegal
ones). -/
structure XBin where
  name  : String
  kind  : BinsKind
  pos   : Pos
  sel   : Sel
  guard : Option (Expr Ann) := none
  count : Nat := 0
  size  : Nat := 0
  deriving Inhabited

/-- A cross of an instance (19.6): the coverpoints `items` (indices),
the user-defined bins, and the automatic cross bins: the cross products
that no user-defined bin has, with their hit counts by the tuple of the
bins of the coverpoints. -/
structure Cross where
  name      : String
  oid       : Nat
  pos       : Pos
  items     : Array Nat
  guard     : Option (Expr Ann)
  bins      : Array XBin := #[]
  autoTotal : Nat := 0
  autoHits  : Std.HashMap (List Nat) Nat := {}
  enabled   : Bool := true
  deriving Inhabited

/-- All tuples with a component of each of `cands`. -/
def tuples (cands : Array (Array Nat)) : Array (Array Nat) :=
  cands.foldl (fun acc c => acc.flatMap fun t => c.map fun j => t.push j) #[#[]]

/-- The bins of coverpoint `p` that are crossed (19.6). -/
def Point.crossed (p : Point) : Array Nat :=
  (Array.range p.bins.size).filter fun j => p.bins[j]!.counts

/-- The cross products of a cross: the tuples of the crossed bins of its
coverpoints `ps`. -/
def Cross.products (x : Cross) (ps : Array Point) : Array (Array Nat) :=
  tuples (x.items.map fun i => (ps[i]?.map Point.crossed).getD #[])

/-- Is the cross product `t` in an ignored or illegal bin? -/
def Cross.excluded (x : Cross) (t : Array Nat) : Bool :=
  x.bins.any fun b => b.kind != .bins && b.sel.eval t

/-- Is the cross product `t` an automatic cross bin: in no user-defined
bin (19.6)? -/
def Cross.isAuto (x : Cross) (t : Array Nat) : Bool := !x.bins.any fun b => b.sel.eval t

/-- The name of an automatic cross bin. -/
def Cross.autoName (x : Cross) (ps : Array Point) (t : List Nat) : String :=
  "<" ++ String.intercalate "," ((x.items.toList.zip t).map fun (i, j) =>
    ((ps[i]?.bind (·.bins[j]?)).map (·.name)).getD "?") ++ ">"

/-! ### Coverage (19.11) -/

/-- Numbers of covered bins and of bins. -/
structure Cnt where
  covered : Nat := 0
  total   : Nat := 0
  deriving Inhabited

def Cnt.add (a b : Cnt) : Cnt := { covered := a.covered + b.covered, total := a.total + b.total }

/-- A coverage number (19.11): the percentage, the numbers of covered
bins and of bins, and whether the denominator of its equation is not
zero.  An item or covergroup with a zero denominator does not
contribute to the coverage of its covergroup or to the overall
coverage. -/
structure Res where
  pct : Float
  cnt : Cnt := {}
  ok  : Bool
  deriving Inhabited

/-- A zero denominator (19.11, 19.11.1, 19.11.2): the coverage is 0 if
the weight is not zero, else 100, and both numbers of bins are 0. -/
def Res.zero (weight : Int) : Res := { pct := if weight != 0 then 0.0 else 100.0, ok := false }

/-- The coverage of a coverpoint or cross with the bins `c` and the
weight `weight` (19.11.1, 19.11.2). -/
def Res.ofCnt (c : Cnt) (weight : Int) : Res :=
  if c.total == 0 then .zero weight
  else { pct := 100.0 * c.covered.toFloat / c.total.toFloat, cnt := c, ok := true }

/-- The bins of a coverpoint that count, and those among them with at
least `atLeast` hits (19.11.1). -/
def Point.cnt (p : Point) (atLeast : Int) : Cnt :=
  p.bins.foldl (fun c b =>
    if b.counts then
      { covered := c.covered + (if (b.count : Int) ≥ atLeast then 1 else 0), total := c.total + 1 }
    else c) {}

/-- The bins of a cross: its user-defined bins that have a cross
product, and its automatic cross bins (19.11.2, 19.6). -/
def Cross.cnt (x : Cross) (atLeast : Int) : Cnt :=
  let user : Cnt := x.bins.foldl (fun c b =>
    if b.kind == .bins && b.size > 0 then
      { covered := c.covered + (if (b.count : Int) ≥ atLeast then 1 else 0), total := c.total + 1 }
    else c) {}
  let autoCovered :=
    if atLeast ≤ 0 then x.autoTotal
    else x.autoHits.fold (fun n _ (k : Nat) => if (k : Int) ≥ atLeast then n + 1 else n) 0
  user.add { covered := autoCovered, total := x.autoTotal }

/-- The weighted average of the coverage numbers `(weight, coverage)`
that contribute (19.11, 19.11.3).  If their weights add up to zero, the
denominator is zero, and `own` is the weight that decides the coverage
(`Res.zero`).  The numbers of bins are those of all of `xs`. -/
def wavg (own : Int) (xs : Array (Int × Res)) : Res :=
  let ys := xs.filter (·.2.ok)
  let w := ys.foldl (fun s x => s + x.1) (0 : Int)
  if w ≤ 0 then .zero own
  else
    { pct := ys.foldl (fun s x => s + Float.ofInt x.1 * x.2.pct) 0.0 / Float.ofInt w,
      cnt := xs.foldl (fun c x => c.add x.2.cnt) {}, ok := true }

/-! ### Instances and types -/

/-- An instance of a covergroup (19.3): its object `oid`, its
coverpoints and crosses, and the scope and local variables (the formal
arguments, and the properties of the object of an embedded covergroup,
19.4) in which its expressions are evaluated. -/
structure Inst where
  cls     : String
  oid     : Nat
  points  : Array Point := #[]
  crosses : Array Cross := #[]
  /-- the objects of the coverpoints and crosses, in the order of the
  declaration, with their level and their index in `points`/`crosses` -/
  items   : Array (String × Nat × CoverLevel × Nat) := #[]
  enabled : Bool := true
  scope   : Nat := 0
  locals  : List (Std.HashMap String Nat) := []
  /-- the signal of `option`, and its value when it was last seen -/
  optSig  : Nat := 0
  lastOpt : Val := .null
  /-- the options that a coverpoint or cross sets in its declaration
  (the object of the item and the member): a later assignment to the
  option of the covergroup does not change them (19.7) -/
  own     : Array (Nat × String) := #[]
  /-- `type_option.strobe` (19.7.1): a clocking event samples in the
  Postponed region -/
  strobe  : Bool := false
  /-- the values of the expressions of the clocking event when they were
  last seen (19.3) -/
  evOld   : Array Val := #[]
  deriving Inhabited

/-- A covergroup type (19.3) as it is simulated: its class `key` (the
covergroup of a scope of the design), the class `tcKey` of the type
checker that denotes it (qualified by the scope of the declaration,
`coverKeyHere`), its declaration, the scope of the class, the class of an
embedded covergroup, and its instances. -/
structure TypeR where
  key   : String
  tcKey : String
  name  : String
  decl  : Covergroup Ann
  scope : Nat
  owner : Option String := none
  insts : Array Nat := #[]
  deriving Inhabited

/-- A block event of the covergroup instance `oid` (19.3): `begin` or
`end` of what it names.  `via` is `(obj, cls)` for a method named
through the handle `obj` of the class type `cls`: the event is the
execution of the method that a call `obj.m()` executes, on the object
that `obj` refers to then. -/
structure BlockWatch where
  oid     : Nat
  isBegin : Bool
  via     : Option (Expr Ann × String) := none
  deriving Inhabited

/-- The covergroups of a simulation. -/
structure St where
  types   : Std.HashMap String TypeR := {}
  /-- the keys of the types, in the order of their declaration -/
  order   : Array String := #[]
  /-- the keys of the types by the class of the type checker that
  denotes them (`TypeR.tcKey`): a covergroup of a module has a type in
  each instance of the module -/
  byTc    : Std.HashMap String (Array String) := {}
  insts   : Std.HashMap Nat Inst := {}
  /-- the object of a coverpoint or cross: the object of its covergroup -/
  itemOf  : Std.HashMap Nat Nat := {}
  /-- the instances with `type_option.strobe` to be sampled at the end of
  the time step -/
  strobed : Array Nat := #[]
  /-- the values of the type options of the declarations: the signal of
  `type_option`, the member, its value and the scope of the declaration -/
  typeInits : Array (Nat × String × CoverLevel × Expr Ann × Nat) := #[]
  /-- print the coverage report at the end of the simulation -/
  report  : Bool := false
  /-- the instance that is being sampled (it is not in `insts`) -/
  sampling : Option Nat := none
  /-- the design has a covergroup with a block event (19.3): named
  blocks (`Build.staticStmt`) and subroutine calls are watched -/
  blockEvents : Bool := false
  /-- the block events of the instances, by what they name: `(sid, "")`
  for the named block with the runtime scope `sid`, `(sid, n)` for the
  subroutine `n` declared in the scope `sid` (a method: in the scope of
  its class) -/
  blockWatch : Std.HashMap (Nat × String) (Array BlockWatch) := {}
  /-- the block events of methods named through a handle, by the name
  of the method -/
  methodWatch : Std.HashMap String (Array BlockWatch) := {}
  deriving Inhabited

/-! ### The members of `option` and `type_option` (19.7, 19.10) -/

/-- The index of the member `m` of `option` (or `type_option`). -/
def optIndex (l : CoverLevel) (isType : Bool) (m : String) : Option Nat :=
  (if isType then Cover.typeOptionMembers l else Cover.optionMembers l).findIdx? (·.1 == m)

def intVal (i : Int) : Val := .bv (BV.ofInt 32 i)

/-- The default values of the options (Table 19-1, Table 19-3): `weight`
1, `goal` 100, `at_least` 1, `auto_bin_max` 64, the others 0 or the
empty string. -/
def optDefault (l : CoverLevel) (isType : Bool) : Val :=
  .strct ((if isType then Cover.typeOptionMembers l else Cover.optionMembers l).toArray.map fun (n, t) =>
    match n, t with
    | "weight", _ => intVal 1
    | "goal", _ => intVal 100
    | "at_least", _ => intVal 1
    | "auto_bin_max", _ => intVal 64
    | _, .string => .str ""
    | _, .atom .. => intVal 0
    | _, _ => .bv (BV.zero 1))

/-- The member `m` of a value of `option`. -/
def optGet (l : CoverLevel) (isType : Bool) (v : Val) (m : String) : Val :=
  match v, optIndex l isType m with
  | .strct fs, some i => fs[i]?.getD .null
  | _, _ => .null

def optSet (l : CoverLevel) (isType : Bool) (v : Val) (m : String) (x : Val) : Val :=
  match v, optIndex l isType m with
  | .strct fs, some i => .strct (fs.set! i x)
  | _, _ => v

/-- An integer member of a value of `option`. -/
def optInt (l : CoverLevel) (isType : Bool) (v : Val) (m : String) : Int :=
  match optGet l isType v m with
  | .bv x => if x.w == 1 then x.toIntS false else x.toIntS true
  | _ => 0

end Cov
end SV.Sim
