/-
  Functional coverage (Clause 19 of IEEE 1800-2017): the bins of the
  coverpoints and crosses of a covergroup instance, built when it is
  constructed (19.3, 19.5, 19.6).

  The expressions of bins are evaluated by the caller (`Ops`), in its
  monad: the simulator (`CoverRun.lean`) interprets them, the synthesis
  for model checking (`synthesis/Covergroups.lean`) lowers them to
  constants.  Both have the same bins, with the same names.
-/
import simulation.Cover

namespace SV.Sim
namespace Cov

open SV

/-- The diagnostics of the construction: a warning, an error of the
design, and an implementation limit. -/
class Diag (m : Type → Type) where
  warn  : Pos → String → m Unit
  fail  : {α : Type} → String → m α
  unsup : {α : Type} → String → m α

/-- The evaluation of the expressions of a covergroup: of an expression
in the scope of the covergroup with its formal arguments; and
`withItems vs f` runs `f` with the variables `vs` (the iterator `item`,
the items of a cross) declared, and a function that assigns them. -/
structure Ops (m : Type → Type) where
  eval      : Expr Ann → m Val
  withItems : {α : Type} → Array (String × Ty) → ((Array Val → m Unit) → m α) → m α

variable {m : Type → Type} [Monad m] [Diag m]

/-- Implementation limits: the values enumerated for a `with` expression,
the bins of a coverpoint, the cross products of a cross, the sequences
of a transition bin, and the states searched for a transition that has
no ignored transition. -/
def maxValues : Nat := 1048576
def maxBins : Nat := 65536
def maxProducts : Nat := 1048576
def maxSeqs : Nat := 4096
def maxStates : Nat := 100000

/-- Is a guard or `with` expression true? -/
def truth (v : Val) : Bool :=
  match v with
  | .bv x => x.truth == .t
  | .real r => r != 0
  | _ => false
/-- The value of an integral covergroup expression without x or z bits. -/
def intOf (h : Ops m) (pos : Pos) (what : String) (e : Expr Ann) : m Int := do
  match ← h.eval e with
  | .bv x =>
    if x.b != 0 then Diag.fail s!"{pos}: {what} has x or z bits (19.5)"
    return x.toIntS e.ann.final.signed
  | _ => Diag.fail s!"{pos}: internal error: {what} is not integral"

/-! ### The values of bins (19.5.1, 19.5.4, 19.5.7) -/

/-- The value of an expression of bins: integral, with its signedness,
or real. -/
inductive BVal where
  | int (v : BV) (signed : Bool)
  | real (r : Float)

def BVal.text : BVal → String
  | .int v signed =>
    if v.b == 0 then toString (v.toIntS signed) else s!"{v.w}'b{bits4 v.w v.a v.b}"
  | .real r => toString r

def BVal.ofVal (pos : Pos) (what : String) (signed : Bool) : Val → m BVal
  | .bv v => pure (.int v signed)
  | .real r => pure (.real r)
  | _ => Diag.fail s!"{pos}: internal error: {what} is not integral or real"

/-- What the values of bins are resolved with (19.5.7): the values of
the coverpoint, whether the bins are wildcard bins (19.5.4), and the
bins, for the warnings.  The values of an `intersect` list (19.6.1) are
resolved without warnings (`quiet`). -/
structure VCtx where
  d     : Dom
  wild  : Bool
  pos   : Pos
  what  : String
  quiet : Bool := false

def VCtx.warn (c : VCtx) (msg : String) : m Unit := unless c.quiet do Diag.warn c.pos msg

/-- Values of bins in a message. -/
def setText (s : VSet) : String :=
  "{" ++ ", ".intercalate (s.toList.map fun x =>
    if x.lo == x.hi then toString x.lo else s!"[{x.lo}:{x.hi}]") ++ "}"

/-- The values of the coverpoint that the wildcard value `v` stands
for (19.5.4, 19.5.7), and whether it also stands for values that the
type of the coverpoint does not have. -/
def wildSet (c : VCtx) (v : BV) (signed : Bool) : m (VSet × Bool) := do
  let (pats, cut) := wildPatterns c.d v signed
  let mut out : VSet := #[]
  for (a, b) in pats do
    match wildRanges c.d a b with
    | some s => out := out ++ s
    | none =>
      Diag.unsup s!"{c.pos}: a wildcard value of {c.what} with more than 12 x, z or ? bits above a bit that is 0 or 1 (19.5.4)"
  return (out, cut)

/-- The values of the coverpoint of a single value `x` of bins (19.5.7):
none, with a warning, if `x` is negative and the coverpoint is unsigned,
if the type of the coverpoint does not have the value, or if it has x or
z bits and the bins are not wildcard bins. -/
def singleValue (c : VCtx) (x : BVal) : m VSet := do
  let known (i : Int) (signed : Bool) : m VSet := do
    let s := resolve c.d signed i i
    if s.isEmpty then
      if i < 0 && !c.d.signed then
        c.warn s!"the value {i} of {c.what} is negative, and the coverpoint is unsigned: it is in no bin (19.5.7)"
      else
        c.warn s!"the value {i} of {c.what} is not a value of the type of the coverpoint: it is in no bin (19.5.7)"
    return s
  match x with
  | .real r =>
    if r.isNaN || r.isInf || r != r.floor then
      c.warn s!"the value {r} of {c.what} is not an integer: it is in no bin (19.5.7)"
      return #[]
    known (floatToInt r) true
  | .int v signed =>
    if v.b == 0 then return ← known (v.toIntS signed) signed
    if !c.wild then
      c.warn s!"the value {x.text} of {c.what} has x or z bits, and the bins are not wildcard bins: it is in no bin (19.5.7)"
      return #[]
    let (s, cut) ← wildSet c v signed
    if s.isEmpty then
      c.warn s!"the wildcard value {x.text} of {c.what} stands for no value of the type of the coverpoint: it is in no bin (19.5.7)"
    else if cut then
      c.warn s!"the wildcard value {x.text} of {c.what} also stands for values that the type of the coverpoint does not have: they are in no bin (19.5.7)"
    return s

/-- The values of the coverpoint of a range `[lo:hi]` of bins (19.5.1,
19.5.7): `$` is the lowest or the highest value of the coverpoint; a
range with a bound that has x or z bits is in no bin (in wildcard bins,
the bound stands for its lowest or highest value); the values of the
range that the type of the coverpoint does not have are dropped, with a
warning. -/
def rangeValues (h : Ops m) (c : VCtx) (lo hi : Expr Ann) : m VSet := do
  -- the value of a bound and whether it is signed; `none`: no range
  let bound (x : Expr Ann) (isLo : Bool) : m (Option (Int × Bool)) := do
    if x matches .dollar _ then return some (if isLo then c.d.lo else c.d.hi, true)
    let b ← BVal.ofVal c.pos s!"a bound of {c.what}" x.ann.final.signed (← h.eval x)
    match b with
    | .real r =>
      if r.isNaN || r.isInf then
        c.warn s!"the bound {r} of a range of {c.what} is not a number: the range is in no bin (19.5.7)"
        return none
      if r != r.floor then
        c.warn s!"the bound {r} of a range of {c.what} is not an integer: the range has the integers that it includes (19.5.7)"
      return some (floatToInt (if isLo then r.ceil else r.floor), true)
    | .int v signed =>
      if v.b == 0 then return some (v.toIntS signed, signed)
      if !c.wild then
        c.warn s!"the bound {b.text} of a range of {c.what} has x or z bits, and the bins are not wildcard bins: the range is in no bin (19.5.7)"
        return none
      let (s, _) ← wildSet c v signed
      let some x0 := s[0]? |
        c.warn s!"the wildcard bound {b.text} of a range of {c.what} stands for no value of the type of the coverpoint: the range is in no bin (19.5.7)"
        return none
      return some (s.foldl (fun (m : Int) x => if isLo then min m x.lo else max m x.hi)
        (if isLo then x0.lo else x0.hi), true)
  let some (l, ls) ← bound lo true | return #[]
  let some (u, us) ← bound hi false | return #[]
  if l > u then
    c.warn s!"the range [{l}:{u}] of {c.what} is empty (19.5.1)"
    return #[]
  let s := resolve c.d (ls && us) l u
  if s.isEmpty then
    c.warn s!"no value of the range [{l}:{u}] of {c.what} is a value of the type of the coverpoint: it is in no bin (19.5.7)"
  else if s.count != (u - l).toNat + 1 then
    c.warn s!"the range [{l}:{u}] of {c.what} has values that are not values of the type of the coverpoint: it is taken as {setText s} (19.5.7)"
  return s

/-- The values of a `covergroup_range_list` (19.5.1, 19.5.7). -/
def rangeItems (h : Ops m) (c : VCtx) (items : List (Expr Ann)) : m VSet := do
  let mut out : VSet := #[]
  for it in items do
    match it with
    | .rangeItem _ lo hi => out := out ++ (← rangeValues h c lo hi)
    | x =>
      let b ← BVal.ofVal c.pos s!"a value of {c.what}" x.ann.final.signed (← h.eval x)
      out := out ++ (← singleValue c b)
  return out

/-- What the bins of a coverpoint are built with: the values and the
type of the coverpoint, the assignment to the iterator `item` of the
`with` expressions, and `type_option.distribute_first`. -/
structure PCtx (m : Type → Type) where
  h         : Ops m
  d         : Dom
  setItem   : Val → m Unit
  distFirst : Bool
  cp        : String

/-- The values of `s` for which the `with` expression `f` holds
(19.5.1.1), in their order and with their repetitions. -/
def filterSet (c : PCtx m) (pos : Pos) (what : String) (f : Expr Ann) (s : VSet) : m VSet := do
  let some vs := s.values maxValues |
    Diag.unsup s!"{pos}: a 'with' expression on more than {maxValues} values of {what} (19.5.1.1)"
  let mut out : VSet := #[]
  for v in vs do
    c.setItem (.bv (BV.ofInt c.d.width v.lo))
    if truth (← c.h.eval f) then out := out.push v
  return out

/-- The bins of a declaration `b` with the values `items` and the `with`
expression `w` (19.5.1): one bin, a bin for each value (`b[]`), or `n`
bins among which the values are distributed (`b[n]`).  With
`type_option.distribute_first`, the values are distributed before the
`with` expression is applied (19.7.1). -/
def valueBins (c : PCtx m) (b : CovBins Ann) (items : VSet) (w : Option (Expr Ann)) :
    m (Array Bin) := do
  let what := s!"{b.kind.text} '{b.name}' of coverpoint '{c.cp}'"
  let filt (s : VSet) : m VSet := match w with
    | some f => filterSet c b.pos what f s
    | none => pure s
  let mk (name : String) (set : VSet) : Bin :=
    { name, base := b.name, kind := b.kind, pos := b.pos, set, guard := b.iff }
  match b.array with
  | none => return #[mk b.name (← filt items)]
  | some none =>
    let s ← filt items
    let some vs := s.values maxBins |
      Diag.unsup s!"{b.pos}: more than {maxBins} bins of {what} (19.5.1)"
    return (distinct vs).map fun v => mk s!"{b.name}[{v.text}]" #[v]
  | some (some n) =>
    let k ← intOf c.h b.pos s!"the number of {what}" n
    if k ≤ 0 then Diag.fail s!"{b.pos}: the number of {what} is {k}: it is positive (19.5.1)"
    if k > maxBins then Diag.unsup s!"{b.pos}: more than {maxBins} bins of {what} (19.5.1)"
    let sets ← if c.distFirst then (distribute items k.toNat).mapM filt
      else pure (distribute (← filt items) k.toNat)
    return (Array.range sets.size).map fun i => mk s!"{b.name}[{i}]" sets[i]!

/-- The bins of a declaration `b` with transitions (19.5.2).  A
repetition `[* n:m]`, `[-> n:m]` or `[= n:m]` stands for the sequences
with each count; an array of bins `b[]` has a bin for each sequence of
single values.  A transition of a single value (or a set of values)
without a repetition, or repeated once, has the length 0 and is
illegal. -/
def transBins (c : PCtx m) (b : CovBins Ann) (sets : List (List (TransItem Ann))) :
    m (Array Bin) := do
  let what := s!"{b.kind.text} '{b.name}' of coverpoint '{c.cp}'"
  let vc : VCtx := { d := c.d, wild := b.wildcard, pos := b.pos, what := s!"a transition of {what}" }
  let isArr := b.array.isSome
  let mut seqs : Array (Array TAtom × String) := #[]
  for set in sets do
    let mut prod : Array (Array TAtom × String) := #[(#[], "")]
    for ti in set do
      let s ← rangeItems c.h vc ti.items
      let (kind?, lo, hi) ← match ti.rep with
        | none => pure (none, (1 : Int), (1 : Int))
        | some (k, lo, hi) => do
          let l ← intOf c.h b.pos s!"a repetition count of {what}" lo
          let u ← match hi with
            | some x => intOf c.h b.pos s!"a repetition count of {what}" x
            | none => pure l
          if l < 1 || u < l then
            Diag.fail s!"{b.pos}: the repetition counts {l} and {u} of a transition of {what}: a count is positive, and the first is not larger than the second (19.5.2)"
          if u > maxSeqs then
            Diag.unsup s!"{b.pos}: a repetition count larger than {maxSeqs} in a transition of {what} (19.5.2)"
          pure (some k, l, u)
      if set.length == 1 && lo == 1 then
        Diag.fail s!"{b.pos}: a transition of {what} has the length 0: it is a single set of values{if kind?.isSome then " that is repeated once" else ""} (19.5.2)"
      if b.kind != .bins && (kind? == some .goto || kind? == some .nonconsecutive) then
        Diag.fail s!"{b.pos}: a transition of {what} has a goto or nonconsecutive repetition: the transitions of {b.kind.text} have a bounded length ({if b.kind == .ignore then "19.5.5" else "19.5.6"})"
      let parts : Array VSet ← if isArr then
          match s.values maxSeqs with
          | some vs => pure ((distinct vs).map fun v => #[v])
          | none => Diag.unsup s!"{b.pos}: more than {maxSeqs} transitions of {what} (19.5.2)"
        else pure (if s.isEmpty then #[] else #[s])
      -- the number of sequences, checked before they are built
      let nAlts := parts.size * (hi.toNat + 1 - lo.toNat)
      if nAlts > maxSeqs || prod.size * nAlts > maxSeqs then
        Diag.unsup s!"{b.pos}: more than {maxSeqs} transitions of {what} (19.5.2)"
      let mut alts : Array (Array TAtom × String) := #[]
      for p in parts do
        let txt := String.intercalate "," (p.toList.map (·.text))
        for k in [lo.toNat : hi.toNat + 1] do
          let pass : Array TAtom := (Array.replicate k #[TAtom.skip p, TAtom.take p]).flatten
          let alt : Array TAtom × String := match kind? with
            | none => (#[TAtom.take p], txt)
            | some .consecutive =>
              (Array.replicate k (TAtom.take p), String.intercalate "=>" (List.replicate k txt))
            | some .goto => (pass, s!"{txt}[->{k}]")
            | some .nonconsecutive => (pass.push (TAtom.skip p), s!"{txt}[={k}]")
          alts := alts.push alt
      prod := prod.flatMap fun (sq, n) => alts.map fun (t, m) =>
        (joinSeq sq t, if n.isEmpty then m else n ++ "=>" ++ m)
    seqs := seqs ++ prod.map fun (sq, n) => (stripSkips sq, n)
  seqs := seqs.filter (!·.1.isEmpty)
  let mk (name : String) (ss : Array (Array TAtom)) : Bin :=
    { name, base := b.name, kind := b.kind, pos := b.pos, seqs := ss,
      act := ss.map fun s => Array.replicate s.size 0, guard := b.iff }
  if isArr then return seqs.map fun (s, n) => mk s!"{b.name}[{n}]" #[s]
  if seqs.isEmpty then return #[]
  return #[mk b.name (seqs.map (·.1))]

/-- Have the sequences `s` and `t` a transition in common: are they of
the same form, with a common value at each position? -/
def seqMeets (s t : Array TAtom) : Bool :=
  s.size == t.size && (Array.range s.size).all fun p =>
    s[p]!.isSkip == t[p]!.isSkip && s[p]!.set.meets t[p]!.set

/-- `option.detect_overlap` (19.7): a warning for each two bins of the
coverpoint `cp` (of `bins` declarations) that have a value or a
transition in common; after 64 warnings, the others are summarized. -/
def detectOverlap (cp : Coverpoint Ann) (bins : Array Bin) : m Unit := do
  let mut said : Array (Nat × Nat) := #[]
  let mut more := false
  -- the ranges of the bins in the order of their lower bounds; `open_`
  -- are the ranges that may overlap the next ones
  let mut rs : Array (Int × Int × Nat) := #[]
  for j in [0:bins.size] do
    let b := bins[j]!
    if b.kind == .bins && !b.isTrans && !b.isDefault then
      for x in b.set do rs := rs.push (x.lo, x.hi, j)
  let mut open_ : Array (Int × Nat) := #[]
  for (lo, hi, j) in rs.toList.mergeSort fun x y => x.1 ≤ y.1 do
    open_ := open_.filter fun (h, _) => h ≥ lo
    for (_, i) in open_ do
      let pair := (min i j, max i j)
      if i != j && !said.contains pair then
        if said.size < 64 then said := said.push pair else more := true
    open_ := open_.push (hi, j)
  let ts := (Array.range bins.size).filter fun j => bins[j]!.kind == .bins && bins[j]!.isTrans
  for i in ts do
    for j in ts do
      if i < j && bins[i]!.seqs.any fun s => bins[j]!.seqs.any (seqMeets s) then
        if said.size < 64 then said := said.push (i, j) else more := true
  for (i, j) in said.toList.mergeSort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2) do
    Diag.warn cp.pos s!"the bins '{bins[i]!.name}' and '{bins[j]!.name}' of coverpoint '{cp.name}' overlap (option.detect_overlap, 19.7)"
  if more then
    Diag.warn cp.pos s!"more bins of coverpoint '{cp.name}' overlap (option.detect_overlap, 19.7)"

/-- The coverpoint `cp` of an instance (19.5): its bins, in the scope
of the instance.  `oid` is its object, `autoMax` and `overlap` its
options `auto_bin_max` and `detect_overlap`, `distFirst` the type option
`distribute_first`. -/
def buildPoint (h : Ops m) (cp : Coverpoint Ann) (oid : Nat) (autoMax : Int)
    (overlap distFirst : Bool) : m Point := do
  let ty := cp.ann.self
  let d : Dom := { width := ty.width, signed := ty.signed }
  let (bins0, hasBins) ← h.withItems #[("item", ty)] fun setItems => do
    let c : PCtx m := { h, d, setItem := fun v => setItems #[v], distFirst, cp := cp.name }
    let mut bins : Array Bin := #[]
    let mut hasBins := false
    for it in cp.items do
      let .bins b := it | continue
      if b.kind == .bins then hasBins := true
      let what := s!"{b.kind.text} '{b.name}' of coverpoint '{cp.name}'"
      let vc : VCtx := { d, wild := b.wildcard, pos := b.pos, what }
      let dflt (k : DefaultKind) (name : String) : Bin :=
        { name, base := b.name, kind := b.kind, pos := b.pos, dflt := some k, guard := b.iff }
      match b.rhs with
      | .ranges items w => bins := bins ++ (← valueBins c b (← rangeItems h vc items) w)
      | .cpWith _ w => bins := bins ++ (← valueBins c b #[⟨d.lo, d.hi⟩] (some w))
      | .setExpr e =>
        -- the elements of an array (19.5.1.2)
        let es : Array Val := match ← h.eval e with
          | .arr es => es
          | _ => #[]
        let signed := match e.ann.final with
          | .unpacked et _ => et.signed
          | _ => false
        let mut items : VSet := #[]
        for x in es do
          items := items ++ (← singleValue vc (← BVal.ofVal b.pos s!"an element of {what}" signed x))
        bins := bins ++ (← valueBins c b items none)
      | .trans sets => bins := bins ++ (← transBins c b sets)
      | .default =>
        match b.array with
        | none => bins := bins.push (dflt .one b.name)
        | some none => bins := bins.push (dflt .each b.name)
        | some (some n) =>
          let k ← intOf h b.pos s!"the number of {what}" n
          if k ≤ 0 then Diag.fail s!"{b.pos}: the number of {what} is {k}: it is positive (19.5.1)"
          if k > maxBins then Diag.unsup s!"{b.pos}: more than {maxBins} bins of {what} (19.5.1)"
          for i in [0:k.toNat] do bins := bins.push (dflt .part s!"{b.name}[{i}]")
      | .defaultSeq => bins := bins.push (dflt .seq b.name)
    return (bins, hasBins)
  let mut bins := bins0
  -- automatic bins of a coverpoint without bins (19.5.3): a bin for
  -- each name of an enum type, or `auto_bin_max` bins at most
  let isEnum := ty matches .enum ..
  if !hasBins then
    match ty with
    | .enum _ _ names =>
      for (n, v) in names do
        if d.lo ≤ v && v ≤ d.hi then
          bins := bins.push { name := s!"auto[{n}]", base := "auto", kind := .bins, pos := cp.pos,
                              set := #[⟨v, v⟩] }
    | _ =>
      if autoMax < 0 then
        Diag.fail s!"{cp.pos}: option.auto_bin_max of coverpoint '{cp.name}' is {autoMax}: it is not negative (19.5.3, 19.7)"
      let n := if 2 ^ d.width ≤ autoMax.toNat then 2 ^ d.width else autoMax.toNat
      if n > maxBins then
        Diag.unsup s!"{cp.pos}: more than {maxBins} automatic bins of coverpoint '{cp.name}' (19.5.3)"
      for (name, set) in autoBins d autoMax.toNat do
        bins := bins.push { name, base := "auto", kind := .bins, pos := cp.pos, set }
  -- the values of the bins: the others are those of a default bin
  let all : VSet := bins.foldl (fun s b => if b.isTrans || b.isDefault then s else s ++ b.set) #[]
  -- `b[n] = default`: these values of the type, distributed (19.5.1)
  let rest : VSet := (subRange all.ranges d.lo d.hi).map fun (l, u) => ⟨l, u⟩
  for it in cp.items do
    let .bins b := it | continue
    let js := (Array.range bins.size).filter fun j =>
      bins[j]!.base == b.name && bins[j]!.dflt == some .part
    if js.isEmpty then continue
    let sets := distribute rest js.size
    for i in [0:js.size] do
      bins := bins.modify js[i]! fun x => { x with set := sets[i]! }
  -- option.detect_overlap (19.7)
  if overlap then detectOverlap cp bins
  -- the values of ignored and illegal bins are in no other bin; a bin
  -- without values is not a bin (19.5.5, 19.5.6)
  let ig : Array (Int × Int) := (bins.foldl (fun (s : VSet) b =>
    if b.kind != .bins && !b.isTrans && !b.isDefault then s ++ b.set else s) #[]).ranges
  -- a transition that has a transition of an ignored or illegal bin in
  -- each of its matches is in no bin
  let mut igSeqs : Array (Array VSet) := #[]
  for b in bins do
    if b.kind != .bins then
      for s in b.seqs do igSeqs := igSeqs.push (s.map TAtom.set)
  let mut kept : Array Bin := #[]
  for b in bins do
    if b.kind != .bins || b.isDefault then kept := kept.push b
    else if b.isTrans then
      let mut ss : Array (Array TAtom) := #[]
      for s in b.seqs do
        if igSeqs.isEmpty then ss := ss.push s
        else
          match cleanMatch s igSeqs (classReps d (s.map TAtom.set ++ igSeqs.flatten) ty.fs) maxStates with
          | some true => ss := ss.push s
          | some false => pure ()
          | none =>
            Diag.unsup s!"{b.pos}: the transitions of {b.kind.text} '{b.name}' of coverpoint '{cp.name}' without the ignored and illegal transitions: more than {maxStates} states (19.5.5)"
      unless ss.isEmpty do
        kept := kept.push { b with seqs := ss, act := ss.map fun s => Array.replicate s.size 0 }
    else
      let s := b.set.minus ig
      unless s.isEmpty do kept := kept.push { b with set := s }
  return { name := cp.name, oid, pos := cp.pos, e := cp.e, ty, dom := d, guard := cp.iff,
           bins := kept, all, auto := !hasBins && !isEnum, autoMax }

/-! ### Crosses (19.6) -/

/-- What the bins of a cross are built with: the coverpoints of the
instance, those of the items of the cross and their names, the cross
products, and the assignment to the items in the `with` expressions. -/
structure XCtx (m : Type → Type) where
  h     : Ops m
  pts   : Array Point
  items : Array Nat
  names : List String
  prods : Array (Array Nat)
  setItems : Array Val → m Unit

/-- `sub with ( e ) [ matches m ]` (19.6.1.2): the cross products of
`sub` that have at least `need` tuples of values of their bins for which
`e` holds (`none`: all of them, `matches $`).  The items of the cross
are the values in `e`. -/
def withSel (c : XCtx m) (pos : Pos) (sub : Sel) (e : Expr Ann) (need : Option Nat) : m Sel := do
  let mut out : Std.HashSet (List Nat) := {}
  let mut evals := 0
  for t in c.prods do
    unless sub.eval t do continue
    -- the values of the bins of the cross product
    let mut vals : Array (Array Int) := #[]
    for k in [0:t.size] do
      match (c.pts[c.items[k]!]!.bins[t[k]!]!).vals.values maxValues with
      | some vs => vals := vals.push ((distinct vs).map (·.lo))
      | none =>
        Diag.unsup s!"{pos}: a 'with' expression of a bins selection on a bin of coverpoint '{c.pts[c.items[k]!]!.name}' with more than {maxValues} values (19.6.1.2)"
    let total := vals.foldl (fun n v => n * v.size) 1
    let mut idx : Array Nat := Array.replicate t.size 0
    let mut sat := 0
    let mut selected := false
    for seen in [0:total] do
      evals := evals + 1
      if evals > maxValues then
        Diag.unsup s!"{pos}: a 'with' expression of a bins selection that is evaluated for more than {maxValues} tuples of values (19.6.1.2)"
      c.setItems ((Array.range t.size).map fun k =>
        .bv (BV.ofInt c.pts[c.items[k]!]!.dom.width vals[k]![idx[k]!]!))
      let ok := truth (← c.h.eval e)
      if ok then sat := sat + 1
      match need with
      | some n =>
        if sat ≥ n then
          selected := true
          break
        if sat + (total - seen - 1) < n then break
      | none =>
        if !ok then break
        if seen + 1 == total then selected := true
      -- the next tuple of values: the last item first
      for i in [0:t.size] do
        let k := t.size - 1 - i
        if idx[k]! + 1 < vals[k]!.size then
          idx := idx.set! k (idx[k]! + 1)
          break
        idx := idx.set! k 0
    if selected then out := out.insert t.toList
  return .tuples out

/-- The number of value tuples that `matches m` asks for (19.6.1.2,
19.6.1.4): one without the clause; `none` for `$`, all of them. -/
def matchesNeed (c : XCtx m) (p : Pos) : Option (Expr Ann) → m (Option Nat)
  | none => pure (some 1)
  | some (.dollar _) => pure none
  | some x => do
    let n ← intOf c.h p "the number of a 'matches' clause of a bins selection" x
    if n ≤ 0 then
      Diag.fail s!"{p}: the number of a 'matches' clause of a bins selection is {n}: it is positive, or '$' (19.6.1.2)"
    pure (some n.toNat)

/-- A cross set expression with the elements `es` (19.6.1.4): the cross
products that have at least `need` value tuples of their bins among the
(distinct) elements (`none`: all their value tuples).  An element is a
`CrossValType` structure with a value for each item of the cross
(19.6.1.3); a value with x or z bits is in no bin. -/
def setSel (c : XCtx m) (pos : Pos) (es : Array Val) (need : Option Nat) : m Sel := do
  let n := c.items.size
  let mut seen : Std.HashSet (List Int) := {}
  let mut counts : Std.HashMap (List Nat) Nat := {}
  for x in es do
    let .strct fs := x | Diag.fail s!"{pos}: internal error: an element of a cross set expression"
    let mut vt : Array SVal := #[]
    for k in [0:n] do
      match fs[k]? with
      | some (.bv v) => vt := vt.push (SVal.of c.pts[c.items[k]!]!.dom v)
      | _ => Diag.fail s!"{pos}: internal error: an element of a cross set expression"
    if vt.any (!·.known) then continue
    let key := vt.toList.map (·.int)
    if seen.contains key then continue
    seen := seen.insert key
    -- the bins of the items that have the values: of a bin with
    -- transitions, the last values of its transitions, as for `binsof`
    let cands := (Array.range n).map fun k =>
      let pt := c.pts[c.items[k]!]!
      pt.crossed.filter fun j => pt.bins[j]!.vals.has vt[k]!
    if cands.foldl (fun m x => m * x.size) 1 > maxProducts then
      Diag.unsup s!"{pos}: an element of a cross set expression that is in more than {maxProducts} cross products (19.6.1.4)"
    for t in tuples cands do
      counts := counts.insert t.toList (counts.getD t.toList 0 + 1)
  -- the number of value tuples of a cross product
  let size (t : List Nat) : Nat :=
    (t.zipIdx.map fun (j, k) =>
      (c.pts[c.items[k]!]!.bins[j]!.vals.ranges.foldl (fun m (l, h) => m + (h - l).toNat + 1) 0)).foldl
      (· * ·) 1
  let mut out : Std.HashSet (List Nat) := {}
  for (t, k) in counts.toList do
    let sel : Bool := match need with
      | some m => decide (k ≥ m)
      | none => k == size t
    if sel then out := out.insert t
  return .tuples out

/-- A bins selection of a cross (19.6.1). -/
def buildSel (c : XCtx m) : SelectExpr Ann → m Sel
  | .binsof p cp bin isect => do
    let some k := c.names.findIdx? (· == cp) | Diag.fail s!"{p}: internal error: binsof({cp})"
    let pt := c.pts[c.items[k]!]!
    let rs ← match isect with
      | some r => do
        let vc : VCtx := { d := pt.dom, wild := false, pos := p,
                           what := s!"the intersect list of binsof({cp})", quiet := true }
        pure (some (← rangeItems c.h vc r))
      | none => pure none
    -- the values of a bin with transitions are the last values of its
    -- transitions (19.6.1.1)
    return .bins k (pt.bins.map fun b => bin.all (· == b.base) && rs.all fun r => b.vals.meets r)
  | .not s => do return .not (← buildSel c s)
  | .and l r => do return .and (← buildSel c l) (← buildSel c r)
  | .or l r => do return .or (← buildSel c l) (← buildSel c r)
  | .withE p s e m => do
    let sub ← buildSel c s
    withSel c p sub e (← matchesNeed c p m)
  | .name .. => pure .all
  | .setExpr p e m => do
    let need ← matchesNeed c p m
    match ← c.h.eval e with
    | .arr es => setSel c p es need
    | _ => Diag.fail s!"{p}: internal error: a cross set expression is not a queue"

/-- The cross `x` of an instance with the coverpoints `pts` (19.6): its
user-defined bins and the number of its automatic cross bins, the cross
products that are in no user-defined bin. -/
def buildCross (h : Ops m) (pts : Array Point) (x : SV.Cross Ann) (oid : Nat) : m Cross := do
  let names := x.items.map (·.2)
  let items ← names.mapM fun n =>
    match pts.findIdx? (·.name == n) with
    | some i => pure i
    | none => Diag.fail s!"{x.pos}: internal error: item '{n}' of cross '{x.name}'"
  let cr : Cross := { name := x.name, oid, pos := x.pos, items := items.toArray, guard := x.iff }
  let n := cr.items.foldl (fun n i => n * pts[i]!.crossed.size) 1
  if n > maxProducts then
    Diag.unsup s!"{x.pos}: cross '{x.name}' has {n} cross products, more than {maxProducts} (19.6)"
  let prods := cr.products pts
  -- the items of the cross in the `with` expressions (19.6.1.2)
  let vars := (names.zip items).map fun (nm, i) => (nm, pts[i]!.ty)
  let bins ← h.withItems vars.toArray fun setItems => do
    let c : XCtx m := { h, pts, items := items.toArray, names, prods, setItems }
    let mut bins : Array XBin := #[]
    for it in x.body do
      if let .bins b := it then
        bins := bins.push { name := b.name, kind := b.kind, pos := b.pos, sel := ← buildSel c b.sel,
                            guard := b.iff }
    return bins
  let cr := { cr with bins }
  let mut autoTotal := 0
  let mut sizes : Array Nat := Array.replicate bins.size 0
  for t in prods do
    let ex := cr.excluded t
    let mut user := false
    for j in [0:bins.size] do
      if bins[j]!.sel.eval t then
        user := true
        if bins[j]!.kind != .bins || !ex then sizes := sizes.modify j (· + 1)
    if !user then autoTotal := autoTotal + 1
  return { cr with autoTotal, bins := (Array.range bins.size).map fun j => { bins[j]! with size := sizes[j]! } }

end Cov
end SV.Sim
