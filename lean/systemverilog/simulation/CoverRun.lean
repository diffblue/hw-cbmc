/-
  Functional coverage (Clause 19 of IEEE 1800-2017) in the simulator:
  the construction of covergroup instances (the bins of their
  coverpoints and crosses), sampling, the built-in methods and the
  coverage report.

  A covergroup type is a class of the simulator (`Build.declCovergroup`):
  an instance is an object with the property `option` and one property
  for each coverpoint and cross, an object with the property `option`;
  `type_option` is a static property.  The coverage data of an instance
  (`Cov.Inst`) is kept in `State.cov`, by its object.

  The expressions of a covergroup are evaluated by the interpreter of
  `Exec.lean`, which passes its functions here (`Hooks`), in the scope of
  the covergroup declaration, with the formal arguments of the
  covergroup (and, for a covergroup embedded in a class, the properties
  of the object that constructed it, 19.4) as local variables.

  * Construction (19.3, 19.5, 19.6): the options of the declaration are
    evaluated (19.7), then the bins of the coverpoints, in the order of
    their declarations, then those of the crosses.  The values of bins
    are resolved to the type of the coverpoint (19.5.7).
  * Sampling (19.3, 19.5, 19.6): the guard of a coverpoint, its value,
    the bins that have the value (or complete a transition), the guards
    of these bins; then the cross products of the bins hit.  An instance
    with a clocking event is sampled when the event occurs, in the
    process that triggers it (`eventChanged`), or once in the Postponed
    region with `type_option.strobe`.
  * Coverage (19.11): `Cov.Point.cnt`, `Cov.Cross.cnt` and the weighted
    averages of `instCov`, `typeCov` and `overall`, with the rules for
    zero denominators.
-/
import simulation.State
import parser.Show

namespace SV.Sim
namespace Cov

open SV

/-- The functions of the interpreter that the covergroups use: the
evaluation of an expression in the current scope, reading and writing a
signal, the allocation of a signal and of an object of a class, the
binding of the arguments of a call to the formal arguments of a
subroutine (as local variables), the signals an expression reads, and
whether a change of a value is an edge (9.4.2). -/
structure Hooks where
  eval     : Expr Ann → SimM Val
  read     : Nat → SimM Val
  write    : Nat → Val → SimM Unit
  alloc    : String → Ty → Val → SimM Nat
  allocObj : String → SimM Nat
  bind     : Subroutine Ann → List (Expr Ann) → SimM (Std.HashMap String Nat)
  /-- the signals that an expression reads -/
  sigs     : Expr Ann → SimM (List Nat)
  edge     : Option Edge → Val → Val → Bool
  /-- what a hierarchical name denotes in the current scope: a named
  block (`(sid, "")`, its runtime scope) or a subroutine (`(sid, n)`,
  declared in the scope `sid`) -/
  hier     : Expr Ann → SimM (Option (Nat × String))

/-- Implementation limits: the values enumerated for a `with` expression,
the bins of a coverpoint, the cross products of a cross, the sequences
of a transition bin, and the states searched for a transition that has
no ignored transition. -/
def maxValues : Nat := 1048576
def maxBins : Nat := 65536
def maxProducts : Nat := 1048576
def maxSeqs : Nat := 4096
def maxStates : Nat := 100000

/-- Run `m` in the scope `scope` with the local variables `locals`. -/
def inCtx (scope : Nat) (locals : List (Std.HashMap String Nat)) (m : SimM α) : SimM α := do
  let s ← get
  let (sc, lo) := (s.scope, s.locals)
  modify fun s => { s with scope, locals }
  try
    let r ← m
    modify fun s => { s with scope := sc, locals := lo }
    return r
  catch e =>
    modify fun s => { s with scope := sc, locals := lo }
    throw e

def warn (p : Pos) (msg : String) : SimM Unit := IO.eprintln s!"{p.loc}: warning: {msg}"

/-- Is a guard or `with` expression true? -/
def truth (v : Val) : Bool :=
  match v with
  | .bv x => x.truth == .t
  | .real r => r != 0
  | _ => false

/-- The signal of the property `f` of the object `oid`. -/
def fieldSig (oid : Nat) (f : String) : SimM Nat := do
  let s ← get
  let some o := s.objs[oid]? | simError "internal error: the object of a covergroup"
  let some i := (s.classes.get? o.cls).bind (·.vis.get? f) |
    simError s!"internal error: member '{f}' of a covergroup"
  return o.fields[i]!

/-- The signal of the static property `type_option` of the class `k`. -/
def typeOptSig (k : String) : SimM Nat := do
  let s ← get
  let some c := s.classes.get? k | simError s!"internal error: covergroup class '{k}'"
  match (s.scopes[c.scope]!).names.get? "type_option" with
  | some (.sig id) => return id
  | _ => simError s!"internal error: type_option of '{k}'"

def instOf (oid : Nat) : SimM Inst := do
  let s ← get
  match s.cov.insts.get? oid with
  | some i => return i
  | none =>
    if s.cov.sampling == some oid then
      simError "a covergroup instance is sampled or queried while its coverpoints are sampled (19.8)"
    simError "internal error: not an instance of a covergroup"

def setInst (i : Inst) : SimM Unit :=
  modify fun s => { s with cov := { s.cov with insts := s.cov.insts.insert i.oid i } }

/-- The value of an integral covergroup expression without x or z bits. -/
def intOf (h : Hooks) (pos : Pos) (what : String) (e : Expr Ann) : SimM Int := do
  match ← h.eval e with
  | .bv x =>
    if x.b != 0 then simError s!"{pos.loc}: {what} has x or z bits (19.5)"
    return x.toIntS e.ann.final.signed
  | _ => simError s!"{pos.loc}: internal error: {what} is not integral"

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

def BVal.ofVal (pos : Pos) (what : String) (signed : Bool) : Val → SimM BVal
  | .bv v => pure (.int v signed)
  | .real r => pure (.real r)
  | _ => simError s!"{pos.loc}: internal error: {what} is not integral or real"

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

def VCtx.warn (c : VCtx) (msg : String) : SimM Unit := unless c.quiet do Cov.warn c.pos msg

/-- Values of bins in a message. -/
def setText (s : VSet) : String :=
  "{" ++ ", ".intercalate (s.toList.map fun x =>
    if x.lo == x.hi then toString x.lo else s!"[{x.lo}:{x.hi}]") ++ "}"

/-- The values of the coverpoint that the wildcard value `v` stands
for (19.5.4, 19.5.7), and whether it also stands for values that the
type of the coverpoint does not have. -/
def wildSet (c : VCtx) (v : BV) (signed : Bool) : SimM (VSet × Bool) := do
  let (pats, cut) := wildPatterns c.d v signed
  let mut out : VSet := #[]
  for (a, b) in pats do
    match wildRanges c.d a b with
    | some s => out := out ++ s
    | none =>
      unsupported s!"{c.pos.loc}: a wildcard value of {c.what} with more than 12 x, z or ? bits above a bit that is 0 or 1 (19.5.4)"
  return (out, cut)

/-- The values of the coverpoint of a single value `x` of bins (19.5.7):
none, with a warning, if `x` is negative and the coverpoint is unsigned,
if the type of the coverpoint does not have the value, or if it has x or
z bits and the bins are not wildcard bins. -/
def singleValue (c : VCtx) (x : BVal) : SimM VSet := do
  let known (i : Int) (signed : Bool) : SimM VSet := do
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
def rangeValues (h : Hooks) (c : VCtx) (lo hi : Expr Ann) : SimM VSet := do
  -- the value of a bound and whether it is signed; `none`: no range
  let bound (x : Expr Ann) (isLo : Bool) : SimM (Option (Int × Bool)) := do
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
def rangeItems (h : Hooks) (c : VCtx) (items : List (Expr Ann)) : SimM VSet := do
  let mut out : VSet := #[]
  for it in items do
    match it with
    | .rangeItem _ lo hi => out := out ++ (← rangeValues h c lo hi)
    | x =>
      let b ← BVal.ofVal c.pos s!"a value of {c.what}" x.ann.final.signed (← h.eval x)
      out := out ++ (← singleValue c b)
  return out

/-- What the bins of a coverpoint are built with: the values and the
type of the coverpoint, the signal of the iterator `item` of the `with`
expressions, and `type_option.distribute_first`. -/
structure PCtx where
  h         : Hooks
  d         : Dom
  item      : Nat
  distFirst : Bool
  cp        : String

/-- The values of `s` for which the `with` expression `f` holds
(19.5.1.1), in their order and with their repetitions. -/
def filterSet (c : PCtx) (pos : Pos) (what : String) (f : Expr Ann) (s : VSet) : SimM VSet := do
  let some vs := s.values maxValues |
    unsupported s!"{pos.loc}: a 'with' expression on more than {maxValues} values of {what} (19.5.1.1)"
  let mut out : VSet := #[]
  for v in vs do
    c.h.write c.item (.bv (BV.ofInt c.d.width v.lo))
    if truth (← c.h.eval f) then out := out.push v
  return out

/-- The bins of a declaration `b` with the values `items` and the `with`
expression `w` (19.5.1): one bin, a bin for each value (`b[]`), or `n`
bins among which the values are distributed (`b[n]`).  With
`type_option.distribute_first`, the values are distributed before the
`with` expression is applied (19.7.1). -/
def valueBins (c : PCtx) (b : CovBins Ann) (items : VSet) (w : Option (Expr Ann)) :
    SimM (Array Bin) := do
  let what := s!"{b.kind.text} '{b.name}' of coverpoint '{c.cp}'"
  let filt (s : VSet) : SimM VSet := match w with
    | some f => filterSet c b.pos what f s
    | none => pure s
  let mk (name : String) (set : VSet) : Bin :=
    { name, base := b.name, kind := b.kind, pos := b.pos, set, guard := b.iff }
  match b.array with
  | none => return #[mk b.name (← filt items)]
  | some none =>
    let s ← filt items
    let some vs := s.values maxBins |
      unsupported s!"{b.pos.loc}: more than {maxBins} bins of {what} (19.5.1)"
    return (distinct vs).map fun v => mk s!"{b.name}[{v.text}]" #[v]
  | some (some n) =>
    let k ← intOf c.h b.pos s!"the number of {what}" n
    if k ≤ 0 then simError s!"{b.pos.loc}: the number of {what} is {k}: it is positive (19.5.1)"
    if k > maxBins then unsupported s!"{b.pos.loc}: more than {maxBins} bins of {what} (19.5.1)"
    let sets ← if c.distFirst then (distribute items k.toNat).mapM filt
      else pure (distribute (← filt items) k.toNat)
    return (Array.range sets.size).map fun i => mk s!"{b.name}[{i}]" sets[i]!

/-- The bins of a declaration `b` with transitions (19.5.2).  A
repetition `[* n:m]`, `[-> n:m]` or `[= n:m]` stands for the sequences
with each count; an array of bins `b[]` has a bin for each sequence of
single values.  A transition of a single value (or a set of values)
without a repetition, or repeated once, has the length 0 and is
illegal. -/
def transBins (c : PCtx) (b : CovBins Ann) (sets : List (List (TransItem Ann))) :
    SimM (Array Bin) := do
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
            simError s!"{b.pos.loc}: the repetition counts {l} and {u} of a transition of {what}: a count is positive, and the first is not larger than the second (19.5.2)"
          if u > maxSeqs then
            unsupported s!"{b.pos.loc}: a repetition count larger than {maxSeqs} in a transition of {what} (19.5.2)"
          pure (some k, l, u)
      if set.length == 1 && lo == 1 then
        simError s!"{b.pos.loc}: a transition of {what} has the length 0: it is a single set of values{if kind?.isSome then " that is repeated once" else ""} (19.5.2)"
      if b.kind != .bins && (kind? == some .goto || kind? == some .nonconsecutive) then
        simError s!"{b.pos.loc}: a transition of {what} has a goto or nonconsecutive repetition: the transitions of {b.kind.text} have a bounded length ({if b.kind == .ignore then "19.5.5" else "19.5.6"})"
      let parts : Array VSet ← if isArr then
          match s.values maxSeqs with
          | some vs => pure ((distinct vs).map fun v => #[v])
          | none => unsupported s!"{b.pos.loc}: more than {maxSeqs} transitions of {what} (19.5.2)"
        else pure (if s.isEmpty then #[] else #[s])
      -- the number of sequences, checked before they are built
      let nAlts := parts.size * (hi.toNat + 1 - lo.toNat)
      if nAlts > maxSeqs || prod.size * nAlts > maxSeqs then
        unsupported s!"{b.pos.loc}: more than {maxSeqs} transitions of {what} (19.5.2)"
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
def detectOverlap (cp : Coverpoint Ann) (bins : Array Bin) : SimM Unit := do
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
    warn cp.pos s!"the bins '{bins[i]!.name}' and '{bins[j]!.name}' of coverpoint '{cp.name}' overlap (option.detect_overlap, 19.7)"
  if more then
    warn cp.pos s!"more bins of coverpoint '{cp.name}' overlap (option.detect_overlap, 19.7)"

/-- The coverpoint `cp` of an instance (19.5): its bins, in the scope
of the instance.  `oid` is its object, `optSig` the signal of its
`option`. -/
def buildPoint (h : Hooks) (cp : Coverpoint Ann) (oid optSig : Nat) (distFirst : Bool) :
    SimM Point := do
  let ty := cp.ann.self
  let d : Dom := { width := ty.width, signed := ty.signed }
  let opt ← h.read optSig
  let autoMax := optInt .point false opt "auto_bin_max"
  let item ← h.alloc "item" ty (defaultVal ty)
  let c : PCtx := { h, d, item, distFirst, cp := cp.name }
  let saved := (← get).locals
  modify fun s => { s with locals := (({} : Std.HashMap String Nat).insert "item" item) :: s.locals }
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
        if k ≤ 0 then simError s!"{b.pos.loc}: the number of {what} is {k}: it is positive (19.5.1)"
        if k > maxBins then unsupported s!"{b.pos.loc}: more than {maxBins} bins of {what} (19.5.1)"
        for i in [0:k.toNat] do bins := bins.push (dflt .part s!"{b.name}[{i}]")
    | .defaultSeq => bins := bins.push (dflt .seq b.name)
  modify fun s => { s with locals := saved }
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
        simError s!"{cp.pos.loc}: option.auto_bin_max of coverpoint '{cp.name}' is {autoMax}: it is not negative (19.5.3, 19.7)"
      let n := if 2 ^ d.width ≤ autoMax.toNat then 2 ^ d.width else autoMax.toNat
      if n > maxBins then
        unsupported s!"{cp.pos.loc}: more than {maxBins} automatic bins of coverpoint '{cp.name}' (19.5.3)"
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
  if optInt .point false opt "detect_overlap" != 0 then detectOverlap cp bins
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
            unsupported s!"{b.pos.loc}: the transitions of {b.kind.text} '{b.name}' of coverpoint '{cp.name}' without the ignored and illegal transitions: more than {maxStates} states (19.5.5)"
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
products, and the signals of the items in the `with` expressions. -/
structure XCtx where
  h     : Hooks
  pts   : Array Point
  items : Array Nat
  names : List String
  prods : Array (Array Nat)
  sigs  : Array Nat

/-- `sub with ( e ) [ matches m ]` (19.6.1.2): the cross products of
`sub` that have at least `need` tuples of values of their bins for which
`e` holds (`none`: all of them, `matches $`).  The items of the cross
are the values in `e`. -/
def withSel (c : XCtx) (pos : Pos) (sub : Sel) (e : Expr Ann) (need : Option Nat) : SimM Sel := do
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
        unsupported s!"{pos.loc}: a 'with' expression of a bins selection on a bin of coverpoint '{c.pts[c.items[k]!]!.name}' with more than {maxValues} values (19.6.1.2)"
    let total := vals.foldl (fun n v => n * v.size) 1
    let mut idx : Array Nat := Array.replicate t.size 0
    let mut sat := 0
    let mut selected := false
    for seen in [0:total] do
      evals := evals + 1
      if evals > maxValues then
        unsupported s!"{pos.loc}: a 'with' expression of a bins selection that is evaluated for more than {maxValues} tuples of values (19.6.1.2)"
      for k in [0:t.size] do
        c.h.write c.sigs[k]! (.bv (BV.ofInt c.pts[c.items[k]!]!.dom.width vals[k]![idx[k]!]!))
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
def matchesNeed (c : XCtx) (p : Pos) : Option (Expr Ann) → SimM (Option Nat)
  | none => pure (some 1)
  | some (.dollar _) => pure none
  | some x => do
    let n ← intOf c.h p "the number of a 'matches' clause of a bins selection" x
    if n ≤ 0 then
      simError s!"{p.loc}: the number of a 'matches' clause of a bins selection is {n}: it is positive, or '$' (19.6.1.2)"
    pure (some n.toNat)

/-- A cross set expression with the elements `es` (19.6.1.4): the cross
products that have at least `need` value tuples of their bins among the
(distinct) elements (`none`: all their value tuples).  An element is a
`CrossValType` structure with a value for each item of the cross
(19.6.1.3); a value with x or z bits is in no bin. -/
def setSel (c : XCtx) (pos : Pos) (es : Array Val) (need : Option Nat) : SimM Sel := do
  let n := c.items.size
  let mut seen : Std.HashSet (List Int) := {}
  let mut counts : Std.HashMap (List Nat) Nat := {}
  for x in es do
    let .strct fs := x | simError s!"{pos.loc}: internal error: an element of a cross set expression"
    let mut vt : Array SVal := #[]
    for k in [0:n] do
      match fs[k]? with
      | some (.bv v) => vt := vt.push (SVal.of c.pts[c.items[k]!]!.dom v)
      | _ => simError s!"{pos.loc}: internal error: an element of a cross set expression"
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
      unsupported s!"{pos.loc}: an element of a cross set expression that is in more than {maxProducts} cross products (19.6.1.4)"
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
def buildSel (c : XCtx) : SelectExpr Ann → SimM Sel
  | .binsof p cp bin isect => do
    let some k := c.names.findIdx? (· == cp) | simError s!"{p.loc}: internal error: binsof({cp})"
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
    | _ => simError s!"{p.loc}: internal error: a cross set expression is not a queue"

/-- The cross `x` of an instance with the coverpoints `pts` (19.6): its
user-defined bins and the number of its automatic cross bins, the cross
products that are in no user-defined bin. -/
def buildCross (h : Hooks) (pts : Array Point) (x : SV.Cross Ann) (oid : Nat) : SimM Cross := do
  let names := x.items.map (·.2)
  let items ← names.mapM fun n =>
    match pts.findIdx? (·.name == n) with
    | some i => pure i
    | none => simError s!"{x.pos.loc}: internal error: item '{n}' of cross '{x.name}'"
  let cr : Cross := { name := x.name, oid, pos := x.pos, items := items.toArray, guard := x.iff }
  let n := cr.items.foldl (fun n i => n * pts[i]!.crossed.size) 1
  if n > maxProducts then
    unsupported s!"{x.pos.loc}: cross '{x.name}' has {n} cross products, more than {maxProducts} (19.6)"
  let prods := cr.products pts
  -- the items of the cross in the `with` expressions (19.6.1.2)
  let mut sigs : Array Nat := #[]
  let mut frame : Std.HashMap String Nat := {}
  for (nm, i) in names.zip items do
    let sig ← h.alloc nm pts[i]!.ty (defaultVal pts[i]!.ty)
    sigs := sigs.push sig
    frame := frame.insert nm sig
  let c : XCtx := { h, pts, items := items.toArray, names, prods, sigs }
  let saved := (← get).locals
  modify fun s => { s with locals := frame :: s.locals }
  let mut bins : Array XBin := #[]
  for it in x.body do
    if let .bins b := it then
      bins := bins.push { name := b.name, kind := b.kind, pos := b.pos, sel := ← buildSel c b.sel,
                          guard := b.iff }
  modify fun s => { s with locals := saved }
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

/-! ### Construction (19.3) -/

/-- The coverpoints and crosses of a covergroup declaration, with their
levels, in order. -/
def itemsOf (cg : Covergroup Ann) : List (String × CoverLevel) :=
  cg.items.filterMap fun
    | .point cp => some (cp.name, .point)
    | .cross x => some (x.name, .cross)
    | .option _ => none

/-- `option.weight` and `type_option.weight` are not negative (19.7,
19.7.1). -/
def weightOf (l : CoverLevel) (isType : Bool) (v : Val) (what : String) : SimM Int := do
  let w := optInt l isType v "weight"
  if w < 0 then
    simError s!"{if isType then "type_option" else "option"}.weight of {what} is {w}: a weight is not negative (19.7)"
  return w

/-- The source-level name of a covergroup key.  Embedded covergroups
carry the qualified key of their owning class internally, but reports use
the class name written by the user (19.11.3). -/
def coverDisplayKey (key : String) : String :=
  match key.splitOn "::" with
  | first :: rest =>
    if rest.isEmpty then key
    else if first == "$unit" then String.intercalate "::" rest
    else if first.contains "." then
      TC.classDisplayName first ++ "::" ++ String.intercalate "::" rest
    else key
  | _ => key

/-- Construct the instance with the object `oid` of the covergroup with
the class `key` (19.3); `locals` are its formal arguments, and the
properties of the object of the class of an embedded covergroup.  The
options of the declaration are evaluated now (19.7).  An instance with
a clocking event watches the signals of the event (`eventChanged`). -/
def construct (h : Hooks) (key : String) (oid : Nat) (locals : List (Std.HashMap String Nat)) :
    SimM Unit := do
  let some ty := (← get).cov.types.get? key | simError s!"internal error: covergroup '{key}'"
  let cg := ty.decl
  let optSig ← fieldSig oid "option"
  h.write optSig (optSet .group false (optDefault .group false) "name"
    (.str s!"{coverDisplayKey key}_{ty.insts.size}"))
  -- the objects of the coverpoints and crosses
  let mut objs : Array (String × Nat × CoverLevel × Nat) := #[]
  for (n, l) in itemsOf cg do
    let io ← h.allocObj (key ++ "::" ++ n)
    h.write (← fieldSig oid n) (.obj io)
    let os ← fieldSig io "option"
    h.write os (optDefault l false)
    objs := objs.push (n, io, l, os)
  let optOf (n : String) : SimM (Nat × Nat) :=
    match objs.find? (·.1 == n) with
    | some (_, io, _, os) => pure (io, os)
    | none => simError s!"internal error: item '{n}' of covergroup '{key}'"
  let setOpt (sig : Nat) (l : CoverLevel) (o : CovOption Ann) : SimM Unit := do
    let some t := (Cover.optionMembers l).lookup o.name | pure ()
    let v := convert (← h.eval o.value) o.value.ann.final t
    h.write sig (optSet l false (← h.read sig) o.name v)
    if o.name == "weight" then
      let w := optInt l false (← h.read sig) "weight"
      if w < 0 then
        simError s!"{o.pos.loc}: option.weight is {w}: a weight is not negative (19.7)"
  let typeOpt ← h.read (← typeOptSig key)
  let strobe := optInt .group true typeOpt "strobe" != 0
  let distFirst := optInt .group true typeOpt "distribute_first" != 0
  let inst ← inCtx ty.scope locals do
    -- the options of the covergroup (19.7): those that are the default
    -- of the coverpoints and crosses are set for them, then their own
    for it in cg.items do
      if let .option o := it then
        unless o.isType do
          setOpt optSig .group o
          if Cover.inherited.contains o.name then
            for (_, _, l, os) in objs do setOpt os l o
    let mut own : Array (Nat × String) := #[]
    for it in cg.items do
      match it with
      | .point cp =>
        for x in cp.items do
          if let .option o := x then
            unless o.isType do
              let (io, os) ← optOf cp.name
              setOpt os .point o
              own := own.push (io, o.name)
      | .cross x =>
        for y in x.body do
          if let .option o := y then
            unless o.isType do
              let (io, os) ← optOf x.name
              setOpt os .cross o
              own := own.push (io, o.name)
      | .option _ => pure ()
    -- the bins of the coverpoints, then those of the crosses
    let mut points : Array Point := #[]
    let mut crosses : Array Cross := #[]
    let mut items : Array (String × Nat × CoverLevel × Nat) := #[]
    for it in cg.items do
      if let .point cp := it then
        let (io, os) ← optOf cp.name
        items := items.push (cp.name, io, .point, points.size)
        points := points.push (← buildPoint h cp io os distFirst)
    -- the items in the order of the declaration
    let mut ordered : Array (String × Nat × CoverLevel × Nat) := #[]
    for it in cg.items do
      match it with
      | .point cp =>
        if let some x := items.find? (·.1 == cp.name) then ordered := ordered.push x
      | .cross x =>
        let (io, _) ← optOf x.name
        ordered := ordered.push (x.name, io, .cross, crosses.size)
        crosses := crosses.push (← buildCross h points x io)
      | .option _ => pure ()
    -- the clocking event (19.3): its signals and their values
    let mut sens : List Nat := []
    let mut evOld : Array Val := #[]
    if let .clocking (.event evs) := cg.event then
      for ev in evs do
        sens := sens ++ (← h.sigs ev.e)
        evOld := evOld.push (← h.eval ev.e)
    pure (({ cls := key, oid, points, crosses, items := ordered, scope := ty.scope, locals,
             optSig, lastOpt := ← h.read optSig, own, strobe, evOld } : Inst), sens)
  let (inst, sens) := inst
  -- the block events (19.3): what they name, in the scope of the
  -- declaration, of this instance of the scope
  let mut bws : Array ((Nat × String) × BlockWatch) := #[]
  let mut mws : Array (String × BlockWatch) := #[]
  if let .block evs := cg.event then
    let st ← get
    let declScope := (st.scopes[ty.scope]?.bind (·.parent)).getD ty.scope
    for ev in evs do
      let text := s!"{if ev.isBegin then "begin" else "end"} {Show.expr ev.name}"
      match ev.target with
      | .block e | .subr _ e =>
        let some k ← inCtx declScope [] (h.hier e) |
          unsupported s!"{ev.pos.loc}: the block event '{text}' of the covergroup '{cg.name}': its name is not found in this instance of the scope"
        bws := bws.push (k, { oid, isBegin := ev.isBegin })
      | .method c m none =>
        let some ci := st.classes.get? c |
          unsupported s!"{ev.pos.loc}: the block event '{text}' of the covergroup '{cg.name}': the class '{c}' (a specialization of a parameterized class, or a class of the package std)"
        bws := bws.push ((ci.scope, m), { oid, isBegin := ev.isBegin })
      | .method c m (some o) => mws := mws.push (m, { oid, isBegin := ev.isBegin, via := some (o, c) })
      | .unresolved => simError s!"internal error: the block event '{text}' is not resolved"
  modify fun s =>
    let cov := s.cov
    let ws := s.watchers.modify optSig fun l => .coverOpt oid :: l
    { s with
      cov := { cov with
        blockWatch := bws.foldl (fun m (k, w) => m.insert k ((m.getD k #[]).push w)) cov.blockWatch,
        methodWatch := mws.foldl (fun m (k, w) => m.insert k ((m.getD k #[]).push w)) cov.methodWatch,
        insts := cov.insts.insert oid inst,
        itemOf := objs.foldl (fun m (_, io, _, _) => m.insert io oid) cov.itemOf,
        types := cov.types.insert key { ty with insts := ty.insts.push oid } },
      watchers := sens.eraseDups.foldl (fun ws id => ws.modify id fun l => .coverEv oid :: l) ws }

/-- The member `option` of the covergroup instance `oid` was written
(19.7): an option that is the default of the coverpoints and crosses is
set for those that follow the default.  A coverpoint or cross that sets
the option in its declaration overwrites the default (19.7), and so does
one whose option was assigned a value other than the default.
`per_instance` and `get_inst_coverage` are set in the declaration of the
covergroup only. -/
def optionChanged (h : Hooks) (oid : Nat) : SimM Unit := do
  let some inst := (← get).cov.insts.get? oid | return
  let cur ← h.read inst.optSig
  for m in ["per_instance", "get_inst_coverage"] do
    unless optGet .group false cur m == optGet .group false inst.lastOpt m do
      simError s!"option.{m} of a covergroup can only be set in the covergroup definition: it cannot be assigned after the construction (19.7)"
  for m in Cover.inherited do
    let v := optGet .group false cur m
    let old := optGet .group false inst.lastOpt m
    unless v == old do
      for (_, io, l, _) in inst.items do
        if (optIndex l false m).isSome && !inst.own.contains (io, m) then
          let os ← fieldSig io "option"
          let item ← h.read os
          if optGet l false item m == old then
            h.write os (optSet l false item m v)
  setInst { inst with lastOpt := cur }

/-! ### Sampling (19.3, 19.5, 19.6) -/

/-- The name of an instance: `option.name` (19.7). -/
def instName (h : Hooks) (inst : Inst) : SimM String := do
  match optGet .group false (← h.read inst.optSig) "name" with
  | .str s => return s
  | _ => return coverDisplayKey inst.cls

/-- Sample the coverpoint `p` of the instance `inst` (19.5): the bins
that have its value, or complete a transition with it, are hit.  An
illegal bin that is hit is a run-time error (19.5.6). -/
def samplePoint (h : Hooks) (inst : Inst) (p : Point) : SimM Point := do
  let mut p := { p with hits := #[] }
  if !p.enabled then return p
  if let some g := p.guard then
    unless truth (← h.eval g) do return p
  if p.auto then
    let cur := optInt .point false (← h.read (← fieldSig p.oid "option")) "auto_bin_max"
    if cur != p.autoMax then
      simError s!"{p.pos.loc}: option.auto_bin_max of coverpoint '{p.name}' was changed from {p.autoMax} to {cur} after the construction of the covergroup: it can only be set in the covergroup or coverpoint definition (19.7)"
  -- the value, converted to the type of the coverpoint (19.5)
  let v : SVal := match convert (← h.eval p.e) p.e.ann.final p.ty with
    | .bv x => SVal.of p.dom x
    | _ => default
  let n := p.bins.size
  let t := p.nsamp
  let hasDefaultSeq := p.bins.any (·.dflt == some .seq)
  -- the bins with the value, and the transitions completed
  let mut matched : Array Bool := Array.replicate n false
  let mut done : Array Nat := Array.replicate n 0
  let mut pending := false
  let mut taint := p.taint
  for j in [0:n] do
    let b := p.bins[j]!
    if b.isTrans then
      let mut acts : Array (Array Nat) := #[]
      let mut dn := 0
      for k in [0:b.seqs.size] do
        let seq := b.seqs[k]!
        let act := b.act[k]?.getD #[]
        let (a, d) := stepSeq seq act v t
        acts := acts.push a
        dn := max dn d
        if hasDefaultSeq then
          -- a match in progress that goes on with this sample (19.5.2)
          let ft := firstTake seq
          let old := (Array.range seq.size).map fun q => if q > ft then act[q]?.getD 0 else 0
          if old.any (· != 0) then
            let (a', _) := stepSeq seq old v t false
            if a'.any (· != 0) then pending := true
      done := done.set! j dn
      p := { p with bins := p.bins.modify j fun b => { b with act := acts } }
      -- a transition of an ignored or illegal bin
      if b.kind != .bins then taint := max taint dn
    else if b.dflt.isNone || b.dflt == some .part then
      if b.set.has v then matched := matched.set! j true
  -- a match with a transition of an ignored or illegal bin among its
  -- samples is in no other bin (19.5.5, 19.5.6)
  for j in [0:n] do
    if p.bins[j]!.isTrans then
      if (if p.bins[j]!.kind == .bins then done[j]! > taint else done[j]! != 0) then
        matched := matched.set! j true
  -- a default bin has the values of no other bin (19.5); a default
  -- sequence bin the transitions of no other bin (19.5.2)
  let other := !p.all.has v
  let otherSeq := t > 0 && !pending &&
    !(Array.range n).any fun j => p.bins[j]!.isTrans && matched[j]!
  for j in [0:n] do
    let b := p.bins[j]!
    let hit := match b.dflt with
      | some .one | some .each => other
      | some .seq => otherSeq
      | _ => matched[j]!
    if !hit then continue
    if let some g := b.guard then
      unless truth (← h.eval g) do continue
    if b.kind == .illegal then
      let how := if b.isTrans || b.dflt == some .seq then "a transition to the value" else "the value"
      simError s!"{b.pos.loc}: illegal_bins '{b.name}' of coverpoint '{p.name}' of the covergroup instance '{← instName h inst}' is hit by {how} {v.text p.dom} at time {(← get).time} (19.5.6)"
    let counts := b.counts
    p := { p with bins := p.bins.modify j fun b =>
      let b := { b with count := b.count + 1 }
      if b.dflt == some .each then
        let name := s!"{b.name}[{v.text p.dom}]"
        match b.sub.findIdx? (·.1 == name) with
        | some i => { b with sub := b.sub.modify i fun (n, c) => (n, c + 1) }
        | none => { b with sub := b.sub.push (name, 1) }
      else b }
    if counts then p := { p with hits := p.hits.push j }
  return { p with nsamp := t + 1, taint }

/-- Sample the cross `x` (19.6) after its coverpoints `pts`: each cross
product of the bins that they hit is a hit of the user-defined bins that
have it, or of its automatic cross bin.  An illegal bin that is hit is a
run-time error, also if the cross product is ignored (19.6.3); an
ignored cross product is a hit of no other bin (19.6.2). -/
def sampleCross (h : Hooks) (inst : Inst) (pts : Array Point) (x : Cross) : SimM Cross := do
  if !x.enabled then return x
  if let some g := x.guard then
    unless truth (← h.eval g) do return x
  let cands := x.items.map fun i => (pts[i]?.map (·.hits)).getD #[]
  if cands.any (·.isEmpty) then return x
  let mut x := x
  let nb := x.bins.size
  let mut hit : Array Bool := Array.replicate nb false
  let mut guards : Array (Option Bool) := Array.replicate nb none
  for t in tuples cands do
    let ex := x.excluded t
    let mut user := false
    for j in [0:nb] do
      unless x.bins[j]!.sel.eval t do continue
      user := true
      let g ← match guards[j]!, x.bins[j]!.guard with
        | some g, _ => pure g
        | none, some e => do pure (truth (← h.eval e))
        | none, none => pure true
      guards := guards.set! j (some g)
      if !g then continue
      if x.bins[j]!.kind == .illegal then
        let what := Cover.crossText x.name (x.items.toList.map fun i => (pts[i]?.map (·.name)).getD "?")
        simError s!"{x.bins[j]!.pos.loc}: illegal_bins '{x.bins[j]!.name}' of {what} of the covergroup instance '{← instName h inst}' is hit by the cross product {x.autoName pts t.toList} at time {(← get).time} (19.6.3)"
      if x.bins[j]!.kind == .ignore || !ex then hit := hit.set! j true
    if !user then
      let k := t.toList
      x := { x with autoHits := x.autoHits.insert k (x.autoHits.getD k 0 + 1) }
  for j in [0:nb] do
    if hit[j]! then x := { x with bins := x.bins.modify j fun b => { b with count := b.count + 1 } }
  return x

/-- Sample the instance `oid` (19.3, 19.8); `extra` are the arguments of
the sample function. -/
def sampleNow (h : Hooks) (oid : Nat) (extra : List (Std.HashMap String Nat)) : SimM Unit := do
  let inst ← instOf oid
  if !inst.enabled then return
  -- the instance is taken out of the table, so that it is updated in place
  modify fun s => { s with cov := { s.cov with insts := s.cov.insts.erase oid, sampling := some oid } }
  let inst ← inCtx inst.scope (extra ++ inst.locals) do
    let mut inst := inst
    for i in [0:inst.points.size] do
      let p := inst.points[i]!
      inst := { inst with points := inst.points.set! i default }
      let p ← samplePoint h inst p
      inst := { inst with points := inst.points.set! i p }
    for k in [0:inst.crosses.size] do
      let x := inst.crosses[k]!
      inst := { inst with crosses := inst.crosses.set! k default }
      let x ← sampleCross h inst inst.points x
      inst := { inst with crosses := inst.crosses.set! k x }
    pure inst
  modify fun s => { s with cov := { s.cov with sampling := none } }
  setInst inst

/-- A signal of the clocking event of the instance `oid` has changed
(19.3): if the event occurs, the instance is sampled at once, "as if the
process triggering the event were to call the built-in sample() method";
with `type_option.strobe`, it is sampled once at the end of the time
step instead (19.7.1). -/
def eventChanged (h : Hooks) (oid : Nat) : SimM Unit := do
  let st ← get
  let some inst := st.cov.insts.get? oid | return
  let some ty := st.cov.types.get? inst.cls | return
  let .clocking (.event evs) := ty.decl.event | return
  let (fired, olds) ← inCtx inst.scope inst.locals do
    let mut fired := false
    let mut olds := inst.evOld
    for k in [0:evs.length] do
      let ev := evs[k]!
      let nv ← h.eval ev.e
      if h.edge ev.edge (olds[k]?.getD nv) nv then
        let ok ← match ev.iff with
          | some c => do pure (truth (← h.eval c))
          | none => pure true
        if ok then fired := true
      olds := if k < olds.size then olds.set! k nv else olds.push nv
    pure (fired, olds)
  setInst { inst with evOld := olds }
  if fired then
    if inst.strobe then
      unless (← get).cov.strobed.contains oid do
        modify fun s => { s with cov := { s.cov with strobed := s.cov.strobed.push oid } }
    else sampleNow h oid []

/-- The Postponed region: the instances with `type_option.strobe` whose
clocking event occurred in the time step are sampled (19.7.1). -/
def sampleStrobed (h : Hooks) : SimM Unit := do
  let oids := (← get).cov.strobed
  if oids.isEmpty then return
  modify fun s => { s with cov := { s.cov with strobed := #[] } }
  for oid in oids do sampleNow h oid []

/-! ### Coverage (19.8, 19.11) -/

/-- `option.at_least` and `option.weight` of a coverpoint or cross. -/
def itemOpts (h : Hooks) (l : CoverLevel) (io : Nat) : SimM (Int × Int) := do
  let v ← h.read (← fieldSig io "option")
  return (optInt l false v "at_least", ← weightOf l false v s!"a {l.text}")

/-- The numbers of bins of item `k` of an instance, and its weight. -/
def itemCnt (h : Hooks) (inst : Inst) (k : Nat) : SimM (Cnt × Int) := do
  let (_, io, l, idx) := inst.items[k]!
  let (al, w) ← itemOpts h l io
  match l with
  | .cross => return (inst.crosses[idx]!.cnt al, w)
  | _ => return (inst.points[idx]!.cnt al, w)

/-- The coverage of item `k` of an instance (19.11.1, 19.11.2), and its
weight. -/
def itemCov (h : Hooks) (inst : Inst) (k : Nat) : SimM (Int × Res) := do
  let (c, w) ← itemCnt h inst k
  return (w, .ofCnt c w)

/-- The coverage of an instance (19.11): the average of the coverage of
its coverpoints and crosses, weighted with their `option.weight`; and
`option.weight` of the instance.  An item without bins does not
contribute. -/
def instCov (h : Hooks) (inst : Inst) : SimM (Int × Res) := do
  let w ← weightOf .group false (← h.read inst.optSig) "a covergroup"
  let mut xs : Array (Int × Res) := #[]
  for k in [0:inst.items.size] do xs := xs.push (← itemCov h inst k)
  return (w, wavg w xs)

/-- The bins of item `k` of the instances of a type, merged
(`type_option.merge_instances`, 19.11.3): the bins of a name are one
bin, with the hits of all instances.  A bin is covered with the largest
`option.at_least` of the instances (19.11.1). -/
def mergedItem (h : Hooks) (ty : TypeR) (k : Nat) : SimM Cnt := do
  let st ← get
  let mut counts : Std.HashMap String Nat := {}
  let mut atLeast : Option Int := none
  for oid in ty.insts do
    let some inst := st.cov.insts.get? oid | continue
    let some (_, io, l, idx) := inst.items[k]? | continue
    let (al, _) ← itemOpts h l io
    atLeast := some (match atLeast with | some a => max a al | none => al)
    match l with
    | .cross =>
      let x := inst.crosses[idx]!
      for b in x.bins do
        if b.kind == .bins && b.size > 0 then
          counts := counts.insert b.name (counts.getD b.name 0 + b.count)
      for t in x.products inst.points do
        if x.isAuto t then
          let n := x.autoName inst.points t.toList
          counts := counts.insert n (counts.getD n 0 + x.autoHits.getD t.toList 0)
    | _ =>
      for b in inst.points[idx]!.bins do
        if b.counts then counts := counts.insert b.name (counts.getD b.name 0 + b.count)
  let al := atLeast.getD 1
  return { covered := counts.fold (fun n _ (c : Nat) => if (c : Int) ≥ al then n + 1 else n) 0,
           total := counts.size }

def mergeInstances (key : String) : SimM Bool := do
  let s ← get
  let some c := s.classes.get? key | return false
  match (s.scopes[c.scope]!).names.get? "type_option" with
  | some (.sig id) => return optInt .group true s.vals[id]! "merge_instances" != 0
  | _ => return false

/-- `type_option.weight` of the class `k` of a covergroup, coverpoint
or cross. -/
def typeWeight (h : Hooks) (l : CoverLevel) (k : String) : SimM Int := do
  weightOf l true (← h.read (← typeOptSig k)) s!"'{k}'"

/-- The coverage of item `k` of the covergroup type `ty` (19.8,
19.11.3): of the merged bins, or the average of the item in the
instances, weighted with its `option.weight` in each instance. -/
def typeItemCov (h : Hooks) (ty : TypeR) (k : Nat) : SimM (Int × Res) := do
  let some (n, l) := (itemsOf ty.decl)[k]? | simError "internal error: item of a covergroup"
  let tw ← typeWeight h l (ty.key ++ "::" ++ n)
  if ← mergeInstances ty.key then return (tw, .ofCnt (← mergedItem h ty k) tw)
  let mut xs : Array (Int × Res) := #[]
  for oid in ty.insts do xs := xs.push (← itemCov h (← instOf oid) k)
  return (tw, wavg tw xs)

/-- The coverage of the covergroup type `key` (19.8, 19.11.3), and its
`type_option.weight`: with `type_option.merge_instances`, that of the
merged bins of all instances, weighted with the `type_option.weight` of
the coverpoints and crosses; otherwise the average of the coverage of
the instances, weighted with their `option.weight`.  A type without
instances has a zero denominator. -/
def typeCov (h : Hooks) (key : String) : SimM (Int × Res) := do
  let some ty := (← get).cov.types.get? key | simError s!"internal error: covergroup '{key}'"
  let tw ← typeWeight h .group key
  let mut xs : Array (Int × Res) := #[]
  if ← mergeInstances key then
    unless ty.insts.isEmpty do
      for k in [0:(itemsOf ty.decl).length] do xs := xs.push (← typeItemCov h ty k)
  else
    for oid in ty.insts do xs := xs.push (← instCov h (← instOf oid))
  return (tw, wavg tw xs)

/-- `$get_coverage` (19.9, 19.11): the overall coverage of the
covergroup types, weighted with their `type_option.weight`; a type with
a zero denominator does not contribute, and the coverage is 100 if no
type does. -/
def overall (h : Hooks) : SimM Float := do
  let st ← get
  let mut xs : Array (Int × Res) := #[]
  for key in st.cov.order do xs := xs.push (← typeCov h key)
  let r := wavg 0 xs
  return r.pct

/-- The covergroup instance of the object `oid` of a covergroup, or of
one of its coverpoints or crosses, and the index of the item. -/
def instAndItem (oid : Nat) : SimM (Inst × Option Nat) := do
  let st ← get
  match st.cov.insts.get? oid with
  | some inst => return (inst, none)
  | none =>
    let some g := st.cov.itemOf.get? oid | simError "internal error: not an object of a covergroup"
    let inst ← instOf g
    let some k := inst.items.findIdx? (·.2.1 == oid) | simError "internal error: item of a covergroup"
    return (inst, some k)

/-- `get_inst_coverage()` of the object `oid` (19.8): the coverage of
the instance, or of its coverpoint or cross.  With
`type_option.merge_instances`, the coverage of an instance is tracked
only with `option.get_inst_coverage`; otherwise the result is that of
`get_coverage()` (19.7, Table 19-1). -/
def getInstCoverage (h : Hooks) (oid : Nat) : SimM Res := do
  let (inst, k?) ← instAndItem oid
  let some ty := (← get).cov.types.get? inst.cls | simError "internal error: covergroup type"
  let tracked := optInt .group false (← h.read inst.optSig) "get_inst_coverage" != 0
  let useType := (← mergeInstances inst.cls) && !tracked
  match k? with
  | none => return (← if useType then typeCov h inst.cls else instCov h inst).2
  | some k => return (← if useType then typeItemCov h ty k else itemCov h inst k).2

/-- `get_coverage()` of the class `cls` of a covergroup, or of one of
its coverpoints or crosses (19.8): the coverage of the type. -/
def getCoverage (h : Hooks) (cls : String) : SimM Res := do
  let st ← get
  if st.cov.types.contains cls then return (← typeCov h cls).2
  -- `key::item`
  for key in st.cov.order do
    let some ty := st.cov.types.get? key | continue
    if cls.startsWith (key ++ "::") then
      let n := (cls.drop (key.length + 2)).toString
      if let some k := (itemsOf ty.decl).findIdx? (·.1 == n) then
        return (← typeItemCov h ty k).2
  simError s!"internal error: covergroup class '{cls}'"

/-- `start()` and `stop()` of the object `oid` (19.8): of a covergroup
instance, or of one of its coverpoints or crosses. -/
def setEnabled (oid : Nat) (on : Bool) : SimM Unit := do
  let (inst, k?) ← instAndItem oid
  match k? with
  | none => setInst { inst with enabled := on }
  | some k =>
    let (_, _, l, idx) := inst.items[k]!
    match l with
    | .cross =>
      setInst { inst with crosses := inst.crosses.modify idx fun x => { x with enabled := on } }
    | _ => setInst { inst with points := inst.points.modify idx fun p => { p with enabled := on } }

/-- `set_inst_name(name)` (19.8): the instance name is `option.name`. -/
def setInstName (h : Hooks) (oid : Nat) (name : String) : SimM Unit := do
  let inst ← instOf oid
  h.write inst.optSig (optSet .group false (← h.read inst.optSig) "name" (.str name))

/-! ### The coverage report -/

/-- A number with two decimals. -/
def fmt2 (f : Float) : String :=
  let n := (f * 100.0 + 0.5).floor.toUInt64.toNat
  let frac := n % 100
  s!"{n / 100}.{if frac < 10 then "0" else ""}{frac}"

/-- The coverage report (`svsim --coverage`): for each covergroup type
with instances its coverage, and for each instance its coverpoints and
crosses with the hit counts of their bins, under the names of 19.5.1,
19.5.2, 19.5.3 and 19.6 (19.11.3).  A user-defined bin of a cross is
listed with the number of its cross products; the automatic bins of a
cross are listed if they were hit, and the first
`option.cross_num_print_missing` of those that are not covered (19.7);
a comment (`option.comment`, `type_option.comment`) is printed with its
covergroup or item. -/
def report (h : Hooks) : SimM String := do
  let st ← get
  let comment (v : Val) (l : CoverLevel) (isType : Bool) (ind : String) : String :=
    match optGet l isType v "comment" with
    | .str "" => ""
    | .str c => s!"{ind}comment: {c}\n"
    | _ => ""
  let mut out := s!"Coverage report: overall coverage {fmt2 (← overall h)}%\n"
  for key in st.cov.order do
    let some ty := st.cov.types.get? key | continue
    if ty.insts.isEmpty then
      out := out ++ s!"covergroup {coverDisplayKey key}: no instances\n"
      continue
    let (_, r) ← typeCov h key
    out := out ++ s!"covergroup {coverDisplayKey key}: coverage {fmt2 r.pct}% ({r.cnt.covered}/{r.cnt.total} bins)\n"
    out := out ++ comment (← h.read (← typeOptSig key)) .group true "  "
    for oid in ty.insts do
      let inst ← instOf oid
      let (_, r) ← instCov h inst
      out := out ++ s!"  instance {← instName h inst}: coverage {fmt2 r.pct}% ({r.cnt.covered}/{r.cnt.total} bins)\n"
      out := out ++ comment (← h.read inst.optSig) .group false "    "
      for k in [0:inst.items.size] do
        let (n, io, l, idx) := inst.items[k]!
        let (_, r) ← itemCov h inst k
        let opt ← h.read (← fieldSig io "option")
        out := out ++ s!"    {l.text} {n}: coverage {fmt2 r.pct}% ({r.cnt.covered}/{r.cnt.total} bins)\n"
        out := out ++ comment opt l false "      "
        match l with
        | .cross =>
          let x := inst.crosses[idx]!
          for b in x.bins do
            out := out ++ s!"      {b.kind.text} {b.name}: {b.count} ({b.size} cross product{if b.size == 1 then "" else "s"})\n"
          let hits := x.autoHits.toList.mergeSort fun a b => a.1 ≤ b.1
          for (t, n) in hits do
            out := out ++ s!"      bins {x.autoName inst.points t}: {n}\n"
          out := out ++ s!"      automatic cross bins: {x.autoHits.size} of {x.autoTotal} hit\n"
          -- the cross products that are not covered (19.7)
          let missing := optInt .cross false opt "cross_num_print_missing"
          if missing > 0 then
            let al := optInt .cross false opt "at_least"
            let mut m := 0
            for t in x.products inst.points do
              if m ≥ missing.toNat then break
              if x.isAuto t && (x.autoHits.getD t.toList 0 : Int) < al then
                out := out ++ s!"      missing {x.autoName inst.points t.toList}\n"
                m := m + 1
        | _ =>
          for b in inst.points[idx]!.bins do
            let what := match b.dflt with
              | some .seq => " (default sequence)"
              | some _ => " (default)"
              | none => ""
            out := out ++ s!"      {b.kind.text} {b.name}{what}: {b.count}\n"
            for (n, c) in b.sub do
              out := out ++ s!"        {b.kind.text} {n}: {c}\n"
  return out

end Cov
end SV.Sim
