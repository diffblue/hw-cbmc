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
import simulation.CoverBuild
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

def warn (p : Pos) (msg : String) : SimM Unit := IO.eprintln s!"{p}: warning: {msg}"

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

/-! ### Construction (19.3) -/

instance : Diag SimM where
  warn p msg := IO.eprintln s!"{p}: warning: {msg}"
  fail := simError
  unsup := unsupported

/-- The evaluation of the expressions of bins (`CoverBuild.lean`): the
items are local variables with a signal each. -/
def Hooks.ops (h : Hooks) : Ops SimM where
  eval := h.eval
  withItems vars f := do
    let mut sigs : Array Nat := #[]
    let mut frame : Std.HashMap String Nat := {}
    for (n, ty) in vars do
      let sig ← h.alloc n ty (defaultVal ty)
      sigs := sigs.push sig
      frame := frame.insert n sig
    let saved := (← get).locals
    modify fun s => { s with locals := frame :: s.locals }
    let r ← f fun vs => do for (sig, v) in sigs.zip vs do h.write sig v
    modify fun s => { s with locals := saved }
    return r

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
    (.str s!"{key}_{ty.insts.size}"))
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
        simError s!"{o.pos}: option.weight is {w}: a weight is not negative (19.7)"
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
        let opt ← h.read os
        points := points.push (← buildPoint h.ops cp io (optInt .point false opt "auto_bin_max")
          (optInt .point false opt "detect_overlap" != 0) distFirst)
    -- the items in the order of the declaration
    let mut ordered : Array (String × Nat × CoverLevel × Nat) := #[]
    for it in cg.items do
      match it with
      | .point cp =>
        if let some x := items.find? (·.1 == cp.name) then ordered := ordered.push x
      | .cross x =>
        let (io, _) ← optOf x.name
        ordered := ordered.push (x.name, io, .cross, crosses.size)
        crosses := crosses.push (← buildCross h.ops points x io)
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
          unsupported s!"{ev.pos}: the block event '{text}' of the covergroup '{cg.name}': its name is not found in this instance of the scope"
        bws := bws.push (k, { oid, isBegin := ev.isBegin })
      | .method c m none =>
        let some ci := st.classes.get? c |
          unsupported s!"{ev.pos}: the block event '{text}' of the covergroup '{cg.name}': the class '{c}' (a specialization of a parameterized class, or a class of the package std)"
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
  | _ => return inst.cls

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
      simError s!"{p.pos}: option.auto_bin_max of coverpoint '{p.name}' was changed from {p.autoMax} to {cur} after the construction of the covergroup: it can only be set in the covergroup or coverpoint definition (19.7)"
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
      simError s!"{b.pos}: illegal_bins '{b.name}' of coverpoint '{p.name}' of the covergroup instance '{← instName h inst}' is hit by {how} {v.text p.dom} at time {(← get).time} (19.5.6)"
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
        simError s!"{x.bins[j]!.pos}: illegal_bins '{x.bins[j]!.name}' of {what} of the covergroup instance '{← instName h inst}' is hit by the cross product {x.autoName pts t.toList} at time {(← get).time} (19.6.3)"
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
      out := out ++ s!"covergroup {key}: no instances\n"
      continue
    let (_, r) ← typeCov h key
    out := out ++ s!"covergroup {key}: coverage {fmt2 r.pct}% ({r.cnt.covered}/{r.cnt.total} bins)\n"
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
