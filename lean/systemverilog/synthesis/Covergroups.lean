/-
  Covergroups (Clause 19 of IEEE 1800-2017) for model checking
  (`McOpts.asserts`, the EBMC bridge): each bin of a covergroup instance
  is a cover goal, `instance.coverpoint.bin`, and each illegal bin an
  assertion that it is not hit (19.5.6, 19.6.3).

  * The instances, their construction and the calls of `sample()` are
    recorded during the synthesis (`CovInst`, `CovAct`), and translated
    at the end (`processCovers`).
  * The bins are those of the simulator (`simulation/CoverBuild.lean`):
    the expressions of bins are lowered, and must be constants.
  * A clocking event is a sample at every tick (every transition of the
    model is a clock tick, as for the assertions) at which its `iff`
    condition holds; a call of `sample()` is a sample when the statement
    is executed.  The samples of one tick are taken one after the other.
  * A bin that needs one hit is covered in a state with a sample that
    hits it.  `option.at_least = n` (19.7) with `n > 1` counts the hits in
    a register.
  * A transition bin (19.5.2) has a register for each position of its
    sequences: is there a partial match that has reached it?  They change
    with the samples of the coverpoint only.
  * An instance that uses a construct that is not supported is reported
    (a warning) and left out.
-/
import synthesis.Assertions
import simulation.CoverBuild

namespace SV.Synth

open SV SV.Rtl

namespace CovJ

open PropJ (PM)
open SV.Sim (Val BV)
open SV.Sim.Cov (VSet TAtom Bin Point)

/-- An error makes the instance unsupported. -/
instance : Sim.Cov.Diag PM where
  warn p msg := do
    let pos0 := (← get).pos
    modify fun s => { s with pos := p }
    swarn msg
    modify fun s => { s with pos := pos0 }
  fail msg := throw msg
  unsup msg := throw msg

/-! ### Constant expressions -/

/-- The value of an aggregate of constants. -/
def valOf : Nat → Agg Nat → PM Val
  | _, .leaf n => do
    let some v ← constOf? n | throw "an expression of its bins, options or arguments is not a constant"
    return .bv { w := ← wOf n, a := v, b := 0 }
  | 0, _ => throw "a constant nested too deeply"
  | k + 1, .arr _ es => return .arr (← es.mapM (valOf k))
  | k + 1, .strct _ fs => return .strct (← fs.mapM (valOf k))

/-- Run `m`; the constructs that are not synthesized are an error. -/
def noErrors (m : SM α) : PM α := do
  let d0 := (← get).diags.size
  let r ← m
  if let some why ← takeErrors d0 then throw why
  return r

/-- The value of a constant expression, with the x and z bits of literals
(for wildcard bins, 19.5.4). -/
def evalC (e : Expr Ann) : PM Val := do
  let hooks : CEval.Hooks := { call := fun _ _ _ => throw "a call" }
  if e.idents.isEmpty then
    if let .ok v := (CEval.evalA hooks e).run' {} then return v
  if let some x ← noErrors (Lower.labelBV synFuel e) then return .bv x
  valOf aggFuel (← noErrors (Lower.cA synFuel e))

/-- A constant in the current local scope. -/
def declConst (n : String) (ty : Ty) (ag : Agg Nat) : SM Unit := declare n (.const ag ty none)

/-- The evaluation of the expressions of bins. -/
def ops : Sim.Cov.Ops PM where
  eval := evalC
  withItems vars f := do
    modify fun s => { s with frames := {} :: s.frames }
    let r ← f fun vs => do
      for ((n, ty), v) in vars.zip vs do
        if let .bv x := v then declConst n ty (.leaf (← cnst x.a (max ty.width 1)))
    modify fun s => { s with frames := s.frames.drop 1 }
    return r

/-- The integer value of an option (19.7), an `int`. -/
def optInt (o : CovOption Ann) : PM Int := do
  match ← evalC o.value with
  | .bv x =>
    if x.b != 0 then throw s!"the value of the option '{o.name}' has x or z bits"
    return x.toIntS o.value.ann.final.signed
  | _ => throw s!"the value of the option '{o.name}'"

/-! ### Contexts -/

/-- Run `m` in the scope `sid` with the local scopes `frames` and the
values `env` of variables, in the procedure of a sample (`inEvent`: of a
clocking event, where the sampled value functions are synthesized). -/
def inCtx (sid : Nat) (frames : List (Std.HashMap String Ent)) (env : Std.HashMap Nat Entry)
    (inEvent : Bool) (m : PM α) : PM α := do
  let s0 ← get
  let fresh ← freshPSt
  modify fun s => { s with cur := sid, frames, p := { fresh with env }, inProc := true,
                           inAssert := inEvent }
  let r ← tryCatch (some <$> noErrors' m) fun e => do
    restore s0
    throw e
  restore s0
  match r with
  | some r => return r
  | none => throw "internal error: covergroup"
where
  restore (s0 : SynSt) : PM Unit :=
    modify fun s => { s with cur := s0.cur, frames := s0.frames, p := s0.p, inProc := s0.inProc,
                             inAssert := s0.inAssert }
  noErrors' (m : PM α) : PM α := do
    let d0 := (← get).diags.size
    let r ← m
    if let some why ← takeErrors d0 then throw why
    return r

/-- The formal arguments `ps` with the values `vals` (`none`: the
default value, in the current scope) in the innermost local scope. -/
def bindFormals (ps : List (TfPort Ann)) (vals : Array (Option (Agg Nat × Bool))) : PM Unit := do
  for (p, i) in ps.zipIdx do
    let ty := p.d.ann.self
    let (ag, signed) ← match vals[i]?.join, p.d.init with
      | some v, _ => pure v
      | none, some d => pure (← Lower.cA synFuel d, d.ann.final.signed)
      | none, none => throw s!"the argument '{p.d.name}' has no value"
    let ag ← match ag with
      | .leaf n => pure (.leaf (← resize n (max ty.width 1) signed))
      | ag => pure ag
    declConst p.d.name ty ag

/-! ### Values and registers -/

def orAll (ns : List Nat) : SM Nat := do
  match ns with
  | [] => zero1
  | n :: ns => ns.foldlM orN n

/-- Is the value of node `v` in the set `s`? -/
def inSet (d : Sim.Cov.Dom) (v : Nat) (s : VSet) : SM Nat := do
  let c (i : Int) : SM Nat := cnst (i % (2 ^ d.width : Int)).toNat d.width
  let lt (a b : Nat) : SM Nat := mk (.cmp (if d.signed then .slt else .ult) a b) 1
  let mut out : List Nat := []
  for (lo, hi) in s.ranges do
    let n ← if lo == hi then do mk (.cmp .eq v (← c lo)) 1
      else do
        let ge ← if lo ≤ d.lo then one1 else do notN (← lt v (← c lo))
        let le ← if hi ≥ d.hi then one1 else do notN (← lt (← c hi) v)
        andN ge le
    out := n :: out
  orAll out.reverse

/-- A register with the initial value 0: its signal and its node. -/
def newReg (w : Nat) : SM (Nat × Nat) := do
  let s ← hiddenSignal s!"$cover{(← get).net.sigs.size}" w
  modify fun st => { st with inits := st.inits.insert s (0, mask w) }
  return (s, ← mk (.sig s) w)

/-- The next value `d` of the register with the signal `s`. -/
def setReg (s d : Nat) : SM Unit := do
  let w ← wOf d
  let clk ← match (← get).propClock with
    | some c => pure c
    | none => zero1
  modify fun st => { st with
    pdrvs := st.pdrvs.push { sig := s, lo := 0, width := w, kind := .reg clk true d [],
                             src := st.srcCount, what := "covergroup" },
    srcCount := st.srcCount + 1 }

/-! ### Transitions (19.5.2)

A partial match of a sequence is a position in it and its age, the
number of samples since its first one.  The age tells whether a match of
an ignored or illegal transition has started since: such a match is not
a hit (19.5.5, 19.5.6).  It is only needed up to the length of the
longest of these transitions. -/

abbrev Pos2 := Nat × Nat

/-- The sequence `seq` of a transition bin: the partial matches between
two samples, with a register each and their current value. -/
structure Track where
  seq  : Array TAtom
  regs : Array (Pos2 × Nat)
  cur  : Std.HashMap Pos2 Nat

/-- The partial match after the element at `p` was passed without a
sample. -/
def skipTo (ft : Nat) (x : Pos2) : Pos2 := (x.1 + 1, if x.1 < ft then 0 else x.2)

/-- The age of the partial match `x` after another sample. -/
def older (ft cap : Nat) (x : Pos2) : Nat := if x.1 < ft then 0 else min (x.2 + 1) cap

/-- The partial matches of `seq` that can exist between two samples. -/
def reachable (seq : Array TAtom) (cap : Nat) : Array Pos2 := Id.run do
  let ft := Sim.Cov.firstTake seq
  let mut seen : Std.HashSet Pos2 := {}
  let mut out : Array Pos2 := #[]
  -- `true`: can exist between two samples
  let mut todo : List (Pos2 × Bool) := [((0, 0), false)]
  for _ in [0:2 * (seq.size + 1) * (cap + 1) * 3 + 2] do
    match todo with
    | [] => break
    | (x, between) :: rest =>
      todo := rest
      if between && !out.contains x then out := out.push x
      if seen.contains x then continue
      seen := seen.insert x
      match seq[x.1]? with
      | some (.take _) =>
        if x.1 + 1 < seq.size then todo := ((x.1 + 1, older ft cap x), true) :: todo
      | some (.skip _) =>
        todo := ((x.1, older ft cap x), true) :: (skipTo ft x, false) :: todo
      | none => pure ()
  return out

def newTrack (cap : Nat) (seq : Array TAtom) : SM Track := do
  let mut regs := #[]
  let mut cur : Std.HashMap Pos2 Nat := {}
  for x in reachable seq cap do
    let (s, n) ← newReg 1
    regs := regs.push (x, s)
    cur := cur.insert x n
  return { seq, regs, cur }

/-- One sample with the value `v`, under the condition `g`; `ends` are
the lengths of the ignored and illegal transitions with the conditions
that they are complete with this sample.  Returns the new state and the
condition that the sequence is complete with this sample. -/
def Track.step (t : Track) (d : Sim.Cov.Dom) (cap : Nat) (v g : Nat) (ends : Array (Nat × Nat)) :
    SM (Track × Nat) := do
  let ft := Sim.Cov.firstTake t.seq
  let add (m : Std.HashMap Pos2 Nat) (x : Pos2) (n : Nat) : SM (Std.HashMap Pos2 Nat) := do
    match m.get? x with
    | some k => return m.insert x (← orN k n)
    | none => return m.insert x n
  -- the partial matches before the sample, and a new one
  let mut st ← add t.cur (0, 0) (← one1)
  let mut next : Std.HashMap Pos2 Nat := {}
  let mut done ← zero1
  for p in [0:t.seq.size] do
    let atom := t.seq[p]!
    let has ← inSet d v atom.set
    for a in [0:cap + 1] do
      let some n := st.get? (p, a) | continue
      -- an element that passes samples may pass none
      if atom.isSkip then st ← add st (skipTo ft (p, a)) n
      let mut live := n
      for (len, e) in ends do
        if len ≤ a + 1 then live ← andN live (← notN e)
      let age := older ft cap (p, a)
      if atom.isSkip then next ← add next (p, age) (← andN live (← notN has))
      else if p + 1 == t.seq.size then done ← orN done (← andN live has)
      else next ← add next (p + 1, age) (← andN live has)
  let mut cur : Std.HashMap Pos2 Nat := {}
  for (x, _) in t.regs do
    cur := cur.insert x (← muxN g (← match next.get? x with
      | some n => pure n
      | none => zero1) ((t.cur.get? x).getD (← zero1)))
  return ({ t with cur }, done)

/-! ### Goals -/

/-- A bin that is a cover goal (`illegal = false`) or an assertion: its
name relative to the instance, its description, and the conditions of
its hits, by sample. -/
structure Goal where
  name    : String
  desc    : String
  pos     : Pos
  illegal : Bool
  atLeast : Int := 1
  hits    : Array Nat := #[]

/-- The condition that the goal is covered in the current state. -/
def covered (g : Goal) : SM Nat := do
  if g.illegal || g.atLeast == 1 then return ← orAll g.hits.toList
  if g.atLeast ≤ 0 then return ← one1
  let n := g.atLeast.toNat
  let w := Nat.log2 (n + g.hits.size) + 1
  let (s, r) ← newReg w
  let mut sum := r
  for h in g.hits do sum ← mk (.bin .add sum (← resize h w false)) w
  let top ← cnst n w
  let ok ← notN (← mk (.cmp .ult sum top) 1)
  setReg s (← muxN ok top sum)
  return ok

/-! ### Descriptions -/

def ppX (e : Expr Ann) : SM PP := ppE (fun e => Lower.constIntOf synFuel e) synFuel e

/-- A set of values of bins; long ones are cut. -/
def setText (s : VSet) : String :=
  let rs := s.ranges.toList
  let xs := (rs.take 16).map fun (l, h) => if l == h then toString l else s!"[{l}:{h}]"
  "{" ++ ", ".intercalate (xs ++ if rs.length > 16 then ["..."] else []) ++ "}"

def itemsText (items : List (Expr Ann)) : SM String :=
  return ", ".intercalate (← items.mapM fun e => do return (← ppX e).s)

/-- The transitions of a bins declaration, in source form. -/
def transText (sets : List (List (TransItem Ann))) : SM String := do
  let ts ← sets.mapM fun set => do
    let xs ← set.mapM fun ti => do
      let s ← itemsText ti.items
      match ti.rep with
      | none => pure s
      | some (k, lo, hi) =>
        let op := match k with
          | .consecutive => "*" | .goto => "->" | .nonconsecutive => "="
        let up ← match hi with
          | some h => do pure (":" ++ (← ppX h).s)
          | none => pure ""
        pure s!"{s} [{op}{(← ppX lo).s}{up}]"
    return "(" ++ " => ".intercalate xs ++ ")"
  return ", ".intercalate ts

/-- A bins selection of a cross (19.6.1), in source form. -/
def selText : SelectExpr Ann → SM String
  | .binsof _ cp bin isect => do
    let b := match bin with | some b => "." ++ b | none => ""
    let i ← match isect with
      | some r => do pure (" intersect {" ++ (← itemsText r) ++ "}")
      | none => pure ""
    return s!"binsof({cp}{b}){i}"
  | .not s => return "!(" ++ (← selText s) ++ ")"
  | .and l r => return "(" ++ (← selText l) ++ " && " ++ (← selText r) ++ ")"
  | .or l r => return "(" ++ (← selText l) ++ " || " ++ (← selText r) ++ ")"
  | .withE _ s e _ => return (← selText s) ++ " with (" ++ (← ppX e).s ++ ")"
  | .name _ n => return n
  | .setExpr _ e _ => return (← ppX e).s

def guardText (g : Option (Expr Ann)) : SM String := do
  match g with
  | some e => return " iff (" ++ (← ppX e).s ++ ")"
  | none => return ""

/-- The description of a goal for `text`. -/
def goalText (illegal : Bool) (atLeast : Int) (text : String) : String :=
  if illegal then "always not (" ++ text ++ ")"
  else "cover " ++ text ++ (if atLeast > 1 then s!" (at least {atLeast} times)" else "")

/-- The description of the bin `b` of the coverpoint `cp`. -/
def binText (cp : Coverpoint Ann) (b : Bin) (all : VSet) : SM String := do
  let e ← ppX cp.e
  let e := paren (Prec.relation > e.prec) e.s
  let decl := cp.items.findSome? fun
    | .bins x => if x.name == b.base then some x else none
    | _ => none
  let t ← match b.dflt with
    | some .one | some .each => pure s!"!({e} inside {setText all})"
    | _ =>
      if !b.isTrans then pure s!"{e} inside {setText b.set}"
      else match decl with
        | some { array := none, rhs := .trans sets, .. } => do pure s!"{e} {← transText sets}"
        | _ =>
          -- `b[t]`, a bin for the transition `t`
          let t := ((b.name.drop (b.base.length + 1)).dropEnd 1).toString
          pure s!"{e} ({t})"
  return t ++ (← guardText b.guard) ++ (← guardText cp.iff)

/-! ### Instances -/

/-- The options that a covergroup, coverpoint or cross declares. -/
def option? (os : List (CovOption Ann)) (isType : Bool) (n : String) : PM (Option Int) := do
  match os.find? fun o => o.isType == isType && o.name == n with
  | some o => return some (← optInt o)
  | none => return none

/-- The declaration of the covergroup of the instance `i`: in the scopes
around it, or the only one. -/
def declOf (i : CovInst) : PM CovDecl := do
  let s ← get
  let ds := s.coverDecls.filter (·.key == i.key)
  let mut sid := some i.sid
  for _ in [0:s.scopes.size + 1] do
    let some k := sid | break
    if let some d := ds.find? (·.sid == k) then return d
    sid := s.scopes[k]?.bind (·.parent)
  if let #[d] := ds then return d
  throw "the declaration of its covergroup is not found"

/-- A sample of an instance: its condition, the arguments of `sample`,
the values of the variables, and whether it is one of the clocking
event. -/
structure Sample where
  guard   : Nat
  args    : Array (Option (Agg Nat)) := #[]
  env     : Std.HashMap Nat Entry := {}
  isEvent : Bool := false

/-- The condition of a clocking event at a clock tick (19.3): one of its
`iff` conditions holds. -/
def eventGuard (evs : List (EventExpr Ann)) : PM Nat := do
  let mut out : List Nat := []
  for ev in evs do
    if ev.edge.isNone then
      throw "its clocking event is not an edge of a clock (19.3)"
    out := (← match ev.iff with
      | some c => do truth (← Lower.cE synFuel c)
      | none => one1) :: out
  orAll out.reverse

/-- The goals of the instance `i` with the actions `acts`. -/
def instGoals (i : CovInst) (acts : Array CovAct) : PM (Array Goal) := do
  for a in acts do
    if let .bad why := a then throw why
  let news := acts.filterMap fun
    | .new args sid frames => some (args, sid, frames)
    | _ => none
  let #[(args, nsid, nframes)] := news |
    throw (if news.isEmpty then "it is not constructed in the synthesized part of the design"
      else "it is constructed more than once")
  let d ← declOf i
  let cg := d.cg
  let ports := cg.ports.getD []
  -- the arguments of `new` (19.3): the input arguments are evaluated
  -- now, the ref arguments denote variables, read at each sample
  let actual (k : Nat) : Option (Expr Ann) :=
    match args[k]? with
    | some e => if e matches .empty _ then none else some e
    | none => none
  let mut inputs : Array (Option (Agg Nat × Bool)) := #[]
  for (p, k) in ports.zipIdx do
    let v ← match actual k with
      | none => pure none
      | some e => inCtx nsid nframes {} false do
        if p.dir == .ref then
          for x in lvalueOperands e do discard (evalC x)
          pure none
        else
          let ag ← Lower.cA synFuel e
          discard (valOf aggFuel ag)
          pure (some (ag, e.ann.final.signed))
    inputs := inputs.push v
  let formals (env : Std.HashMap Nat Entry) (isEvent : Bool) :
      PM (Array (Option (Agg Nat × Bool))) := do
    let mut out := inputs
    for (p, k) in ports.zipIdx do
      if p.dir == .ref then
        if let some e := actual k then
          out := out.set! k (some (← inCtx nsid nframes env isEvent (Lower.cA synFuel e), false))
    return out
  -- the options (19.7): those of the covergroup are the default
  let gos := cg.items.filterMap fun | .option o => some o | _ => none
  let init ← formals {} false
  let inDecl (env : Std.HashMap Nat Entry) (isEvent : Bool)
      (vals : Array (Option (Agg Nat × Bool))) (sps : List (TfPort Ann))
      (svals : Array (Option (Agg Nat × Bool))) {β : Type} (m : PM β) : PM β :=
    inCtx d.sid [{}] env isEvent do
      -- the names of the arguments are shown in the instance
      let blocks := (← get).blocks
      modify fun s => { s with blocks := [((i.name.splitOn ".").getLast?).getD i.name] }
      bindFormals ports vals
      bindFormals sps svals
      let r ← tryCatch (some <$> m) fun e => do
        modify fun s => { s with blocks }
        throw e
      modify fun s => { s with blocks }
      match r with
      | some r => return r
      | none => throw "internal error: covergroup"
  let sports := match cg.event with
    | .sample ps => ps
    | _ => []
  -- the bins
  let atGroup ← inDecl {} false init [] #[] (option? gos false "at_least")
  let autoGroup ← inDecl {} false init [] #[] (option? gos false "auto_bin_max")
  let distFirst ← inDecl {} false init [] #[] (option? gos true "distribute_first")
  let strobe ← inDecl {} false init [] #[] (option? gos true "strobe")
  let isClocked := cg.event matches .clocking _
  if isClocked && strobe.getD 0 != 0 then
    throw "type_option.strobe (19.7.1)"
  let mut cps : Array (Coverpoint Ann) := #[]
  let mut pts : Array Point := #[]
  -- the goals; `binGoal[j][k]` is the goal of the bin `k` of coverpoint `j`
  let mut goals : Array Goal := #[]
  let mut binGoal : Array (Array (Option Nat)) := #[]
  let mut crosses : Array (SV.Cross Ann × Sim.Cov.Cross × Array (Nat × Array (Array Nat))) := #[]
  -- the formal arguments of `sample`, only for the descriptions
  let mut dummies : Array (Option (Agg Nat × Bool)) := #[]
  for p in sports do
    match ← allocVar aggFuel p.d.name p.d.ann.self false with
    | some ag => dummies := dummies.push (some (← ag.mapM aggFuel readLeaf, false))
    | none => throw s!"the argument '{p.d.name}' of the sample function: {typeWhy p.d.ann.self}"
  for it in cg.items do
    match it with
    | .option _ => pure ()
    | .point cp =>
      let os := cp.items.filterMap fun | .option o => some o | _ => none
      let (pt, atl) ← inDecl {} false init [] #[] do
        let atl := ((← option? os false "at_least") <|> atGroup).getD 1
        let auto := ((← option? os false "auto_bin_max") <|> autoGroup).getD 64
        pure (← Sim.Cov.buildPoint ops cp 0 auto false (distFirst.getD 0 != 0), atl)
      let mut idx : Array (Option Nat) := #[]
      for b in pt.bins do
        if b.kind == .illegal && b.dflt == some .seq then
          swarn s!"the illegal bins '{i.name}.{cp.name}.{b.name}' of a default sequence are not supported: ignored"
          idx := idx.push none
        else if b.counts || b.kind == .illegal then
          let illegal := b.kind == .illegal
          let text ← inDecl {} true init sports dummies (binText cp b pt.all)
          idx := idx.push (some goals.size)
          goals := goals.push { name := s!"{cp.name}.{b.name}", desc := goalText illegal atl text,
                                pos := b.pos, illegal, atLeast := atl }
        else idx := idx.push none
      cps := cps.push cp
      pts := pts.push pt
      binGoal := binGoal.push idx
    | .cross x =>
      let os := x.body.filterMap fun | .option o => some o | _ => none
      let (cr, atl) ← inDecl {} false init [] #[] do
        let atl := ((← option? os false "at_least") <|> atGroup).getD 1
        pure (← Sim.Cov.buildCross ops pts x 0, atl)
      if cr.autoTotal > Sim.Cov.maxBins then
        throw s!"cross '{x.name}' has more than {Sim.Cov.maxBins} bins"
      let what := s!"cross {", ".intercalate (x.items.map (·.2))}"
      let g ← inDecl {} true init sports dummies (guardText x.iff)
      -- each goal with its cross products
      let mut gs : Array (Nat × Array (Array Nat)) := #[]
      let prods := cr.products pts
      let decls := x.body.filterMap fun | .bins b => some b | _ => none
      for (b, bd) in cr.bins.toList.zip decls do
        if b.kind == .ignore || (b.kind == .bins && b.size == 0) then continue
        let illegal := b.kind == .illegal
        let text ← inDecl {} true init sports dummies do
          return s!"{what} {← selText bd.sel}{← guardText bd.iff}{g}"
        gs := gs.push (goals.size, prods.filter fun t =>
          b.sel.eval t && (illegal || !cr.excluded t))
        goals := goals.push { name := s!"{x.name}.{b.name}", desc := goalText illegal atl text,
                              pos := b.pos, illegal, atLeast := atl }
      for t in prods do
        if cr.isAuto t then
          let n := cr.autoName pts t.toList
          gs := gs.push (goals.size, #[t])
          goals := goals.push { name := s!"{x.name}.{n}", desc := goalText false atl s!"{what} {n}{g}",
                                pos := x.pos, illegal := false, atLeast := atl }
      crosses := crosses.push (x, cr, gs)
  -- the samples
  let mut samples : Array Sample := #[]
  match cg.event with
  | .clocking (.event evs) =>
    let g ← inDecl {} true init [] #[] (eventGuard evs)
    samples := samples.push { guard := g, isEvent := true }
  | .clocking _ => throw "its clocking event is not an edge of a clock (19.3)"
  | .block _ => throw "its coverage event is a block event expression (19.3)"
  | .none | .sample _ => pure ()
  for a in acts do
    if let .sample guard args env := a then samples := samples.push { guard, args, env }
  if samples.isEmpty then
    swarn s!"the covergroup instance '{(← get).topName}.{i.name}' is never sampled: its bins cannot be covered"
  -- the state of the transitions
  let caps := pts.map fun pt => pt.bins.foldl (init := 1) fun m b =>
    if b.kind == .bins then m else b.seqs.foldl (fun m s => max m s.size) m
  let mut tracks : Array (Array (Array Track)) := #[]
  for (pt, cap) in pts.zip caps do
    tracks := tracks.push (← pt.bins.mapM fun b => b.seqs.mapM fun q => newTrack (cap - 1) q)
  for s in samples do
    let vals ← formals s.env s.isEvent
    let svals := s.args.zipIdx.map fun (v, k) =>
      v.map (·, ((sports[k]?).map (·.d.ann.self.signed)).getD false)
    -- the coverpoints: their conditions and values, and the conditions
    -- of the guards of the bins
    let cond (g : Option (Expr Ann)) : PM Nat := do
      match g with
      | some e => truth (← Lower.cE synFuel e)
      | none => one1
    let (conds, xguards) ← inDecl s.env s.isEvent vals sports svals do
      let cs ← cps.zip pts |>.mapM fun (cp, pt) => do
        let g ← andN s.guard (← cond cp.iff)
        let v ← resize (← Lower.cE synFuel cp.e) pt.dom.width cp.e.ann.final.signed
        pure (g, v, ← pt.bins.mapM fun b => cond b.guard)
      let xs ← crosses.mapM fun (_, cr, _) => do
        pure (← andN s.guard (← cond cr.guard), ← cr.bins.mapM fun b => cond b.guard)
      pure (cs, xs)
    -- the hits of the bins of the coverpoints
    let mut hits : Array (Array Nat) := #[]
    for j in [0:pts.size] do
      let pt := pts[j]!
      let (g, v, bgs) := conds[j]!
      let cap := caps[j]! - 1
      let nb := pt.bins.size
      let mut matched : Array Nat := Array.replicate nb (← zero1)
      -- the ignored and illegal transitions first
      let mut ends : Array (Nat × Nat) := #[]
      for pass in [true, false] do
        for k in [0:nb] do
          let b := pt.bins[k]!
          if !b.isTrans || (b.kind != .bins) != pass then continue
          let mut done : List Nat := []
          for q in [0:b.seqs.size] do
            let some t := (tracks[j]!)[k]!.toList[q]? | continue
            let (t', dn) ← t.step pt.dom cap v g (if pass then #[] else ends)
            tracks := tracks.modify j (·.modify k (·.modify q fun _ => t'))
            if pass then ends := ends.push (t.seq.size, dn)
            done := dn :: done
          matched := matched.set! k (← orAll done.reverse)
      for k in [0:nb] do
        let b := pt.bins[k]!
        if b.isTrans then continue
        if b.kind == .ignore then continue
        let m ← match b.dflt with
          | some .one | some .each => do notN (← inSet pt.dom v pt.all)
          | some .seq => zero1
          | _ => inSet pt.dom v b.set
        matched := matched.set! k m
      let mut hs : Array Nat := #[]
      for k in [0:nb] do
        let h ← andN g (← andN matched[k]! bgs[k]!)
        hs := hs.push h
        if let some n := (binGoal[j]!)[k]! then
          goals := goals.modify n fun x => { x with hits := x.hits.push h }
      hits := hits.push hs
    -- the crosses (19.6)
    for c in [0:crosses.size] do
      let (_, cr, gs) := crosses[c]!
      let (g, bgs) := xguards[c]!
      -- the guards of the user-defined bins, in the order of the goals
      let users := (Array.range cr.bins.size).filter fun k =>
        let b := cr.bins[k]!
        !(b.kind == .ignore || (b.kind == .bins && b.size == 0))
      for q in [0:gs.size] do
        let (n, prods) := gs[q]!
        let mut hs : List Nat := []
        for t in prods do
          let mut h := g
          for k in [0:t.size] do h ← andN h (hits[cr.items[k]!]!)[t[k]!]!
          hs := h :: hs
        let bg ← match users[q]? with
          | some k => pure bgs[k]!
          | none => one1
        let h ← andN (← orAll hs.reverse) bg
        goals := goals.modify n fun x => { x with hits := x.hits.push h }
  for ps in tracks do
    for bs in ps do
      for t in bs do
        for (x, r) in t.regs do setReg r ((t.cur.get? x).getD (← zero1))
  return goals

end CovJ

/-- The properties of the covergroup instances (`SynSt.propOuts`); the
instances that are not supported are reported. -/
def processCovers : SM Unit := do
  let insts := (← get).coverInsts
  let mut acts : Array (Array CovAct) := Array.replicate insts.size #[]
  for (id, a) in (← get).coverActs do acts := acts.modify id (·.push a)
  let saved := ((← get).inst, (← get).pos)
  for d in (← get).coverDecls do
    unless insts.any (·.key == d.key) do
      modify fun s => { s with inst := (s.scopes[d.sid]?.map (·.path)).getD "", pos := d.cg.pos }
      swarn s!"the covergroup '{d.cg.name}' has no instance that is synthesized: it has no cover goals (19.3)"
  let top := (← get).topName
  for (i, as) in insts.zip acts do
    modify fun s => { s with inst := i.inst, pos := i.pos }
    match ← (CovJ.instGoals i as).run with
    | .error why =>
      modify fun s => { s with inst := i.inst, pos := i.pos }
      swarn s!"the covergroup instance '{top}.{i.name}' is not supported ({why}): ignored"
    | .ok goals =>
      for g in goals do
        let c ← CovJ.covered g
        let c ← if g.illegal then notN c else pure c
        let out : PropOut := { name := s!"{i.name}.{g.name}",
                               kind := if g.illegal then "assert" else "cover", initial := false,
                               desc := g.desc, json := ← PropJ.leafNode c, pos := g.pos }
        modify fun s => { s with propOuts := s.propOuts.push out }
  modify fun s => { s with inst := saved.1, pos := saved.2 }

end SV.Synth
