/-
  Synthesis of the design hierarchy: declarations, ports and instances
  (flattened), continuous assignments, procedures, and the final netlist
  (`synthesize`).
-/
import synthesis.Lower
import synthesis.Assertions

namespace SV.Synth

open SV SV.Rtl SV.Sim

/-- Run `m` in a fresh procedure state (`proc`: a procedure, else a
static expression; `drivers`: the final state gives the drivers of the
variables, see `SynSt.procCtx`); returns the final state. -/
def inContext (proc : Bool) (m : SM α) (drivers := proc) : SM (α × PSt) := do
  -- the fields that are restored (keeping the whole state would share it)
  let (p0, inProc0, frames0, budget0, retVar0, procCtx0, slotErrs0) :=
    ((← get).p, (← get).inProc, (← get).frames, (← get).iterBudget, (← get).retVar,
     (← get).procCtx, (← get).slotErrs)
  let fresh ← freshPSt
  modify fun s => { s with p := fresh, inProc := proc, frames := [], iterBudget := maxIterations,
                           retVar := none, procCtx := drivers, slotErrs := {} }
  let r ← m
  let st := (← get).p
  modify fun s => { s with p := p0, inProc := inProc0, frames := frames0,
                           iterBudget := budget0, retVar := retVar0, procCtx := procCtx0,
                           slotErrs := slotErrs0 }
  return (r, st)

/-- Run `m` in scope `sid`. -/
def withScope (sid : Nat) (m : SM α) : SM α := do
  let old := (← get).cur
  modify fun s => { s with cur := sid }
  let r ← m
  modify fun s => { s with cur := old }
  return r

def newSrc : SM Nat := do
  modifyGet fun s => (s.srcCount, { s with srcCount := s.srcCount + 1 })

/-- A static expression: no assignments to variables of the design. -/
def staticA (e : Expr Ann) : SM (Agg Nat) := do
  let (v, st) ← inContext false (Lower.cA synFuel e)
  for (var, _) in st.touched.toList do
    let vi ← varInfo var
    -- (the static variables of subroutines are reported by `writeLeaf`)
    if vi.sig.isSome && vi.slot.isNone then
      serr "a function called in a continuous assignment or port connection assigns a variable of the design"
  return v

def staticE (e : Expr Ann) : SM Nat := do
  match ← staticA e with
  | .leaf n => return n
  | _ => serr "an unpacked value where an integral one is expected"; zero 1

/-- A combinational driver of target `t` with the value `n` of the whole
lvalue. -/
def addComb (t : LT) (n : Nat) (src : Nat) : SM Unit := do
  let vi ← varInfo t.var
  let some sid := vi.sig | serr s!"'{vi.name}' cannot be driven"; return
  if t.cond.isSome then
    serr "a continuous assignment to an element selected by a variable index is not synthesized"
    return
  match t.off with
  | .c lo =>
    if t.w == 0 || lo + t.w > vi.width then return
    let part ← extractPad n t.voff t.w
    let what := (← get).what
    let pd : PDrv := { sig := sid, lo, width := t.w, kind := .comb part, src, what }
    modify fun s => { s with pdrvs := s.pdrvs.push pd }
  | .d .. => serr "a continuous assignment to a variable select is not synthesized"

/-- Drive the lvalue `lhs` with the value `v` of type `vty`
(continuous assignment, port connection). -/
def driveLhs (lhs : Expr Ann) (v : Agg Nat) (vty : Ty) : SM Unit := do
  let src ← newSrc
  let ((), _) ← inContext false do
    if lhs.ann.self.isIntegral then
      let .leaf n := v | serr "an unpacked value assigned to an integral net"; return
      let n ← resize n (max lhs.ann.self.width 1) vty.signed
      for t in ← Lower.lvBits synFuel lhs do addComb t n src
    else
      for (c, ag) in ← Lower.lvBase synFuel lhs do
        if c.isSome then serr "a continuous assignment to an element selected by a variable index is not synthesized"
        let r ← Agg.zipM aggFuel (fun var x => do
            let vi ← varInfo var
            addComb { var, off := .c 0, w := vi.width, cond := none, voff := 0 }
              (← resize x vi.width false) src
            pure 0) ag v
        if r.isNone then serr "assignment of unpacked values of different shapes"
  pure ()

/-- Drive variable `ag` (a port) with the value `v`. -/
def driveAgg (ag : Agg Nat) (v : Agg Nat) (signed : Bool) : SM Unit := do
  let src ← newSrc
  let r ← Agg.zipM aggFuel (fun var x => do
      let vi ← varInfo var
      addComb { var, off := .c 0, w := vi.width, cond := none, voff := 0 }
        (← resize x vi.width signed) src
      pure 0) ag v
  if r.isNone then serr "a port connected to a value of another shape"

/-- The value of variable `ag` (the signals). -/
def aggValue (ag : Agg Nat) : SM (Agg Nat) := ag.mapM aggFuel fun v => do
  let vi ← varInfo v
  match vi.sig with
  | some s => mk (.sig s) vi.width
  | none => zero vi.width

/-! ## Procedures -/

/-- Does a statement contain timing controls (an `initial` procedure of a
testbench)? -/
def hasTiming (fuel : Nat) (s : Stmt Ann) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
  match s with
  | .timed .. | .wait .. | .waitFork => true
  | .blocking _ _ (some _) _ | .nonblocking _ (some _) _ => true
  | .ifStmt _ _ t e => hasTiming fuel t || (e.map (hasTiming fuel)).getD false
  | .caseStmt _ _ _ _ items => items.any fun | .mk _ b => hasTiming fuel b
  | .block _ par _ body => par.isSome || body.any (hasTiming fuel)
  | .forLoop _ _ _ b | .whileLoop _ b | .doWhile b _ | .repeatLoop _ b | .forever b
  | .foreach _ _ b => hasTiming fuel b
  | _ => false

/-- The kinds of procedures. -/
inductive PKind where
  | comb
  | latch
  /-- edge-triggered: the clock, its edge, and the asynchronous controls
  with the state of the branch of each (in priority order) -/
  | ff (clk : Nat) (pos : Bool) (resets : List (Nat × Bool × PSt))

/-- The node that is 1 while an asynchronous control is active. -/
def activeOf (c : Nat) (high : Bool) : SM Nat := if high then pure c else notN c

/-- Turn the final state of a procedure into drivers. -/
def finishProc (k : PKind) (st : PSt) : SM Unit := do
  let src ← newSrc
  let what := (← get).what
  let vars := (st.touched.toList.map (·.1)).toArray.qsort (· < ·)
  for v in vars do
    let vi ← varInfo v
    let some sid := vi.sig | continue
    let tm := st.touched.getD v 0
    if tm == 0 then continue
    let kd := st.kinds.getD v 0
    if kd == 3 then
      serr s!"'{vi.name}' is written with both blocking and nonblocking assignments in one procedure"
    let e? := if kd &&& 2 != 0 then st.nba.get? v else st.env.get? v
    let some e := e? | continue
    -- a temporary: written with blocking assignments only, on all paths
    -- before any read
    let dfnAll := match ← constOf? e.dfn with
      | some m => m &&& tm == tm
      | none => false
    let temp := kd == 1 && dfnAll && !st.oldReads.contains v
    for (lo, w) in runs tm vi.width do
      let d ← mk (.extract e.val lo) w
      let df ← mk (.extract e.dfn lo) w
      let kind? : Option Rtl.DriverKind ← match k with
        | .comb | .latch =>
          if (← constOf? df) == some (Rtl.mask w) then
            if k matches .latch then
              swarn s!"'{vi.name}' is assigned on all paths of an always_latch procedure: combinational logic"
            pure (some (.comb d))
          else
            if k matches .comb then
              swarn s!"latch inferred for '{vi.name}' (not assigned on all paths of a combinational procedure)"
            let en ← enableOf df
            -- the value while the latch is open
            let d' ← match ← opOf? d with
              | some (.mux c x _) => if c == en then pure x else pure d
              | _ => pure d
            pure (some (.latch en d'))
        | .ff clk pos resets =>
          -- the asynchronous controls (1364.1 5.2.2): the reset value where
          -- the branch assigns the bits, else the value is held
          let mut arst : Array AsyncCtl := #[]
          let mut holds : Array Nat := #[]
          let mut assignedAny := false
          let mut bad := false
          for (c, high, sk) in resets do
            let ek := if kd &&& 2 != 0 then sk.nba.get? v else sk.env.get? v
            let hold ← mk (.extract (← mk (.sig sid) vi.width) lo) w
            match ek with
            | some ek =>
              let dk ← mk (.extract ek.dfn lo) w
              match ← constOf? dk with
              | some m =>
                if m == Rtl.mask w then
                  arst := arst.push { cond := c, high, val := ← mk (.extract ek.val lo) w }
                  assignedAny := true
                else if m == 0 then
                  arst := arst.push { cond := c, high, val := hold }
                  holds := holds.push (← activeOf c high)
                else bad := true
              | none => bad := true
            | none =>
              arst := arst.push { cond := c, high, val := hold }
              holds := holds.push (← activeOf c high)
          if bad then
            serr s!"'{vi.name}' is assigned on some paths of an asynchronous reset branch only: not synthesized as an asynchronous reset"
          if bad then pure none
          else if assignedAny then pure (some (.reg clk pos d arst.toList))
          else
            -- no asynchronous value: the clock is disabled while a control
            -- is active
            let hold ← mk (.extract (← mk (.sig sid) vi.width) lo) w
            let mut d' := d
            for a in holds.reverse do d' ← muxN a hold d'
            pure (some (.reg clk pos d' []))
      if let some kind := kind? then
        let pd : PDrv := { sig := sid, lo, width := w, kind, src, temp, what }
        modify fun s => { s with pdrvs := s.pdrvs.push pd }

/-- Remove blocks around a single statement. -/
def unwrap (fuel : Nat) (s : Stmt Ann) : Stmt Ann :=
  match fuel with
  | 0 => s
  | fuel + 1 =>
  match s with
  | .block _ none [] [x] => unwrap fuel x
  | s => s

/-- The 1-bit node of an event expression: its least significant bit. -/
def eventNode (e : Expr Ann) : SM Nat := do
  let n ← staticE e
  if (← wOf n) == 1 then return n
  mk (.extract n 0) 1

/-- Run `m` with the enabling condition `g` of the assertions. -/
def withPropGuard (g : Option Nat) (m : SM α) : SM α := do
  let old := (← get).propGuard
  modify fun s => { s with propGuard := g }
  let r ← m
  modify fun s => { s with propGuard := old }
  return r

/-- An edge-triggered procedure with the events `evs` (9.4.2), with the
asynchronous controls recognized as in 1364.1 5.2.2: the body is an `if`
whose condition is an event signal (active high for `posedge`, low for
`negedge`), whose `else` branch is the synchronous part (or further
asynchronous controls); the event that is not tested is the clock. -/
def synthFF (evs : List (EventExpr Ann)) (body : Stmt Ann) : SM Unit := do
  for ev in evs do
    if ev.iff.isSome then serr "event expressions with iff are not synthesized"; return
    if !(ev.edge matches some .posedge || ev.edge matches some .negedge) then
      serr "an edge-triggered procedure with an event without posedge or negedge is not synthesized"
      return
  let mut evn : List (Nat × Bool) := []
  for ev in evs do evn := evn ++ [(← eventNode ev.e, ev.edge matches some .posedge)]
  let mut rest := evn
  let mut resets : List (Nat × Bool × Stmt Ann) := []
  let mut cur := body
  let mut ok := true
  for _ in [0:evn.length] do
    if rest.length ≤ 1 then break
    match unwrap 64 cur with
    | .ifStmt _ c t e =>
      let cn ← truth (← staticE c)
      let ncn ← notN cn
      let found := rest.find? fun (n, _) => n == cn || n == ncn
      match found with
      | some (n, pos) =>
        let high := n == cn
        if high != pos then
          serr s!"the asynchronous control tested in the if does not match the edge of its event (1364.1 5.2.2)"
          ok := false
          break
        resets := resets ++ [(n, high, t)]
        rest := rest.filter (·.1 != n)
        cur := e.getD .null
      | none =>
        serr "the condition of the if is not one of the asynchronous control signals of the event list (1364.1 5.2.2)"
        ok := false
        break
    | _ =>
      serr "an edge-triggered procedure with several events whose body is not an if on the asynchronous controls is not synthesized (1364.1 5.2.2)"
      ok := false
      break
  if !ok then return
  let some (clk, pos) := rest.head? | serr "no clock in the event list"; return
  -- the enabling conditions of the assertions in the branches
  let asserts := (← get).mc.asserts
  let mut inactive ← if asserts then one1 else pure 0
  let mut guards : List (Option Nat) := []
  for (n, high, _) in resets do
    if asserts then
      let act ← activeOf n high
      guards := guards ++ [some (← andN inactive act)]
      inactive ← andN inactive (← notN act)
    else guards := guards ++ [none]
  let (_, st) ← withPropGuard (if asserts then some inactive else none)
    (inContext true (Lower.exec synFuel cur))
  let mut rs : List (Nat × Bool × PSt) := []
  for ((n, high, t), g) in resets.zip guards do
    let (_, sk) ← withPropGuard g (inContext true (Lower.exec synFuel t))
    rs := rs ++ [(n, high, sk)]
  finishProc (.ff clk pos rs) st

/-- An `always` procedure (9.2.2). -/
def synthAlways (k : AlwaysKind) (s : Stmt Ann) : SM Unit := do
  match k with
  | .always_comb =>
    withWhat "always_comb" do
      let (_, st) ← inContext true (Lower.exec synFuel s)
      finishProc .comb st
  | .always_latch =>
    withWhat "always_latch" do
      let (_, st) ← inContext true (Lower.exec synFuel s)
      finishProc .latch st
  | _ =>
    let kw := if k == .always_ff then "always_ff" else "always"
    match s with
    | .timed .star body =>
      withWhat kw do
        let (_, st) ← inContext true (Lower.exec synFuel body)
        finishProc .comb st
    | .timed (.event evs) body =>
      withWhat kw do
      if evs.all (·.edge.isNone) then
        -- a sensitivity list (9.4.2): synthesized as combinational logic
        let (_, st) ← inContext true (Lower.exec synFuel body)
        -- the variables of the list (whole variables only)
        let mut listed : Std.HashSet Nat := {}
        let mut whole := true
        for ev in evs do
          match ← Lower.varPath synFuel ev.e with
          | some ag => for v in ag.leaves aggFuel do listed := listed.insert v
          | none => whole := false
        if whole then
          let missing ← st.oldReads.toList.filterMapM fun v => do
            if listed.contains v then return none
            -- variables that the procedure writes before it reads them are
            -- not in `oldReads`
            return some (← varInfo v).name
          unless missing.isEmpty do
            swarn s!"incomplete sensitivity list (missing {", ".intercalate ((missing.toArray.qsort (· < ·)).toList.map (s!"'{·}'"))}): synthesized as combinational logic, which differs from the simulation (1364.1 5.2.1)"
        finishProc .comb st
      else if evs.any (·.edge.isNone) then
        serr "an event list with both edges and levels is not synthesized"
      else synthFF evs body
    | .timed (.delay _) _ =>
      withWhat kw do serr "an always procedure with a delay (a clock generator?) is not synthesized"
    | .assertion .. | .concurrent _ =>
      withWhat kw do
        if (← get).mc.asserts then discard (inContext true (Lower.exec synFuel s) (drivers := false))
        else swarn "assertions are not synthesized (ignored)"
    | _ =>
      withWhat kw do serr "an always procedure without an event control at the start is not synthesized"

/-- Run initial-value work in a fresh procedure state; returns the state
at its end. -/
def runInit (w : InitWork) : SM PSt := do
  match w with
  | .proc s =>
    let init0 := (← get).propInitial
    modify fun s => { s with propInitial := true }
    let (_, st) ← inContext true (Lower.exec synFuel s)
    modify fun s => { s with propInitial := init0 }
    return st
  | .decl ag init =>
    let (_, st) ← inContext true do
      let v ← Lower.cA synFuel init
      let r ← Agg.zipM aggFuel (fun var x => do
          let vi ← varInfo var
          writeLeaf var (.c 0) vi.width (← resize x vi.width init.ann.final.signed) true
          pure 0) ag v
      if r.isNone then serr "an initializer of another shape"
    return st

/-- The initial values that the final state `st` of initial-value work
assigns to the signals of the design: per variable, its signal, and the
value and the mask of the assigned bits if they are constants (`none`
also if the assigned bits are not known: a condition on a value that is
not a constant). -/
def initValues (st : PSt) : SM (Array (Nat × Nat × VarInfo × Option (Nat × Nat))) := do
  let mut out := #[]
  for (v, tm) in st.touched.toList do
    let vi ← varInfo v
    let some sid := vi.sig | continue
    let some e := st.env.get? v <|> st.nba.get? v | continue
    let some m := ← constOf? e.dfn | out := out.push (v, sid, vi, none); continue
    let m := m &&& tm
    -- only the assigned bits need to be constants
    let x ← match ← constOf? e.val with
      | some x => pure (some x)
      | none => do
        let mut x := 0
        let mut ok := true
        for (lo, w) in runs m vi.width do
          match ← constOf? (← mk (.extract e.val lo) w) with
          | some c => x := x ||| (c <<< lo)
          | none => ok := false
        pure (if ok then some x else none)
    out := out.push (v, sid, vi, x.map (·, m))
  return out

/-- The names of the signals that node `i` depends on (at most 4). -/
def Net.sigNames (net : Net) (i : Nat) : List String := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array String := #[]
  let mut stack : List Nat := [i]
  for _ in [0:maxCaseWork] do
    match stack with
    | [] => break
    | j :: rest =>
      stack := rest
      if seen.contains j then continue
      seen := seen.insert j
      match net.nodes[j]? with
      | some { op := .sig s, .. } =>
        let n := (net.sigs[s]?.map (·.name)).getD "?"
        if !out.contains n then out := out.push n
        if out.size ≥ 4 then break
      | some nd => stack := nd.op.args ++ stack
      | none => pure ()
  return out.toList

/-- Record the initial values of the final state `st` of initial-value
work; a value that is not a constant is reported. -/
def recordInits (st : PSt) : SM Unit := do
  for (v, sid, vi, r) in ← initValues st do
    match r with
    | some (x, m) =>
      modify fun s =>
        let (ov, om) := s.inits.getD sid (0, 0)
        { s with inits := s.inits.insert sid ((ov &&& (Rtl.mask vi.width ^^^ m)) ||| (x &&& m), om ||| m) }
    | none =>
      let e := (st.env.get? v <|> st.nba.get? v).map (·.val)
      let net := (← get).net
      let deps := ((e.map net.sigNames).getD []).filter (· != vi.name)
      let on := if deps.isEmpty then "signals"
        else ", ".intercalate (deps.map (s!"'{·}'"))
      serr s!"the initial value of '{vi.name}' depends on the value of {on} at time 0 (an input of the design, or a net or variable with a continuous driver or a latch): not synthesized"

/-- Initial-value work (6.8, 9.2.1): the constant values it assigns are
the initial values of the variables.  Once a value is not a constant (it
depends on values at time 0 that are not known yet: of other initial
procedures, of continuous drivers), this and all later work is deferred
to `resolveInits`, so that it is evaluated in order. -/
def initWork (w : InitWork) : SM Unit := do
  let s0 := (← get)
  let job : InitJob := { work := w, sid := s0.cur, inst := s0.inst, pos := s0.pos, what := s0.what }
  if !s0.initJobs.isEmpty then
    modify fun s => { s with initJobs := s.initJobs.push job }
    return
  let nd := s0.diags.size
  let np := s0.props.size
  let st ← runInit w
  let vals ← initValues st
  if vals.all (·.2.2.2.isSome) then recordInits st
  else
    -- undo the diagnostics and the assertions of this run: the work is
    -- synthesized again
    modify fun s =>
      let s := { s with props := s.props.extract 0 np }
      let ds := s.diags
      let s := { s with diags := #[] }
      let seen := (ds.extract nd ds.size).foldl (fun m d => m.erase s!"{d.err}|{d.ctx}|{d.msg}") s.seen
      { s with diags := ds.extract 0 nd, seen, initJobs := s.initJobs.push job }

/-- Evaluate the deferred initial-value work in order, with the values of
the signals at time 0 (`time0Value`). -/
def resolveInits : SM Unit := do
  let jobs := (← get).initJobs
  if jobs.isEmpty then return
  let mut idx : Std.HashMap Nat (Array Nat) := {}
  let pds := (← get).pdrvs
  for k in [0:pds.size] do
    let sg := pds[k]!.sig
    idx := idx.insert sg ((idx.getD sg #[]).push k)
  let saved := ((← get).cur, (← get).inst, (← get).pos)
  modify fun s => { s with initMode := true, drvIndex := idx, initJobs := #[] }
  for j in jobs do
    modify fun s => { s with cur := j.sid, inst := j.inst, pos := j.pos }
    withWhat j.what (recordInits (← runInit j.work))
  modify fun s => { s with initMode := false, drvIndex := {}, cur := saved.1,
                           inst := saved.2.1, pos := saved.2.2 }

/-- An `initial` procedure: the constant values it assigns are initial
values of the variables (registers). -/
def synthInitial (s : Stmt Ann) : SM Unit := withWhat "initial" do
  if hasTiming 1000 s then
    swarn "initial procedures with timing controls are ignored by synthesis (testbench code)"
    return
  initWork (.proc s)

/-- Initial values of variable declarations (6.8). -/
def synthVarInit (ag : Agg Nat) (ty : Ty) (init : Expr Ann) : SM Unit := withWhat "initializer" do
  let _ := ty
  initWork (.decl ag init)

/-! ## Gates (28.4) -/

def gateOp (k : String) (ins : List Nat) : SM Nat := do
  let fold (op : BinK) : SM Nat := do
    match ins with
    | [] => zero1
    | x :: xs => xs.foldlM (fun acc y => mk (.bin op acc y) 1) x
  match k with
  | "and" => fold .and
  | "nand" => do notN (← fold .and)
  | "or" => fold .or
  | "nor" => do notN (← fold .or)
  | "xor" => fold .xor
  | "xnor" => do notN (← fold .xor)
  | "buf" => pure (ins.headD 0)
  | "not" => notN (ins.headD 0)
  | _ => zero1

def synthGate (k : String) (delay : List (Expr Ann)) (insts : List (GateInst Ann)) : SM Unit := do
  if !delay.isEmpty then swarn "gate delays are ignored by synthesis"
  let some c := gateClass? k | serr s!"gate '{k}'"; return
  for i in insts do
    if i.range.isSome then serr "arrays of gate instances are not synthesized"; continue
    let bit (t : Expr Ann) : SM Nat := do
      let n ← staticE t
      if (← wOf n) == 1 then pure n else mk (.extract n 0) 1
    let ts := i.terms
    match c with
    | .nInput =>
      let ins ← (ts.drop 1).mapM bit
      let v ← gateOp k ins
      driveLhs (ts.headD default) (.leaf v) (Ty.bv 1 false false)
    | .nOutput =>
      let inp ← bit (ts.getLast?.getD default)
      let v ← gateOp k [inp]
      for o in ts.dropLast do driveLhs o (.leaf v) (Ty.bv 1 false false)
    | _ => serr s!"the primitive '{k}' (tri-state, switch or pull) is not synthesized (28)"

/-! ## Declarations and instances -/

/-- Work deferred to after the declarations of an instance. -/
structure Deferred where
  sid  : Nat
  item : Item Ann
  pre  : String
  deriving Inhabited

structure InstCtx where
  node : InstNode
  kids : Std.HashMap String InstNode
  /-- the prefix of the signal names of the instance -/
  pfx : String
  isTop : Bool

/-- Declarations of nets, variables and parameters in the current scope;
returns the initializers of variables. -/
def declDecl (d : Decl Ann) (deferred : Array Deferred) (pre : String) :
    SM (Array Deferred × Array (Agg Nat × Ty × Expr Ann)) := do
  let mut ds := deferred
  let mut inits := #[]
  match d with
  | .var _ _ _ xs =>
    for x in xs do
      if x.ann.self matches .intf .. then
        serr s!"'{x.name}': virtual interfaces are not synthesized (25.9)"
        continue
      if ← isCoverTy x.ann.self then
        -- an instance of a covergroup (19.3), with its construction
        skipCover s!"the covergroup instance '{x.name}' is ignored by synthesis (19)"
          s!"the initializer of the covergroup instance '{x.name}' has" "19.3"
          ((x.init.map coverValueParts).getD [])
        if let some i := x.init then skipCoverNew x.ann.self i
      else if let some i := x.init then
        -- constructions of covergroups in an array or structure of handles
        skipCoverNewsIn x.ann.self i
      let existing := (← curScope).names.get? x.name
      let ag? ← match existing with
        | some (.var ag _) => pure (some ag)
        | _ => declVar x.name x.ann.self
      if let (some init, some ag) := (x.init, ag?) then inits := inits.push (ag, x.ann.self, init)
  | .net nt _ _ delay xs =>
    if !delay.isEmpty then swarn "net delays are ignored by synthesis"
    match nt with
    | .interconnect => serr "interconnect nets are not synthesized (6.6.8)"
    | .user .. => serr "nets of user-defined nettypes are not synthesized (6.6.7)"
    | .trireg => swarn "trireg nets are synthesized as wires (no charge storage)"
    | _ => pure ()
    for x in xs do
      let existing := (← curScope).names.get? x.name
      let ag? ← match existing with
        | some (.var ag _) => pure (some ag)
        | _ => declVar x.name x.ann.self
      if let some init := x.init then
        ds := ds.push { sid := (← get).cur, pre,
                        item := .contAssign {} [] [{ lhs := .ident (.same x.ann.self) none x.name, rhs := init }] }
      if let some ag := ag? then
        match nt with
        | .supply0 | .supply1 =>
          let src ← newSrc
          for v in ag.leaves aggFuel do
            let vi ← varInfo v
            addComb { var := v, off := .c 0, w := vi.width, cond := none, voff := 0 }
              (← cnst (if nt == .supply1 then Rtl.mask vi.width else 0) vi.width) src
        | _ => pure ()
  | .param _ _ xs =>
    for x in xs do
      let ty := x.ann.self
      match x.init with
      | some init =>
        if !init.ann.final.isIntegral && !(init.ann.final matches .unpacked ..) then
          declare x.name (.bad s!"parameters of type '{ty}' are not synthesized")
          continue
        let (noFree0, constEval0) := ((← get).noFree, (← get).constEval)
        modify fun s => { s with noFree := true, constEval := true }
        let (v, _) ← inContext false (Lower.cA synFuel init)
        modify fun s => { s with noFree := noFree0, constEval := constEval0 }
        let v ← match v with
          | .leaf n => pure (Agg.leaf (← resize n (max ty.width 1) init.ann.final.signed))
          | v => pure v
        let isConst ← v.leaves aggFuel |>.allM fun n => do return (← constOf? n).isSome
        if isConst then declare x.name (.const v ty (some init))
        else declare x.name (.bad "the value of the parameter is not a constant")
      | none => declare x.name (.bad "a parameter without a value")
  | _ => pure ()
  return (ds, inits)

/-! ## Static variables of subroutines -/

/-- A new static variable of a subroutine of the current scope (`Slot`),
a temporary until `slotSignals` makes it of signals. -/
def newSlot (name sub var : String) (ty : Ty) (init : Option (Expr Ann)) : SM Nat := do
  let k := (← get).slots.size
  let ag ← allocVar aggFuel name ty false (slot := some k)
  let s ← get
  let sl : Slot := { name, sub, var, ty, sid := s.cur, init, ag, inst := s.inst, pos := s.pos }
  modify fun st => { st with slots := st.slots.push sl }
  return k

/-- Allocate the static variables among the declarations `ds` of
subroutine `sub` or of a block in it (`auto`: the default lifetime is
automatic; `pre`: the prefix of the names), and mark them with the
initializer `Sim.staticRef` (6.21).  A declaration of a type that is not
synthesized (a covergroup instance, a string, ...) stays unmarked: it is
declared as before, with its diagnostics (`Lower.declLocal`). -/
def staticDecls (pre sub : String) (auto : Bool) (ds : List (Decl Ann)) : SM (List (Decl Ann)) :=
  ds.mapM fun d => do
    match d with
    | .var c lt dt items =>
      if !Sim.isStaticDecl auto lt then return d
      let items' ← items.mapM fun x => do
        let k ← newSlot (pre ++ x.name) sub x.name x.ann.self x.init
        if ((← get).slots[k]!.ag).isNone then return x
        pure { x with init := some (Sim.staticRef k x.ann) }
      return .var c lt dt items'
    | d => return d

/-- Allocate and mark the static variables of the blocks of statement
`s` of subroutine `sub` (`staticDecls`); the variables of a named block
are named after it.  The loop variables of `for` and `foreach` are
automatic (12.7.1, 12.7.3). -/
def staticStmt (fuel : Nat) (pre sub : String) (auto : Bool) (s : Stmt Ann) : SM (Stmt Ann) := do
  let fuel + 1 := fuel | outOfFuel
  let go := staticStmt fuel pre sub auto
  match s with
  | .block name par decls body =>
    let pre' := match name with
      | some n => pre ++ n ++ "."
      | none => pre
    let decls' ← staticDecls pre' sub auto decls
    return .block name par decls' (← body.mapM (staticStmt fuel pre' sub auto))
  | .ifStmt q c t e =>
    return .ifStmt q c (← go t) (← match e with | some e => some <$> go e | none => pure none)
  | .caseStmt q k ins e items =>
    return .caseStmt q k ins e (← items.mapM fun | .mk ls b => do pure (.mk ls (← go b)))
  | .forLoop i c st b => return .forLoop i c st (← go b)
  | .whileLoop c b => return .whileLoop c (← go b)
  | .doWhile b c => return .doWhile (← go b) c
  | .repeatLoop n b => return .repeatLoop n (← go b)
  | .forever b => return .forever (← go b)
  | .timed ctl b => return .timed ctl (← go b)
  | .wait c b => return .wait c (← go b)
  | .foreach a vs b => return .foreach a vs (← go b)
  | .assertion p k d c pass fail =>
    let opt (s? : Option (Stmt Ann)) : SM (Option (Stmt Ann)) := do
      match s? with
      | some s => return some (← go s)
      | none => return none
    return .assertion p k d c (← opt pass) (← opt fail)
  | s => return s
termination_by structural fuel

/-! ### Static variables that a call may read before it writes them

A static variable of a subroutine keeps its value between calls only if
a call can read its value from before the call, that is, read it before
the call has written all its bits (13.3.2, 13.4.2).  Only such a variable
is made of signals (`SynSt.stateful`); the others are temporaries.  This
is decided before synthesis, from the body of the subroutine, by a
conservative analysis of the paths of a call (`slotReads`):

* a variable is written by an assignment to the whole of it (also with an
  operator assignment, `++` or `--`, the copy-out of an output or inout
  argument of a call, and `return` for the result variable); writing a
  part of it does not count;
* a variable is read where it or a part of it is read (also in an index
  of the left-hand side of an assignment, but not as the first argument
  of `$bits` and the other type and array query functions), and at the
  end of the call by the copy-out of an output formal and as the value of
  a function (its result variable);
* the inputs and inouts are written when the call starts;
* after `if`, `case` and `?:`, a variable is written if it is written on
  all branches (and, for a `case` without `default`, also before it); the
  writes of the labels of a `case` and of the right operand of `&&`, `||`
  and `->` (11.4.7), which may not be evaluated, do not count; a loop
  may run zero times, so its writes do not count after it; `break`,
  `continue` and `return` end a path; `disable` ends the call and the
  blocks around it, so their writes do not count after them; the branches
  of a fork-join block write nothing that counts after it;
* a statement that the analysis does not know reads all variables in
  scope.

A call of another subroutine reads and writes the static variables of the
caller only through its arguments (svsynth does not resolve hierarchical
references to them); its own static variables are decided from its own
body.  The analysis is per call: a variable that a procedure writes in a
call before another call reads it is still made of signals. -/

/-- The static variables written (all bits) on all paths of a call that
reach a point; `none` where no path reaches it. -/
abbrev Defs := Option (List Nat)

/-- The join of two paths. -/
def Defs.meet : Defs → Defs → Defs
  | none, d => d
  | d, none => d
  | some a, some b => some (a.filter b.contains)

/-- `k` (if any) is written. -/
def Defs.add (d : Defs) : Option Nat → Defs
  | some k => d.map fun ks => if ks.contains k then ks else k :: ks
  | none => d

/-- The names in scope in the analysis: the static variable of each name
(`none`: another variable, which may hide a static one). -/
abbrev RbwEnv := List (String × Option Nat)

def RbwEnv.slot? (env : RbwEnv) (n : String) : Option Nat :=
  (env.find? (·.1 == n)).bind (·.2)

/-- A call of a subroutine declared in scope `sid`: its static result
variable and output formals, which the end of the call reads. -/
structure RbwCtx where
  sid    : Nat
  result : Option Nat := none
  outs   : List Nat := []

/-- The state of the analysis: the static variables that a call may read
before it writes them. -/
abbrev RbwM := StateT (Std.HashSet Nat) SM

/-- A read of the variable `k?` where `d` holds. -/
def rbwRead (d : Defs) (k? : Option Nat) : RbwM Unit := do
  if let (some ks, some k) := (d, k?) then
    unless ks.contains k do modify (·.insert k)

/-- A read of all static variables in scope. -/
def rbwReadAll (env : RbwEnv) (d : Defs) : RbwM Unit := do
  for (_, k) in env do rbwRead d k

/-- The end of a call (normally, by `return` or by `disable`): the value
of a function and the copy-out of the outputs read them. -/
def rbwEnd (c : RbwCtx) (d : Defs) : RbwM Unit := do
  rbwRead d c.result
  for k in c.outs do rbwRead d (some k)

/-- The write of the lvalue `l`: the variables that it writes as a
whole. -/
def rbwLv (fuel : Nat) (env : RbwEnv) (d : Defs) (l : Expr Ann) : Defs :=
  match fuel with
  | 0 => d
  | fuel + 1 =>
    match l with
    | .ident _ none n => d.add (env.slot? n)
    | .concat _ es | .stream _ _ _ es => es.foldl (rbwLv fuel env) d
    | _ => d
termination_by structural fuel

/-- Does the statement `s` contain a `disable` (`true` for the
statements that the analysis does not know)? -/
def hasDisable (fuel : Nat) (s : Stmt Ann) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    let go := hasDisable fuel
    match s with
    | .disable _ => true
    | .ifStmt _ _ t e => go t || (e.map go).getD false
    | .caseStmt _ _ _ _ items => items.any fun | .mk _ b => go b
    | .block _ _ _ body => body.any go
    | .forLoop _ _ _ b | .whileLoop _ b | .doWhile b _ | .repeatLoop _ b | .forever b
    | .timed _ b | .wait _ b | .foreach _ _ b => go b
    | .assertion _ _ _ _ p f => (p.map go).getD false || (f.map go).getD false
    | .null | .blocking .. | .nonblocking .. | .expr .. | .ret .. | .brk | .cont | .trigger _
    | .waitFork | .disableFork | .procAssign .. => false
    | _ => true
termination_by structural fuel

/-- The system functions whose value depends on the type of their first
argument only (20.6.1, 20.6.2, 20.7; the static variables of subroutines
have fixed-size types). -/
def typeQueries : List String :=
  ["$bits", "$typename", "$isunbounded", "$left", "$right", "$low", "$high", "$increment",
   "$size", "$dimensions", "$unpacked_dimensions"]

mutual
/-- The reads and writes of the expression `e` where `d` holds; the
static variables written after it. -/
def rbwE (fuel : Nat) (c : RbwCtx) (env : RbwEnv) (d : Defs) (e : Expr Ann) : RbwM Defs := do
  match fuel with
  | 0 => rbwReadAll env d; return d
  | fuel + 1 =>
    match e with
    | .ident _ none n => rbwRead d (env.slot? n); return d
    | .assign _ op l r =>
      let d ← rbwE fuel c env d r
      let d ← if op == .eq then rbwIdx fuel c env d l else rbwE fuel c env d l
      return rbwLv fuel env d l
    | .incDec _ _ x =>
      let d ← rbwE fuel c env d x
      return rbwLv fuel env d x
    | .call _ pkg n args =>
      -- the outputs are copied out at the end of the call (13.5.1)
      let dirs : List Dir ← match ← (calledFunc (some c.sid) pkg n : SM _) with
        | some (.func g _) => pure (g.ports.map (·.dir))
        | _ => pure []
      let mut d := d
      let mut outs : List (Expr Ann) := []
      let mut i := 0
      for a in args do
        match dirs[i]? with
        | some .output =>
          d ← rbwIdx fuel c env d a
          outs := outs ++ [a]
        | some .inout =>
          d ← rbwE fuel c env d a
          outs := outs ++ [a]
        | _ => d ← rbwE fuel c env d a
        i := i + 1
      return outs.foldl (rbwLv fuel env) d
    | .binary _ op l r =>
      let d ← rbwE fuel c env d l
      if op == .land || op == .lor || op == .implies then
        -- the right operand may not be evaluated (11.4.7): its writes do
        -- not count after it
        discard (rbwE fuel c env d r)
        return d
      rbwE fuel c env d r
    | .guarded _ l r =>
      let d ← rbwE fuel c env d l
      discard (rbwE fuel c env d r)
      return d
    | .cond _ cnd t f =>
      let d ← rbwE fuel c env d cnd
      return (← rbwE fuel c env d t).meet (← rbwE fuel c env d f)
    | .sysCall _ n (_ :: rest) =>
      -- the type of the first argument, not its value (20.6, 20.7)
      if typeQueries.contains n then
        let mut d := d
        for x in rest do d ← rbwE fuel c env d x
        return d
      let mut d := d
      for x in e.children do d ← rbwE fuel c env d x
      return d
    | e =>
      let mut d := d
      for x in e.children do d ← rbwE fuel c env d x
      return d
termination_by structural fuel

/-- The reads of the indices of the lvalue `l` (not of its variable). -/
def rbwIdx (fuel : Nat) (c : RbwCtx) (env : RbwEnv) (d : Defs) (l : Expr Ann) : RbwM Defs := do
  match fuel with
  | 0 => rbwReadAll env d; return d
  | fuel + 1 =>
    match l with
    | .ident .. => return d
    | .select _ b i => rbwE fuel c env (← rbwIdx fuel c env d b) i
    | .range _ b m l =>
      rbwE fuel c env (← rbwE fuel c env (← rbwIdx fuel c env d b) m) l
    | .indexed _ b s _ w =>
      rbwE fuel c env (← rbwE fuel c env (← rbwIdx fuel c env d b) s) w
    | .member _ b _ => rbwIdx fuel c env d b
    | .concat _ es | .stream _ _ _ es =>
      let mut d := d
      for x in es do d ← rbwIdx fuel c env d x
      return d
    | e => rbwE fuel c env d e
termination_by structural fuel

/-- The reads of a timing control. -/
def rbwT (fuel : Nat) (c : RbwCtx) (env : RbwEnv) (d : Defs) (t : Timing Ann) : RbwM Defs := do
  match fuel with
  | 0 => rbwReadAll env d; return d
  | fuel + 1 =>
    match t with
    | .delay e => rbwE fuel c env d e
    | .event evs =>
      let mut d := d
      for ev in evs do
        d ← rbwE fuel c env d ev.e
        if let some i := ev.iff then d ← rbwE fuel c env d i
      return d
    | .star => return d
    | .repeat_ n ev => rbwT fuel c env (← rbwE fuel c env d n) ev
termination_by structural fuel

/-- The declarations of a block: the names in scope after them, and the
reads of the initializers of its automatic variables (those of the static
ones, `Sim.staticRef`, run once at time 0, 6.21). -/
def rbwDecls (fuel : Nat) (c : RbwCtx) (env : RbwEnv) (d : Defs) (ds : List (Decl Ann)) :
    RbwM (RbwEnv × Defs) := do
  let mut env := env
  let mut d := d
  for dd in ds do
    match dd with
    | .var _ _ _ xs =>
      for x in xs do
        match Sim.staticId? x.init with
        | some k => env := (x.name, some k) :: env
        | none =>
          if let some i := x.init then d ← rbwE fuel c env d i
          env := (x.name, none) :: env
    | .param _ _ xs => for x in xs do env := (x.name, none) :: env
    | _ => pure ()
  return (env, d)

/-- The reads and writes of the statement `s` where `d` holds; the static
variables written after it. -/
def rbwS (fuel : Nat) (c : RbwCtx) (env : RbwEnv) (d : Defs) (s : Stmt Ann) : RbwM Defs := do
  match fuel with
  | 0 => rbwReadAll env d; return d
  | fuel + 1 =>
    let ex := rbwE fuel c env
    let go := rbwS fuel c env
    match s with
    | .null | .waitFork | .disableFork => return d
    | .blocking l op ctl r =>
      let d ← match ctl with
        | some t => rbwT fuel c env d t
        | none => pure d
      let d ← ex d r
      let d ← if op == .eq then rbwIdx fuel c env d l else ex d l
      return rbwLv fuel env d l
    | .nonblocking l ctl r =>
      let d ← match ctl with
        | some t => rbwT fuel c env d t
        | none => pure d
      rbwIdx fuel c env (← ex d r) l
    | .expr e _ | .trigger e => ex d e
    | .procAssign _ l r =>
      let d ← match r with
        | some r => ex d r
        | none => pure d
      rbwIdx fuel c env d l
    | .ifStmt _ cnd t e =>
      let d ← ex d cnd
      let dt ← go d t
      let de ← match e with
        | some e => go d e
        | none => pure d
      return dt.meet de
    | .caseStmt _ _ _ e items =>
      let d ← ex d e
      -- (the labels after the matching one are not evaluated, 12.5)
      for it in items do
        let .mk ls _ := it
        for l in ls do discard (ex d l)
      let mut out : Defs := if items.any (fun | .mk [] _ => true | _ => false) then none else d
      for it in items do
        let .mk _ b := it
        out := out.meet (← go d b)
      return out
    | .block _ par decls body =>
      let (env', d0) ← rbwDecls fuel c env d decls
      if par.isSome then
        for b in body do discard (rbwS fuel c env' d0 b)
        return d0
      let mut d1 := d0
      for b in body do d1 ← rbwS fuel c env' d1 b
      return if body.any (hasDisable fuel) then d1.meet d0 else d1
    | .forLoop init cnd step body =>
      let mut env' := env
      let mut d1 := d
      for i in init do
        match i with
        | .decl _ x =>
          if let some e := x.init then d1 ← rbwE fuel c env' d1 e
          -- the loop variables are automatic (12.7.1)
          env' := (x.name, none) :: env'
        | .assign l r =>
          d1 ← rbwIdx fuel c env' (← rbwE fuel c env' d1 r) l
          d1 := rbwLv fuel env' d1 l
      if let some e := cnd then d1 ← rbwE fuel c env' d1 e
      discard (rbwS fuel c env' d1 body)
      for e in step do discard (rbwE fuel c env' d1 e)
      return d1
    | .whileLoop cnd b | .repeatLoop cnd b =>
      let d1 ← ex d cnd
      discard (go d1 b)
      return d1
    | .doWhile b cnd =>
      discard (go d b)
      discard (ex d cnd)
      return d
    | .forever b =>
      discard (go d b)
      return d
    | .foreach a vs b =>
      let d1 ← ex d a
      -- the loop variables are automatic (12.7.3)
      discard (rbwS fuel c (vs.filterMap (·.map (·, none)) ++ env) d1 b)
      return d1
    | .timed t b => go (← rbwT fuel c env d t) b
    | .wait cnd b => go (← ex d cnd) b
    | .ret _ e =>
      let d ← match e with
        | some e => do pure ((← ex d e).add c.result)
        | none => pure d
      rbwEnd c d
      return none
    | .brk | .cont => return none
    | .disable _ =>
      rbwEnd c d
      return d
    | .assertion _ _ _ cnd pass fail =>
      let d1 ← ex d cnd
      if let some p := pass then discard (go d1 p)
      if let some f := fail then discard (go d1 f)
      return d1
    | _ =>
      rbwReadAll env d
      return d
termination_by structural fuel
end

/-- The static variables of the subroutine `f` (marked by `staticSub`),
declared in scope `sid`, that a call may read before it writes them. -/
def slotReads (f : Subroutine Ann) (sid : Nat) : SM (Std.HashSet Nat) := do
  let ss := ((← get).subSlots.get? (sid, f.name)).getD {}
  let mut env : RbwEnv := []
  let mut d0 : List Nat := []
  let mut outs : List Nat := []
  for tp in f.ports do
    let k? := ss.ports.get? tp.d.name
    env := (tp.d.name, k?) :: env
    if let some k := k? then
      if tp.dir == .output then outs := outs ++ [k] else d0 := k :: d0
  if !f.isTask then env := (f.name, ss.result) :: env
  let c : RbwCtx := { sid, result := ss.result, outs }
  let run : RbwM Unit := do
    let d ← rbwS synFuel c env (some d0) (.block none none f.decls f.body)
    rbwEnd c d
  return (← run.run {}).2

/-- The static variables of subroutine `f` of the current scope (13.3.1,
13.4.2, 6.21): of a static subroutine (the default, unless the unit is
declared `automatic`), the formals (other than `ref` ones, 13.5.2), the
result variable (13.4.1) and the locals not declared `automatic`; of an
automatic one, the locals declared `static`.  Returns `f` with its
lifetime and its static declarations marked. -/
def staticSub (f : Subroutine Ann) : SM (Subroutine Ann) := do
  let auto := f.lifetime == some .automatic || (f.lifetime.isNone && (← get).dfltAuto)
  let pre := (← curScope).path ++ f.name ++ "."
  let mut ss : SubSlots := {}
  if !auto then
    for tp in f.ports do
      if tp.dir != .ref then
        let k ← newSlot (pre ++ tp.d.name) f.name tp.d.name tp.d.ann.self none
        ss := { ss with ports := ss.ports.insert tp.d.name k }
    if !f.isTask && !(f.ann.self matches .void) then
      ss := { ss with result := some (← newSlot (pre ++ f.name) f.name f.name f.ann.self none) }
  let decls ← staticDecls pre f.name auto f.decls
  let body ← f.body.mapM (staticStmt synFuel pre f.name auto)
  let sid := (← get).cur
  if !auto then modify fun s => { s with subSlots := s.subSlots.insert (sid, f.name) ss }
  return { f with lifetime := some (if auto then .automatic else .static), decls, body }

/-- The initializers of the static variables of subroutines `[n0, n1)`
(all from `n0` by default) that keep their values: executed once, at
time 0 (6.21, 6.8), before the procedures. -/
def slotInits (n0 : Nat) (n1 : Option Nat := none) : SM Unit := do
  let slots := (← get).slots
  for k in [n0:n1.getD slots.size] do
    let sl := slots[k]!
    if let (some ag, some init) := (sl.ag, sl.init) then
      if (← get).stateful.contains k then withScope sl.sid (synthVarInit ag sl.ty init)

/-- The writes of static variables of subroutines that keep their values
in calls outside of procedures (`SynSt.slotOutWrites`): an error if a
procedure reads the value from before (`SynSt.slotOldUse`), which such a
call would change at times that synthesis does not model (13.3.2,
13.4.2). -/
def slotWriteErrs : SM Unit := do
  let s0 ← get
  for (k, inst, pos) in s0.slotOutWrites do
    if s0.slotOldUse.contains k then
      modify fun s => { s with inst, pos }
      serr (slotWriteMsg s0.slots[k]!)
  modify fun s => { s with inst := s0.inst, pos := s0.pos }

/-- Declare the subroutines of a list of items (visible before their
declaration).  Then the static variables of the subroutines that a call
may read before it writes them (`slotReads`, after all of them are
declared, for the calls between them) keep their values
(`SynSt.stateful`); those with an initializer are made of signals now,
for the initial values (`slotInits`), the others by the first procedure
that uses them (`Synth.useSlot`). -/
def predeclare (is : List (Item Ann)) : SM Unit := do
  let sid := (← get).cur
  let n0 := (← get).slots.size
  let mut subs : Array (Subroutine Ann) := #[]
  for it in is do
    match it with
    | .subroutine f =>
      let f ← staticSub f
      declare f.name (.func f sid)
      subs := subs.push f
    | .dpiImport _ _ _ _ f => declare f.name (.bad "DPI functions are not synthesized (35)")
    | _ => pure ()
  for f in subs do
    let ks ← slotReads f sid
    modify fun s => { s with stateful := ks.fold (·.insert ·) s.stateful }
  for k in [n0:(← get).slots.size] do
    if (← get).stateful.contains k && ((← get).slots[k]!.init).isSome then slotSignals k

/-- Phase 1: the declarations of a list of items, in scope `cur`;
generate blocks get scopes. -/
def declItems (fuel : Nat) (pre : String) (is : List (Item Ann)) :
    SM (Array Deferred × Array (Agg Nat × Ty × Expr Ann)) := do
  let fuel + 1 := fuel | outOfFuel
  predeclare is
  let mut ds : Array Deferred := #[]
  let mut inits := #[]
  for it in is do
    match it with
    | .decl d =>
      let (ds', is') ← declDecl d ds pre
      ds := ds'
      inits := inits ++ is'
    | .portDecl _ _ _ _ xs =>
      for x in xs do
        if ((← curScope).names.get? x.name).isNone then discard (declVar x.name x.ann.self)
        if let some init := x.init then
          if let some (.var ag _) := (← curScope).names.get? x.name then
            inits := inits.push (ag, x.ann.self, init)
    | .genRegion is =>
      let (ds', is') ← declItems fuel pre is
      ds := ds ++ ds'
      inits := inits ++ is'
    | .genBlock (.mk name is) =>
      let n := name.getD "genblk"
      let sid := (← get).cur
      let path := (← curScope).path
      let child ← newScope (path ++ n ++ ".") (some sid)
      declare n (.scope child)
      let (ds', is') ← withScope child (declItems fuel (pre ++ n ++ ".") is)
      ds := ds ++ ds'
      inits := inits ++ is'
    | .genFor .. | .genIf .. | .genCase .. =>
      serr "a generate construct that is not expanded"
    | .modport n _ _ =>
      -- a modport (25.5) names the interface instance itself: the
      -- signals accessed through it are those of the instance
      let cur := (← get).cur
      declareIn cur n (.scope cur)
    | .subroutine _ | .dpiImport .. | .elabTask ..
    | .defaultClocking _ | .defaultDisable _ | .svaDecl _ | .dpiExport .. | .pkgExport ..
    | .defparam .. | .bind .. | .timeunits .. | .udp _ => pure ()
    -- classes are not synthesized; their covergroups are recorded (19.4)
    | .classDecl c => noteClassCovers c
    | .clocking .. => swarn "clocking blocks are ignored by synthesis (14)"
    | .covergroup c =>
      noteCoverDecl c
      let pos0 := (← get).pos
      modify fun s => { s with pos := c.pos }
      swarn s!"covergroup '{c.name}' is ignored by synthesis (19)"
      modify fun s => { s with pos := pos0 }
    | .contAssign _ _ as =>
      -- implicit nets of the left-hand sides (6.10)
      for a in as do
        let ids := match a.lhs with
          | .concat _ es => es
          | e => [e]
        for e in ids do
          if let .ident an none n := e then
            if (← lookup none n).isNone then discard (declVar n an.self)
      ds := ds.push { sid := (← get).cur, item := it, pre }
    | it => ds := ds.push { sid := (← get).cur, item := it, pre }
  return (ds, inits)
termination_by structural fuel

/-- Connect the interface port `name` (25.3) to the interface instance
that the connection `conn` (in the scope `psid` of the parent) denotes: an
instance, an interface port of the parent, a modport selection
`bus.mp` (25.5), or an element of an array of instances.  The port names
the scope of the instance, so `name.sig` resolves to its signals. -/
def connectIntf (name : String) (conn : Option (Expr Ann)) (psid : Option Nat) : SM Unit := do
  let sid := (← get).cur
  match conn, psid with
  | some e, some psid =>
    match ← withScope psid (Lower.hierEnt synFuel e) with
    | some (.scope isid) => declareIn sid name (.scope isid)
    | _ => serr s!"interface port '{name}': the connection '{Sim.hierName e}' is not an interface instance"
  | _, none =>
    serr s!"interface port '{name}' of the top module: an interface port is only synthesized when it is connected to an interface instance (25.3)"
  | none, _ => serr s!"interface port '{name}' is not connected"

/-- Is the `idx`-th port `name` of an instance omitted from its
connections (23.2.2.4, 23.3.2): not named (a `.name()` connects nothing),
after the last ordered connection (a blank one connects nothing), or with
`.*` not declared in the scope `psid` of the parent (23.3.2.4)? -/
def portOmitted (ix : ConnIndex) (idx : Nat) (name : String) (psid : Nat) : SM Bool := do
  if ix.named.contains name then return false
  if !ix.ordered.isEmpty then return idx ≥ ix.ordered.size
  if ix.wildcard then return (← withScope psid (lookup none name)).isNone
  return true

/-- Connect the ports of an instance (23.3.2); `psid`: the scope of the
parent, where the connections are elaborated.  Returns the port
expressions of non-ANSI ports, and the default values of the omitted
input ports (23.2.2.4), which are evaluated in the scope of the instance
once its declarations are known. -/
def connectPorts (node : InstNode) (psid : Option Nat) (isTop : Bool) :
    SM (Array (Agg Nat × Dir × Expr Ann) × Array (Agg Nat × Expr Ann)) := do
  let ix := ConnIndex.of node.conns
  let mut idx := 0
  let mut inner := #[]
  let mut defaults := #[]
  for ps in node.ports do
    let conn := findConn ix idx ps.name ps.ty
    -- the default value of an omitted input port (23.2.2.4)
    let dflt ← match psid, ps.dir with
      | some p, .input =>
        match (node.module.ports.find? (·.d.name == ps.name)).bind (·.d.init) with
        | some d => if ← portOmitted ix idx ps.name p then pure (some d) else pure none
        | none => pure none
      | _, _ => pure none
    idx := idx + 1
    if ps.empty then continue
    if let .intf .. := ps.ty then
      connectIntf ps.name conn psid
      continue
    if let .unpacked (.intf ..) _ := ps.ty then
      serr s!"interface port '{ps.name}': arrays of interface ports are not synthesized (25.3)"
      continue
    if ps.interconnect then serr "interconnect ports are not synthesized (6.6.8)"; continue
    if ps.dir == .inout then
      serr s!"inout port '{ps.name}': bidirectional (tri-state) ports are not synthesized; treated as an input"
    if ps.dir == .ref then serr s!"ref port '{ps.name}' is not synthesized"; continue
    let dir : PortDir := if !isTop then .none else if ps.dir == .output then .output else .input
    let name := if ps.name.isEmpty then s!"port#{idx}" else ps.name
    let ag? ← if ps.inner.isSome then do
        let path := (← curScope).path
        allocVar aggFuel (path ++ name) ps.ty true dir
      else declVar name ps.ty dir
    let some ag := ag? | serr s!"port '{name}': {typeWhy ps.ty}"; continue
    if let some ie := ps.inner then inner := inner.push (ag, ps.dir, ie)
    -- an initializer of an ANSI port: the initial value of a variable, a
    -- net declaration assignment of a net (23.2.2.2)
    if let some p := node.module.ports.find? (·.d.name == ps.name) then
      if let (some init, .output) := (p.d.init, ps.dir) then
        if ps.isVar then synthVarInit ag ps.ty init
        else
          let v ← withWhat "net declaration assignment" (staticA init)
          driveAgg ag v init.ann.final.signed
    if let some d := dflt then
      defaults := defaults.push (ag, d)
      continue
    match conn, psid with
    | some e, some psid =>
      withScope psid do
        -- an implicit net (6.10)
        if let .ident a none n := e then
          if (← lookup none n).isNone then discard (declVar n a.self)
        if ps.dir == .output then driveLhs e (← aggValue ag) ps.ty
        else
          let v ← staticA e
          driveAgg ag v e.ann.final.signed
    | _, _ => pure ()
  return (inner, defaults)

/-- Phase 2: assignments, procedures, gates. -/
def buildItem1 (it : Item Ann) : SM Unit := do
  match it with
  | .contAssign _ delay as =>
    withWhat "continuous assignment" do
      if !delay.isEmpty then swarn "delays of continuous assignments are ignored by synthesis"
      for a in as do
        let v ← staticA a.rhs
        driveLhs a.lhs v a.rhs.ann.final
  | .always k s => synthAlways k s
  | .initial s => synthInitial s
  | .final _ => swarn "final procedures are ignored by synthesis"
  | .gate p k _ delay insts =>
    modify fun s => { s with pos := p }
    withWhat "gate" (synthGate k delay insts)
  | .udpInst p u .. =>
    modify fun s => { s with pos := p }
    serr s!"instances of the user-defined primitive '{u}' are not synthesized (29)"
  | .assertion l s =>
    if (← get).mc.asserts then
      -- a deferred immediate assertion (16.4): checked in every state
      let s := match l with
        | some n => Stmt.block (some n) none [] [s]
        | none => s
      discard (inContext true (Lower.exec synFuel s) (drivers := false))
    else swarn "assertions are not synthesized (ignored)"
  | .concurrent c =>
    if (← get).mc.asserts then recordConc (fun e => Lower.constIntOf synFuel e) c true
    else swarn "assertions are not synthesized (ignored)"
  | .inst .. => pure ()
  | _ => pure ()

/-- The width of an integral part of type `t` (an element or member)
that is wider than `maxWidth`, if any. -/
def tooWide (fuel : Nat) (t : Ty) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match t.intInfo? with
    | some i => if i.width > maxWidth then some i.width else none
    | none =>
      match t with
      | .unpacked et _ => tooWide fuel et
      | .struct _ _ _ _ ms => ms.toList.findSome? fun (_, ft) => tooWide fuel ft
      | _ => none

/-- A port or a variable or net declared in the items `is` (also in
generate blocks) with a part wider than `maxWidth`: its name and the
width.  The values of such a variable cannot be represented, so that the
instance is not synthesized. -/
def wideDecl (fuel : Nat) (is : List (Item Ann)) : Option (String × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let decls (xs : List (Declarator Ann)) : Option (String × Nat) :=
      xs.findSome? fun x => (tooWide aggFuel x.ann.self).map (x.name, ·)
    is.findSome? fun it => match it with
      | .decl (.var _ _ _ xs) | .decl (.net _ _ _ _ xs) | .portDecl _ _ _ _ xs => decls xs
      | .genRegion is | .genBlock (.mk _ is) => wideDecl fuel is
      | _ => none

mutual

/-- Synthesize an instance and its sub-hierarchy (flattened). -/
def buildInst (fuel : Nat) (node : InstNode) (pfx : String) (psid : Option Nat) : SM Unit := do
  let fuel + 1 := fuel | outOfFuel
  let parent := (← get).unitScope
  let sid ← newScope pfx (some parent)
  modify fun s => { s with scopes := s.scopes.modify sid fun sc =>
    { sc with unit := some (SV.TC.unitBase node.module.name, (node.path.splitOn ".").getLastD node.path),
              instParent := psid } }
  let saved := ((← get).inst, (← get).pos, (← get).cur)
  modify fun s => { s with inst := node.path, pos := node.module.pos, cur := sid }
  let wide := (node.ports.findSome? fun ps => (tooWide aggFuel ps.ty).map (ps.name, ·)).orElse
    fun _ => wideDecl synFuel node.module.items
  if let some (n, w) := wide then
    serr s!"'{n}': variables wider than {maxWidth} bits are not synthesized ({w} bits); the instance is not synthesized"
    modify fun s => { s with inst := saved.1, pos := saved.2.1, cur := saved.2.2 }
    return
  -- the parameter port list (23.2.3)
  for d in node.module.params do discard (declDecl d #[] "")
  let (inner, defaults) ← connectPorts node psid psid.isNone
  let (n0, auto0) := ((← get).slots.size, (← get).dfltAuto)
  modify fun s => { s with dfltAuto := node.module.lifetime == some .automatic }
  let (ds, inits) ← declItems synFuel "" node.module.items
  modify fun s => { s with dfltAuto := auto0 }
  for (ag, d) in defaults do
    let v ← withWhat "default port value" (staticA d)
    driveAgg ag v d.ann.final.signed
  slotInits n0
  for (ag, ty, init) in inits do withScope sid (synthVarInit ag ty init)
  -- non-ANSI port expressions (23.2.2.1)
  for (ag, dir, ie) in inner do
    if dir == .output then
      let v ← staticA ie
      driveAgg ag v ie.ann.final.signed
    else driveLhs ie (← aggValue ag) ie.ann.final
  -- instances first (hierarchical references into them), then the rest
  let kids := node.children.foldl (fun m k => m.insertIfNew k.relPath k) ({} : Std.HashMap String InstNode)
  -- interface instances before module instances: the ports of a module
  -- instance name the scopes of the interface instances (25.3)
  let isIntf (d : Deferred) : Bool := match d.item with
    | .inst _ _ _ insts => insts.any fun i =>
        match kids.get? (d.pre ++ i.name) with
        | some c => c.module.kind == .interface
        | none => false
    | _ => false
  let order := ds.filter isIntf ++ ds.filter (fun d => !isIntf d)
  for d in order do
    if let .inst p _ _ insts := d.item then
      for i in insts do
        match kids.get? (d.pre ++ i.name) with
        | some child =>
          modify fun s => { s with pos := p }
          -- the scope of the child (created first by `buildInst`), for
          -- hierarchical references
          let csid := (← get).scopes.size
          buildInst fuel child (pfx ++ d.pre ++ i.name ++ ".") (some d.sid)
          declareIn d.sid i.name (.scope csid)
          modify fun s => { s with pos := node.module.pos, inst := node.path }
        | none => serr s!"instance '{d.pre ++ i.name}' was not elaborated"
  for d in ds do
    withScope d.sid (buildItem d.item)
  modify fun s => { s with inst := saved.1, pos := saved.2.1, cur := saved.2.2 }
termination_by structural fuel

/-- Phase 2: assignments, procedures, gates. -/
def buildItem (it : Item Ann) : SM Unit := do
  let pos0 := (← get).pos
  buildItem1 it
  modify fun s => { s with pos := pos0 }

end

/-! ## The netlist -/

/-- The part `[lo, lo+w)` (relative to the driver) of a driver. -/
def subDriver (pd : PDrv) (lo w : Nat) : SM PDrv := do
  let ex (n : Nat) : SM Nat := mk (.extract n lo) w
  let kind ← match pd.kind with
    | .comb n => pure (Rtl.DriverKind.comb (← ex n))
    | .reg c p d as => do
      let as' ← as.mapM fun a => do pure { a with val := ← ex a.val }
      pure (.reg c p (← ex d) as')
    | .latch en d => do
      let en' ← if (← wOf en) == 1 then pure en else ex en
      pure (.latch en' (← ex d))
  return { pd with lo := pd.lo + lo, width := w, kind }

/-- The name `n` of a signal with the indices of unpacked elements
replaced by `*`, for diagnostics about all elements of an array. -/
def elemPattern (n : String) : String := Id.run do
  let mut out := ""
  let mut inIdx := false
  let mut digits := ""
  for c in n.toList do
    if inIdx then
      if c.isDigit || c == '-' then digits := digits.push c
      else
        out := out ++ (if c == ']' && !digits.isEmpty then "*" else digits)
        out := out.push c
        inIdx := c == '['
        digits := ""
    else
      out := out.push c
      inIdx := c == '['
  return out ++ digits

/-- Merge the drivers: each bit of a signal has at most one driver;
undriven bits are tied to 0. -/
def mergeDrivers : SM (Array Rtl.Driver) := do
  let s ← get
  let nsig := s.net.sigs.size
  let mut cover : Array Nat := Array.replicate nsig 0
  let mut srcOf : Array (Array (Nat × Nat × Bool × String)) := Array.replicate nsig #[]
  let mut out : Array Rtl.Driver := #[]
  for pd in s.pdrvs do
    let (oi, op) := s.origin[pd.sig]?.getD ("", {})
    modify fun s => { s with inst := oi, pos := op }
    let m := Rtl.mask pd.width <<< pd.lo
    let c := cover[pd.sig]!
    let name := elemPattern s.net.sigs[pd.sig]!.name
    if s.net.sigs[pd.sig]!.dir == .input then
      serr s!"the input port '{name}' is driven in the design: the driver is not synthesized"
      continue
    let mut parts : List PDrv := [pd]
    if c &&& m != 0 then
      let others := srcOf[pd.sig]!.filter fun (src, om, _, _) => src != pd.src && om &&& m != 0
      let allTemp := pd.temp && others.all (·.2.2.1)
      if allTemp then
        swarn s!"'{name}' is written by several procedures that use it as a temporary; the value of the first one is kept"
      else
        let w2 := (others.map (·.2.2.2))[0]?.getD ""
        serr s!"'{name}' has several drivers ({w2} and {pd.what}): only the first one is synthesized"
      -- the bits that are still free
      let free := m &&& (Rtl.mask (pd.lo + pd.width) ^^^ c)
      parts := []
      for (lo, w) in runs (free >>> pd.lo) pd.width do
        parts := parts ++ [← subDriver pd lo w]
    for p in parts do
      out := out.push ({ sig := p.sig, lo := p.lo, width := p.width, kind := p.kind } : Rtl.Driver)
    cover := cover.modify pd.sig (· ||| m)
    srcOf := srcOf.modify pd.sig (·.push (pd.src, m, pd.temp, pd.what))
  -- undriven bits
  let net := (← get).net
  let freeSet : Std.HashSet Nat := (← get).free.foldl (·.insert ·) {}
  for i in [0:nsig] do
    let sg := net.sigs[i]!
    if sg.dir == .input || freeSet.contains i then continue
    let free := Rtl.mask sg.width &&& (Rtl.mask sg.width ^^^ cover[i]!)
    if free == 0 then continue
    -- a variable that is only initialized is a constant (a ROM)
    let (iv, im) := (s.inits.get? i).getD (0, 0)
    if free &&& im == free then
      for (lo, w) in runs free sg.width do
        out := out.push ({ sig := i, lo, width := w, kind := .comb (← cnst ((iv >>> lo) &&& Rtl.mask w) w) } : Rtl.Driver)
      continue
    let read := net.memo.contains { op := .sig i, width := sg.width }
    let nondet := s.mc.nondet
    if read || sg.dir == .output then
      let part := free != Rtl.mask sg.width
      let (oi, op) := s.origin[i]?.getD ("", {})
      modify fun s => { s with inst := oi, pos := op }
      swarn s!"'{elemPattern sg.name}' is {if part then "partly " else ""}not driven: {if nondet then "nondeterministic" else "tied to 0"}"
    if nondet then
      -- for model checking: the undriven bits are free
      if free == Rtl.mask sg.width then
        modify fun s => { s with free := s.free.push i }
      else
        for (lo, w) in runs free sg.width do
          out := out.push ({ sig := i, lo, width := w, kind := .comb (← freeNode w) } : Rtl.Driver)
      continue
    for (lo, w) in runs free sg.width do
      out := out.push ({ sig := i, lo, width := w, kind := .comb (← zero w) } : Rtl.Driver)
  return out

/-- Keep the nodes used by the drivers, renumbered in order. -/
def compact (nodes : Array Node) (drivers : Array Rtl.Driver) : Array Node × Array Rtl.Driver := Id.run do
  let n := nodes.size
  let mut used : Array Bool := Array.replicate n false
  let mark (u : Array Bool) (i : Nat) : Array Bool := if i < n then u.set! i true else u
  for d in drivers do
    match d.kind with
    | .comb x => used := mark used x
    | .reg c _ x as =>
      used := mark (mark used c) x
      for a in as do used := mark (mark used a.cond) a.val
    | .latch en x => used := mark (mark used en) x
  -- operands are earlier nodes
  for k in [0:n] do
    let i := n - 1 - k
    if used[i]! then
      for a in nodes[i]!.op.args do used := mark used a
  let mut idx : Array Nat := Array.replicate n 0
  let mut out : Array Node := #[]
  for i in [0:n] do
    if used[i]! then
      idx := idx.set! i out.size
      out := out.push nodes[i]!
  let r (j : Nat) : Nat := idx[j]?.getD 0
  let remap (op : Op) : Op :=
    match op with
    | .const v => .const v
    | .sig s => .sig s
    | .not a => .not (r a)
    | .neg a => .neg (r a)
    | .redAnd a => .redAnd (r a)
    | .redOr a => .redOr (r a)
    | .redXor a => .redXor (r a)
    | .bin k a b => .bin k (r a) (r b)
    | .cmp k a b => .cmp k (r a) (r b)
    | .shift k a b => .shift k (r a) (r b)
    | .pow sa sb a b => .pow sa sb (r a) (r b)
    | .mux c a b => .mux (r c) (r a) (r b)
    | .concat as => .concat (as.map r)
    | .extract a lo => .extract (r a) lo
    | .zext a => .zext (r a)
    | .sext a => .sext (r a)
    | .repl k a => .repl k (r a)
    | .amux i as d => .amux (r i) (as.map r) (r d)
  let nodes' := out.map fun nd => { nd with op := remap nd.op }
  let drivers' := drivers.map fun d =>
    { d with kind := match d.kind with
      | .comb x => .comb (r x)
      | .reg c p x as => .reg (r c) p (r x) (as.map fun a => { a with cond := r a.cond, val := r a.val })
      | .latch en x => .latch (r en) (r x) }
  return (nodes', drivers')

/-- Synthesize the design with top-level instance `top`. -/
def synthesizeM (src : SourceText Ann) (top : InstNode) : SM Design := do
  let unitSid ← newScope "" none
  modify fun s => { s with unitScope := unitSid, cur := unitSid }
  -- the compilation unit and the packages (3.12.1, 26)
  let mut unitItems := #[]
  for d in src do
    match d with
    | .item i => unitItems := unitItems.push i
    | _ => pure ()
  modify fun s => { s with inst := "$unit" }
  let (uds, uinits) ← declItems synFuel "" unitItems.toList
  let un := (← get).slots.size
  for d in src do
    match d with
    | .package p =>
      let sid ← newScope (p.name ++ "::") (some unitSid)
      modify fun s => { s with packages := s.packages ++ [(p.name, sid)], inst := p.name, pos := p.pos }
      let n0 := (← get).slots.size
      modify fun s => { s with dfltAuto := p.lifetime == some .automatic }
      let (ds, inits) ← withScope sid (declItems synFuel "" p.items)
      modify fun s => { s with dfltAuto := false }
      slotInits n0
      for (ag, ty, init) in inits do withScope sid (synthVarInit ag ty init)
      for d in ds do withScope d.sid (buildItem d.item)
    | _ => pure ()
  -- (the static variables of the subroutines of the compilation unit)
  slotInits 0 (some un)
  for (ag, ty, init) in uinits do withScope unitSid (synthVarInit ag ty init)
  for d in uds do withScope d.sid (buildItem d.item)
  buildInst synFuel top "" none
  resolveInits
  if (← get).mc.asserts then processProps
  slotWriteErrs
  let drivers ← mergeDrivers
  let s ← get
  -- initial values of registers and latches
  let drivers := drivers.map fun d =>
    match d.kind, s.inits.get? d.sig with
    | .comb _, _ | _, none => d
    | _, some (v, m) =>
      if (m >>> d.lo) &&& Rtl.mask d.width == Rtl.mask d.width then
        { d with init := some ((v >>> d.lo) &&& Rtl.mask d.width) }
      else d
  let (nodes, drivers) := compact s.net.nodes drivers
  return { name := top.unit, nodes, sigs := s.net.sigs, drivers, arrays := s.net.arrays,
           free := s.free }

/-- Synthesize the design with top-level instance `top`: the netlist and
the diagnostics. -/
def synthesize (src : SourceText Ann) (top : InstNode) : Except String (Design × Array Diag) :=
  match (synthesizeM src top).run {} with
  | .ok (d, s) => .ok (d, s.diags)
  | .error e => .error e

/-- The result of the synthesis for model checking. -/
structure McResult where
  design : Design
  diags  : Array Diag
  props  : Array PropOut
  /-- the auxiliary signals -/
  hidden : Array Nat

/-- Synthesize the design for model checking (`McOpts`): also the
properties of the assertions and the auxiliary signals. -/
def synthesizeMc (opts : McOpts) (src : SourceText Ann) (top : InstNode) : Except String McResult :=
  match (synthesizeM src top).run { mc := opts, topName := top.unit } with
  | .ok (d, s) => .ok { design := d, diags := s.diags, props := s.propOuts, hidden := s.hidden }
  | .error e => .error e

end SV.Synth
