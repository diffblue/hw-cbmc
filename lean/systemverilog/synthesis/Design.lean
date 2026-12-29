/-
  Synthesis of the design hierarchy: declarations, ports and instances
  (flattened), continuous assignments, procedures, and the final netlist
  (`synthesize`).
-/
import synthesis.Lower
import synthesis.Assertions
import synthesis.Eval

namespace SV.Synth

open SV SV.Rtl SV.Sim

/-- Run `m` in a fresh procedure state (`proc`: a procedure, else a
static expression); returns the final state. -/
def inContext (proc : Bool) (m : SM α) : SM (α × PSt) := do
  -- the fields that are restored (keeping the whole state would share it)
  let (p0, inProc0, frames0, budget0, retVar0) :=
    ((← get).p, (← get).inProc, (← get).frames, (← get).iterBudget, (← get).retVar)
  let fresh ← freshPSt
  modify fun s => { s with p := fresh, inProc := proc, frames := [], iterBudget := maxIterations,
                           retVar := none }
  let r ← m
  let st := (← get).p
  modify fun s => { s with p := p0, inProc := inProc0, frames := frames0,
                           iterBudget := budget0, retVar := retVar0 }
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
    if ((← varInfo var).sig).isSome then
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
    let some e ← finalEntry st v | continue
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
            let ek ← finalEntry sk v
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
    -- for model checking every transition is a tick of every clock, so that
    -- a register with both edges is one with either
    let both := ev.edge matches some .edge && evs.length == 1 && (← get).mc.nondet
    if !(ev.edge matches some .posedge || ev.edge matches some .negedge || both) then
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
        if (← get).mc.asserts then discard (inContext true (Lower.exec synFuel s))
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
  | .decl ag init twoState =>
    let (_, st) ← inContext true do
      -- x and z bits become 0 in a variable of a 2-state type (6.3.1)
      let two := (init matches .lit ..) && ((ag.leaves aggFuel).length == 1) && twoState
      let noFree0 := (← get).noFree
      modify fun s => { s with noFree := noFree0 || two }
      let v ← Lower.cA synFuel init
      modify fun s => { s with noFree := noFree0 }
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
    let some e ← finalEntry st v | continue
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
        { s with inits := s.inits.insert sid ((ov &&& (Rtl.mask vi.width ^^^ m)) ||| (x &&& m), om ||| m),
                 initNodes := match s.initNodes.get? sid with
                   | some (n, nm) => s.initNodes.insert sid (n, nm &&& (Rtl.mask vi.width ^^^ m))
                   | none => s.initNodes }
    | none =>
      let e? ← finalEntry st v
      -- for model checking: a constraint on the initial state
      if let (true, some e) := ((← get).mc.nondet, e?) then
        if let some m ← constOf? e.dfn then
          let m := m &&& st.touched.getD v 0
          let w := vi.width
          let other := Rtl.mask w ^^^ m
          let (on, onm) := (← get).initNodes.getD sid (e.val, 0)
          let n ← orN (← andN e.val (← cnst m w)) (← andN on (← cnst (onm &&& other) w))
          modify fun s =>
            let (ov, om) := s.inits.getD sid (0, 0)
            { s with initNodes := s.initNodes.insert sid (n, onm ||| m),
                     inits := s.inits.insert sid (ov &&& other, om &&& other) }
          continue
      let e := e?.map (·.val)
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
  initWork (.decl ag init ((ty.intInfo?).any (!·.fs)))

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

/-- The bit that terminal `lhs` of a net has when its driver is off (z): its
pull, or any value. -/
def offValue (t : LT) : SM Nat := do
  let vi ← varInfo t.var
  if let (some s, .c lo) := (vi.sig, t.off) then
    let (pv, pm) := (← get).pulls.getD s (0, 0)
    if pm.testBit lo then return ← cnst (if pv.testBit lo then 1 else 0) 1
  freeNode 1

/-- Drive terminal `lhs` with the 1-bit node `v` while `en` is 1. -/
def driveTri (lhs : Expr Ann) (v en : Nat) : SM Unit := do
  let src ← newSrc
  discard <| inContext false do
    for t in ← Lower.lvBits synFuel lhs do
      addComb t (← muxN en v (← offValue t)) src

/-- Record the pulls of `pullup` and `pulldown` instances (28.10), before
the drivers of the nets are built. -/
def declPulls (k : String) (insts : List (GateInst Ann)) : SM Unit := do
  for i in insts do
    if i.range.isSome then continue
    discard <| inContext false do
      for x in i.terms do
        for t in ← Lower.lvBits synFuel x do
          let vi ← varInfo t.var
          if let (some s, .c lo) := (vi.sig, t.off) then
            let m := Rtl.mask t.w <<< lo
            modify fun st =>
              let (pv, pm) := st.pulls.getD s (0, 0)
              let v := if k == "pullup" then pv ||| m else pv ^^^ (pv &&& m)
              { st with pulls := st.pulls.insert s (v, pm ||| m) }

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
    | .pull => pure ()
    | _ =>
    if (← get).mc.nondet then
      -- for model checking: a net that no driver drives (z) has any value
      swarn s!"the primitive '{k}': z is a nondeterministic value"
      let high (x : Nat) (on : Bool) : SM Nat := if on then pure x else notN x
      match c, ts with
      | .enable, [o, d, e] =>
        let v ← high (← bit d) (k.startsWith "buf")
        driveTri o v (← high (← bit e) (k.endsWith "1"))
      | .mos, [o, d, e] => driveTri o (← bit d) (← high (← bit e) (k == "nmos" || k == "rnmos"))
      | .cmos, [o, d, n, p] => driveTri o (← bit d) (← orN (← bit n) (← notN (← bit p)))
      | _, _ =>
        -- a bidirectional switch: the values of both nets are not known
        for x in ts.take 2 do driveTri x (← freeNode 1) (← one1)
    else serr s!"the primitive '{k}' (tri-state, switch or pull) is not synthesized (28)"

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

/-- Record the pull of a net `ag` of type `nt` (`tri0`, `tri1`, 6.6.5). -/
def declPull (nt : Option NetType) (ag : Agg Nat) : SM Unit := do
  if nt == some .tri0 || nt == some .tri1 then
    for v in ag.leaves aggFuel do
      let vi ← varInfo v
      if let some sid := vi.sig then
        let m := Rtl.mask vi.width
        modify fun s => { s with pulls := s.pulls.insert sid (if nt == some .tri1 then m else 0, m) }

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
      let existing := (← curScope).names.get? x.name
      let ag? ← match existing with
        | some (.var ag _) => pure (some ag)
        | _ => declVar x.name x.ann.self
      if let (some init, some ag) := (x.init, ag?) then inits := inits.push (ag, x.ann.self, init)
  | .net nt _ _ delay xs =>
    if !delay.isEmpty then swarn "net delays are ignored by synthesis"
    match nt with
    | .interconnect => serr "interconnect nets are not synthesized (6.6.8)"
    | .user sc n =>
      if !((← lookup sc n) matches some (.nettype false)) then
        serr "nets of user-defined nettypes with a resolution function are not synthesized (6.6.7)"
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
        | _ => declPull (some nt) ag
  | .nettype dt n r _ =>
    -- the alias form has the resolution function of the other nettype
    let other ← match dt with
      | .named sc o _ _ => lookup sc o
      | _ => pure none
    declare n (.nettype (r.isSome || other matches some (.nettype true)))
  | .param _ _ xs =>
    for x in xs do
      let ty := x.ann.self
      match x.init with
      | some init =>
        if !init.ann.final.isIntegral && !(init.ann.final matches .unpacked ..) then
          declare x.name (.bad s!"parameters of type '{ty}' are not synthesized")
          continue
        let noFree0 := (← get).noFree
        modify fun s => { s with noFree := true }
        let (v, _) ← inContext false (Lower.cA synFuel init)
        modify fun s => { s with noFree := noFree0 }
        let v ← match v with
          | .leaf n => pure (Agg.leaf (← resize n (max ty.width 1) init.ann.final.signed))
          | v => pure v
        let isConst ← v.leaves aggFuel |>.allM fun n => do return (← constOf? n).isSome
        if isConst then declare x.name (.const v ty (some init))
        else declare x.name (.bad "the value of the parameter is not a constant")
      | none => declare x.name (.bad "a parameter without a value")
  | _ => pure ()
  return (ds, inits)

/-- Declare the subroutines of a list of items (visible before their
declaration). -/
def predeclare (is : List (Item Ann)) : SM Unit := do
  let sid := (← get).cur
  for it in is do
    match it with
    | .subroutine f => declare f.name (.func f sid)
    | .dpiImport _ _ _ _ f => declare f.name (.bad "DPI functions are not synthesized (35)")
    | _ => pure ()

/-- The operands of a concatenation, also of nested ones. -/
def lhsParts (fuel : Nat) (e : Expr Ann) : List (Expr Ann) :=
  match fuel, e with
  | fuel + 1, .concat _ es => es.flatMap (lhsParts fuel)
  | _, e => [e]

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
    | .portDecl _ nt _ _ xs =>
      for x in xs do
        if ((← curScope).names.get? x.name).isNone then discard (declVar x.name x.ann.self)
        if let some (.var ag _) := (← curScope).names.get? x.name then declPull nt ag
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
    | .subroutine _ | .dpiImport .. | .elabTask .. | .classDecl _
    | .defaultClocking _ | .defaultDisable _ | .svaDecl _ | .dpiExport .. | .pkgExport ..
    | .defparam .. | .bind .. | .timeunits .. | .udp _ => pure ()
    | .clocking .. => swarn "clocking blocks are ignored by synthesis (14)"
    | .contAssign _ _ as =>
      -- implicit nets of the left-hand sides (6.10)
      for a in as do
        for e in lhsParts synFuel a.lhs do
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
    -- an inout port of the top module that the design does not drive is an
    -- input
    if ps.dir == .inout && !isTop then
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
    declPull ((node.module.ports.find? (·.d.name == ps.name)).bind (·.nt)) ag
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
      discard (inContext true (Lower.exec synFuel s))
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
  let (ds, inits) ← declItems synFuel "" node.module.items
  for (ag, d) in defaults do
    let v ← withWhat "default port value" (staticA d)
    driveAgg ag v d.ann.final.signed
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
  for d in ds do
    if let .gate p k _ _ insts := d.item then
      if gateClass? k == some .pull then
        modify fun s => { s with pos := p }
        withScope d.sid (declPulls k insts)
        modify fun s => { s with pos := node.module.pos }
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
          declareIn d.sid i.name (.scope csid)
          buildInst fuel child (pfx ++ d.pre ++ i.name ++ ".") (some d.sid)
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

/-- The initial value of signal `s`, as a node (`inits`, `initNodes`); the
bits without an initial value are 0. -/
def initNodeOf (s : Nat) : SM Nat := do
  let st ← get
  let w := ((st.net.sigs[s]?).map (·.width)).getD 1
  let (iv, im) := st.inits.getD s (0, 0)
  let c ← cnst (iv &&& im) w
  match st.initNodes.get? s with
  | some (n, nm) => orN (← andN n (← cnst nm w)) c
  | none => return c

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
    -- nothing drives these bits of a net with a pull
    let (pv, pm) := s.pulls.getD i (0, 0)
    for (lo, w) in runs (free &&& pm) sg.width do
      out := out.push ({ sig := i, lo, width := w, kind := .comb (← cnst ((pv >>> lo) &&& Rtl.mask w) w) } : Rtl.Driver)
    let free := free &&& (Rtl.mask sg.width ^^^ (pm &&& Rtl.mask sg.width))
    if free == 0 then continue
    -- a variable that is only initialized is a constant (a ROM)
    let (iv, im) := (s.inits.get? i).getD (0, 0)
    if free &&& im == free then
      for (lo, w) in runs free sg.width do
        out := out.push ({ sig := i, lo, width := w, kind := .comb (← cnst ((iv >>> lo) &&& Rtl.mask w) w) } : Rtl.Driver)
      continue
    -- with an initial value that is not a constant: it keeps that value
    let (_, nm) := (s.initNodes.get? i).getD (0, 0)
    if free &&& (im ||| nm) == free then
      for (lo, w) in runs free sg.width do
        let hold ← mk (.extract (← mk (.sig i) sg.width) lo) w
        out := out.push ({ sig := i, lo, width := w, kind := .reg (← zero1) true hold [] } : Rtl.Driver)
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

/-- `op` with the operands renamed by `r`. -/
def _root_.SV.Rtl.Op.mapArgs (r : Nat → Nat) (op : Op) : Op :=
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

/-! ## Combinational loops (for model checking)

The model checker takes the drivers as constraints, so that the signals
on a loop have any values that are consistent with their drivers
(`assign a = b; assign b = a;`).  As in the Verilog front end of EBMC, a
range of a signal that depends on itself through ranges of the same signal
only (`assign u[1:0] = ~u[1:0];`) is nondeterministic instead: the
constraint could have no solution. -/

/-- The nodes that node `x` depends on, up to the reads of signals; an
`extract` of a `sig` node is one read. -/
def coneOf (nodes : Array Node) (x : Nat) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array Nat := #[]
  let mut stack : List Nat := [x]
  -- each node is expanded once, and has its operands pushed once
  let steps := (List.range (x + 1)).foldl (fun n i =>
    n + 1 + ((nodes[i]?).map (·.op.args.length)).getD 0) 1
  for _ in [0:steps] do
    match stack with
    | [] => break
    | j :: rest =>
      stack := rest
      if seen.contains j then continue
      seen := seen.insert j
      out := out.push j
      let some nd := nodes[j]? | continue
      let isRead : Bool := match nd.op with
        | .extract a _ => (nodes[a]?).any (·.op matches .sig _)
        | _ => false
      unless isRead do stack := nd.op.args ++ stack
  return out

/-- The bits `(lo, width)` of signal `s` that node `nd` reads, if it is a
read of `s`. -/
def readOf (nodes : Array Node) (s : Nat) (nd : Node) : Option (Nat × Nat) :=
  match nd.op with
  | .sig t => if t == s then some (0, nd.width) else none
  | .extract a lo =>
    match (nodes[a]?).map Node.op with
    | some (.sig t) => if t == s then some (lo, nd.width) else none
    | _ => none
  | _ => none

/-- The vertices reachable from `k` in the graph `succ`. -/
def reachable (succ : Array (Array Nat)) (k : Nat) : Std.HashSet Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut stack := (succ[k]?.getD #[]).toList
  for _ in [0:succ.foldl (· + ·.size + 1) 1] do
    match stack with
    | [] => break
    | j :: rest =>
      stack := rest
      if seen.contains j then continue
      seen := seen.insert j
      stack := (succ[j]?.getD #[]).toList ++ stack
  return seen

/-- Replace, in the drivers `drivers` of signal `s`, the reads of a driven
range of `s` that depends on the range being driven. -/
def freeSelfReads (s : Nat) (drivers : Array Rtl.Driver) : SM (Array Rtl.Driver) := do
  let nodes := (← get).net.nodes
  let mut ks : Array Nat := #[]
  for k in [0:drivers.size] do
    if drivers[k]!.sig == s && drivers[k]!.kind matches .comb _ then ks := ks.push k
  let rootOf (k : Nat) : Nat := match drivers[k]!.kind with
    | .comb x => x
    | _ => 0
  let cones := ks.map fun k => coneOf nodes (rootOf k)
  let reads := cones.map fun c => c.filterMap fun j => do
    let (lo, w) ← readOf nodes s (← nodes[j]?)
    return (j, lo, w)
  -- driver `i` depends on the drivers of the ranges that it reads
  let succ := reads.map fun rs => (Array.range ks.size).filter fun i =>
    let d := drivers[ks[i]!]!
    rs.any fun (_, lo, w) => lo < d.lo + d.width && d.lo < lo + w
  let reach := (Array.range ks.size).map (reachable succ)
  let mut out := drivers
  for i in [0:ks.size] do
    if !(reach[i]!.contains i) then continue
    let mut subst : Std.HashMap Nat Nat := {}
    for (j, lo, w) in reads[i]! do
      let loops := (Array.range ks.size).any fun h =>
        let d := drivers[ks[h]!]!
        d.lo == lo && d.width == w && (h == i || reach[h]!.contains i)
      if loops then subst := subst.insert j (← freeNode w)
    if subst.isEmpty then continue
    for j in cones[i]!.qsort (· < ·) do
      if subst.contains j then continue
      let some nd := nodes[j]? | continue
      if nd.op.args.any (fun a => subst.getD a a != a) then
        subst := subst.insert j (← mk (nd.op.mapArgs fun a => subst.getD a a) nd.width)
    let x := rootOf ks[i]!
    out := out.modify ks[i]! fun d => { d with kind := .comb (subst.getD x x) }
  return out

/-- The combinational loops of the netlist with the drivers `drivers`: the
signals on them, or after them. -/
def loopSigs (drivers : Array Rtl.Driver) : SM (Array Nat) := do
  let net := (← get).net
  let d : Design := { name := "", nodes := net.nodes, sigs := net.sigs, drivers }
  if (Rtl.schedule d).2.isEmpty then return #[]
  let d := Rtl.splitDrivers d
  let n := d.nodes.size
  let mut seen : Std.HashSet Nat := {}
  let mut out := #[]
  for v in (Rtl.schedule d).2 do
    if v < n then continue
    let some dr := d.drivers[v - n]? | continue
    unless seen.contains dr.sig do
      seen := seen.insert dr.sig
      out := out.push dr.sig
  return out

/-- Report the combinational loops, and make the ranges of signals that
depend on themselves nondeterministic. -/
def relaxLoops (drivers : Array Rtl.Driver) : SM (Array Rtl.Driver) := do
  let sigs ← loopSigs drivers
  if sigs.isEmpty then return drivers
  let net := (← get).net
  let hidden : Std.HashSet Nat := (← get).hidden.foldl (·.insert ·) {}
  let names := sigs.toList.filterMap fun s =>
    if hidden.contains s then none else (net.sigs[s]?).map (·.name)
  swarn s!"combinational loop through {", ".intercalate names}: the values are nondeterministic"
  sigs.foldlM (fun ds s => freeSelfReads s ds) drivers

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
    if let some n := d.initNode then used := mark used n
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
  let nodes' := out.map fun nd => { nd with op := nd.op.mapArgs r }
  let drivers' := drivers.map fun d =>
    { d with kind := match d.kind with
      | .comb x => .comb (r x)
      | .reg c p x as => .reg (r c) p (r x) (as.map fun a => { a with cond := r a.cond, val := r a.val })
      | .latch en x => .latch (r en) (r x),
             initNode := d.initNode.map r }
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
  for d in src do
    match d with
    | .package p =>
      let sid ← newScope (p.name ++ "::") (some unitSid)
      modify fun s => { s with packages := s.packages ++ [(p.name, sid)], inst := p.name, pos := p.pos }
      let (ds, inits) ← withScope sid (declItems synFuel "" p.items)
      for (ag, ty, init) in inits do withScope sid (synthVarInit ag ty init)
      for d in ds do withScope d.sid (buildItem d.item)
    | _ => pure ()
  for (ag, ty, init) in uinits do withScope unitSid (synthVarInit ag ty init)
  for d in uds do withScope d.sid (buildItem d.item)
  buildInst synFuel top "" none
  resolveInits
  if (← get).mc.asserts then processProps
  let drivers ← mergeDrivers
  modify fun s => { s with inst := top.unit, pos := top.module.pos }
  let drivers ← if (← get).mc.nondet then relaxLoops drivers else pure drivers
  let nodeInits := (← get).initNodes
  let drivers ← drivers.mapM fun d => do
    if d.kind matches .comb _ then return d
    let some (_, nm) := nodeInits.get? d.sig | return d
    let m := Rtl.mask d.width
    let (_, im) := (← get).inits.getD d.sig (0, 0)
    -- the constant initial values are added below
    if (nm >>> d.lo) &&& m == 0 || ((nm ||| im) >>> d.lo) &&& m != m then return d
    return { d with initNode := some (← mk (.extract (← initNodeOf d.sig) d.lo) d.width) }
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
