/-
  The event scheduler (4.4, 4.5).

  Each time step runs the regions

    Active  → Inactive (#0) → NBA → (back to Active while events remain)
    → Postponed ($strobe, $monitor)

  and then advances to the earliest time in the time wheel.  Concurrent
  assertions sample their operands in the Preponed region: the value of a
  signal at the beginning of the time step is kept when it is first
  written (`State.prevVal`).  Assertion attempts are evaluated when the
  clocking event occurs, on those sampled values.
-/
import simulation.Build
import simulation.AssertLv

namespace SV.Sim

open SV

/-- The maximum number of continuations a process runs without
suspending (a zero-delay loop). -/
def maxProcSteps : Nat := 50000000

/-- The maximum number of rounds of the scheduler in one time step
(events run, region switches), and the maximum number of time steps
(README, "Limits").  Both fit in 32 bits, so that they are literals of
the compiled code. -/
def maxStepRounds : Nat := 4000000000
def maxTimeSteps : Nat := 4000000000

/-- The continuations of the running process, until it suspends or ends;
`fuel` is the number of continuations it may still run. -/
def runConts (scope : Nat) : Nat → SimM Unit
  | 0 => zeroDelay scope
  | fuel + 1 => do
    let s ← get
    if s.suspended || s.finished then return
    match s.stack with
    | [] => return
    | k :: rest =>
      set { s with stack := rest }
      execK k
      if fuel == 0 then zeroDelay scope
      runConts scope fuel
where
  zeroDelay (scope : Nat) : SimM Unit := do
    simError s!"process in '{(← get).scopes[scope]!.name}' runs without suspending (zero-delay loop?)"

/-- Run a process until it suspends or ends. -/
def runProc (pid tok : Nat) : SimM Unit := do
  let s ← get
  let p := s.procs[pid]!
  if p.status == .done || p.token != tok then return
  if p.flush then flushDeferred pid
  let s ← get
  set { s with cur := pid, stack := p.stack, scope := p.scope, locals := p.locals,
               suspended := false, funDepth := 0,
               procs := s.procs.modify pid fun p => { p with status := .ready, stack := [], flush := false } }
  -- the error after `maxProcSteps + 1` continuations
  runConts p.scope (maxProcSteps + 1)
  let s ← get
  let status := if s.suspended then PStatus.waiting else if s.stack.isEmpty then .done else .ready
  let st := if s.finished && status == .ready then .waiting else status
  let procs := s.procs.modify pid fun q =>
    { q with stack := s.stack, scope := s.scope, locals := s.locals, status := st }
  set { s with procs, stack := [], locals := [] }

def spawn (s : Stmt Ann) (sid : Nat) : SimM Unit := do
  let pid := (← get).procs.size
  modify fun st => { st with procs := st.procs.push { stack := [.stmt s], scope := sid, locals := [] } }
  pushActive (.run pid 0)

/-- Resume the process blocked by an `expect` statement (16.17), with the
pass or fail statement of its action block. -/
def resumeExpect (ca : CAssert) (s : Option (Stmt Ann)) : SimM Unit := do
  let some pid := ca.waiter | return
  modify fun st => { st with procs := st.procs.modify pid fun p =>
    { p with stack := (match s with | some x => [K.stmt x] | none => []) ++ p.stack } }
  wake pid

/-- A clock tick of a concurrent assertion (16.14). -/
def assertTick (aid : Nat) : SimM Unit := do
  modify fun s => { s with asserts := s.asserts.modify aid fun c => { c with tickQueued := false } }
  let ca := (← get).asserts[aid]!
  let t := ca.hist.size
  if t == 0 then
    let init ← withReadMode 2 (withCtx ca.scope [] (ca.sargs.mapM eval))
    modify fun s => { s with asserts := s.asserts.modify aid fun c => { c with argInit := init } }
  let row ← withReadMode 1 (withCtx ca.scope [] (ca.sargs.mapM eval))
  modify fun s => { s with asserts := s.asserts.modify aid fun c => { c with argHist := c.argHist.push row } }
  let disabled ← match ca.disableIff with
    | some d => do pure (isTrue (← withCtx ca.scope [] (eval d)))
    | none => pure false
  modify fun s => { s with svaCtx := some (aid, t) }
  let lrow ← try
      withReadMode 1 (withCtx ca.scope [] ((ca.leaves.zipIdx).mapM fun (e, k) => do
        -- leaves with local variables are evaluated for each thread (16.10)
        if ca.lvLeaf.contains k then pure false else pure (isTrue (← eval e))))
    catch e =>
      modify fun s => { s with svaCtx := none }
      throw e
  modify fun s => { s with svaCtx := none }
  -- an `expect` statement (16.17) starts one attempt, at the first tick
  -- after it is executed
  let start := !disabled && (ca.kind != .expect || ca.armed)
  modify fun s => { s with asserts := s.asserts.modify aid fun c =>
    { c with hist := c.hist.push lrow, armed := false,
             pending := if disabled then #[] else if start then c.pending.push t else c.pending } }
  let ca := (← get).asserts[aid]!
  let mut keep := #[]
  for i in ca.pending do
    match ← evalAttempt aid ca false (ca.kind == .cover || ca.kind == .coverSeq) i with
    | .pend => keep := keep.push i
    | .pass =>
      if let some id := ca.trigger then
        -- the end point of a match of a sequence in an event control
        let v ← readSig id
        writeSig id (.bv ((v.toBV 32).add (BV.ofNat 32 1)))
      else if ca.kind == .expect then resumeExpect ca ca.pass
      else if let some s := ca.pass then spawn s ca.scope
    | .fail =>
      if ca.kind == .cover || ca.kind == .coverSeq then continue
      modify fun s => { s with failures := s.failures + 1 }
      if ca.kind == .expect && ca.fail.isSome then resumeExpect ca ca.fail; continue
      match ca.fail with
      | some s => spawn s ca.scope
      | none =>
        if ca.kind == .expect then resumeExpect ca none
        let lbl := match ca.label with
          | some l => s!"assertion {l}"
          | none => "assertion"
        emit (← severityLine ca.pos.loc "Error" ca.scope s!"{lbl} failed")
  modify fun s => { s with asserts := s.asserts.modify aid fun c => { c with pending := keep } }

/-- The end of simulation (`$finish`, no more events, or the time
limit): the pending attempts of concurrent assertions are decided on the
complete trace; those of strong properties fail, those of weak ones do
not (16.12.15).  The failure actions run to completion, as `final`
procedures do; an `expect` statement does not resume its process. -/
def finishAsserts : SimM Unit := do
  modify fun s => { s with finished := false }
  for aid in [0:(← get).asserts.size] do
    let ca := (← get).asserts[aid]!
    if ca.pending.isEmpty || ca.kind == .cover || ca.kind == .coverSeq then continue
    modify fun s => { s with asserts := s.asserts.modify aid fun c => { c with pending := #[] } }
    for i in ca.pending do
      if (← evalAttempt aid ca true false i) != .fail then continue
      modify fun s => { s with failures := s.failures + 1 }
      match ca.fail with
      | some st =>
        let procs := (← get).procs
        let (sid, locals) := match ca.waiter with
          | some pid => (procs[pid]!.scope, procs[pid]!.locals)
          | none => (ca.scope, [])
        let pid ← newProc [.stmt st] sid
        modify fun s => { s with finished := false,
                                 procs := s.procs.modify pid fun p => { p with locals } }
        runProc pid 0
      | none =>
        let lbl := match ca.label with
          | some l => s!"assertion {l}"
          | none => "assertion"
        emit (← severityLine ca.pos.loc "Error" ca.scope s!"{lbl} failed")

def runEv (ev : Ev) : SimM Unit := do
  match ev with
  | .run pid tok => runProc pid tok
  | .assign aid => runAssign aid
  | .update r v => writeRef r v
  | .updateSig id v => writeSig id v
  | .atick aid => assertTick aid
  | .drive did v => driveSlot did v
  | .decay nid e => decayNet nid e
  | .delayed aid gen evs =>
    -- a propagation of a delayed continuous assignment (10.3.3), unless
    -- it was descheduled
    let some ca := (← get).assigns[aid]? | return
    if ca.gen != gen then return
    modify fun s => { s with assigns := s.assigns.modify aid fun c =>
      { c with sched := none, out := c.sched } }
    for ev in evs do
      match ev with
      | .update r v => writeRef r v
      | .updateSig id v => writeSig id v
      | .drive did v => driveSlot did v
      | _ => pure ()

/-- Execute a matured report of a deferred assertion (16.4.1): its action
as a new process (`now`: run it to completion), or the default failure
message. -/
def runReport (r : DReport) (now : Bool) : SimM Unit := do
  if r.fail then modify fun s => { s with failures := s.failures + 1 }
  match r.action with
  | some st =>
    let pid ← newProc [.stmt st, .popLocals true] r.scope
    modify fun s => { s with procs := s.procs.modify pid fun p => { p with locals := r.frame :: r.locals } }
    if now then runProc pid 0 else pushActive (.run pid 0)
  | none =>
    if r.fail then emit (← severityLine r.pos.loc "Error" r.scope "assertion failed")

/-- The Postponed region: the reports of final deferred assertions
(16.4.1), `$strobe` and `$monitor` (21.2.2, 21.2.3). -/
def postponed : SimM Unit := do
  -- the covergroups with `type_option.strobe` (19.7.1)
  Cov.sampleStrobed covHooks
  let s ← get
  if !s.deferred.isEmpty then
    let (fin, rest) := s.deferred.partition (·.final)
    set { s with deferred := rest }
    for r in fin do
      runReport r true
      if (← get).finished then return
  let s ← get
  let strobes := s.strobes
  modify fun s => { s with strobes := #[] }
  for m in strobes do
    let txt ← withCtx m.scope m.locals (formatArgs m.args m.radix)
    emit (txt ++ "\n")
  if !s.monitorOn then return
  for k in [0:s.monitors.size] do
    let m := (← get).monitors[k]!
    -- changes of `$time` do not trigger the monitor
    let vals ← withCtx m.scope m.locals (m.args.mapM fun a => match a with
      | .sysCall _ n _ => if n == "$time" || n == "$stime" || n == "$realtime" then pure Val.null else eval a
      | .empty _ => pure Val.null
      | a => eval a)
    if m.last.all (fun l => !(l == vals)) then
      let txt ← withCtx m.scope m.locals (formatArgs m.args m.radix)
      emit (txt ++ "\n")
      modify fun s => { s with monitors := s.monitors.modify k fun m => { m with last := some vals } }

/-- The regions of the current time step (4.4), until no events remain
in them or `$finish`; `fuel` is the number of rounds left. -/
def timeStep : Nat → SimM Unit
  | 0 => simError s!"a time step exceeds the limit of {maxStepRounds} scheduler rounds (zero-delay loop?)"
  | fuel + 1 => do
    let s ← get
    if s.finished then return
    if s.activeHead < s.active.size then
      let ev := s.active[s.activeHead]!
      set { s with activeHead := s.activeHead + 1 }
      runEv ev
      timeStep fuel
    else if !s.active.isEmpty then
      set { s with active := #[], activeHead := 0 }
      timeStep fuel
    else if !s.inactive.isEmpty then
      set { s with active := s.inactive, activeHead := 0, inactive := #[] }
      timeStep fuel
    else if !s.nba.isEmpty then
      set { s with nba := #[] }
      for ev in s.nba do runEv ev
      timeStep fuel
    else if s.deferred.any (!·.final) then
      -- Observed region: the pending reports of observed deferred
      -- assertions mature; their actions run in the Reactive region
      -- (16.4.1), which may lead to more events in the Active region
      let (obs, rest) := s.deferred.partition (!·.final)
      set { s with deferred := rest }
      for r in obs do runReport r false
      timeStep fuel
    else return

/-- The time steps, until no events remain, `$finish`, or the time limit;
`fuel` is the number of time steps left. -/
def timeSteps : Nat → SimM Unit
  | 0 => simError s!"the simulation exceeds the limit of {maxTimeSteps} time steps"
  | fuel + 1 => do
    timeStep maxStepRounds
    if (← get).finished then return
    postponed
    if (← get).finished then return
    let s ← get
    match s.wheel.minEntry? with
    | none => return
    | some (t, evs) =>
      if let some m := s.opts.maxTime then
        if t > m then return
      set { s with wheel := s.wheel.erase t, time := t, prevVal := {} }
      for ev in evs do
        match ev with
        -- the propagation of a continuous assignment is an active event
        | .update .. | .updateSig .. | .drive .. => pushNBA ev
        | ev => pushActive ev
      timeSteps fuel

/-- Run the scheduler until no events remain, `$finish`, or the time
limit. -/
def simulate : SimM Unit := timeSteps maxTimeSteps

/-- Run the `final` procedures (9.2.3). -/
def runFinals : SimM Unit := do
  let fs := (← get).finals
  modify fun s => { s with finished := false }
  for (st, sid) in fs do
    let pid ← newProc [.stmt st] sid
    runProc pid 0
    if (← get).procs[pid]!.status != .done then
      simError "a final procedure must not suspend (9.2.3)"

/-- A continuous assignment of a dynamically sized array to a fixed-size
one that does not have its size before time 0, e.g., as an `initial`
procedure allocates it.  The order of the events of time 0 is arbitrary
(4.7): it is evaluated after these procedures, as a size mismatch is an
error (7.6). -/
def sizeLater (ca : CAssign) : SimM Bool := do
  let dst := match ca.lhs with
    | .expr e _ => e.ann.self
    | .sig _ t => t
    | _ => .void
  unless dst matches .unpacked _ (.range _) do return false
  match ca.rhs with
  | .sig id _ => return (arrSizeError? (← readSig id) dst).isSome
  | .expr e sid =>
    if e.ann.self matches .unpacked _ (.range _) then return false
    -- a function may have side effects: it is only called once
    if e matches .call .. | .methodCall .. then return true
    return (arrSizeError? (← withCtx sid [] (eval e)) dst).isSome
  | _ => return false

/-- Build the model of the design hierarchy `tops` with the packages and
compilation-unit items of `src`, and run it.  Returns the warnings. -/
def runDesign (src : SourceText Ann) (tops : List InstNode)
    (specs : List (String × ClassDecl Ann) := []) (facts : Std.HashMap String ClassFacts := {}) :
    SimM (Array String) := do
  let unitSid ← newScope "$unit" none
  let rootSid ← newScope "$root" none
  -- time units (3.14.2.3): the declarations of the compilation unit, and
  -- the global time precision (3.14.3), the smallest precision of the
  -- design elements
  let cuItems := src.filterMap fun | .item i => some i | _ => none
  let cu := cuTimeOf cuItems
  let unitTS := timeScaleOf cuItems none cu
  let pg := src.foldl (fun pg d => match d with
    | .module m => min pg (timeScaleOf m.items m.timescale cu).2
    | .package p => min pg (timeScaleOf p.items p.timescale cu).2
    | .item _ => pg) unitTS.2
  modify fun s => { s with unitScope := unitSid, rootScope := rootSid, cuTime := cu, prec := pg,
                           cov := { s.cov with blockEvents := designBlockEvents src tops specs } }
  setTimeScale unitSid unitTS
  setTimeScale rootSid (pg, pg)
  let build : BM Unit := do
    -- the compilation unit and the packages (3.12.1, 26)
    for d in src do
      match d with
      | .item i =>
        declItems default unitSid unitSid "" [i]
      | .package p =>
        let sid ← newScope p.name (some unitSid)
        setTimeScale sid (timeScaleOf p.items p.timescale cu)
        modifyThe State fun s => { s with packages := s.packages.insert p.name sid }
        declItems default sid sid "" p.items (p.lifetime == some .automatic)
      | .module _ => pure ()
    let ds := (← getThe BuildSt).deferred
    modify fun b => { b with deferred := #[] }
    for d in ds do buildDeferred d
    for t in tops do
      let sid ← buildInst t none none
      declareIn rootSid t.unit (.scope sid)
    -- the specializations of parameterized classes (8.25), in the scope of
    -- their generic class
    for (key, cd) in specs do
      let g := (key.splitOn "#(").headD key
      if let some p := (← getThe BuildSt).classScopes.get? g then
        declClass p key { cd with name := key }
  -- the user-defined primitives (29)
  let udpDecls : Std.HashMap String Udp := src.foldl (fun m d =>
    match d with
    | .item (.udp u) => m.insert u.name u
    | _ => m) {}
  let ((), b) ← build.run { udpDecls, classFacts := facts }
  linkClasses
  for w in b.warnings do IO.eprintln s!"warning: {w}"
  -- the type options of the covergroup declarations (19.7.1)
  for (tid, m, lvl, e, sc) in (← get).cov.typeInits do
    if let some t := (Cover.typeOptionMembers lvl).lookup m then
      let v := convert (← withCtx sc [] (eval e)) e.ann.final t
      writeSig tid (Cov.optSet lvl true (← readSig tid) m v)
  -- variable initializers, before any process starts (6.8, 10.5)
  for (id, init, sid) in b.inits do
    -- the initializer of a static property of a class that cannot be
    -- simulated (a specialization with a method whose body could not be
    -- checked, 8.25) is an error when the class is used
    try
      let v ← withCtx sid [] (eval init)
      writeSig id (← convertTo v init.ann.final (← get).sigs[id]!.ty)
    catch e =>
      let msg := toString e
      match ((← get).scopes[sid]!).cls with
      | some k =>
        if msg.startsWith "unsupported:" then
          let why := s!"class '{k}' cannot be simulated: initializing its static property failed: {msg}"
          modify fun s => { s with brokenClasses := s.brokenClasses.insertIfNew k why }
        else throw e
      | none => throw e
  -- net delays (6.6, 10.3.3): added to the delays of the drivers of the
  -- net; the drivers with a delay of nets are x until their first
  -- propagation
  let bit1 : Ty := Ty.logic true false []
  let mut xInit : Array (Nat × Ty) := #[]
  for aid in [0:(← get).assigns.size] do
    let ca := (← get).assigns[aid]!
    if ca.bidir then continue
    match ca.lhs with
    | .pca .. | .none => continue
    | _ => pure ()
    let ps ← if b.netDelays.isEmpty && ca.delay.isEmpty then pure #[]
      else try lhsParts ca catch _ => pure #[]
    let nd := ps.findSome? fun p => p.tgt.bind fun (sg, _) => b.netDelays.get? sg
    if let some (ds, sid) := nd then
      modify fun s => { s with assigns := s.assigns.modify aid fun c =>
        { c with netDelay := ds, netDelayScope := sid } }
    if ca.delay.isEmpty && nd.isNone then continue
    let vty : Ty := match ca.rhs with
      | .expr e _ => e.ann.final
      | .sig _ ty => ty
      | .udp .. | .gate .. | .sw .. => bit1
      | _ => .void
    let st ← get
    if vty.isIntegral && !ps.isEmpty &&
        ps.all (fun p => p.tgt.any fun (sg, _) => (st.sigs[sg]?.map (·.isNet)).getD false) then
      xInit := xInit.push (aid, vty)
  -- the drivers of nets (6.6, 28.12)
  setupNets b
  for (aid, vty) in xInit do
    let ca := (← get).assigns[aid]!
    assignNow ca (.bv (BV.allX vty.width)) vty none
  -- sensitivity of continuous assignments and assertion clocks
  let st ← get
  for aid in [0:st.assigns.size] do
    let ca := st.assigns[aid]!
    if let .udp uid ins sid := ca.rhs then
      -- the inputs of a UDP instance, for the order of their changes
      for (t, k) in ins.zipIdx do
        for id in (← withCtx sid [] (exprSigs t.e)).eraseDups do
          modify fun s => { s with watchers := s.watchers.modify id fun l => .udpIn aid uid k :: l }
      continue
    let sens ← match ca.rhs with
      | .expr e sid => withCtx sid [] (exprSigs e)
      | .sig id _ => pure [id]
      | .gate _ ins sid => do pure (← withCtx sid [] (ins.mapM (exprSigs ·.e))).flatten
      | .sw _ d ctl sid => do pure (← withCtx sid [] ((d :: ctl).mapM (exprSigs ·.e))).flatten
      | .tranCtl _ c sid => withCtx sid [] (exprSigs c.e)
      | _ => pure []
    for id in sens.eraseDups do
      modify fun s => { s with watchers := s.watchers.modify id fun l => .assign aid :: l }
  for aid in [0:st.asserts.size] do
    let ca := st.asserts[aid]!
    let mut sens := []
    for ev in ca.clock do sens := sens ++ (← withCtx ca.scope [] (exprSigs ev.e))
    for id in sens.eraseDups do
      modify fun s => { s with watchers := s.watchers.modify id fun l => .aclock aid :: l }
    if let some d := ca.disableIff then
      for id in (← withCtx ca.scope [] (exprSigs d)).eraseDups do
        modify fun s => { s with watchers := s.watchers.modify id fun l => .adisable aid :: l }
  modify fun s => { s with prevVal := {} }
  for aid in [0:(← get).asserts.size] do
    let ca := (← get).asserts[aid]!
    let olds ← ca.clock.mapM fun ev => withCtx ca.scope [] (eval ev.e)
    modify fun s => { s with asserts := s.asserts.modify aid fun c => { c with clockOld := olds } }
  -- time 0: continuous assignments, then the processes; `always_comb` and
  -- `always_latch` start after the `initial` and `always` procedures
  -- (9.2.2.2, 9.2.2.3)
  let mut late := #[]
  for aid in [0:(← get).assigns.size] do
    modify fun s => { s with assigns := s.assigns.modify aid fun c => { c with pending := true } }
    if ← sizeLater (← get).assigns[aid]! then late := late.push aid else pushActive (.assign aid)
  let isComb (p : Proc) := p.stack.any (· matches .combK ..)
  let procs := (← get).procs
  for pid in [0:procs.size] do unless isComb procs[pid]! do pushActive (.run pid 0)
  for aid in late do pushActive (.assign aid)
  for pid in [0:procs.size] do if isComb procs[pid]! then pushActive (.run pid 0)
  simulate
  finishAsserts
  runFinals
  -- the coverage report (`svsim --coverage`)
  if (← get).cov.report then emit (← Cov.report covHooks)
  return b.warnings

end SV.Sim
