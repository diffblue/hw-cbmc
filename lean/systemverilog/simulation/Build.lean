/-
  Construction of the simulation model from the design hierarchy: runtime
  scopes, signals, processes, continuous assignments, port connections
  (23.3.3), and concurrent assertions (16.14).

  Declarations are handled first in each scope (in source order: parameters
  are evaluated as they are met); instances, processes and assignments are
  created afterwards, so that port connections can refer to nets and
  variables declared after the instance.  A port connected to a whole net
  or variable of the same width is collapsed with it (the port and the
  connected signal are the same object); other connections become
  continuous assignments in the direction of the port.
-/
import simulation.Exec
import simulation.Elaborate

namespace SV.Sim

open SV

structure Deferred where
  sid    : Nat
  instSid : Nat
  node   : InstNode
  /-- the children of `node`, by `relPath` -/
  kids   : Std.HashMap String InstNode := {}
  pre    : String
  item   : Item Ann
  deriving Inhabited

structure BuildSt where
  deferred : Array Deferred := #[]
  inits    : Array (Nat × Expr Ann × Nat) := #[]
  /-- warnings about constructs that are not simulated -/
  warnings : Array String := #[]
  /-- the user-defined nettypes with a resolution function (6.6.7) -/
  resolvedNettypes : List String := []
  /-- named sequences without formals, by scope, for `@s` (9.4.2.4) -/
  seqDecls : List ((Nat × String) × SvaDecl Ann) := []
  /-- the signals of nets of the net types with a resolution (6.6) -/
  netKinds : Array (Nat × NetKind) := #[]
  /-- the bidirectional switches (28.8): terminals, kind (`TranSw.kind`),
  control and the value that turns it on, scope -/
  tranDefs : Array (GTerm × GTerm × Nat × Option (GTerm × Nat) × Nat) := #[]
  /-- the user-defined primitives (29), and their compiled tables -/
  udpDecls : Std.HashMap String Udp := {}
  udpTblIdx : Std.HashMap String Nat := {}
  /-- the nets declared with a net delay (6.6, 10.3.3): the delays and
  the scope of the declaration -/
  netDelays : Std.HashMap Nat (List (Expr Ann) × Nat) := {}
  /-- the scope in which each class is declared (8) -/
  classScopes : Std.HashMap String Nat := {}
  /-- the base class and the parameter values of the classes (8.25) -/
  classFacts : Std.HashMap String ClassFacts := {}
  deriving Inhabited

abbrev BM := StateT BuildSt SimM

def newScope (name : String) (parent : Option Nat) (instParent : Option Nat := none)
    (unit : Option String := none) : SimM Nat := do
  let s ← get
  let id := s.scopes.size
  -- the time unit and precision of the enclosing scope (3.14.2.3)
  let sc : ScopeR := { name, parent, instParent, unit }
  let sc := match parent.bind (s.scopes[·]?) with
    | some p => { sc with tu := p.tu, tp := p.tp, uSteps := p.uSteps, pSteps := p.pSteps,
                          uPrec := p.uPrec }
    | none => sc
  set { s with scopes := s.scopes.push sc }
  return id

/-- Set the time unit and precision of a scope. -/
def setTimeScale (sid : Nat) (up : Int × Int) : SimM Unit := modify fun s =>
  let (u, p) := up
  { s with scopes := s.scopes.modify sid fun sc =>
    { sc with tu := u, tp := p, uSteps := 10 ^ (u - s.prec).toNat,
              pSteps := 10 ^ (p - s.prec).toNat, uPrec := pow10F (u - p) } }

def declareIn (sid : Nat) (n : String) (e : Ent) : SimM Unit := modify fun s =>
  { s with scopes := s.scopes.modify sid fun sc => { sc with names := sc.names.insert n e } }

def hasName (sid : Nat) (n : String) : SimM Bool := do
  return ((← get).scopes[sid]!).names.contains n

def newProc (stack : List K) (sid : Nat) : SimM Nat := do
  let s ← get
  let pid := s.procs.size
  set { s with procs := s.procs.push { stack, scope := sid, locals := [] } }
  return pid

def warn (msg : String) : BM Unit := modify fun b => { b with warnings := b.warnings.push msg }

/-! ### Static storage (6.21)

Variables of static subroutines and blocks are static: they are allocated
once per instance of their scope, before time 0, and keep their values
between calls and entries.  Their initializers run once, with the
initializers of the module variables (6.8).  The subroutines and the
procedural code of each instance are rewritten: a static variable
declaration gets the marker initializer `staticRef id` of its storage,
which `declLocals` binds instead of allocating a new variable.  The
formals and the result variable of a static subroutine are static
(13.3.1, 13.4.1); `bindArgs` and `callFunction` find their storage in the
scope `NAME()` of the subroutine.  Named blocks and subroutines with
static variables get a runtime scope, for hierarchical references
(23.6). -/

/-- Is the variable declaration static?  Explicit `static`/`automatic`,
otherwise the lifetime of the enclosing subroutine or block (`auto`). -/
def isStaticDecl (auto : Bool) (lt : Option Lifetime) : Bool :=
  lt == some .static || (lt.isNone && !auto)

/-- Allocate the static variables among `ds` in scope `sid` and mark
their declarations. -/
def staticDecls (sid : Nat) (auto : Bool) (ds : List (Decl Ann)) : BM (List (Decl Ann)) :=
  ds.mapM fun d => do
    match d with
    | .var c lt dt items =>
      if !isStaticDecl auto lt then return d
      let items' ← items.mapM fun x => do
        let id ← allocStatic x.name x.ann.self
        declareIn sid x.name (.sig id)
        if let some init := x.init then
          modify fun b => { b with inits := b.inits.push (id, init, sid) }
        pure { x with init := some (staticRef id x.ann) }
      return .var c (some .static) dt items'
    | d => return d

/-- The resolution of nets of type `nt` (6.6), if it is not that of
`wire`; for `trireg`, the charge strength (28.15.2) and the charge decay
time, the third delay (28.16.2). -/
def netKindOf (sid : Nat) (nt : NetType) (st : Strength) (delay : List (Expr Ann)) :
    BM (Option NetKind) := do
  match nt with
  | .wand | .triand => return some .wand
  | .wor | .trior => return some .wor
  | .tri0 => return some .tri0
  | .tri1 => return some .tri1
  | .supply0 => return some .supply0
  | .supply1 => return some .supply1
  | .trireg =>
    let decay ← match delay[2]? with
      | some e => do pure (some (← withCtx sid [] (delayValue e)))
      | none => pure none
    return some (.trireg (chargeLvl st.charge) decay)
  | _ => return none

def pushAssign (ca : CAssign) : BM Unit :=
  modifyThe State fun s => { s with assigns := s.assigns.push ca }

/-- The number of instances of an array of gate or UDP instances
(28.3.5). -/
def instCount (sid : Nat) (i : GateInst Ann) : BM Nat := do
  match i.range with
  | some (m, l) =>
    let vm ← withCtx sid [] (eval m)
    let vl ← withCtx sid [] (eval l)
    let a := (valInt? vm m.ann.final.signed).getD 0
    let b := (valInt? vl l.ann.final.signed).getD 0
    return (a - b).natAbs + 1
  | none => return 1

/-- Declarations of nets, variables and parameters (6.5–6.8, 6.20). -/
def declDecl (sid : Nat) (d : Decl Ann) : BM Unit := do
  match d with
  | .var _ _ _ ds =>
    for x in ds do
      if ← hasName sid x.name then
        -- a variable declaration of a port (23.2.2.1)
        if let some init := x.init then
          if let some (.sig id) := ((← getThe State).scopes[sid]!).names.get? x.name then
            modify fun b => { b with inits := b.inits.push (id, init, sid) }
        continue
      let ty := x.ann.self
      let id ← allocSig x.name ty false (defaultVal ty)
      declareIn sid x.name (.sig id)
      if let some init := x.init then
        modify fun b => { b with inits := b.inits.push (id, init, sid) }
  | .nettype _ n r _ =>
    if r.isSome then modify fun b => { b with resolvedNettypes := n :: b.resolvedNettypes }
  | .net .interconnect .. => unsupported "interconnect nets (6.6.8)"
  | .net nt st _ delay ds =>
    -- a net of a user-defined nettype without a resolution function has
    -- at most one driver and the initial value of its data type (6.6.7,
    -- 6.7.3)
    let user := nt matches .user ..
    if let .user _ n := nt then
      if (← get).resolvedNettypes.contains n then
        unsupported s!"nets of the nettype '{n}' with a resolution function (6.6.7)"
    -- the resolution of the net type (6.6)
    let kind? ← netKindOf sid nt st delay
    for x in ds do
      let id ← match ((← getThe State).scopes[sid]!).names.get? x.name with
        | some (.sig id) => pure id
        | _ => do
          let ty := x.ann.self
          let id ← allocSig x.name ty true (defaultVal ty !user)
          declareIn sid x.name (.sig id)
          pure id
      if let some k := kind? then modify fun b => { b with netKinds := b.netKinds.push (id, k) }
      -- a net delay (10.3.3); the third delay of a `trireg` is its charge
      -- decay time (28.16.2)
      if x.init.isNone && !delay.isEmpty then
        let ds := if nt matches .trireg then delay.take 2 else delay
        modify fun b => { b with netDelays := b.netDelays.insert id (ds, sid) }
      if let some init := x.init then
        -- a net declaration assignment is a continuous assignment (10.3.1)
        -- with the drive strength of the declaration (10.3.4)
        let ty := (← getThe State).sigs[id]!.ty
        let strength := if st.charge.isSome then {} else st
        pushAssign
          { lhs := .sig id ty, rhs := .expr init sid, delay, strength }
  | .param _ _ ds =>
    for x in ds do
      let ty := x.ann.self
      let v ← match x.init with
        | some init => do
          let v ← withCtx sid [] (eval init)
          pure (convert v init.ann.final ty)
        | none => pure (defaultVal ty)
      declareIn sid x.name (.const v ty)
  | _ => pure ()

/-- The port connections of an instance, indexed by port: the named
connections (`.p(e)`, or `.p` with `true`; the first one of each name),
the ordered ones, and whether there is a `.*`. -/
structure ConnIndex where
  named : Std.HashMap String (Bool × Option (Expr Ann)) := {}
  ordered : Array (Option (Expr Ann)) := #[]
  wildcard : Bool := false

def ConnIndex.of (conns : List (PortConn Ann)) : ConnIndex :=
  conns.foldl (fun ix c => match c with
    | .named n e => { ix with named := ix.named.insertIfNew n (false, e) }
    | .namedImplicit n => { ix with named := ix.named.insertIfNew n (true, none) }
    | .ordered e => { ix with ordered := ix.ordered.push e }
    | .wildcard => { ix with wildcard := true }) {}

/-- The connection of the `idx`-th port `name` of an instance. -/
def findConn (ix : ConnIndex) (idx : Nat) (name : String) (portTy : Ty) :
    Option (Expr Ann) :=
  match ix.named.get? name with
  | some (false, e) => e
  | some (true, _) => some (.ident ⟨portTy, portTy⟩ none name)
  | none =>
    if !ix.ordered.isEmpty then (ix.ordered[idx]?).bind id
    else if ix.wildcard then some (.ident ⟨portTy, portTy⟩ none name)
    else none

/-- The signal denoted by a whole-signal expression, if any. -/
def wholeSig? (e : Expr Ann) : SimM (Option Nat) := do
  match e with
  | .ident _ s n =>
    match ← resolve s n with
    | some (.sig id) => return some id
    | _ => return none
  | .member _ b _ =>
    if isScopeTy b.ann.self then
      match ← resolveHier e with
      | .ent (.sig id) => return some id
      | _ => return none
    else return none
  | _ => return none

structure CompSt where
  leaves : Array (Expr Ann) := #[]
  sargs  : Array (Expr Ann) := #[]
  /-- local variables (16.10): the local variables in scope with the name
  of their signal; the signals; the leaves that depend on them; whether
  expressions are rewritten for evaluation with local variables -/
  lvNames : List (String × String) := []
  slots  : Array Nat := #[]
  lvIdx  : Array Nat := #[]
  lvOn   : Bool := false
  deriving Inhabited

abbrev CompM := StateT CompSt (ExceptT String SimM)

def cfail (msg : String) : CompM α := throwThe String msg

def constNatS (sid : Nat) (e : Expr Ann) : SimM Nat := do
  let v ← withCtx sid [] (eval e)
  return ((valInt? v e.ann.final.signed).getD 0).toNat

def srange (sid : Nat) (r : SRange Ann) : CompM (Nat × Option Nat) := do
  let lo ← constNatS sid r.lo
  match r.hi with
  | none => return (lo, some lo)
  | some none => return (lo, none)
  | some (some h) => return (lo, some (← constNatS sid h))

-- the compiler needs more than the default for this block
set_option maxHeartbeats 2000000

/-! ### Covergroups (Clause 19) -/

mutual
/-- Do the items `is` have a covergroup with a block event (19.3), also
in generate constructs and classes? -/
def itemsBlockEvents : Nat → List (Item Ann) → Bool
  | 0, _ => false
  | fuel + 1, is => is.any fun
    | .covergroup cg => (cg.event matches .block _)
    | .genRegion xs | .genBlock (.mk _ xs) | .genFor _ _ _ _ _ (.mk _ xs) => itemsBlockEvents fuel xs
    | .genIf _ (.mk _ t) e =>
      itemsBlockEvents fuel t || match e with
        | some (.mk _ xs) => itemsBlockEvents fuel xs
        | none => false
    | .genCase _ cs => cs.any fun | .mk _ (.mk _ xs) => itemsBlockEvents fuel xs
    | .classDecl c => classBlockEvents fuel c
    | _ => false

/-- `itemsBlockEvents` of a class: its embedded covergroups (19.4). -/
def classBlockEvents : Nat → ClassDecl Ann → Bool
  | 0, _ => false
  | fuel + 1, c => c.items.any fun
    | .covergroup cg => (cg.event matches .block _)
    | .cls d => classBlockEvents fuel d
    | _ => false
end

/-- Does the design have a covergroup with a block event (19.3)?  Then
named blocks and subroutine calls are watched (`Cov.St.blockEvents`). -/
def designBlockEvents (src : SourceText Ann) (tops : List InstNode)
    (specs : List (String × ClassDecl Ann)) : Bool :=
  -- (the bounds are beyond any nesting of the design)
  let rec inst : Nat → InstNode → Bool
    | 0, _ => false
    | fuel + 1, n => itemsBlockEvents 4096 n.module.items || n.children.any (inst fuel)
  src.any (fun
    | .module m => itemsBlockEvents 4096 m.items
    | .package p => itemsBlockEvents 4096 p.items
    | .item i => itemsBlockEvents 4096 [i]) ||
  tops.any (inst 4096) || specs.any (classBlockEvents 4096 ·.2)

/-- A covergroup declared in scope `sid` (19.3) as classes of the
simulator: the covergroup with the key `key` and each of its coverpoints
and crosses `x` with the key `key::x`.  An object has the property
`option`, and a covergroup a property for each coverpoint and cross;
`type_option` is a static property of the class; the methods of 19.8
are functions whose bodies call the simulator (`Fuel.covCall`).  The
scope of the covergroup class, a child of `sid`, is the scope in which
the expressions of the covergroup are evaluated.

A covergroup that is not embedded in a class is declared in every scope
that declares it (in each instance of its module): its key is the name
of its scope, and the scope `sid` has it under the name `covergroup K`,
with the class `K` of the type checker that denotes it (`coverKey?`).  `owner` is the class of an embedded covergroup (19.4),
which is declared once, as its class. -/
def declCovergroup (sid : Nat) (key : String) (owner : Option String) (cg : Covergroup Ann) :
    BM Unit := do
  if (← getThe State).classes.contains key then return
  let parent := (← getThe State).scopes[sid]!
  let call (name : String) (ret : Ty) : Expr Ann := .sysCall (Ann.same ret) name []
  let fn (name : String) (ret : Ty) (ports : List (TfPort Ann)) (native : String) : Subroutine Ann :=
    { isTask := false, lifetime := some .automatic,
      ret := if ret matches .void then .void else .real .real, name, ports, decls := [],
      body := if ret matches .void then [.expr (call native .void) false]
        else [.ret default (some (call native ret))],
      ann := Ann.same ret }
  let port (dir : Dir) (n : String) (dt : DataType Ann) (t : Ty) : TfPort Ann :=
    { dir, dt, d := { name := n, udims := [], init := none, ann := Ann.same t } }
  let counts := [port .ref "covered_bins" (.atom .int none) Ty.int,
                 port .ref "total_bins" (.atom .int none) Ty.int]
  let real : Ty := .real .real
  -- a class of the covergroup: its scope, `type_option`, the methods
  let mkClass (k scopeName : String) (lvl : CoverLevel) (props : Array PropR)
      (extra : List (Subroutine Ann)) : BM (Nat × Nat) := do
    let csid ← newScope scopeName (some sid)
    modifyThe State fun s => { s with scopes := s.scopes.modify csid fun sc => { sc with cls := some k } }
    let tid ← allocSig "type_option" (Cover.optionTy lvl true) false (Cov.optDefault lvl true)
    declareIn csid "type_option" (.sig tid)
    let fs : List (Subroutine Ann × Bool) :=
      [(fn "get_coverage" real counts s!"$covergroup:get_coverage:{k}", true),
       (fn "get_inst_coverage" real counts "$covergroup:get_inst_coverage", false),
       (fn "start" .void [] "$covergroup:start", false),
       (fn "stop" .void [] "$covergroup:stop", false)] ++ extra.map (·, false)
    let mut meths : Std.HashMap String MethR := {}
    for (f, static) in fs do
      meths := meths.insert f.name { f, quals := { isStatic := static } }
      declareIn csid f.name (.subr f csid)
    let own : Array PropR := #[{ owner := k, name := "option", ty := Cover.optionTy lvl false }] ++ props
    let cr : ClassR :=
      { name := k, base := none, scope := csid, ownProps := own, methods := meths, layout := own,
        vis := own.zipIdx.foldl (fun m (p, j) => m.insert p.name j) {}, linked := true,
        cover := true }
    modifyThe State fun s => { s with classes := s.classes.insert k cr }
    return (csid, tid)
  let items := Cov.itemsOf cg
  let samplePorts := match cg.event with
    | .sample ps => ps
    | _ => []
  let (csid, tid) ← mkClass key (parent.name ++ "." ++ cg.name) .group
    (items.toArray.map fun (n, _) => { owner := key, name := n, ty := .cls (key ++ "::" ++ n) })
    [fn "sample" .void samplePorts "$covergroup:msample",
     fn "set_inst_name" .void [port .input "name" .string .string] "$covergroup:set_inst_name"]
  -- the values of the type options of the declaration (19.7.1), set
  -- before the simulation starts
  let mut inits : Array (Nat × String × CoverLevel × Expr Ann × Nat) := #[]
  for it in cg.items do
    if let .option o := it then
      if o.isType then inits := inits.push (tid, o.name, .group, o.value, csid)
  for (n, lvl) in items do
    let (_, itid) ← mkClass (key ++ "::" ++ n) (parent.name ++ "." ++ cg.name ++ "." ++ n) lvl #[] []
    for it in cg.items do
      let opts : List (CovOption Ann) := match it with
        | .point cp =>
          if cp.name == n then cp.items.filterMap fun | .option o => some o | _ => none else []
        | .cross x =>
          if x.name == n then x.body.filterMap fun | .option o => some o | _ => none else []
        | .option _ => []
      for o in opts do
        if o.isType then inits := inits.push (itid, o.name, lvl, o.value, csid)
  let tcKey := match cg.ann.self with
    | .cls k => k
    | _ => key
  if owner.isNone then declareIn sid ("covergroup " ++ tcKey) (.scope csid)
  modifyThe State fun s =>
    let cov := s.cov
    { s with cov := { cov with
        types := cov.types.insert key { key, tcKey, name := cg.name, decl := cg, scope := csid, owner },
        order := cov.order.push key,
        byTc := cov.byTc.insert tcKey ((cov.byTc.getD tcKey #[]).push key),
        typeInits := cov.typeInits ++ inits } }

/-- The clocking event of a property declaration, which is inside the
declarations of its local variables (16.10). -/
def hoistClock : Sva Ann → Option (List (EventExpr Ann) × Sva Ann)
  | .clocked (.event evs) q => some (evs, q)
  | .locals ds q => (hoistClock q).map fun (evs, q') => (evs, .locals ds q')
  | _ => none

namespace BFuel

mutual

/-- Rewrite the static variable declarations of the blocks of `s`;
`sid` is the runtime scope of the enclosing named block, subroutine, or
instance. -/
def staticStmt (fuel : Nat) (sid : Nat) (auto : Bool) (s : Stmt Ann) : BM (Stmt Ann) := do
  let fuel + 1 := fuel | outOfFuel
  let go := (staticStmt fuel) sid auto
  match s with
  | .block name par decls body =>
    let hasStatic := decls.any fun | .var _ lt _ _ => isStaticDecl auto lt | _ => false
    if name.isNone && !hasStatic then
      return .block name par decls (← body.mapM go)
    let sc := (← getThe State).scopes[sid]!
    let child ← newScope (sc.name ++ "." ++ name.getD "$block") (some sid)
    if let some n := name then
      unless ← hasName sid n do declareIn sid n (.scope child)
    let decls' ← staticDecls child auto decls
    let body ← body.mapM ((staticStmt fuel) child auto)
    -- a named block that a block event of a covergroup may name (19.3):
    -- its runtime scope, as the marker that `Fuel.execStmt` reads
    -- (`coverMark?`)
    let body := if name.isSome && (← getThe State).cov.blockEvents then
        .expr (.sysCall (Ann.same .void) s!"$coverblock:{child}" []) false :: body
      else body
    return .block name par decls' body
  | .ifStmt q c t e =>
    return .ifStmt q c (← go t) (← match e with | some e => some <$> go e | none => pure none)
  | .caseStmt q k ins e items =>
    return .caseStmt q k ins e (← items.mapM fun | .mk ls b => do pure (.mk ls (← go b)))
  | .randcase items => return .randcase (← items.mapM fun | .mk ls b => do pure (.mk ls (← go b)))
  | .forLoop i c st b => return .forLoop i c st (← go b)
  | .whileLoop c b => return .whileLoop c (← go b)
  | .doWhile b c => return .doWhile (← go b) c
  | .repeatLoop n b => return .repeatLoop n (← go b)
  | .forever b => return .forever (← go b)
  | .timed ctl b => return .timed ctl (← go b)
  | .wait c b => return .wait c (← go b)
  | .foreach a vs b => return .foreach a vs (← go b)
  | s => return s
termination_by structural fuel

/-- Static storage of a subroutine declared in scope `sid` (`dflt`: the
default lifetime of the unit is automatic). -/
def staticSubr (fuel : Nat) (sid : Nat) (dflt : Bool) (f : Subroutine Ann) : BM (Subroutine Ann) := do
  let fuel + 1 := fuel | outOfFuel
  let auto := f.lifetime == some .automatic || (f.lifetime.isNone && dflt)
  let sc := (← getThe State).scopes[sid]!
  let child ← newScope (sc.name ++ "." ++ f.name) (some sid)
  if !auto then
    for p in f.ports do
      declareIn child p.d.name (.sig (← allocStatic p.d.name p.d.ann.self))
    let retTy := f.ann.self
    if !f.isTask && !(retTy matches .void) then
      declareIn child f.name (.sig (← allocStatic f.name retTy))
  let decls ← staticDecls child auto f.decls
  let body ← f.body.mapM ((staticStmt fuel) child auto)
  if !auto || !((← getThe State).scopes[child]!).names.isEmpty then
    declareIn sid (f.name ++ "()") (.scope child)
  return { f with decls, body }

/-- Subroutines of a scope are visible before their declaration. -/
def predeclare (fuel : Nat) (sid : Nat) (dflt : Bool) (is : List (Item Ann)) : BM Unit := do
  let fuel + 1 := fuel | outOfFuel
  for it in is do
    match it with
    | .subroutine f => declareIn sid f.name (.subr (← (staticSubr fuel) sid dflt f) sid)
    -- an imported subroutine has no SystemVerilog body; a call is
    -- unsupported (35.5)
    | .dpiImport _ _ _ _ f => declareIn sid f.name (.subr { f with name := "DPI:" ++ f.name } sid)
    | .genRegion is => (predeclare fuel) sid dflt is
    | _ => pure ()
termination_by structural fuel

/-- A class declared in scope `sid` (8.2) under the name `key` (`C::D` for
a class `D` nested in `C`, 8.23): its scope, with the static properties
(`declDecl`), the methods and the parameters; the non-static properties
and the constructor are linked by `linkClasses`.  A class declared more
than once (in several instances of a module) is the first one. -/
def declClass (fuel : Nat) (sid : Nat) (key : String) (c : ClassDecl Ann) : BM Unit := do
  let fuel + 1 := fuel | outOfFuel
  modify fun b => { b with classScopes := b.classScopes.insertIfNew key sid }
  -- a class with type parameters is simulated by its specializations
  -- (`Sim.runDesign`), whose bodies are checked with the parameter values
  if c.params.any (· matches .typeParam ..) then return
  if (← getThe State).classes.contains key then return
  let parent := (← getThe State).scopes[sid]!
  let className := TC.classDisplayName key
  let csid ← newScope (parent.name ++ "." ++ className) (some sid)
  modifyThe State fun s => { s with scopes := s.scopes.modify csid fun sc => { sc with cls := some key } }
  -- a base class that is a specialization of a parameterized class is not
  -- simulated: it gets a name that no class has
  let facts := ((← get).classFacts.get? key).getD {}
  let base := match facts.base with
    | some b => some b
    | none => c.base.map fun (b, ps) => if ps.isEmpty then b else b ++ "#(...)"
  -- the parameters of the class (8.25)
  for (n, v, t) in facts.consts do declareIn csid n (.const v t)
  let mut own : Array PropR := #[]
  let mut meths : Std.HashMap String MethR := {}
  for it in c.items do
    match it with
    | .prop q d =>
      match d with
      | .var _ lt _ items =>
        if q.isStatic || lt == some .static then declDecl csid d
        else
          for x in items do
            own := own.push { owner := key, name := x.name, ty := x.ann.self, init := x.init }
      | d => declDecl csid d
    | .method q f =>
      -- a method whose body could not be checked (`ClassDecl.stubs`), or
      -- that is not simulated: the methods of the class `process` of the
      -- package `std` (9.7)
      let why :=
        if parent.name == "std" && key == "std::process" then some "the class process is not simulated (9.7)"
        else if (c.stubs.getD []).contains f.name then
          some "its body cannot be checked for this specialization of a parameterized class (8.25)"
        else none
      let f := match why with
        | some w => { f with body := [.expr (.sysCall (Ann.same .void)
            s!"$unsupported:the method '{key}::{f.name}': {w}" []) false] }
        | none => f
      let f' ← (staticSubr fuel) csid true f
      meths := meths.insert f.name { f := f', quals := q }
      declareIn csid f.name (.subr f' csid)
    | .proto q f =>
      meths := meths.insert f.name { f, quals := { q with isPure := true } }
      declareIn csid f.name (.subr f csid)
    | .constraint .. => pure ()
    | .cls icd => (declClass fuel) csid (key ++ "::" ++ icd.name) icd
    | .covergroup cg =>
      -- an embedded covergroup (19.4): a property of its covergroup type
      let ck := key ++ "::" ++ cg.name
      declCovergroup csid ck (some key) cg
      own := own.push { owner := key, name := cg.name, ty := .cls ck }
  let ifaces ← c.implements.mapM fun (i, _) => do
    pure (classRefKey parent.name i (← getThe BuildSt).classFacts)
  let cr : ClassR :=
    { name := key, base, ifaces, isAbstract := c.isVirtual,
      isInterface := c.isInterface, scope := csid, baseArgs := c.baseArgs, ownProps := own,
      methods := meths }
  modifyThe State fun s => { s with classes := s.classes.insert key cr }
termination_by structural fuel

/-- The internal key of a class declaration in a runtime scope.  The
elaborator qualifies classes by their package, compilation-unit, unit and
generate scope; annotated class declarations retain their source name. -/
def classKey (unit pre n : String) (scope : String)
    (facts : Std.HashMap String ClassFacts) : String :=
  let gp := pre.splitOn "." |>.filter (!·.isEmpty)
  let candidates := if scope == "$unit" then
      [s!"$unit::{n}"]
    else
      [s!"{String.intercalate "." ([unit] ++ gp ++ [n])}", s!"{scope}.{n}", s!"{scope}::{n}"]
  (candidates.find? (facts.contains ·)).getD n

/-- Resolve a source-level class reference against the qualified runtime
class keys. -/
def classRefKey (scope n : String) (facts : Std.HashMap String ClassFacts) : String :=
  if facts.contains n then n
  else
    let candidates := if n.contains "::" then [n]
      else if scope == "$unit" then [s!"$unit::{n}"]
      else [s!"{scope}.{n}", s!"{scope}::{n}"]
    (candidates.find? (facts.contains ·)).getD n

/-- Phase 1: declarations, generate blocks, subroutines. -/
def declItems (fuel : Nat) (node : InstNode) (instSid sid : Nat) (pre : String) (is : List (Item Ann))
    (dflt : Bool := node.module.lifetime == some .automatic)
    (kids : Std.HashMap String InstNode := {}) : BM Unit := do
  let fuel + 1 := fuel | outOfFuel
  (predeclare fuel) sid dflt is
  -- the variables declared in `is`, for port declarations
  let vars : Std.HashSet String := is.foldl (fun acc it => match it with
    | .decl (.var _ _ _ vs) => vs.foldl (fun acc v => acc.insert v.name) acc
    | _ => acc) {}
  for it in is do
    match it with
    | .decl d => declDecl sid d
    | .portDecl dir nt isVar dt ds =>
      let kind? ← match nt with
        | some nt => netKindOf sid nt {} []
        | none => pure none
      -- without a net type, a port is a net if it has no data type or is
      -- an input or inout port (23.2.2.3)
      let isNet := nt.isSome || (!isVar && dir != .ref &&
        (dt matches .implicit .. || dir == .input || dir == .inout))
      for x in ds do
        unless ← hasName sid x.name do
          let ty := x.ann.self
          -- a variable declaration of the port in the body (23.2.2.1)
          let isNet := isNet && !vars.contains x.name
          let id ← allocSig x.name ty isNet (defaultVal ty isNet)
          declareIn sid x.name (.sig id)
        -- `output reg b = 1;` initializes the variable (23.2.2.1)
        if let some init := x.init then
          if let some (.sig id) := ((← getThe State).scopes[sid]!).names.get? x.name then
            modify fun b => { b with inits := b.inits.push (id, init, sid) }
        if let some k := kind? then
          if let some (.sig id) := ((← getThe State).scopes[sid]!).names.get? x.name then
            modify fun b => { b with netKinds := b.netKinds.push (id, k) }
    | .subroutine _ => pure ()
    | .genRegion is => declItems fuel node instSid sid pre is dflt kids
    | .genBlock (.mk name is) =>
      let n := name.getD "genblk"
      let sc := (← getThe State).scopes[sid]!
      let child ← newScope (sc.name ++ "." ++ n) (some sid)
      declareIn sid n (.scope child)
      let base := (n.splitOn "[").headD n
      if base != n then declareIn sid (base ++ "[]") (.scope sid)
      declItems fuel node instSid child (pre ++ n ++ ".") is dflt kids
    | .clocking _ _ _ _ _ sigs =>
      -- clockvars (clocking drives and samples, 14) are not simulated
      unless sigs.isEmpty do unsupported "clocking blocks with clockvars (14.3)"
    | .svaDecl d =>
      if !d.isProperty && d.ports.isEmpty then
        modify fun b => { b with seqDecls := ((sid, d.name), d) :: b.seqDecls }
    | .classDecl c =>
      let scope := (← getThe State).scopes[sid]!.name
      let facts := (← getThe BuildSt).classFacts
      let key := classKey node.unit pre c.name scope facts
      declClass fuel sid key c
    | .covergroup c =>
      declCovergroup sid (((← getThe State).scopes[sid]!).name ++ "." ++ c.name) none c
    | .defaultClocking _ | .defaultDisable _ | .modport ..
    | .elabTask .. | .dpiImport .. | .dpiExport .. => pure ()
    | it => modify fun b => { b with deferred := b.deferred.push { sid, instSid, node, kids, pre, item := it } }

/-- Phase 2: instances, processes, assignments, assertions. -/
def buildDeferred (fuel : Nat) (d : Deferred) : BM Unit := do
  let fuel + 1 := fuel | outOfFuel
  let sid := d.sid
  let auto := d.node.module.lifetime == some .automatic
  match d.item with
  | .contAssign st delay as =>
    for a in as do
      pushAssign
        { lhs := .expr a.lhs sid, rhs := .expr a.rhs sid, delay, strength := st }
  | .initial s =>
    (procAsserts fuel) sid s
    let s ← (staticStmt fuel) sid auto s
    discard (newProc [.stmt s] sid)
  | .final s =>
    let s ← (staticStmt fuel) sid auto s
    modifyThe State fun st => { st with finals := st.finals.push (s, sid) }
  | .always k s =>
    (procAsserts fuel) sid s
    let s ← (staticStmt fuel) sid auto s
    match k with
    | .always_comb | .always_latch =>
      -- also the signals read by called functions (9.2.2.2.1)
      modifyThe State fun st => { st with combFuns := some [] }
      let sens ← withCtx sid [] (combSens s)
      modifyThe State fun st => { st with combFuns := none }
      discard (newProc [.stmt s, .combK sens s] sid)
    | _ => discard (newProc [.foreverK s] sid)
  | .assertion _ s =>
    -- like `always_comb` (16.4.3)
    modifyThe State fun st => { st with combFuns := some [] }
    let sens ← withCtx sid [] (combSens s)
    modifyThe State fun st => { st with combFuns := none }
    discard (newProc [.stmt s, .combK sens s] sid)
  | .concurrent c => (registerAssert fuel) sid c
  | .gate _ k st delay is =>
    -- gates (28.4–28.6) and MOS switches (28.7, 28.9) are continuous
    -- assignments of their outputs; pull gates (28.10) are constant
    -- drivers; bidirectional switches (28.8) connect their nets
    let some c := gateClass? k | unsupported s!"gate '{k}'"
    for i in is do
      let n ← instCount sid i
      for j in [0:n] do
        let term (t : Expr Ann) : GTerm :=
          { e := t, bit := if n > 1 && t.ann.self.width > 1 then some j else none }
        let out (t : Expr Ann) : ASide := match (term t).bit with
          | some b => .bitOf t b sid
          | none => .expr t sid
        let ts := i.terms
        let t0 := ts.headD default
        match c with
        | .nInput | .enable =>
          pushAssign { lhs := out t0, rhs := .gate k ((ts.drop 1).map term) sid, delay, strength := st }
        | .nOutput =>
          let inp := term (ts.getLast?.getD default)
          for o in ts.dropLast do
            pushAssign { lhs := out o, rhs := .gate k [inp] sid, delay, strength := st }
        | .mos | .cmos =>
          pushAssign { lhs := out t0, rhs := .sw k (term (ts[1]?.getD default)) ((ts.drop 2).map term) sid, delay }
        | .pull =>
          for t in ts do
            pushAssign { lhs := out t, rhs := .pull (k == "pullup"), strength := st }
        | .pass | .passEn =>
          let kind := if k.startsWith "r" then 2 else 1
          let ctl := if c == .passEn then
              some (term (ts[2]?.getD default), if k.endsWith "1" then 1 else 0)
            else none
          modify fun b => { b with tranDefs := b.tranDefs.push (term t0, term (ts[1]?.getD default), kind, ctl, sid) }
  | .udpInst _ u st delay is =>
    let some ud := (← get).udpDecls.get? u | unsupported s!"the user-defined primitive '{u}' (29)"
    let tbl ← match (← get).udpTblIdx.get? u with
      | some t => pure t
      | none => do
        let t := (← getThe State).ns.udpTbls.size
        let ct := compileUdp ud.name ud.sequential ud.init (ud.rows.map fun (_, i, c, o) => (i, c, o))
        modifyNs fun s => { s with udpTbls := s.udpTbls.push ct }
        modify fun b => { b with udpTblIdx := b.udpTblIdx.insert u t }
        pure t
    let ct := (← getThe State).ns.udpTbls[tbl]!
    for i in is do
      let n ← instCount sid i
      for j in [0:n] do
        let term (t : Expr Ann) : GTerm :=
          { e := t, bit := if n > 1 && t.ann.self.width > 1 then some j else none }
        let t0 := i.terms.headD default
        let out : ASide := match (term t0).bit with
          | some b => .bitOf t0 b sid
          | none => .expr t0 sid
        let uid := (← getThe State).ns.udps.size
        modifyNs fun s => { s with udps := s.udps.push ({ tbl, state := ct.init, last := Array.replicate ct.nins 2, fresh := ct.sequential && ud.init.isSome } : UdpInst) }
        pushAssign { lhs := out, rhs := .udp uid ((i.terms.drop 1).map term) sid, delay, strength := st }
  | .inst _ _ _ insts =>
    for i in insts do
      match d.kids.get? (d.pre ++ i.name) with
      | some child =>
        let csid ← (buildInst fuel) child (some sid) (some d.instSid)
        declareIn sid i.name (.scope csid)
      | none => warn s!"instance '{d.pre ++ i.name}' of '{d.node.path}' was not elaborated"
  | _ => pure ()
termination_by structural fuel

/-- Concurrent assertions in procedural code (16.14.6). -/
def procAsserts (fuel : Nat) (sid : Nat) (s : Stmt Ann) : BM Unit := do
  let fuel + 1 := fuel | outOfFuel
  match s with
  | .concurrent c => (registerAssert fuel) sid c
  | .ifStmt _ _ t e =>
    (procAsserts fuel) sid t
    if let some e := e then (procAsserts fuel) sid e
  | .caseStmt _ _ _ _ items | .randcase items =>
    for it in items do match it with | .mk _ b => (procAsserts fuel) sid b
  | .block _ _ _ body => for b in body do (procAsserts fuel) sid b
  | .forLoop _ _ _ b | .whileLoop _ b | .doWhile b _ | .repeatLoop _ b | .forever b =>
    (procAsserts fuel) sid b
  | .timed ctl b =>
    -- `@s` with a named sequence `s` (9.4.2.4): an event signal `s`
    -- triggered by each match of `s`
    if let .event evs := ctl then
      for ev in evs do
        if let .ident a none n := ev.e then
          if a.self == .void && !(← hasName sid n) then
            if let some d := (← getThe BuildSt).seqDecls.lookup (sid, n) then
              let k := (← getThe State).asserts.size
              (registerAssert fuel) sid (.mk d.pos .cover none none none d.body none none)
              if (← getThe State).asserts.size > k then
                let id ← allocSig n .event false (defaultVal .event)
                declareIn sid n (.sig id)
                modifyThe State fun s => { s with asserts := s.asserts.modify k fun c =>
                  { c with trigger := some id } }
    (procAsserts fuel) sid b
  | .wait _ b | .foreach _ _ b => (procAsserts fuel) sid b
  | _ => pure ()
termination_by structural fuel

/-- Register a concurrent assertion. -/
def registerAssert (fuel : Nat) (sid : Nat) (c : ConcAssert Ann) : BM Unit := do
  let fuel + 1 := fuel | outOfFuel
  match c with
  | .mk p k label clock dis prop pa fa =>
    if k == .restrict then return
    -- the clock of the property itself takes precedence over the default
    -- clocking and the clock of the enclosing procedure (16.16)
    let (evs, prop) ← match clock, hoistClock prop with
      | _, some (evs, q) => pure (evs, q)
      | some (.event evs), none => pure (evs, prop)
      | _, _ =>
        warn s!"{p}: unsupported: concurrent assertion without a clocking event; assertion ignored"
        return
    match ← (((compileSva fuel) sid prop).run ({} : CompSt)).run with
    | .ok (sp, cs) =>
      let ca : CAssert := { pos := p, kind := k, label, scope := sid, clock := evs.toArray,
                            disableIff := dis, prop := sp, leaves := cs.leaves, sargs := cs.sargs,
                            lvLeaf := cs.lvIdx.foldl (·.insert ·) {}, slots := cs.slots,
                            pass := pa, fail := fa }
      let aid := (← getThe State).asserts.size
      modifyThe State fun s => { s with asserts := s.asserts.push ca }
      if k == .expect then
        modifyThe State fun s => { s with expects := s.expects.insert s!"{sid}:{p}" aid }
    | .error msg => warn s!"{p}: unsupported: {msg}; assertion ignored"

/-- Build an instance (and its sub-hierarchy).  Returns its scope. -/
def buildInst (fuel : Nat) (node : InstNode) (parentSid : Option Nat) (instParent : Option Nat) : BM Nat := do
  let fuel + 1 := fuel | outOfFuel
  let sid ← newScope node.path (some (← getThe State).unitScope) instParent (some node.unit)
  setTimeScale sid (timeScaleOf node.module.items node.module.timescale (← getThe State).cuTime)
  -- the parameter port list (23.2.3)
  for d in node.module.params do declDecl sid d
  -- ports (23.3.3)
  let mut idx := 0
  -- port expressions of non-ANSI ports (23.2.2.1): connected to their
  -- port signal after the body is declared
  let mut inner : Array (Nat × Dir × Expr Ann) := #[]
  let connIx := ConnIndex.of node.conns
  for ps in node.ports do
    let conn := findConn connIx idx ps.name ps.ty
    idx := idx + 1
    if ps.interconnect then unsupported "interconnect ports (6.6.8)"
    -- an empty port connects nothing inside the instance
    if ps.empty then continue
    if let some ie := ps.inner then
      let isNet := ps.dir != .output
      let id ← allocSig (if ps.name.isEmpty then s!"port#{idx}" else ps.name) ps.ty isNet
        (defaultVal ps.ty isNet)
      inner := inner.push (id, ps.dir, ie)
      if let (some e, some psid) := (conn, parentSid) then
        if let .ident a none n := e then
          if (← withCtx psid [] (resolve none n)).isNone then
            let nid ← allocSig n a.self true (defaultVal a.self true)
            declareIn psid n (.sig nid)
        if ps.dir == .output then
          modifyThe State fun s => { s with assigns := s.assigns.push { lhs := .expr e psid, rhs := .sig id ps.ty } }
        else
          pushAssign
            { lhs := .sig id ps.ty, rhs := .expr e psid, bidir := ps.dir == .inout }
      continue
    match conn, parentSid with
    | some e, some psid =>
      if let .intf .. := ps.ty then
        match ← withCtx psid [] (resolveHier e) with
        | .ent (.scope isid) => declareIn sid ps.name (.scope isid)
        | _ => warn s!"{node.path}: cannot connect interface port '{ps.name}'"
        continue
      -- an implicit net for an undeclared identifier (6.10)
      if let .ident a none n := e then
        if (← withCtx psid [] (resolve none n)).isNone then
          let id ← allocSig n a.self true (defaultVal a.self true)
          declareIn psid n (.sig id)
      let target ← withCtx psid [] (wholeSig? e)
      let sigs := (← getThe State).sigs
      let aliasId : Option Nat := match target with
        | some id =>
          let t := (sigs[id]?.map (·.ty)).getD .void
          if (t.isIntegral && ps.ty.isIntegral && t.width == ps.ty.width) || decide (t = ps.ty) then some id
          else none
        | none => none
      match aliasId with
      | some id =>
        declareIn sid ps.name (.sig id)
        -- a variable output port collapsed with a net of the parent keeps
        -- the initial value of a variable (6.8): the net is driven by it
        if ps.isVar && ps.dir == .output && sigs[id]!.isNet then
          modifyThe State fun s => { s with vals := s.vals.set! id (defaultVal ps.ty) }
      | none =>
        let isNet := ps.dir != .output
        let id ← allocSig ps.name ps.ty isNet (defaultVal ps.ty isNet)
        declareIn sid ps.name (.sig id)
        if ps.dir == .output then
          modifyThe State fun s => { s with assigns := s.assigns.push { lhs := .expr e psid, rhs := .sig id ps.ty } }
        else
          pushAssign
            { lhs := .sig id ps.ty, rhs := .expr e psid, bidir := ps.dir == .inout }
    | _, _ =>
      if let .intf .. := ps.ty then
        warn s!"{node.path}: interface port '{ps.name}' is not connected"
        continue
      let isNet := ps.dir != .output
      let id ← allocSig ps.name ps.ty isNet (defaultVal ps.ty isNet)
      declareIn sid ps.name (.sig id)
  -- the net types of ANSI ports (6.6)
  let outPorts : Std.HashSet String :=
    node.ports.foldl (fun acc ps => if ps.dir == .output then acc.insert ps.name else acc) {}
  for p in node.module.ports do
    -- `output reg o = 1` initializes the variable (23.2.2.2); for an
    -- input port it is a default value (23.2.2.4)
    let out := outPorts.contains p.d.name
    if let (some init, true) := (p.d.init, out) then
      if let some (.sig id) := ((← getThe State).scopes[sid]!).names.get? p.d.name then
        modify fun b => { b with inits := b.inits.push (id, init, sid) }
    if let some nt := p.nt then
      if let some k ← netKindOf sid nt {} [] then
        if let some (.sig id) := ((← getThe State).scopes[sid]!).names.get? p.d.name then
          modify fun b => { b with netKinds := b.netKinds.push (id, k) }
  -- the body
  let saved := (← getThe BuildSt).deferred
  modify fun b => { b with deferred := #[] }
  -- the first child of each name, as `find?` would
  let kids := node.children.foldl (fun m k => m.insertIfNew k.relPath k) {}
  declItems fuel node sid sid "" node.module.items (kids := kids)
  for (id, dir, ie) in inner do
    let ty := ((← getThe State).sigs[id]?.map (·.ty)).getD .void
    if dir == .output then
      modifyThe State fun s => { s with assigns := s.assigns.push { lhs := .sig id ty, rhs := .expr ie sid } }
    else
      pushAssign
        { lhs := .expr ie sid, rhs := .sig id ty, bidir := dir == .inout }
  let ds := (← getThe BuildSt).deferred
  modify fun b => { b with deferred := saved }
  for d in ds do (buildDeferred fuel) d
  return sid
termination_by structural fuel

/-- Compile a sequence or property (16.7–16.13). -/
def compileSva (fuel : Nat) (sid : Nat) (s : Sva Ann) : CompM SP := do
  let fuel + 1 := fuel | outOfFuel
  let go := (compileSva fuel) sid
  let leaf := fun e => (leafOf fuel) sid e false
  match s with
  | .bool e => return .b (← leaf e)
  | .delay l r rhs =>
    let (lo, hi) ← srange sid r
    let l' ← match l with
      | some l => some <$> go l
      | none => pure none
    return .delay l' lo hi (← go rhs)
  | .rep .consecutive x r =>
    let (lo, hi) ← srange sid r
    return .rep (← go x) lo hi
  | .rep k (.bool e) r =>
    let (lo, hi) ← srange sid r
    let b ← leaf e
    return if k == .goto then .goto b lo hi else .noncons b lo hi
  | .rep _ _ _ => cfail "goto or nonconsecutive repetition of a sequence"
  | .and_ l r =>
    if l.isSeq && r.isSeq then return .sand (← go l) (← go r)
    else return .pand (← go l) (← go r)
  | .or_ l r =>
    if l.isSeq && r.isSeq then return .sor (← go l) (← go r)
    else return .por (← go l) (← go r)
  | .intersect l r => return .intersect (← go l) (← go r)
  | .within l r => return .within (← go l) (← go r)
  | .throughout (.bool c) x => return .throughout (← leaf c) (← go x)
  | .throughout .. => cfail "throughout with a non-Boolean left operand"
  | .firstMatch x => return .firstMatch (← go x)
  | .clocked .. => cfail "clocking event inside a property (multiclock assertions)"
  | .strong x => return .seqProp true (← go x)
  | .weak x => return .seqProp false (← go x)
  | .not_ p => return .pnot (← go p)
  | .implication o l r => return .impl o (← go l) (← go r)
  | .followedBy o l r => return .followedBy o (← go l) (← go r)
  | .implies l r => return .implies (← go l) (← go r)
  | .iff l r => return .iff (← go l) (← go r)
  | .ifElse c t e =>
    let e' ← match e with
      | some e => some <$> go e
      | none => pure none
    return .ifElse (← leaf c) (← go t) e'
  | .nexttime st n p =>
    let k ← match n with
      | some n => constNatS sid n
      | none => pure 1
    return .nexttime st k (← go p)
  | .always st r p =>
    match r with
    | some r =>
      let (lo, hi) ← srange sid r
      return .always st lo hi hi.isSome (← go p)
    | none => return .always st 0 none false (← go p)
  | .eventually st r p =>
    match r with
    | some r =>
      let (lo, hi) ← srange sid r
      return .eventually st lo hi hi.isSome (← go p)
    | none => return .eventually st 0 none false (← go p)
  | .until st o l r => return .until st o (← go l) (← go r)
  | .abort .. => cfail "accept_on/reject_on"
  | .matchItems x is =>
    let x' ← go x
    let mut idx := #[]
    for it in is do idx := idx.push (← (itemOf fuel) sid it)
    return .matchItems x' idx
  | .locals ds x =>
    let saved := (← get).lvNames
    let mut decls : Array (Nat × Option Nat) := #[]
    for d in ds do
      if let .var _ _ _ xs := d then
        for v in xs do
          -- the initial value may refer to the variables declared before
          let init ← match v.init with
            | some e => some <$> (leafOf fuel) sid e true
            | none => pure none
          let id ← allocSig "$lv" v.ann.self false (defaultVal v.ann.self)
          let nm := s!"$lv{id}"
          declareIn sid nm (.sig id)
          modify fun cs => { cs with lvNames := (v.name, nm) :: cs.lvNames,
                                     slots := cs.slots.push id }
          decls := decls.push ((← get).slots.size - 1, init)
    let x' ← go x
    modify fun cs => { cs with lvNames := saved }
    return .locals decls x'
  | .inst _ n _ => throw s!"instance of '{n}'"
termination_by structural fuel

def leafOf (fuel : Nat) (sid : Nat) (e : Expr Ann) (force : Bool) : CompM Nat := do
  let fuel + 1 := fuel | outOfFuel
  let cs ← get
  -- an expression with local variables (16.10) is evaluated for each
  -- thread, with the sampled values of its other parts
  let lv := force || e.idents.any fun (_, s, n) => s.isNone && cs.lvNames.any (·.1 == n)
  if lv then set { cs with lvOn := true }
  let e' ← (rewriteSampled fuel) sid e
  let cs ← get
  set { cs with leaves := cs.leaves.push e', lvOn := false,
                lvIdx := if lv then cs.lvIdx.push cs.leaves.size else cs.lvIdx }
  return cs.leaves.size

/-- A sequence match item (16.10, 16.11): the subroutine call itself is
executed for the thread; its arguments are sampled. -/
def itemOf (fuel : Nat) (sid : Nat) (e : Expr Ann) : CompM Nat := do
  let fuel + 1 := fuel | outOfFuel
  modify fun cs => { cs with lvOn := true }
  let r := (rewriteSampled fuel) sid
  let e' ← match e with
    | .call a s n es => pure (.call a s n (← es.mapM r))
    | .sysCall a n es => pure (.sysCall a n (← es.mapM r))
    | .methodCall a o n es => pure (.methodCall a (← r o) n (← es.mapM r))
    | _ => r e
  let cs ← get
  set { cs with leaves := cs.leaves.push e', lvOn := false, lvIdx := cs.lvIdx.push cs.leaves.size }
  return cs.leaves.size

/-- Rename the sampled value functions of a leaf (16.9.3), recording
their arguments. -/
def rewriteSampled (fuel : Nat) (sid : Nat) (e : Expr Ann) : CompM (Expr Ann) := do
  let fuel + 1 := fuel | outOfFuel
  let r := (rewriteSampled fuel) sid
  let cs0 ← get
  let hasLv (e : Expr Ann) : Bool :=
    e.idents.any fun (_, s, n) => s.isNone && cs0.lvNames.any (·.1 == n)
  -- expressions with local variables (16.10): the parts without local
  -- variables are sampled at every tick
  if cs0.lvOn && !hasLv e then
    match e with
    | .lit .. | .dollar _ | .typeArg .. | .empty _ | .patVar .. | .patWild _ => return e
    | _ =>
      let n0 := cs0.sargs.size
      set { cs0 with lvOn := false }
      let e' ← r e
      let cs ← get
      let k := cs.sargs.size
      if k == n0 && !(e matches .rangeItem .. | .keyMember .. | .keyDefault .. | .keyIndex ..) then
        set { cs with sargs := cs.sargs.push e', lvOn := true }
        return .sysCall e.ann s!"$sv#{k}" []
      -- an expression with sampled value functions, which are evaluated
      -- for the thread (their arguments are sampled at every tick), or an
      -- item that is not an expression: its operands are sampled
      set cs0
  let cs := cs0
  match e with
  | .ident a none n =>
    match cs.lvNames.lookup n with
    | some m => if cs.lvOn then return .ident a none m else return e
    | none => return e
  | .sysCall a n args =>
    if ["$past", "$rose", "$fell", "$stable", "$changed"].contains n then
      let some x := args.head? | throw s!"{n} without an argument"
      -- the history of the argument does not depend on the thread
      if cs.lvOn && hasLv x then cfail s!"{n} of an expression with local variables"
      set { cs with lvOn := false }
      let x' ← r x
      let cs ← get
      let k := cs.sargs.size
      set { cs with sargs := cs.sargs.push x', lvOn := cs0.lvOn }
      if n == "$past" then
        if args.length > 2 then cfail "$past with a gating expression or clock"
        let d ← match args[1]? with
          | some y => constNatS sid y
          | none => pure 1
        return .sysCall a s!"$past#{k}#{d}" []
      if args.length > 1 then throw s!"{n} with an explicit clock"
      return .sysCall a s!"{n}#{k}" []
    return .sysCall a n (← args.mapM r)
  | .lit .. | .ident .. | .dollar _ | .typeArg .. | .empty _ => return e
  | .select a b i => return .select a (← r b) (← r i)
  | .range a b m l => return .range a (← r b) (← r m) (← r l)
  | .indexed a b s u w => return .indexed a (← r b) (← r s) u (← r w)
  | .member a b f => return .member a (← r b) f
  | .unary a o x => return .unary a o (← r x)
  | .binary a o x y => return .binary a o (← r x) (← r y)
  | .cond a c t f => return .cond a (← r c) (← r t) (← r f)
  | .inside a x s => return .inside a (← r x) (← s.mapM r)
  | .concat a es => return .concat a (← es.mapM r)
  | .repl a n es => return .repl a (← r n) (← es.mapM r)
  | .call a s n es => return .call a s n (← es.mapM r)
  | .castSimple a t x => return .castSimple a t (← r x)
  | .castPrimary a t x => return .castPrimary a t (← r x)
  | .castSign a s x => return .castSign a s (← r x)
  | .castConst a x => return .castConst a (← r x)
  | .newCopy a x => return .newCopy a (← r x)
  | .pattern a es => return .pattern a (← es.mapM r)
  | .keyMember a n x => return .keyMember a n (← r x)
  | .keyDefault a x => return .keyDefault a (← r x)
  | .keyIndex a k x => return .keyIndex a (← r k) (← r x)
  | .incDec a o x => return .incDec a o (← r x)
  | .assign a o x y => return .assign a o (← r x) (← r y)
  | .rangeItem a x y => return .rangeItem a (← r x) (← r y)
  | .methodCall a o n es => return .methodCall a (← r o) n (← es.mapM r)
  | .newObj a c es => return .newObj a c (← es.mapM r)
  | .newArray a n es => return .newArray a (← r n) (← es.mapM r)
  | .uconcat a es => return .uconcat a (← es.mapM r)
  | .stream a l sl es => return .stream a l (← r sl) (← es.mapM r)
  | .tagged a m x => return .tagged a m (← r x)
  | .withCall a o n i w => return .withCall a (← r o) n i (← r w)
  | .patVar .. | .patWild _ => return e
  | .matchPat a x p => return .matchPat a (← r x) (← r p)
  | .guarded a l r' => return .guarded a (← r l) (← r r')
termination_by structural fuel

end

end BFuel

/-- Link the classes (8.13, 8.15): the layout of the properties of the
objects (base class first), the static members and methods inherited by
the scope of a derived class, and the constructors with the initializers
of the properties and the call of the constructor of the base class.  A
class whose base class is not simulated stays unlinked. -/
def linkClasses : SimM Unit := do
  let names := (← get).classes.toList.map (·.1)
  for _ in [0:names.length + 1] do
    for n in names do
      let st ← get
      let ci := st.classes[n]!
      if ci.linked then continue
      let bi? := ci.base.map (st.classes.get? ·)
      -- the base class must be linked first
      let baseReady := match bi? with
        | none => true
        | some none => false
        | some (some bi) => bi.linked
      if !baseReady then continue
      let bi := bi?.bind id
      let layout := (bi.map (·.layout)).getD #[] ++ ci.ownProps
      let vis := (ci.ownProps.zipIdx.foldl (fun m (p, j) =>
        m.insert p.name ((bi.map (·.layout.size)).getD 0 + j)) ((bi.map (·.vis)).getD {}))
      -- the constructor (8.7, 8.15): the call of the constructor of the
      -- base class, with the arguments of `extends B(args)` unless the first
      -- statement is `super.new(...)`; then the initializers of the
      -- properties; then the rest of the body
      let inits := ci.ownProps.toList.filterMap fun p =>
        p.init.map fun i => Stmt.blocking (.ident (Ann.same p.ty) none p.name) .eq none i
      let superNew (args : List (Expr Ann)) (b : String) : Stmt Ann :=
        .expr (.methodCall (Ann.same .void) (.ident (Ann.same (.cls b)) none "super") "new" args) false
      let explicit := ci.methods.get? "new"
      let body := match explicit.map (·.f.body), ci.base with
        | some (s@(.expr (.methodCall _ (.ident _ none "super") "new" _) _) :: rest), _ =>
          s :: inits ++ rest
        | some b, some bn => superNew ci.baseArgs bn :: inits ++ b
        | some b, none => inits ++ b
        | none, some bn => superNew ci.baseArgs bn :: inits
        | none, none => inits
      let ctor : Subroutine Ann := match explicit with
        | some m => { m.f with body }
        | none => { isTask := false, lifetime := some .automatic, ret := .void, name := "new",
                    ports := [], decls := [], body, ann := Ann.same .void }
      -- the scope of a derived class has the names of the base class
      if let some bi := bi then
        let bnames := st.scopes[bi.scope]!.names
        modify fun s => { s with scopes := s.scopes.modify ci.scope fun sc =>
          { sc with names := bnames.fold (fun m k v => if m.contains k then m else m.insert k v) sc.names } }
      let ci' : ClassR := { ci with layout, vis, ctor := some ctor, linked := true }
      modify fun s => { s with classes := s.classes.insert n ci' }

set_option maxHeartbeats 200000

@[inline] def staticStmt := BFuel.staticStmt topFuel
@[inline] def staticSubr := BFuel.staticSubr topFuel
@[inline] def declClass := BFuel.declClass topFuel
@[inline] def predeclare := BFuel.predeclare topFuel
@[inline] def declItems (node : InstNode) (instSid sid : Nat) (pre : String) (is : List (Item Ann))
    (dflt : Bool := node.module.lifetime == some .automatic) : BM Unit :=
  BFuel.declItems topFuel node instSid sid pre is dflt
@[inline] def buildDeferred := BFuel.buildDeferred topFuel
@[inline] def procAsserts := BFuel.procAsserts topFuel
@[inline] def registerAssert := BFuel.registerAssert topFuel
@[inline] def buildInst := BFuel.buildInst topFuel
@[inline] def compileSva := BFuel.compileSva topFuel
@[inline] def leafOf := BFuel.leafOf topFuel
@[inline] def itemOf := BFuel.itemOf topFuel
@[inline] def rewriteSampled := BFuel.rewriteSampled topFuel

/-! ### Resolved nets (6.6, 28.12) and switch networks (28.8) -/

/-- A part of an lvalue: bits `[off, off+w)` of the value go to bits
starting at the given offset of a signal (`tgt`), if the part is a
signal or a constant part of a vector. -/
structure LPart where
  off : Nat
  w   : Nat
  tgt : Option (Nat × Nat)
  e   : Option (Expr Ann)
  bit : Option Nat := none
  deriving Inhabited

/-- The parts of an lvalue (a concatenation is split). -/
def lvParts (e : Expr Ann) (voff : Nat) : SimM (Array LPart) := do
  match e with
  | .concat _ es =>
    let total := es.foldl (fun s x => s + x.ann.self.width) 0
    let mut off := total
    let mut out := #[]
    for ⟨x, _⟩ in es.attach do
      let w := x.ann.self.width
      off := off - w
      out := out ++ (← lvParts x (voff + off))
    return out
  | _ =>
    let w := e.ann.self.width
    let none' : Array LPart := #[{ off := voff, w, tgt := none, e := some e }]
    let r ← try (some <$> lref e) catch _ => pure none
    let some r := r | return none'
    if r.void then return none'
    if (← get).sigs[r.sig]?.isNone then return none'
    match r.path with
    | [] => return #[{ off := voff, w, tgt := some (r.sig, 0), e := some e }]
    | [.bits o w'] =>
      if o < 0 then return none'
      return #[{ off := voff, w := w', tgt := some (r.sig, o.toNat), e := some e }]
    -- an element or member: not a part of a resolved net
    | _ => return none'
termination_by sizeOf e
decreasing_by have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega

/-- The parts of the target of a continuous assignment. -/
def lhsParts (ca : CAssign) : SimM (Array LPart) := do
  match ca.lhs with
  | .expr e sid => withCtx sid [] (lvParts e 0)
  | .sig id ty => return #[{ off := 0, w := ty.width, tgt := some (id, 0), e := none }]
  | .bitOf e b sid =>
    let ps ← withCtx sid [] (lvParts e 0)
    return ps.map fun p =>
      { p with off := 0, w := 1, tgt := p.tgt.map fun (sg, o) => (sg, o + b), bit := some b }
  | _ => return #[]

/-- A driver with strengths (or L and H values, 28.6): its nets need
strength codes. -/
def strengthy (ca : CAssign) : Bool :=
  !ca.strength.isDefault ||
  match ca.rhs with
  | .sw .. | .pull _ => true
  | .gate k _ _ => (gateClass? k) == some .enable
  | _ => false

/-- The bit of a resolved net that a terminal of a bidirectional switch
connects, as a node of the switch network. -/
def termNode (t : GTerm) (sid : Nat) : SimM (Option Nat) := do
  let ps ← withCtx sid [] (lvParts t.e 0)
  let some p := ps[0]? | return none
  let some (sg, o) := p.tgt | return none
  nodeOf sg (o + t.bit.getD 0)
where
  nodeOf (sg bit : Nat) : SimM (Option Nat) := do
    let s ← get
    let some nid := s.ns.netOf.get? sg | return none
    let n := s.ns.nets[nid]!
    if bit ≥ n.w then return none
    let k := n.node[bit]?.getD 0
    if k != 0 then return some (k - 1)
    let id := s.ns.nodes.size
    let node := if n.node.isEmpty then Array.replicate n.w 0 else n.node
    set { s with ns := { s.ns with nodes := s.ns.nodes.push (nid, bit), nodeSw := s.ns.nodeSw.push [], nets := s.ns.nets.set! nid { n with node := node.set! bit (id + 1) } } }
    return some id

/-- Find the nets that need resolution: nets with several drivers of a
bit, drivers with strengths, a net type other than `wire` (6.6), or
connected to a bidirectional switch or an `inout` port connection that
is not collapsed.  Their drivers get driver slots; the switches connect
the bits of these nets.  Then all resolved nets are resolved once. -/
def setupNets (b : BuildSt) : SimM Unit := do
  let n := (← get).assigns.size
  let mut parts : Array (Array LPart) := #[]
  for aid in [0:n] do
    let ca := (← get).assigns[aid]!
    parts := parts.push (← try lhsParts ca catch _ => pure #[])
  let isNetSig (sg : Nat) : SimM Bool := do
    match (← get).sigs[sg]? with
    | some si => return si.isNet && si.ty.isIntegral
    | none => return false
  let mut need : Std.HashMap Nat Unit := {}
  for (sg, k) in b.netKinds do
    if ← isNetSig sg then
      match k with
      | .wire => pure ()
      | _ => need := need.insert sg ()
  -- `inout` port connections between nets: bidirectional
  let mut bidir : Array (Nat × Nat × Array LPart) := #[]
  for aid in [0:n] do
    let ca := (← get).assigns[aid]!
    if !ca.bidir then continue
    let (port, other) ← match ca.lhs, ca.rhs with
      | .sig id _, .expr e sid => pure (id, ← try withCtx sid [] (lvParts e 0) catch _ => pure #[])
      | .expr e sid, .sig id _ => pure (id, ← try withCtx sid [] (lvParts e 0) catch _ => pure #[])
      | _, _ => pure (0, #[])
    if other.isEmpty || !(← isNetSig port) then continue
    let mut ok := true
    for p in other do
      match p.tgt with
      | some (sg, _) => if !(← isNetSig sg) then ok := false
      | none => ok := false
    if !ok then continue
    bidir := bidir.push (aid, port, other)
    need := need.insert port ()
    for p in other do
      if let some (sg, _) := p.tgt then need := need.insert sg ()
  let bidirIds := bidir.map (·.1)
  -- several drivers of a bit, drivers with strengths
  let mut cover : Std.HashMap Nat Nat := {}
  for aid in [0:n] do
    if bidirIds.contains aid then continue
    let ca := (← get).assigns[aid]!
    for p in parts[aid]! do
      let some (sg, o) := p.tgt | continue
      if !(← isNetSig sg) then continue
      let m := mask p.w <<< o
      let c := cover.getD sg 0
      if c &&& m != 0 || strengthy ca then need := need.insert sg ()
      cover := cover.insert sg (c ||| m)
  -- the terminals of bidirectional switches
  for (ta, tb, _, _, sid) in b.tranDefs do
    for t in [ta, tb] do
      let ps ← try withCtx sid [] (lvParts t.e 0) catch _ => pure #[]
      for p in ps do
        if let some (sg, _) := p.tgt then
          if ← isNetSig sg then need := need.insert sg ()
          else unsupported "a terminal of a bidirectional switch that is not a net (28.8)"
  -- a resolved net passes its strengths through port connections
  let mut changed := true
  -- each round that changes adds a signal
  for _ in [0:(← get).sigs.size + 2] do
    if !changed then break
    changed := false
    for aid in [0:n] do
      let ca := (← get).assigns[aid]!
      if let .sig src _ := ca.rhs then
        if need.contains src && ca.strength.isDefault then
          for p in parts[aid]! do
            if let some (sg, _) := p.tgt then
              if !need.contains sg && (← isNetSig sg) then
                need := need.insert sg ()
                changed := true
  if need.isEmpty then
    -- the writers of each signal, for `release` (10.6.2)
    for aid in [0:n] do
      for p in parts[aid]! do
        if let some (sg, _) := p.tgt then
          modifyNs fun s => { s with sigDrivers := s.sigDrivers.insert sg (aid :: (s.sigDrivers.getD sg [])) }
    return
  -- the resolved nets
  let sigsN := (need.toList.map (·.1)).toArray.qsort (· < ·)
  for sg in sigsN do
    let s ← get
    let si := s.sigs[sg]!
    let w := si.ty.width
    let kind := (b.netKinds.filter (·.1 == sg)).foldl (fun k (_, k') =>
      match k' with
      | .wire => k
      | _ => k') NetKind.wire
    let nid := s.ns.nets.size
    set { s with ns := { s.ns with nets := s.ns.nets.push { sig := sg, w, kind, stored := BV.allX w, forceVal := BV.zero w }, netOf := s.ns.netOf.insert sg nid } }
  -- drivers
  for aid in [0:n] do
    if bidirIds.contains aid then
      modify fun s => { s with assigns := s.assigns.modify aid fun c => { c with dead := true } }
      continue
    let ps := parts[aid]!
    let s ← get
    let resolved (p : LPart) : Option (Nat × Nat) := p.tgt.bind fun (sg, o) =>
      (s.ns.netOf.get? sg).map (·, o)
    if !ps.any (resolved · |>.isSome) then
      for p in ps do
        if let some (sg, _) := p.tgt then
          modifyNs fun s => { s with sigDrivers := s.sigDrivers.insert sg (aid :: (s.sigDrivers.getD sg [])) }
      continue
    let ca := s.assigns[aid]!
    let sid := (ca.lhs.scope? <|> ca.rhs.scope?).getD 0
    let mut dps : Array DPart := #[]
    for p in ps do
      match resolved p with
      | some (nid, o) =>
        let s ← get
        let did := s.ns.drivers.size
        set { s with ns := { s.ns with drivers := s.ns.drivers.push { net := nid, off := o, val := DV.z p.w }, nets := s.ns.nets.modify nid fun nr => { nr with drivers := nr.drivers.push did } } }
        dps := dps.push { off := p.off, w := p.w, slot := some did }
      | none =>
        if let some (sg, _) := p.tgt then
          modifyNs fun s => { s with sigDrivers := s.sigDrivers.insert sg (aid :: (s.sigDrivers.getD sg [])) }
        dps := dps.push { off := p.off, w := p.w, slot := none, e := p.e, bit := p.bit }
    modify fun s => { s with assigns := s.assigns.modify aid fun c => { c with lhs := .drv dps sid } }
  -- bidirectional switches
  let addSw (a b kind : Nat) (ctl : Option (GTerm × Nat × Nat)) : SimM Nat := do
    let s ← get
    let id := s.ns.trans.size
    set { s with ns := { s.ns with trans := s.ns.trans.push { a, b, kind, ctl, on := if ctl.isSome then 2 else 1 }, nodeSw := (s.ns.nodeSw.modify a (id :: ·)).modify b (id :: ·) } }
    return id
  for (ta, tb, kind, ctl, sid) in b.tranDefs do
    let (some na, some nb) := (← termNode ta sid, ← termNode tb sid) | continue
    let id ← addSw na nb kind (ctl.map fun (g, en) => (g, sid, en))
    if let some (g, _) := ctl then
      modify fun s => { s with assigns := s.assigns.push { lhs := .none, rhs := .tranCtl id g sid } }
  for (_, port, other) in bidir do
    let pw := ((← get).sigs[port]!).ty.width
    for p in other do
      let some (sg, o) := p.tgt | continue
      for i in [0:p.w] do
        let pb := p.off + i
        if pb ≥ pw then continue
        let (some na, some nb) := (← termNode.nodeOf port pb, ← termNode.nodeOf sg (o + i)) | continue
        discard (addSw na nb 0 none)
  -- the initial values
  for nid in [0:(← get).ns.nets.size] do applyNet nid

end SV.Sim
