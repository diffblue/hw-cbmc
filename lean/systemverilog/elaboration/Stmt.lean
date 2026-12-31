/-
  Elaboration of declarations (6, 7), statements (Clauses 9–12, 16.3,
  16.14.6) and subroutines (Clause 13).
-/
import elaboration.Sva

namespace SV

open TC

/-! ### Declarations -/

/-- The limit of the nesting depth of the recursive elaboration of
statements, expressions used as statements, and module items with the
units they instantiate (`stmtF`, `exprStmtF`, `Items.lean`): a fuel far
beyond what the stack allows. -/
def elabDepthLimit : Nat := 1000000

/-- The error when `elabDepthLimit` is exhausted. -/
def depthLimitMsg : String :=
  s!"the design is nested too deeply: more than {elabDepthLimit} nested elaboration steps"

/-- Type of a declared item with unpacked dimensions. -/
def withUdims (t : Ty) (us : List UDim) : Ty := us.foldr (fun d t => Ty.unpacked t d) t

def declarator (base : Ty) (d : Declarator Pos) (sym : Ty → Sym) :
    TC (Declarator Ann) := withPos d.ann do
  let (uda, us) ← unpackedDims d.udims
  let t := withUdims base us
  -- the variable is visible in its own initializer, as in
  -- `T e = e.first();` (6.8)
  declare d.name (sym t)
  let init ← match d.init with
    | some x => pure (some (← annAssign t x))
    | none => pure none
  return { name := d.name, udims := uda, init, ann := .same t }

/-- A literal for an integer parameter value (23.10). -/
def intLitExpr (p : Pos) (v : Int) : Expr Pos :=
  let lit : IntLit := { size := none, based := false, signed := true, base := .dec,
                        digits := toString v.natAbs }
  if v < 0 then .unary p .minus (.lit p (.int lit)) else .lit p (.int lit)

/-- Type of a value parameter (6.20.2): an explicit type; or for an
implicit type, the type of the final value, with the signedness and
range given in the declaration, if any.  The value of a parameter of the
instance being elaborated is overridden (23.10). -/
def paramDeclarator (isLocal : Bool) (dt : DataType Pos) (d : Declarator Pos) (dtTy : Ty) :
    TC (Declarator Ann) := withPos d.ann do
  let (uda, us) ← unpackedDims d.udims
  let ovs := (← get).overrides
  let override : Option ParamVal := if isLocal then none else ovs.lookup d.name
  let init := match override with
    | some (ParamVal.value v vt) => (CEval.valExpr d.ann v vt).orElse fun _ => d.init
    | _ => d.init
  match init with
  | none =>
    -- a parameter port without a default value
    let t := withUdims dtTy us
    declare d.name (.param t none)
    return { name := d.name, udims := uda, init := none, ann := .same t }
  | some x =>
    -- without a range (6.20.2): an integral final value gives a logic
    -- vector of its size with the range `[size-1:0]` (at least 32 bits for
    -- an unsized value such as `'0`), with its signedness unless `signed`
    -- is given
    let vec (x : Expr Pos) (xt : Ty) (signed : Bool) : Ty :=
      let w := match x with
        | .lit _ (.unbased _) => max 32 xt.width
        | _ => xt.width
      .logic true signed [⟨(w : Int) - 1, 0⟩]
    let t ← match dt with
      | .implicit none [] => do
        let xt ← infer x
        pure (if xt.ann.isIntegral then vec x xt.ann xt.ann.signed else xt.ann)
      | .implicit (some s) [] => do
        let xt ← infer x
        pure (vec x xt.ann (s == Signing.signed))
      | _ => pure dtTy
    let t := withUdims t us
    -- an override is the literal of a value of type `vt` (23.10): the
    -- check is for `vt`, which may be an enum type
    let xa ← if let some (.value _ vt) := override then do
        checkAssign t vt
        let et ← inferWith t x
        let r := propagate (← formals) (assignCtx t et.ann) et
        noteTypes x r
        pure r
      else annAssign t x
    if let some r ← nonConstRef? x then
      error s!"parameter '{d.name}': '{r}' is not a constant (11.2.1)"
    -- the value at the type of the parameter (11.8.2, 6.20.2)
    let v ← try some <$> (do return Sim.convert (← evalAnn xa) xa.ann.final t) catch msg => do
      -- a call that violates the rules of constant functions is an error
      -- (13.4.3); other errors (also statements that the evaluator does not
      -- support, such as `disable`) are reported if the parameter is used
      -- in a constant expression
      let has (x : String) := (msg.splitOn x).length > 1
      if has "(13.4.3)" && !has "deeper than" && !has "takes more than" && !has "not supported" then
        throw msg
      -- so is a reference to a parameter of an instance that a bind
      -- directive creates (23.11)
      if has "created by a bind directive" then throw msg
      let sid := (← get).scopeIds.headD 0
      modify fun e => { e with paramErrors := e.paramErrors.insert (sid, d.name) msg }
      pure none
    declare d.name (.param t v)
    noteParam d.ann d.name t v
    return { name := d.name, udims := uda, init := some xa, ann := .same t }

def importDecl (p : String) (item : Option String) : TC Unit := do
  let env ← get
  match env.packages.lookup p with
  | none => error s!"unknown package '{p}'"
  | some syms =>
    -- the declaration that `p::n` denotes (26.6)
    let origin (n : String) : String := (env.exportOrigin.get? s!"{p}::{n}").getD s!"{p}::{n}"
    let sid := env.scopeIds.headD 0
    let note (n : String) (explicit : Bool) : TC Unit :=
      modify fun e => { e with importedAt := e.importedAt.insert (sid, n) (p, origin n, explicit) }
    match item with
    | none =>
      for (n, s) in syms.toList do
        if !(← currentScope).contains n then
          declare n s
          -- a candidate for import: a later declaration of the name in the
          -- scope hides it (26.3)
          allowRedeclaration n
          note n false
    | some n =>
      -- with the declaration of a function (13.4.3)
      if let some s := syms.get? (funBodyName n) then
        if !(← currentScope).contains (funBodyName n) then declare (funBodyName n) s
      match syms.get? n with
      | some s =>
        -- the same declaration, imported again or by another path, is
        -- no conflict (26.6)
        let same := ((← get).importedAt.get? (sid, n)).any (·.2.1 == origin n)
        unless same && (← currentScope).contains n do declare n s
        note n true
      | none => error s!"package '{p}' has no member '{n}'"

/-- Valid data type of a net (6.7.1): a 4-state integral type, or a
fixed-size unpacked array or unpacked structure/union of valid net types. -/
def validNetTy : Ty → Bool
  | .unpacked e (.range _) => validNetTy e
  | .struct _ _ false _ ms => go ms
  | t => t.intInfo?.any (·.fs)
where go : Members → Bool
  | .nil => true
  | .cons _ t r => validNetTy t && go r

/-- Valid data type of a user-defined nettype (6.6.7): a 2- or 4-state
integral type, `real` or `shortreal`, or a fixed-size unpacked array or
unpacked structure/union of valid types. -/
def validNettypeTy : Ty → Bool
  | .unpacked e (.range _) => validNettypeTy e
  | .struct _ _ false _ ms => go ms
  | .real _ => true
  | t => t.intInfo?.isSome
where go : Members → Bool
  | .nil => true
  | .cons _ t r => validNettypeTy t && go r

/-- The resolution function `[scope::]f` of a nettype of data type `t`
(6.6.7): a function returning `t` with a single argument, a dynamic array
of `t`; a class method must be static. -/
def resolutionFn (t : Ty) (sc : Option String) (f : String) : TC Unit := do
  let what := s!"resolution function '{(sc.map (· ++ "::")).getD ""}{f}'"
  match ← lookupSubr sc f with
  | some (.subr false ret fs _ _) =>
    unless ret.matching t do
      error s!"the {what} returns {describe ret}, not the data type {describe t} of the nettype (6.6.7)"
    match fs with
    | [ft] =>
      unless ft.matching (.unpacked t .dynamic) do
        error s!"the argument of the {what} has type {describe ft}, not a dynamic array of the data type {describe t} of the nettype (6.6.7)"
    | _ => error s!"the {what} has {fs.length} arguments, not one (6.6.7)"
    if let some s := sc then
      let env ← get
      if let some c := resolveScope? env s then
        if let some (_, q) := memberDecl? env c f then
          unless q.isStatic do error s!"the {what} is a method that is not static (6.6.7)"
  | some (.subr true ..) => error s!"the {what} is a task, not a function (6.6.7)"
  | _ => error s!"unknown {what} (6.6.7)"

def decl (d : Decl Pos) : TC (Decl Ann) := do
  match d with
  | .var c lt dt ds =>
    if let some d := ds.head? then setPos d.ann
    let (dta, t) ← elabType dt
    if t matches .void then error "variable of type void"
    let dsa ← ds.mapM fun d => do
      let r ← declarator t d (fun t => if c then .constVar t else .var t false)
      -- a variable initialization counts as a procedural assignment (6.5)
      if d.init.isSome then recordDriver .init (.ident d.ann none d.name)
      pure r
    return .var c lt dta dsa
  | .net (.user sc n) st dt delay ds =>
    -- a net of a user-defined nettype (6.7.2)
    if let some d := ds.head? then setPos d.ann
    let (t, resolved) ← match ← lookup sc n with
      | some (.nettype t r) => pure (t, r.isSome)
      | _ => error s!"'{n}' is not a nettype (6.6.7)"
    let da ← delay.mapM annSelf
    let dsa ← ds.mapM fun d => do
      let r ← declarator t d (fun t => .var t true)
      unless resolved do
        -- without a resolution function, at most one driver (6.6.7)
        let sid := (← get).scopeIds.headD 0
        modify fun e => { e with unresolvedNets := e.unresolvedNets.insert (sid, d.name) }
        if d.init.isSome then recordDriver .cont (.ident d.ann none d.name)
      pure r
    return .net (.user sc n) st (← elabType dt).1 da dsa
  | .net .interconnect st dt delay ds =>
    -- an interconnect net (6.6.8, 6.7.1)
    if let some d := ds.head? then setPos d.ann
    unless dt matches .implicit .. do
      error "an interconnect net has no data type, only optional dimensions (6.7.1)"
    unless st.isDefault do error "an interconnect net has no drive or charge strength (6.7.1)"
    if delay.length > 1 then error "an interconnect net has at most one delay value (6.7.1)"
    let (dta, t) ← elabType dt
    let da ← delay.mapM annSelf
    let dsa ← ds.mapM fun d => do
      if d.init.isSome then
        withPos d.ann (error s!"the interconnect net '{d.name}' shall not have a net declaration assignment (10.3.1)")
      declarator t d (fun t => .interconnect t)
    return .net .interconnect st dta da dsa
  | .nettype dt n r p => withPos p do
    let alias? ← match dt with
      | .named sc m [] [] => do
        match ← lookup sc m with
        | some (.nettype t res) => pure (some (t, res))
        | _ => pure none
      | _ => pure none
    match alias? with
    | some (t, res) =>
      -- another name for a nettype (6.6.7)
      if r.isSome then error s!"'{n}' names another nettype and takes no resolution function (6.6.7)"
      declare n (.nettype t res)
      let .named sc m _ _ := dt | unreachable!
      return .nettype (.named sc m [] []) n res (.same t)
    | none =>
      let (dta, t) ← elabType dt
      unless validNettypeTy t do
        error s!"invalid data type {describe t} of nettype '{n}': a nettype has an integral, real or shortreal type, or a fixed-size unpacked array or unpacked structure or union of these (6.6.7)"
      if let some (sc, f) := r then resolutionFn t sc f
      declare n (.nettype t r)
      return .nettype dta n r (.same t)
  | .net nt st dt delay ds =>
    if let some d := ds.head? then setPos d.ann
    let (dta, t) ← elabType dt
    unless validNetTy t do error s!"nets must have a 4-state integral data type (6.7.1), not {describe t}"
    let da ← delay.mapM annSelf
    let dsa ← ds.mapM fun d => declarator t d (fun t => .var t true)
    if st.charge.isSome && nt != .trireg then
      error "a charge strength is only allowed for trireg nets (6.3.2.1)"
    return .net nt st dta da dsa
  | .param isLocal dt ds =>
    if let some d := ds.head? then setPos d.ann
    let (dta, t) ← elabType dt
    let dsa ← ds.mapM fun d => paramDeclarator isLocal dt d t
    return .param isLocal dta dsa
  | .typeParam isLocal n dflt p => withPos p do
    let ovs := (← get).overrides
    let override : Option ParamVal := if isLocal then none else ovs.lookup n
    match override, dflt with
    | some (ParamVal.type t), _ =>
      declare n (.typedef t)
      let dta ← match dflt with
        | some dt => pure (some (← elabType dt).1)
        | none => pure none
      return .typeParam isLocal n dta (.same t)
    | _, some dt =>
      let (dta, t) ← elabType dt
      declare n (.typedef t)
      return .typeParam isLocal n (some dta) (.same t)
    | _, none => error s!"type parameter '{n}' without a default type"
  | .typedef dt n ud p => withPos p do
    let (dta, t) ← elabType dt (some n)
    let (uda, us) ← unpackedDims ud
    let t := withUdims t us
    declare n (.typedef t)
    return .typedef dta n uda (.same t)
  | .import p i => importDecl p i; return .import p i
  | .genvar ns =>
    for n in ns do declare n (.genvar none)
    return .genvar ns
  | .forwardType n _ =>
    -- a forward declaration of a class (8.27) or other type (6.18)
    if (← lookup none n).isNone then
      if ((← get).classDecls.get? n).isSome then declare n (.classT n)
      else
        declare n (.classT n)
        allowRedeclaration n
    return .forwardType n (.same Ty.void)
  | .letDecl p n ps body => withPos p <| withWhere s!"let '{n}'" do
    let mut seen : List String := []
    let mut psa : List (LetPort Ann) := []
    let mut infos : List (String × Option Ty × Option (Expr Pos)) := []
    for port in ps do
      if seen.contains port.name then error s!"duplicate formal argument '{port.name}' (11.12)"
      seen := seen ++ [port.name]
      match port.dt with
      | some dt =>
        let (dta, t) ← elabType dt
        -- `event` or a type allowed in assertions (11.12, 16.6)
        if t matches .event then
          error s!"formal argument '{port.name}' of type event: not supported (11.12)"
        unless t.isIntegral || t.isReal do
          error s!"formal argument '{port.name}' of let has type {describe t}; it must be integral or real (11.12, 16.6)"
        psa := psa ++ [{ dt := some dta, name := port.name, dflt := port.dflt }]
        infos := infos ++ [(port.name, some t, port.dflt)]
      | none =>
        psa := psa ++ [{ dt := none, name := port.name, dflt := port.dflt }]
        infos := infos ++ [(port.name, none, port.dflt)]
    -- the names of the body are resolved where the let is declared, and
    -- declared before it (11.12)
    let env ← get
    for (q, sc, x) in body.idents do
      if sc.isNone && !seen.contains x && x != "this" && x != "super" && x != "$root" &&
          (← lookup none x).isNone && !env.units.contains x then
        withPos q (error s!"undeclared identifier '{x}' in the body of let '{n}' (11.12)")
    let key ← freshUid
    let li : LetInfo := { name := n, ports := infos, body, scopes := env.scopes,
                          scopeIds := env.scopeIds }
    modify fun e => { e with lets := e.lets.insert key li }
    declare n (.letDecl key)
    return .letDecl p n psa body

/-! ### Statements (Clause 12) -/

/-- An event control (9.4.2); `@s` with a named sequence `s` waits for
the end point of a match of `s` (9.4.2.4), and is represented by the
name of the sequence, of type `void`. -/
def timing (t : Timing Pos) : TC (Timing Ann) := do
  match t with
  | .event evs =>
    let mut out := []
    for ev in evs do
      match ← svaInstance? ev.e with
      | some (p, d, _) =>
        withPos p do
          if d.isProperty then
            error s!"'{d.name}' is a property: an event control takes a sequence (9.4.2.4)"
          if ev.edge.isSome then error s!"an edge of the sequence '{d.name}' (9.4.2.4)"
          let sa ← svaElab (.bool ev.e)
          unless sa.isSeq do error s!"'{d.name}' is not a sequence (9.4.2.4)"
        let iff ← ev.iff.mapM annSelf
        let x : EventExpr Ann := { edge := none, e := .ident (Ann.same .void) none d.name, iff }
        out := out ++ [x]
      | none =>
        match ← svaTiming (.event [ev]) with
        | .event xs => out := out ++ xs
        | _ => pure ()
    return .event out
  | t => svaTiming t

def forkReturn : String :=
  "a return statement in a fork (9.3.2): it cannot return from the enclosing subroutine"

/-- `return` is only allowed in a subroutine (12.8) and in the code
blocks of a `randsequence` (18.17.6), and not in a fork (9.3.2). -/
def checkReturn : TC Unit := do
  let env ← get
  unless env.stmtCtx.inSubr || env.stmtCtx.inRandseq do
    error "a return statement outside of a subroutine (12.8)"
  if env.inFork then error forkReturn

/-! ### Restrictions of procedures and jump statements -/

/-- The statements of the code blocks of a production item (18.17). -/
def rsProdStmts : Nat → RsProd α → List (Stmt α)
  | 0, _ => []
  | fuel + 1, p =>
    match p with
    | .item .. => []
    | .code s => [s]
    | .ifElse _ t e => rsProdStmts fuel t ++ (e.map (rsProdStmts fuel)).getD []
    | .rep _ p => rsProdStmts fuel p
    | .case _ is => is.flatMap fun (_, p) => rsProdStmts fuel p

/-- The statements immediately contained in the statement `s`. -/
def Stmt.kids : Stmt α → List (Stmt α)
  | .ifStmt _ _ t e => t :: e.toList
  | .caseStmt _ _ _ _ items | .randcase items => items.map fun | .mk _ b => b
  | .block _ _ _ body => body
  | .forLoop _ _ _ b | .whileLoop _ b | .doWhile b _ | .repeatLoop _ b | .forever b
  | .timed _ b | .wait _ b | .foreach _ _ b => [b]
  | .assertion _ _ _ _ p f | .concurrent (.mk _ _ _ _ _ _ p f) => p.toList ++ f.toList
  | .randsequence _ ps => ps.flatMap fun
    | .mk _ _ _ _ rules => rules.flatMap fun
      | .mk xs _ c => xs.flatMap (rsProdStmts elabDepthLimit) ++ c.toList
      | .randJoin _ xs => xs.flatMap (rsProdStmts elabDepthLimit)
  | _ => []

/-- The number of event controls of the statement `s` (9.2.2.4). -/
def eventControls : Nat → Stmt α → Nat
  | 0, _ => 0
  | fuel + 1, s =>
    let own := match s with
      | .timed (.delay _) _ => 0
      | .timed .. => 1
      | _ => 0
    own + (s.kids.map (eventControls fuel)).sum

/-- Can the statement `s` of the body of a task block (9.2.2.2.2): does it
contain, other than in a `fork-join_none`, a timing control, a wait
statement, `wait fork`, `expect` or a call of a task that can block?
`seen` are the tasks being checked; the called tasks are looked up in the
current scope, and tasks that are not found (also methods) are taken not
to block. -/
def mayBlock (seen : List String) : Nat → Stmt Pos → TC Bool
  | 0, _ => pure false
  | fuel + 1, s => do
    match s with
    | .timed .. | .wait .. | .waitFork | .blocking _ _ (some _) _
    | .concurrent (.mk _ .expect ..) => return true
    | .block _ (some .join_none) _ _ => return false
    | .expr (.call _ sc n _) _ =>
      let key := s!"{sc}::{n}"
      if seen.contains key then return false
      let some (.subr true ..) ← lookupSubr sc n | return false
      let some (.funBody k) ← lookup sc (funBodyName n) | return false
      let some fd := (← get).funDecls.get? k | return false
      fd.f.body.anyM (mayBlock (key :: seen) fuel)
    | _ => s.kids.anyM (mayBlock seen fuel)

/-- The position of a timing control, if it has an expression. -/
def timingPos : Timing Pos → Pos
  | .delay e => e.ann
  | .event (ev :: _) => ev.e.ann
  | .repeat_ n _ => n.ann
  | _ => default

/-- The `always_comb` or `always_latch` procedure (`""` if none) that
encloses the statement being checked, and the clause of its
restrictions (9.2.2.2.2, 9.2.2.3). -/
def combProc : TC (Option (String × String)) := do
  match (← get).stmtCtx.proc with
  | "always_comb" => return some ("always_comb", "9.2.2.2.2")
  | "always_latch" => return some ("always_latch", "9.2.2.2.2, 9.2.2.3")
  | _ => return none

/-- `what` blocks: an error in a function, a final procedure, an
`always_comb` or an `always_latch` procedure (13.4.4, 9.2.3, 9.2.2.2.2). -/
def noBlock (what : String) (clause : String := "") : TC Unit := do
  if (← get).inFunc then
    let (w, c, pl) ← funcCtx
    error s!"{what} in {w} ({c}{clause}): {pl} cannot block"
  if let some (p, c) ← combProc then
    error s!"{what} in an {p} procedure ({c}{clause}): {p} procedures cannot block"

/-- A blocking timing control (a delay, or the timing control of a
blocking assignment) in an `always_ff` procedure (9.2.2.4). -/
def noBlockingTiming (what : String) : TC Unit := do
  if (← get).stmtCtx.proc == "always_ff" then
    error s!"{what} in an always_ff procedure (9.2.2.4): always_ff procedures cannot have blocking timing controls"

/-- A call of the task `n` (with scope `sc`) from an `always_comb`,
`always_latch` or `always_ff` procedure: the task shall not block
(9.2.2.2.2, 9.2.2.4). -/
def checkTaskCall (sc : Option String) (n : String) : TC Unit := do
  let p := (← get).stmtCtx.proc
  let c := match p with
    | "always_comb" => "9.2.2.2.2" | "always_latch" => "9.2.2.2.2, 9.2.2.3"
    | _ => "9.2.2.4"
  unless p == "always_comb" || p == "always_latch" || p == "always_ff" do return
  if ← mayBlock [] elabDepthLimit (.expr (.call default sc n []) false) then
    error s!"task '{n}' called from an {p} procedure can block ({c}): it contains a timing control or a wait statement"

/-- The keyword of a restricted `always` procedure (9.2.2.2 to
9.2.2.4); `""` for a general purpose `always`. -/
def alwaysName : AlwaysKind → String
  | .always => "" | .always_comb => "always_comb"
  | .always_latch => "always_latch" | .always_ff => "always_ff"

/-- Run `m` with the statement context changed by `f`, restoring it after. -/
def withStmtCtx (f : StmtCtx → StmtCtx) (m : TC α) : TC α := do
  let saved := (← get).stmtCtx
  modify fun e => { e with stmtCtx := f saved }
  let r ← m
  modify fun e => { e with stmtCtx := saved }
  return r

/-- The body of a loop, where `break` and `continue` are allowed (12.8). -/
def loopBody (m : TC α) : TC α := withStmtCtx (fun c => { c with inLoop := true }) m

/-- A `break` or `continue` statement (`kw`) is only allowed in a loop, and
not across a fork to control a loop outside of it (12.8); `break` also
ends a `randsequence` (18.17.6). -/
def checkJump (kw : String) : TC Unit := do
  let env ← get
  if env.stmtCtx.inLoop || (kw == "break" && env.stmtCtx.inRandseq) then return
  if env.inFork then
    error s!"a {kw} statement in a fork, outside of a loop of the fork (12.8): it cannot control a loop outside of the fork"
  error s!"a {kw} statement outside of a loop (12.8)"

/-- The operand of an event trigger `->`/`->>` (15.5.1): an event. -/
def triggered (e : Expr Pos) : TC (Expr Ann) := do
  let ea ← annSelf e
  unless ea.ann.self == .event do
    withPos e.ann (error s!"an event trigger needs an event, not {describe ea.ann.self} (15.5.1)")
  return ea

def optTiming : Option (Timing Pos) → TC (Option (Timing Ann))
  | some t => some <$> timing t
  | none => pure none

/-- Type the labels and the expression of a case statement: all are
evaluated at the common type of all of them (12.5). -/
def caseExprs (e : Expr Pos) (labels : List (List (Expr Pos))) :
    TC (Expr Ann × List (List (Expr Ann))) := do
  let et ← infer e
  let lts ← labels.mapM fun ls => ls.mapM fun l =>
    match l with
    | .rangeItem _ lo hi => do
      let lot ← infer lo
      let hit ← infer hi
      pure (Expr.rangeItem (cmpCtx lot.ann hit.ann) lot hit)
    | l => infer l
  let fm ← formals
  let c := lts.foldl (fun c ls => insideCtx c ls) et.ann
  let ann (x : Expr Ty) : Expr Ann := propagate fm (ctxOperand c x.ann) x
  let ea := ann et
  let lsa := lts.map fun ls => propInside fm c ls
  noteTypes e ea
  for (ls, las) in labels.zip lsa do
    for (l, la) in ls.zip las do noteTypes l la
  return (ea, lsa)

def assignment (lhs rhs : Expr Pos) (lv : Expr Pos → TC (Expr Ty)) :
    TC (Expr Ann × Expr Ann) := do
  let lt ← lv lhs
  let fm ← formals
  let la := propagateSelf fm lt
  noteTypes lhs la
  return (la, ← annAssign lt.ann rhs)

/-- The left-hand side of a procedural continuous assignment (10.6): a
variable or net, a member or a concatenation of these; with `force`
(`nets = true`), also a bit-select or part-select of a vector net. -/
def procAssignLhs (nets : Bool) (kw : String) (e : Expr Pos) : TC Unit := do
  match e with
  | .ident .. | .member .. => pure ()
  | .concat _ es => es.attach.forM fun ⟨x, _⟩ => procAssignLhs nets kw x
  | .select _ b _ | .range _ b _ _ | .indexed _ b _ _ _ =>
    let isNet ← match b with
      | .ident _ s n => do pure ((← lookup s n) matches some (.var _ true))
      | _ => pure false
    unless nets && isNet do
      withPos e.ann (error s!"the left-hand side of '{kw}' shall not be a bit-select or part-select{
        if nets then " of a variable" else ""} (10.6)")
  | _ => withPos e.ann (error s!"invalid left-hand side of '{kw}' (10.6)")
termination_by e
decreasing_by have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega

/-- The annotated items of an assertion's action block. -/
def optStmt (f : Stmt Pos → TC (Stmt Ann)) : Option (Stmt Pos) → TC (Option (Stmt Ann))
  | some s => some <$> f s
  | none => pure none

/-- A call of `$finish`, `$stop` (20.2), of a severity task (20.10), or of
`$exit` (24.7), at `p`.  The optional argument of `$finish` and `$stop` selects
the diagnostic messages (Table 20-2).  The optional first argument of
`$fatal`, its `finish_number`, is passed to the implicit call of `$finish`.
Both are integral; the values other than 0, 1 and 2 count as 1.  A string
as the first argument of `$fatal` starts the message instead, as in common
usage: a string literal, a concatenation of string literals, or an
expression of type `string`.  `$exit` has no argument.
The elaborated call of `$finish`, `$stop` and `$fatal` has two arguments
in front: the position of the call (a string literal), and the
diagnostic level (1 if omitted); those of `$fatal` follow with its
message.  The severity tasks need the hierarchical name of the scope of
the call (20.10): `$fatal`, `$error`, `$warning` and `$info` get the part
of it below the design element (`Env.procPath`, a string literal) as
their second argument, after the position, in front of the level of
`$fatal` and of the message. -/
def finishCall (p : Pos) (n : String) (as : List (Expr Pos)) : TC (Expr Ty) := do
  let as := match as with | [.empty _] => [] | as => as
  if n == "$exit" then
    unless as.isEmpty do error "$exit has no arguments (24.7)"
    return .sysCall .void n []
  let level (a : Expr Pos) : TC (Expr Ty) := withPos a.ann do
    let xt ← inferArg a
    let what := if n == "$fatal" then "the finish number of $fatal" else s!"the argument of {n}"
    let sec := if n == "$fatal" then "20.10" else "20.2"
    unless xt.ann.isIntegral do
      error s!"{what} has type {describe xt.ann}, not an integral type ({sec})"
    return xt
  let one : Expr Pos := .lit p (.int { size := none, based := false, signed := true,
                                        base := .dec, digits := "1" })
  let pos ← inferArg (.lit p (.str (toString p)))
  let scope ← inferArg (.lit p (.str (".".intercalate (← get).procPath.reverse)))
  if n == "$error" || n == "$warning" || n == "$info" then
    return .sysCall .void n (pos :: scope :: (← as.mapM inferArg))
  if n == "$fatal" then
    -- the string literals are integral, and so are their concatenations
    let str? : Expr Pos → Option String
      | .lit _ (.str s) => some s
      | .concat _ es@(_ :: _) =>
        String.join <$> es.mapM fun | .lit _ (.str s) => some s | _ => none
      | _ => none
    let (lv, msg) ← match as with
      | [] => pure (← inferArg one, [])
      | a :: rest => match str? a with
        | some s => pure (← inferArg one, .lit a.ann (.str s) :: rest)
        | none =>
          if (← inferArg a).ann matches .string then pure (← inferArg one, a :: rest)
          else pure (← level a, rest)
    return .sysCall .void n (pos :: scope :: lv :: (← msg.mapM inferArg))
  let lv ← match as with
    | [] => inferArg one
    | [a] => level a
    | _ => error s!"{n} has at most one argument (20.2)"
  return .sysCall .void n [pos, lv]

/-- An expression used as a statement, with `fuel` (`elabDepthLimit`): subroutine calls (including
tasks and void functions), method calls, increments, and system tasks. -/
def exprStmtF (fuel : Nat) (e : Expr Pos) : TC (Expr Ann) := withPos e.ann do
  match fuel with
  | 0 => error depthLimitMsg
  | fuel + 1 =>
  if let some e' ← scopeChain? e then return ← exprStmtF fuel e'
  match e with
  | .call _ s n as =>
    match ← lookupSubr s n with
    | some (.subr isTask ret fs nreq nms) =>
      if isTask && (← get).inFunc then
        let (w, c, _) ← funcCtx
        error s!"task '{n}' called from {w} ({c})"
      if isTask then checkTaskCall s n
      let ats ← callArgs s!"'{n}'" fs nreq true as nms
      let sc ← canonScope s
      -- `cg::get_coverage()` of a covergroup type (19.8)
      coverScopeCall sc n ats
      return propagateSelf (← formals) (.call ret sc n ats)
    | _ =>
      match ← builtinCall? e true with
      | some r => return propagateSelf (← formals) r
      | none => error s!"undeclared subroutine '{n}'"
  | .methodCall p (.call _ (some "#") c cs) n as =>
    adorned (exprStmtF fuel (.call p (some (← classScopeKey c cs)) n as))
  | .methodCall p (.member q o c) n as =>
    if n == "constraint_mode" || n == "rand_mode" then
      if let some r ← memberModeCall? p o c n as true then return propagateSelf (← formals) r
    let ot ← inferPrefix (.member q o c)
    return propagateSelf (← formals) (← methodCallTy ot n as true)
  | .methodCall p (.ident q none c) n as =>
    if (n == "constraint_mode" || n == "rand_mode") && (← get).curClass.isSome then
      if let some r ← memberModeCall? p (.ident q none "this") c n as true then
        return propagateSelf (← formals) r
    return propagateSelf (← formals) (← methodCallTy (← inferPrefix (.ident q none c)) n as true)
  | .methodCall _ o n as =>
    let ot ← inferPrefix o
    return propagateSelf (← formals) (← methodCallTy ot n as true)
  | .sysCall p n as =>
    if ["$finish", "$stop", "$exit", "$fatal", "$error", "$warning", "$info"].contains n then
      return propagateSelf (← formals) (← finishCall p n as)
    if isSysTask n then
      -- an empty argument of a display task prints a space (21.2.1.1)
      let display := ["$display", "$write", "$fdisplay", "$fwrite", "$strobe", "$monitor"].any
        (n.startsWith ·)
      let ats ← as.mapM fun a => match a with
        | .empty _ => if display then pure (Expr.empty Ty.void) else inferArg a
        | _ => inferArg a
      -- `$set_coverage_db_name ( filename )`, `$load_coverage_db ( filename )` (19.9)
      if n == "$set_coverage_db_name" || n == "$load_coverage_db" then
        match ats with
        | [a] =>
          unless a.ann matches .string || a.ann.isIntegral do
            error s!"the argument of '{n}' is the file name of the coverage database: it has type {describe a.ann} (19.9)"
        | _ => error s!"'{n}' takes one argument, the file name of the coverage database (19.9)"
      return propagateSelf (← formals) (.sysCall .void n ats)
    annSelf e
  | e => annSelf e

/-- An expression used as a statement (see `exprStmtF`). -/
def exprStmt (e : Expr Pos) : TC (Expr Ann) := exprStmtF elabDepthLimit e

/-- A concurrent assertion (16.14): the clock is the explicit one, the
clock of the enclosing `always` procedure (16.14.6), or the default
clocking (14.12); likewise for `disable iff` (16.15). -/
def concAssert (f : Stmt Pos → TC (Stmt Ann)) (c : ConcAssert Pos) : TC (ConcAssert Ann) := do
  match c with
  | .mk p k label clock dis prop pa fa => withPos p <| withWhere "assertion" do
    let env ← get
    let clocka ← match clock with
      | some t => some <$> svaTiming t
      | none => pure (env.procClock <|> env.defaultClock)
    let (idis, propA) ← svaTop prop
    if dis.isSome && idis.isSome then
      error "nested 'disable iff' (16.12.1)"
    let disa ← match dis <|> idis with
      | some x => some <$> svaBool x
      | none => pure env.defaultDisable
    if k == .coverSeq && !propA.isSeq then error "'cover sequence' requires a sequence (16.14.3)"
    return .mk p k label clocka disa propA (← optStmt f pa) (← optStmt f fa)

/-- Register a named block's scope for hierarchical references (23.6);
`isStmt` for a named block of a statement (9.3.4). -/
def registerBlock (name : String) (sc : Scope) (isArray : Bool := false) (isStmt : Bool := false) :
    TC Unit := do
  let id := String.intercalate "." ((← get).path.reverse ++ [name])
  addBlockScope id sc
  if isStmt then modify fun e => { e with stmtBlocks := e.stmtBlocks.insert id }
  if !(← currentScope).contains name then declare name (.block id isArray)

/-- The source of an assignment to a streaming concatenation (11.4.14.3):
a value of a bit-stream type with at least as many bits as the target. -/
def checkStreamSource (target : Ty) (rhs : Expr Ty) : TC Unit := do
  unless rhs.ann.isBitStream || rhs.isStream do
    error s!"the source of an assignment to a streaming concatenation must have a bit-stream type, not {describe rhs.ann} (11.4.14.3)"
  if let (some wt, some ws) := (target.streamBits?, rhs.ann.streamBits?) then
    if ws < wt then
      error s!"the source ({ws} bits) has fewer bits than the streaming concatenation target ({wt} bits) (11.4.14.3)"

/-- `stmt` with `fuel`, which bounds the nesting depth of the
statements (`elabDepthLimit`). -/
def stmtF (fuel : Nat) (s : Stmt Pos) : TC (Stmt Ann) := do
  match fuel with
  | 0 => error depthLimitMsg
  | fuel + 1 =>
  match s with
  | .null => return .null
  | .blocking l op ctl r =>
    if let some c := ctl then
      withPos (timingPos c) do
        noBlock "a timing control of a blocking assignment"
        noBlockingTiming "a timing control of a blocking assignment"
    let lt ← inferLvalue l
    recordDriver .proc l
    let ctla ← optTiming ctl
    let fm ← formals
    let rt ← inferWith lt.ann r
    withPos r.ann do
      if op == .eq then
        if l.isStream then checkStreamSource lt.ann rt
        else checkAssignE lt.ann rt
      if let some b := op.toBinOp? then
        if (binaryTy b lt.ann rt.ann).isNone then error "invalid operand types for an operator assignment"
        if lt.ann.isEnumTy then
          error s!"operator assignment to a variable of enum type {describe lt.ann}: the int result needs a cast (6.19.4)"
    let la := propagateSelf fm lt
    let ra := propagate fm (opAssignCtx op lt.ann rt.ann) rt
    noteTypes l la
    noteTypes r ra
    return .blocking la op ctla ra
  | .nonblocking l ctl r =>
    let (la, ra) ← assignment l r inferLvalue
    recordDriver .proc l
    return .nonblocking la (← optTiming ctl) ra
  | .expr e v => return .expr (← exprStmt e) v
  | .ifStmt q c t e =>
    -- the scope of the pattern identifiers of the predicate extends to the
    -- true branch (12.6.2)
    let (ca, ta) ← scopedIf c.hasMatch do
      let ca := propagateSelf (← formals) (← predicate c)
      noteTypes c ca
      unless ca.ann.self.isNumeric || ca.ann.self matches .cls _ do
        withPos c.ann (error s!"if condition has type {describe ca.ann.self}")
      return (ca, ← stmtF fuel t)
    let ea ← match e with
      | some e => pure (some (← stmtF fuel e))
      | none => pure none
    return .ifStmt q ca ta ea
  | .caseStmt q k ins e items =>
    if items.any (fun | .mk ls _ => ls.any (·.hasMatch)) then
      -- pattern-matching case statement (12.6.1): each item has a scope
      -- for its pattern identifiers
      let ea ← annSelf e
      let mut itemsA : Array (CaseItem Ann) := #[]
      for it in items do
        match it with
        | .mk ls b =>
          let r ← withScope do
            let lsa ← ls.mapM fun l => do
              return propagateSelf (← formals) (← casePattern ea.ann.self l)
            return CaseItem.mk lsa (← stmtF fuel b)
          itemsA := itemsA.push r
      return .caseStmt q k ins ea itemsA.toList
    let (e, labels) ← typeCase e (items.map fun | .mk ls _ => ls)
    let (ea, lsa) ← caseExprs e labels
    let mut itemsA : Array (CaseItem Ann) := #[]
    for (it, ls) in items.zip lsa do
      match it with
      | .mk _ b => itemsA := itemsA.push (CaseItem.mk ls (← stmtF fuel b))
    return .caseStmt q k ins ea itemsA.toList
  | .block n par ds body =>
    let inFunc := (← get).inFunc
    if inFunc && (par == some .join || par == some .join_any) then
      let (w, c, _) ← funcCtx
      error s!"fork-join and fork-join_any in {w} ({c}): only fork-join_none is allowed"
    if par.isSome then
      if let some (p, c) ← combProc then
        error s!"a fork-join statement in an {p} procedure ({c}): {p} procedures cannot contain fork-join statements"
    -- the processes spawned by fork-join_none may block (13.4.4)
    if par == some .join_none then modify fun e => { e with inFunc := false }
    let inFork := (← get).inFork
    if par.isSome then modify fun e => { e with inFork := true }
    -- a jump statement cannot control a loop outside of a fork (12.8)
    let jumps (c : StmtCtx) : StmtCtx :=
      if par.isSome then { c with inLoop := false, inRandseq := false } else c
    let procPath := (← get).procPath
    if let some name := n then modify fun e => { e with procPath := name :: procPath }
    let (r, sc) ← withStmtCtx jumps <| withScope do
      let dsa ← ds.mapM decl
      let ba ← body.mapM (stmtF fuel)
      return (Stmt.block n par dsa ba, ← currentScope)
    modify fun e => { e with inFunc := inFunc, inFork := inFork, procPath }
    if let some name := n then registerBlock name sc (isStmt := true)
    -- an unnamed block without declarations is no scope (9.3.5): the
    -- named blocks in it are names of the enclosing scope (23.6)
    if n.isNone && ds.isEmpty then
      for (k, sym) in sc do
        if let .block .. := sym then
          if !(← currentScope).contains k then declare k sym
    return r
  | .forLoop init c step body =>
    let (r, sc) ← withScope do
      let ia ← init.mapM fun
        | .decl dt d => do
          let (dta, t) ← elabType dt
          return ForInit.decl dta (← declarator t d (fun t => .var t false))
        | .assign l r => do
          let (la, ra) ← assignment l r inferLvalue
          recordDriver .proc l
          return ForInit.assign la ra
      let ca ← match c with
        | some c => pure (some (← annSelf c))
        | none => pure none
      let sa ← step.mapM annSelf
      return (Stmt.forLoop ia ca sa (← loopBody (stmtF fuel body)), ← currentScope)
    -- without loop variable declarations, there is no implicit block
    -- (12.7.1): the named blocks in the loop are names of the enclosing
    -- scope (23.6)
    unless init.any (· matches .decl ..) do
      for (k, sym) in sc do
        if let .block .. := sym then
          if !(← currentScope).contains k then declare k sym
    return r
  | .foreach arr vars body =>
    let aa ← annSelf arr
    let dims := foreachDims aa.ann.self
    if vars.length > dims.length then
      withPos arr.ann (error s!"foreach over {describe aa.ann.self} with {vars.length} loop variables (12.7.3)")
    withScope do
      for (v, t) in vars.zip (dims.take vars.length) do
        if let some n := v then declare n (.var t false)
      return .foreach aa vars (← loopBody (stmtF fuel body))
  | .whileLoop c b => return .whileLoop (← annSelf c) (← loopBody (stmtF fuel b))
  | .doWhile b c => return .doWhile (← loopBody (stmtF fuel b)) (← annSelf c)
  | .repeatLoop n b => return .repeatLoop (← annSelf n) (← loopBody (stmtF fuel b))
  | .forever b => return .forever (← loopBody (stmtF fuel b))
  | .timed ctl b =>
    withPos (timingPos ctl) do
      noBlock "a timing control"
      if ctl matches .delay _ then noBlockingTiming "a delay control"
    return .timed (← timing ctl) (← stmtF fuel b)
  | .wait c b =>
    withPos c.ann (noBlock "a wait statement")
    return .wait (← annSelf c) (← stmtF fuel b)
  | .ret p none => withPos p do
    checkReturn
    match (← get).retTy with
    | some .void | none => return .ret p none
    | some t => error s!"return without a value in a function returning {describe t} (13.4.1)"
  | .ret p (some e) =>
    withPos e.ann checkReturn
    match (← get).retTy with
    | some .void =>
      let ea ← annSelf e
      unless ea.ann.self matches .void do
        withPos p (error "a void function, task or constructor must not return a value (13.4.1)")
      return .ret p (some ea)
    | some t => return .ret p (some (← annAssign t e))
    | none => withPos e.ann (error "return with a value outside of a function")
  | .brk => checkJump "break"; return .brk
  | .cont => checkJump "continue"; return .cont
  | .randcase items =>
    -- the weights are integral expressions (18.16)
    let itemsA ← items.mapM fun
      | .mk ls b => do
        let lsa ← ls.mapM fun w => do
          let wt ← infer w
          withPos w.ann (checkIntegral "randcase weight" wt)
          return propagateSelf (← formals) wt
        pure (CaseItem.mk lsa (← stmtF fuel b))
    return .randcase itemsA
  | .randsequence top ps =>
    -- productions (18.17): names, result types and port types
    let mut sigs : List (String × Ty × List Ty) := []
    for p in ps do
      let .mk pos r nm pts _ := p
      if sigs.any (·.1 == nm) then withPos pos (error s!"production '{nm}' is declared twice (18.17)")
      let (_, rt) ← elabType r
      let fts ← pts.mapM fun pt => do pure (← elabType pt.dt).2
      sigs := sigs ++ [(nm, rt, fts)]
    if let some t := top then
      unless sigs.any (·.1 == t) do error s!"randsequence: unknown production '{t}' (18.17)"
    let sigsF := sigs
    let rec item (kf : Nat) (x : RsProd Pos) : TC (RsProd Ann) := do
      match kf with
      | 0 => error depthLimitMsg
      | kf + 1 =>
      match x with
      | .item pos nm as => withPos pos do
        let some (_, _, fts) := sigsF.find? (·.1 == nm) |
          error s!"randsequence: unknown production '{nm}' (18.17)"
        let ats ← callArgs s!"production '{nm}'" fts fts.length true as
        let fm ← formals
        return .item pos nm (propArgs fm fts ats)
      | .code s => return .code (← stmtF kf s)
      | .ifElse c t e => do
        let ca ← annSelf c
        return .ifElse ca (← item kf t) (← e.mapM (item kf))
      | .rep k p => do
        let kt ← infer k
        checkIntegral "repeat count" kt
        return .rep (propagateSelf (← formals) kt) (← item kf p)
      | .case e is => do
        -- analogous to the case statement (18.17.3): the expression and the
        -- labels at their common type (12.5)
        let (ea, lsa) ← caseExprs e (is.map (·.1))
        let isa ← (is.zip lsa).mapM fun ((_, p), ls) => do pure (ls, ← item kf p)
        return .case ea isa
    let saved := (← get).retTy
    let savedInFork := (← get).inFork
    -- `return` ends the production and `break` the randsequence (18.17.6)
    modify fun e => { e with inFork := false }
    let psa ← withStmtCtx (fun c => { c with inRandseq := true }) <| withScope do
      -- the values of productions are referred to by their names in the
      -- code blocks (18.17.7)
      for (nm, rt, _) in sigs do
        unless rt matches .void do
          if !(← currentScope).contains nm then declare nm (.var rt false)
      ps.mapM fun p => do
        let .mk pos r nm pts rules := p
        let (ra, rt) ← elabType r
        withScope do
          let ptsA ← pts.mapM fun pt => do
            let (dta, t) ← elabType pt.dt
            let d ← declarator t pt.d (fun t => .var t false)
            pure { dir := pt.dir, dt := dta, d : TfPort Ann }
          -- `return` in a code block ends the production (18.17.6)
          modify fun e => { e with retTy := some rt }
          let rulesA ← rules.mapM fun
            | .mk xs w c => do
              let xsa ← xs.mapM (item fuel)
              let wa ← w.mapM fun w => do
                let wt ← infer w
                withPos w.ann (checkIntegral "production weight" wt)
                return propagateSelf (← formals) wt
              return RsRule.mk xsa wa (← c.mapM (stmtF fuel))
            | .randJoin b xs => do
              return RsRule.randJoin (← b.mapM annSelf) (← xs.mapM (item fuel))
          return RsProduction.mk pos ra nm ptsA rulesA
    modify fun e => { e with retTy := saved, inFork := savedInFork }
    return .randsequence top psa
  | .disable n => return .disable n
  | .waitFork => noBlock "a wait fork statement"; return .waitFork
  | .disableFork => return .disableFork
  | .trigger e => return .trigger (← triggered e)
  | .ntrigger c e => return .ntrigger (← optTiming c) (← triggered e)
  | .assertion p k d c pa fa => withPos p do
    -- 16.4: the pass and fail statements of a deferred assertion are
    -- each a single subroutine call
    if d.isDeferred then
      for x in [pa, fa] do
        if let some x := x then
          unless x matches .null | .expr (.call ..) _ | .expr (.sysCall ..) _ | .expr (.methodCall ..) _ do
            error "an action of a deferred assertion that is not a subroutine call (16.4)"
    let ca ← annSelf c
    unless ca.ann.self.isNumeric do error s!"assertion expression has type {describe ca.ann.self}"
    -- without a fail statement, a failing assertion calls `$error` (16.3),
    -- whose message has the scope of the assertion (20.10)
    let fa := match fa with
      | none =>
        if k == .cover || k == .coverSeq then none
        else some (.expr (.sysCall p "$error" [.lit p (.str "assertion failed")]) false)
      | some x => some x
    return .assertion p k d ca (← optStmt (stmtF fuel) pa) (← optStmt (stmtF fuel) fa)
  | .concurrent c =>
    if let .mk p .expect .. := c then
      withPos p (noBlock "an expect statement" ", 16.17")
    return .concurrent (← concAssert (stmtF fuel) c)
  | .procAssign k l r =>
    -- `assign`/`deassign` apply to variables, `force`/`release` also to
    -- nets (10.6.1, 10.6.2); they are type-checked as assignments
    let nets := k == .force || k == .release
    let kw := match k with
      | .assign => "assign" | .deassign => "deassign" | .force => "force" | .release => "release"
    procAssignLhs nets kw l
    -- a procedural `assign` counts as a procedural assignment; `force` is
    -- neither procedural nor continuous (6.5)
    if k == .assign then recordDriver .proc l
    let lv := if nets then inferLvalueAs false else inferLvalue
    match r with
    | some r =>
      let (la, ra) ← assignment l r lv
      return .procAssign k la (some ra)
    | none => return .procAssign k (propagateSelf (← formals) (← lv l)) none

/-- An annotated statement (Clause 9 to 12, 18.16, 18.17). -/
def stmt (s : Stmt Pos) : TC (Stmt Ann) := stmtF elabDepthLimit s

/-! ### Subroutines (Clause 13) -/

/-- Old-style ports may be declared again as variables (13.3); a port
declared in a port list in parentheses may not (23.9). -/
def redeclaredType (decls : List (Decl Pos)) (p : TfPort Pos) : Option (DataType Pos) :=
  if !p.oldStyle then none else
  decls.findSome? fun
    | .var _ _ dt ds => if ds.any (·.name == p.d.name) then some dt else none
    | _ => none

def subroutine (f : Subroutine Pos) : TC (Subroutine Ann) := withPos f.ann <|
  withWhere s!"{if f.isTask then "task" else "function"} '{f.name}'" do
  let (reta, ret) ← elabType f.ret
  let (_, fs, nreq, nms) ← subroutineSig f
  -- no `ref` formals in a subroutine with a static lifetime (13.5.2): its
  -- lifetime is that of the declaration, else that of the enclosing
  -- module, interface, program or package (6.21); class methods are
  -- automatic (8.6)
  let env ← get
  let isMethod := env.curClass.isSome || (f.name.splitOn "::").length > 1
  let automatic := f.lifetime == some .automatic ||
    (f.lifetime.isNone && (isMethod || env.unitLifetime == some .automatic))
  unless automatic do
    if let some p := f.ports.find? (·.dir == .ref) then
      withPos p.d.ann <| error s!"'{p.d.name}' is passed by reference, which is illegal in a {if f.isTask then "task" else "function"} with a static lifetime (13.5.2)"
  -- the subroutine is visible in its own body (recursion)
  if !(← currentScope).contains f.name then
    declare f.name (.subr f.isTask ret fs nreq nms)
  if (← get).curClass.isNone then registerFunBody f
  let saved := (← get).retTy
  let savedInFunc := (← get).inFunc
  let savedInFork := (← get).inFork
  let savedPath := (← get).procPath
  modify fun e => { e with procPath := [f.name] }
  let r ← withStmtCtx (fun _ => { inSubr := true }) <| withScope do
    let ports ← f.ports.mapM fun p => do
      -- an old-style port gets the type of its declaration in the body
      -- (`input x; real x;`), as in the signature
      let (dta, t) ← elabType ((redeclaredType f.decls p).getD p.dt)
      -- a `const ref` formal may not be written (13.5.2)
      let d ← declarator t p.d (fun t => if p.isConst then .constVar t else .var t false)
      if (redeclaredType f.decls p).isSome then allowRedeclaration p.d.name
      pure { dir := p.dir, dt := dta, d, isConst := p.isConst : TfPort Ann }
    if !f.isTask && !(ret matches .void) && f.name != "new" then
      -- the function name is an implicit variable of the return type (13.4.1)
      declare f.name (.var ret false)
    modify fun e => { e with retTy := if f.isTask || f.name == "new" then none else some ret,
                             inFunc := !f.isTask, inFork := false }
    let dsa ← f.decls.mapM decl
    let ba ← f.body.mapM stmt
    pure ({ isTask := f.isTask, lifetime := f.lifetime, ret := reta, name := f.name,
            ports, decls := dsa, body := ba, ann := .same ret : Subroutine Ann }, ← currentScope)
  modify fun e => { e with retTy := saved, inFunc := savedInFunc, inFork := savedInFork,
                           procPath := savedPath }
  -- the scope of the subroutine, for hierarchical references to its
  -- variables (23.6, 23.9); the name itself remains the subroutine
  let id := String.intercalate "." ((← get).path.reverse ++ [f.name])
  addBlockScope id r.2
  return r.1

end SV
