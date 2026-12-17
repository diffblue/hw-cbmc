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
    let t ← match dt with
      | .implicit none [] => do
        let xt ← infer x
        pure xt.ann
      | .implicit (some s) [] => do
        let xt ← infer x
        pure (Ty.bv xt.ann.width (s == Signing.signed) xt.ann.fs)
      | _ => pure dtTy
    let t := withUdims t us
    -- an override is the literal of a value of type `vt` (23.10): the
    -- check is for `vt`, which may be an enum type
    let xa ← if let some (.value _ vt) := override then do
        checkAssign t vt
        let et ← inferWith t x
        pure (propagate (← formals) (assignCtx t et.ann) et)
      else annAssign t x
    if let some r ← nonConstRef? x then
      error s!"parameter '{d.name}': '{r}' is not a constant (11.2.1)"
    -- the value at the type of the parameter (11.8.2, 6.20.2)
    let v ← try some <$> (do return Sim.convert (← evalAnn xa) xa.ann.final t) catch msg => do
      -- reported if the parameter is used in a constant expression
      let sid := (← get).scopeIds.headD 0
      modify fun e => { e with paramErrors := e.paramErrors.insert (sid, d.name) msg }
      pure none
    declare d.name (.param t v)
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
  return (ann et, lts.map fun ls => propInside fm c ls)

def assignment (lhs rhs : Expr Pos) (lv : Expr Pos → TC (Expr Ty)) :
    TC (Expr Ann × Expr Ann) := do
  let lt ← lv lhs
  let fm ← formals
  return (propagateSelf fm lt, ← annAssign lt.ann rhs)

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
        error s!"task '{n}' called from a function (13.4.4)"
      let ats ← callArgs s!"'{n}'" fs nreq true as nms
      return propagateSelf (← formals) (.call ret s n ats)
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
  | .sysCall _ n as =>
    if isSysTask n then
      -- an empty argument of a display task prints a space (21.2.1.1)
      let display := ["$display", "$write", "$fdisplay", "$fwrite", "$strobe", "$monitor"].any
        (n.startsWith ·)
      let ats ← as.mapM fun a => match a with
        | .empty _ => if display then pure (Expr.empty Ty.void) else inferArg a
        | _ => inferArg a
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

/-- Register a named block's scope for hierarchical references (23.6). -/
def registerBlock (name : String) (sc : Scope) (isArray : Bool := false) : TC Unit := do
  let id := String.intercalate "." ((← get).path.reverse ++ [name])
  modify fun e => { e with blockScopes := e.blockScopes.insert id sc }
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
    return .blocking (propagateSelf fm lt) op ctla (propagate fm (opAssignCtx op lt.ann rt.ann) rt)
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
      let mut itemsA := []
      for it in items do
        match it with
        | .mk ls b =>
          let r ← withScope do
            let lsa ← ls.mapM fun l => do
              return propagateSelf (← formals) (← casePattern ea.ann.self l)
            return CaseItem.mk lsa (← stmtF fuel b)
          itemsA := itemsA ++ [r]
      return .caseStmt q k ins ea itemsA
    let (e, labels) ← typeCase e (items.map fun | .mk ls _ => ls)
    let (ea, lsa) ← caseExprs e labels
    let mut itemsA := []
    for (it, ls) in items.zip lsa do
      match it with
      | .mk _ b => itemsA := itemsA ++ [CaseItem.mk ls (← stmtF fuel b)]
    return .caseStmt q k ins ea itemsA
  | .block n par ds body =>
    let inFunc := (← get).inFunc
    if inFunc && (par == some .join || par == some .join_any) then
      error "fork-join and fork-join_any in a function (13.4.4): only fork-join_none is allowed"
    -- the processes spawned by fork-join_none may block (13.4.4)
    if par == some .join_none then modify fun e => { e with inFunc := false }
    let inFork := (← get).inFork
    if par.isSome then modify fun e => { e with inFork := true }
    let (r, sc) ← withScope do
      let dsa ← ds.mapM decl
      let ba ← body.mapM (stmtF fuel)
      return (Stmt.block n par dsa ba, ← currentScope)
    modify fun e => { e with inFunc := inFunc, inFork := inFork }
    if let some name := n then registerBlock name sc
    return r
  | .forLoop init c step body =>
    withScope do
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
      return .forLoop ia ca sa (← stmtF fuel body)
  | .foreach arr vars body =>
    let aa ← annSelf arr
    let dims := foreachDims aa.ann.self
    if vars.length > dims.length then
      withPos arr.ann (error s!"foreach over {describe aa.ann.self} with {vars.length} loop variables (12.7.3)")
    withScope do
      for (v, t) in vars.zip (dims.take vars.length) do
        if let some n := v then declare n (.var t false)
      return .foreach aa vars (← stmtF fuel body)
  | .whileLoop c b => return .whileLoop (← annSelf c) (← stmtF fuel b)
  | .doWhile b c => return .doWhile (← stmtF fuel b) (← annSelf c)
  | .repeatLoop n b => return .repeatLoop (← annSelf n) (← stmtF fuel b)
  | .forever b => return .forever (← stmtF fuel b)
  | .timed ctl b =>
    if (← get).inFunc then
      error "a timing control in a function (13.4.4): functions cannot block"
    return .timed (← timing ctl) (← stmtF fuel b)
  | .wait c b =>
    if (← get).inFunc then error "a wait statement in a function (13.4.4): functions cannot block"
    return .wait (← annSelf c) (← stmtF fuel b)
  | .ret none =>
    if (← get).inFork then error forkReturn
    match (← get).retTy with
    | some .void | none => return .ret none
    | some t => error s!"return without a value in a function returning {describe t} (13.4.1)"
  | .ret (some e) =>
    if (← get).inFork then error forkReturn
    match (← get).retTy with
    | some t => return .ret (some (← annAssign t e))
    | none => withPos e.ann (error "return with a value outside of a function")
  | .brk => return .brk
  | .cont => return .cont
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
        let ea ← annSelf e
        let isa ← is.mapM fun (ls, p) => do pure (← ls.mapM annSelf, ← item kf p)
        return .case ea isa
    let saved := (← get).retTy
    let psa ← withScope do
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
    modify fun e => { e with retTy := saved }
    return .randsequence top psa
  | .disable n => return .disable n
  | .waitFork => return .waitFork
  | .disableFork => return .disableFork
  | .trigger e => return .trigger (← triggered e)
  | .ntrigger c e => return .ntrigger (← optTiming c) (← triggered e)
  | .assertion p k d c pa fa => withPos p do
    let ca ← annSelf c
    unless ca.ann.self.isNumeric do error s!"assertion expression has type {describe ca.ann.self}"
    return .assertion p k d ca (← optStmt (stmtF fuel) pa) (← optStmt (stmtF fuel) fa)
  | .concurrent c =>
    if let .mk p .expect .. := c then
      if (← get).inFunc then
        withPos p (error "an expect statement in a function (13.4.4, 16.17): functions cannot block")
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

/-- Old-style ports may be declared again as variables (13.3). -/
def redeclaredType (decls : List (Decl Pos)) (n : String) : Option (DataType Pos) :=
  decls.findSome? fun
    | .var _ _ dt ds => if ds.any (·.name == n) then some dt else none
    | _ => none

def subroutine (f : Subroutine Pos) : TC (Subroutine Ann) := withPos f.ann <|
  withWhere s!"{if f.isTask then "task" else "function"} '{f.name}'" do
  let (reta, ret) ← elabType f.ret
  let (_, fs, nreq, nms) ← subroutineSig f
  -- the subroutine is visible in its own body (recursion)
  if !(← currentScope).contains f.name then
    declare f.name (.subr f.isTask ret fs nreq nms)
  if (← get).curClass.isNone then registerFunBody f
  let saved := (← get).retTy
  let savedInFunc := (← get).inFunc
  let savedInFork := (← get).inFork
  let r ← withScope do
    let ports ← f.ports.mapM fun p => do
      let (dta, t) ← elabType p.dt
      -- a `const ref` formal may not be written (13.5.2)
      let d ← declarator t p.d (fun t => if p.isConst then .constVar t else .var t false)
      if (redeclaredType f.decls p.d.name).isSome then allowRedeclaration p.d.name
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
  modify fun e => { e with retTy := saved, inFunc := savedInFunc, inFork := savedInFork }
  -- the scope of the subroutine, for hierarchical references to its
  -- variables (23.6, 23.9); the name itself remains the subroutine
  let id := String.intercalate "." ((← get).path.reverse ++ [f.name])
  modify fun e => { e with blockScopes := e.blockScopes.insert id r.2 }
  return r.1

end SV
