/-
  Elaboration of module items, generate constructs (Clause 27), instances
  (23.3), interfaces and modports (Clause 25), classes (Clause 8),
  sequence/property declarations and concurrent assertions (Clause 16),
  design units, packages, and source text.

  In the default mode each design unit is checked once, with its
  parameters at their default values, and the body of a generate loop is
  checked once, for the first value of the genvar; errors in generate
  blocks are deferred (`deferGen`).  Then `checkSourceEnv` elaborates the
  design from its top-level units with `Env.select`: generate loops are
  unrolled, only the selected generate blocks are elaborated, and each
  instance refers to the specialization of its unit with the instance's
  parameter values (23.3.1, 23.10, 27.3–27.5).  `Env.unroll` (see
  `Elaborate.lean`) expands generate constructs in the same way for the
  simulator.
-/
import elaboration.Stmt
import elaboration.Covergroup
import elaboration.Rewrite

namespace SV

open TC

/-! ### Instances -/

/-- Is `e` a net lvalue whose nets are all `interconnect` nets (6.6.8)?
An error if it mixes them with other nets. -/
def isInterconnectLv (e : Expr Pos) : TC Bool := do
  let roots := lvRoots e
  if roots.isEmpty || !isLv e then return false
  let mut ics := 0
  for (s, n) in roots do
    if let some (.interconnect _) ← lookup s n then ics := ics + 1
  if ics == 0 then return false
  if ics < roots.length then
    error "a port connection that mixes interconnect nets with other nets (6.6.8)"
  return true

/-- The type `t` of the connection of the port `p` is compatible with the
port type (23.3.3): an input port is assigned from its connection (checked
by `annAssign`), an output port to it, an inout port both ways (6.22.3);
a ref port and its connection have equivalent types (23.3.3.2, 6.22.2).
Integral types are converted; unpacked types need the same number of
elements and equivalent element types. -/
def checkPortType (p : PortSig) (t : Ty) : TC Unit := do
  if p.ty matches .void || t matches .void then return
  let env ← get
  match p.dir with
  | .input => pure ()
  | .ref =>
    unless p.ty.equiv t do
      error s!"ref port '{p.name}' of type '{p.ty}' connected to an expression of type '{t}', which is not equivalent (23.3.3.2, 6.22.2)"
  | d =>
    let dir := if d == .output then "output" else "inout"
    unless assignCompatibleIn env t p.ty do
      error s!"{dir} port '{p.name}': a value of type '{p.ty}' cannot be assigned to type '{t}' (6.22.3, 23.3.3)"
    unless d == .output || assignCompatibleIn env p.ty t do
      error s!"{dir} port '{p.name}': a value of type '{t}' cannot be assigned to type '{p.ty}' (6.22.3, 23.3.3)"

/-- The connection of the inout port `p` is a net (or a concatenation of
nets), not a variable (23.3.3.2, 23.3.3.3). -/
def inoutNets (p : PortSig) (e : Expr Pos) : TC Unit := do
  for (s, n) in lvRoots e do
    if let some (.var _ false) ← lookup s n then
      error s!"inout port '{p.name}' connected to variable '{n}': an inout port connects to nets only (23.3.3.2)"

/-- The index at position `k` of a range, counted from its left
index. -/
def Rng.atPos (r : Rng) (k : Nat) : Int :=
  if r.msb ≥ r.lsb then r.msb - k else r.msb + k

/-- The indices `[i]...[j]` of the elements of an array of instances
(23.3.2) or interface ports (25.4) with the dimensions `ds`, from the left
index to the right index of each dimension, the last dimension fastest,
with their positions. -/
def instIndices : List Rng → List (String × List Nat)
  | [] => [("", [])]
  | r :: rs =>
    let inner := instIndices rs
    (List.range r.width).flatMap fun k =>
      inner.map fun (s, ps) => (s!"[{r.atPos k}]" ++ s, k :: ps)

/-- The type of an implicit connection `.n` or `.*` to the port `p`
(23.3.2.3, 23.3.2.4). -/
def implicitConnType (p : PortSig) (n : String) (conn : Bool) : TC Unit := do
  if p.empty || p.interconnect || p.ty matches .intf .. then return
  let s ← get
  let r ← try some <$> annSelf (.ident s.pos none n) catch _ => pure none
  set s
  let some ea := r | return
  if ea.ann.self.intfArr?.isSome || p.ty matches .void then return
  unless p.ty.equiv ea.ann.self do
    let k := if conn then s!"'.{n}'" else "'.*'"
    error s!"implicit connection {k}: port '{n}' of type '{p.ty}' and '{n}' of type '{ea.ann.self}' are not equivalent (23.3.2.3, 6.22.2)"
  if p.dir == .inout then inoutNets p (.ident s.pos none n)

/-- The types of the interfaces in the connection `e` of an interface port
or of an array of interface ports: an interface instance, an array of
them, or an assignment pattern of these (10.9.1). -/
def intfLeafTys (e : Expr Pos) : TC (List Ty) :=
  match e with
  | .pattern _ items => do
    let tys ← items.attach.mapM fun ⟨x, _⟩ => intfLeafTys x
    return tys.flatten
  | .repl _ _ xs => do
    let tys ← xs.attach.mapM fun ⟨x, _⟩ => intfLeafTys x
    return tys.flatten
  | e => do
    let some (_, t) := (← withPos e.ann (annSelf e)).ann.self.intfArr? | return []
    return [t]
termination_by sizeOf e
decreasing_by all_goals (have := List.sizeOf_lt_of_mem ‹_›; simp at this ⊢; omega)

/-- Check that the connection `e` of the array of interface ports `pn` of
the interface `i`, or of its part with the dimensions `ds`, gives an
interface instance for each element: the items of an assignment pattern
are interface instances, or arrays of them with the remaining dimensions. -/
def checkIntfElems (pn i : String) (e : Expr Pos) : List Rng → TC Unit
  | [] => check e []
  | r :: rs =>
    match e with
    | .pattern _ items => do
      for x in items do
        match x with
        | .repl _ _ xs => for y in xs do checkIntfElems pn i y rs
        | .keyDefault .. | .keyIndex .. | .keyMember .. => pure ()
        | x => checkIntfElems pn i x rs
    | e => check e (r :: rs)
where
  check (e : Expr Pos) (ds : List Rng) : TC Unit := withPos e.ann do
    let t := (← annSelf e).ann.self
    if let some (es, .intf j _) := t.intfArr? then
      if es.map (·.width) == ds.map (·.width) && (unitBase i == unitBase j || i == "*") then return
    let what := if ds.isEmpty then "an element" else
      s!"a part with the dimensions {String.join (ds.map Rng.toString)}"
    error s!"{what} of the array of interface ports '{pn}' of type '{i}' is connected to {describe t} (25.3)"

/-- The annotated connection `c` (the `idx`th of `conns`) of an instance
of a unit with the port signatures `sig`; `arrayed` for an array of
instances. -/
def portConn (sig : Option (Array PortSig × Std.HashMap String PortSig)) (idx : Nat)
    (c : PortConn Pos) (conns : List (PortConn Pos) := []) (arrayed : Bool := false) :
    TC (PortConn Ann) := do
  let portTy : Option PortSig := sig.bind fun (ps, byName) =>
    match c with
    | .ordered _ => ps[idx]?
    | .named n _ | .namedImplicit n => byName.get? n
    | .wildcard => none
  let connect (e : Expr Pos) : TC (Expr Ann) := withPos e.ann do
    -- an interconnect net connects to ports only, as a net lvalue of
    -- interconnect nets (6.6.8); it takes the type of what it connects
    if ← isInterconnectLv e then
      if let some { isVar := true, .. } := portTy then
        error "an interconnect net connected to a variable port (23.3.3.2)"
      let saved := (← get).inConn
      modify fun env => { env with inConn := true }
      let ea ← annSelf e
      modify fun env => { env with inConn := saved }
      return ea
    if let some { interconnect := true, .. } := portTy then
      -- an interconnect port takes the type of its connection
      declareImplicit e
      return ← annSelf e
    if let some { ty := .unpacked t0 d0, name := pn, .. } := portTy then
      if let some (ds, .intf i mp) := (Ty.unpacked t0 d0).intfArr? then
        -- an array of interface ports (25.4) takes an array of interface
        -- instances with the same dimensions, element by element, or an
        -- assignment pattern of interface instances (10.9.1)
        if e matches .pattern .. then
          let tys : List Ty ← try intfLeafTys e catch _ => pure []
          let i := match i, tys with
            | "*", .intf j _ :: _ => j
            | i, _ => i
          let ea ← annAssign (withUdims (.intf i mp) (ds.map .range)) e
          checkIntfElems pn i e ds
          return ea
        let ea ← annSelf e
        let dims (ds : List Rng) := String.join (ds.map Rng.toString)
        match ea.ann.self.intfArr? with
        | some (es, .intf j _) =>
          unless unitBase i == unitBase j || i == "*" do
            error s!"array of interface ports of type '{i}' connected to an array of instances of '{j}' (25.3)"
          -- (`elemConn` checks the dimensions for an array of instances)
          unless arrayed || es.map (·.width) == ds.map (·.width) do
            error s!"the array of interface ports '{pn}' with the dimensions {dims ds} is connected to {if es.isEmpty then "a single interface instance" else s!"an array of interface instances with the dimensions {dims es}"} (23.3.3)"
        | _ => error s!"array of interface ports of type '{i}' connected to {describe ea.ann.self} (25.3)"
        return ea
    match portTy with
    | some { ty := .intf i _, .. } =>
      -- an interface port takes an interface instance or port (25.3)
      if e matches .pattern .. then
        error "an assignment pattern connected to an interface port that is not an array"
      let ea ← annSelf e
      match ea.ann.self with
      | .intf j _ =>
        unless unitBase i == unitBase j || i == "*" do
          error s!"interface port of type '{i}' connected to an instance of '{j}' (25.3)"
      | t =>
        -- the port of an array of instances may be connected to an array
        -- of interface instances (23.3.3.5; the dimensions are checked by
        -- `elemConn`)
        match arrayed, t.intfArr? with
        | true, some (_, .intf j _) =>
          unless unitBase i == unitBase j || i == "*" do
            error s!"interface port of type '{i}' connected to an array of instances of '{j}' (25.3)"
        | _, _ => error s!"interface port of type '{i}' connected to {describe t} (25.3)"
      return ea
    | some { empty := true, .. } =>
      -- nothing inside the instance is connected to an empty port
      declareImplicit e
      annSelf e
    | some p =>
      declareImplicit e
      if p.dir == .input then
        -- the connection of an array of instances may be an array of the
        -- port connections (23.3.3.5) or be split over the instances
        -- (23.3.3): it keeps its self-determined type
        if arrayed then
          let s ← get
          let t? ← try some <$> infer e catch _ => pure none
          set s
          if let some t := t? then
            if (t.ann matches .unpacked .. && t.ann != p.ty) ||
               (t.ann.isIntegral && p.ty.isIntegral && t.ann.width != p.ty.width) then
              return ← annSelf e
        annAssign p.ty e
      else
        let et ← inferNetLvalue e
        -- the connection of an array of instances may be an array of
        -- the port connections (23.3.3.5)
        unless arrayed do checkPortType p et.ann
        if p.dir == .inout then inoutNets p e
        let ea := propagateSelf (← formals) et
        -- the connection to an output port is a continuous assignment (6.5)
        if p.dir == .output then recordDriver .port e
        return ea
    | none =>
      declareImplicit e
      annSelf e
  match c with
  | .ordered none => return .ordered none
  | .ordered (some e) => return .ordered (some (← connect e))
  | .named n none => return .named n none
  | .named n (some e) => return .named n (some (← connect e))
  | .namedImplicit n =>
    if (← lookup none n).isNone then error s!"implicit connection '.{n}': '{n}' is not declared"
    if let some p := portTy then unless arrayed do implicitConnType p n true
    if let some { dir := .output, .. } := portTy then recordDriver .port (.ident (← get).pos none n)
    return .namedImplicit n
  | .wildcard =>
    -- `.*` connects the ports with the names declared in the scope
    -- that are not connected by name (23.3.2.4); it is not a reference
    -- that imports a wildcard import candidate (`Env.wildImported`)
    let imported := (← get).wildImported
    unless arrayed do
      let byName : Std.HashSet String := conns.foldl (init := {}) fun m c =>
        match c with
        | .named n _ | .namedImplicit n => m.insert n
        | _ => m
      for p in (sig.map (·.1)).getD #[] do
        if p.name.isEmpty || byName.contains p.name then
          continue
        if (← lookup none p.name).isSome then implicitConnType p p.name false
    modify fun e => { e with wildImported := imported }
    return .wildcard

/-- Checks of the qualifiers of a class method: methods have automatic
lifetime (8.6), and a static method cannot be virtual (8.10). -/
def methodQuals (q : Quals) (f : Subroutine Pos) : TC Unit := withPos f.ann do
  if f.lifetime == some .static then
    error s!"method '{f.name}' declared with static lifetime: class methods have automatic lifetime (8.6)"
  if q.isStatic && q.isVirtual then
    error s!"method '{f.name}' is static and virtual: a static method cannot be virtual (8.10)"

/-- Is the innermost scope the body of the unit being checked (not a
generate block)? -/
def atUnitLevel : TC Bool := do
  let env ← get
  return env.curUnit.any (·.2 + 1 == env.scopes.length)

/-- Directions of the ports declared in a non-ANSI module body. -/
def portDirs (is : List (Item Pos)) : List (String × Dir) :=
  is.foldr (fun it acc => match it with
    | .portDecl dir _ _ _ ds => ds.map (fun d => (d.name, dir)) ++ acc
    | _ => acc) []

/-- The interface port declarations of a non-ANSI unit (A.2.1.2, 25.3):
the declarations `I x;` (`I` an interface) and `I.mp x;` of the items
`is` whose names are all port identifiers of the port list `ports` without
a direction declaration.  Returns `(name, interface, modport, unpacked
dimensions)` for each port, and the items without these declarations. -/
def nonAnsiIntfPorts (isIntf : String → Bool) (ports : List (Port Pos)) (is : List (Item Pos)) :
    List (String × String × Option String × List (Dim Pos)) × List (Item Pos) :=
  let dirs := portDirs is
  let refs : List String := ports.filterMap fun p => if p.pexpr.isNone then some p.d.name else none
  let isPort (n : String) : Bool := refs.contains n && !(dirs.any (·.1 == n))
  is.foldr (fun it (ps, rest) =>
    let intf? : Option (String × Option String × List (Declarator Pos)) := match it with
      | .decl (.var false none (.named none i [] []) ds) =>
        if isIntf i then some (i, none, ds) else none
      | .intfPortDecl _ i mp ds => some (i, some mp, ds)
      | _ => none
    match intf? with
    | some (i, mp, ds) =>
      if !ds.isEmpty && ds.all (fun d => isPort d.name && d.init.isNone) then
        (ds.map (fun d => (d.name, i, mp, d.udims)) ++ ps, rest)
      else (ps, it :: rest)
    | none => (ps, it :: rest)) ([], [])

/-- The interface ports of the ANSI header of `md` as port signatures
(the other ports have type `void`), for `intfArgs` when the check of the
unit with its default parameterization failed (e.g. because of a generic
interface port). -/
def intfPortSigs (env : Env) (md : Module Pos) : Option (List PortSig) :=
  if !md.ansi then
    let isIntf := fun n => (env.units.get? n).any (·.kind == .interface)
    let (ips, _) := nonAnsiIntfPorts isIntf md.ports md.items
    some <| md.ports.map fun p =>
      let ty := match ips.find? (·.1 == p.d.name) with
        | some (_, i, mp, _) => Ty.intf i mp
        | none => .void
      { name := p.d.name, dir := .inout, ty }
  else
  some <| md.ports.map fun p =>
    let ty := match p.intf, p.dt with
      | some (i, mp), _ => Ty.intf (i.getD "*") mp
      | none, some (.named none n [] []) =>
        if (env.units.get? n).any (·.kind == .interface) then Ty.intf n none else .void
      | _, _ => .void
    { name := p.d.name, dir := .inout, ty }

/-- The interface that the key `k` of `Env.units` stands for, with the
values of its parameters: in unroll mode, each interface instance has a
key of its own. -/
def intfParamKey (env : Env) (k : String) : String :=
  match (env.units.get? k).bind (·.scope) with
  | some sc => sc.foldl (init := unitBase k) fun s n x => match x with
    | .param t (some v) => s ++ s!";{n}={(ParamVal.value v t).key}"
    | .typedef t => s ++ s!";{n}={(ParamVal.type t).key}"
    | _ => s
  | none => k

/-- The interfaces of the instances and ports that the connections `cs`
connect to the interface ports of a unit with the port signatures `sig`
(25.3): `(".port", interface)` for each such port connected to a
specialization of its interface with other parameter values, or for a
generic interface port (`interface p`).  For an array of interface ports, these
are the interfaces of all its elements, if they are the same.  These are passed to the
specialization of the unit as overrides, so its interface ports have the
types of the interfaces they are connected to (23.10, 25.3). -/
def intfArgs (sig : Option (List PortSig)) (cs : List (PortConn Pos)) :
    TC (List (String × ParamVal)) := do
  let some ps := sig | return []
  -- only interface ports matter
  unless ps.any (·.ty.intfArr?.isSome) do return []
  let named : Std.HashSet String := Std.HashSet.ofList (cs.filterMap fun
    | .named n _ | .namedImplicit n => some n | _ => none)
  let byName : Std.HashMap String PortSig := ps.foldl (fun m p => m.insertIfNew p.name p) {}
  let psA := ps.toArray
  let pos := (← get).pos
  let pairs : List (PortSig × Expr Pos) := (cs.zipIdx.flatMap fun (c, k) =>
    match c with
    | .ordered (some e) => (psA[k]?.map (·, e)).toList
    | .named n (some e) => ((byName.get? n).map (·, e)).toList
    | .namedImplicit n => ((byName.get? n).map (·, .ident pos none n)).toList
    | .wildcard => (ps.filter (fun p => !named.contains p.name && !p.name.isEmpty)).map
        fun p => (p, .ident pos none p.name)
    | _ => [])
  let mut out := []
  for (p, e) in pairs do
    let some (_, .intf i _) := p.ty.intfArr? | continue
    let s ← get
    let tys ← try intfLeafTys e catch _ => pure []
    set s
    -- the elements of an array of interface instances have one type
    let .intf j jm :: rest := tys | continue
    let env ← get
    unless rest.all (fun
      | .intf k _ => k == j || intfParamKey env k == intfParamKey env j
      | _ => false) do continue
    if i == "*" || (unitBase j == unitBase i && j != i && j != unitBase i ++ "#()") then
      out := out ++ [("." ++ p.name, ParamVal.type (.intf j jm))]
  return out

/-- A subroutine with its signature elaborated and no body. -/
def subroutineStub (f : Subroutine Pos) : TC (Subroutine Ann) := withScope do
  let (reta, ret) ← elabType f.ret
  let ports ← f.ports.mapM fun q => withPos q.d.ann do
    let (dta, t) ← elabType q.dt
    let d ← declarator t { q.d with init := none } (fun t => .var t false)
    pure { dir := q.dir, dt := dta, d, isConst := q.isConst : TfPort Ann }
  return { isTask := f.isTask, lifetime := f.lifetime, ret := reta, name := f.name, ports,
           decls := [], body := [], ann := .same ret }

/-! ### DPI (Clause 35) -/

/-- The result types of imported and exported functions (35.5.5). -/
def dpiResultOk : Ty → Bool
  | .void | .real _ | .chandle | .string => true
  | .atom k _ => k != .integer && k != .time
  | .logic _ _ ds => ds.all (·.width == 1) && ds.length ≤ 1
  | _ => false

/-- The types of formal arguments of DPI subroutines (35.5.6): C types,
packed types, enums, and unpacked arrays and structures of those. -/
def dpiFormalOk : Ty → Bool
  | .void | .real _ | .chandle | .string | .atom .. | .logic .. | .enum .. | .packedArr .. => true
  | .struct _ k packed _ ms => packed || (k == .struct && go ms)
  | .unpacked e _ => dpiFormalOk e
  | _ => false
where go : Members → Bool
  | .nil => true
  | .cons _ t r => dpiFormalOk t && go r

/-! ### Predeclaration -/

/-- Declare an imported subroutine (35.5.4) ahead of its import
declaration, which declares it again; `false` if its signature cannot be
elaborated yet. -/
def predeclareImport (f : Subroutine Pos) : TC Bool := do
  if (← currentScope).contains f.name then return true
  -- declared after the `try` (see `predeclareData`)
  let some (ret, fs, nreq, nms) ← try some <$> subroutineSig f catch _ => pure none
    | return false
  declare f.name (.subr f.isTask ret fs nreq nms)
  allowRedeclaration f.name
  return true

/-- Declare the signature of the subroutines of a scope before checking
its items, so that they can be called before their declaration. -/
def predeclareSubroutines (items : List (Item Pos)) : TC Unit := do
  for it in items do
    if let .subroutine f := it then
      if !(← currentScope).contains f.name then
        -- declared after the `try` (see `predeclareData`)
        if let some (ret, fs, nreq, nms) ← try some <$> subroutineSig f catch _ => pure none then
          declare f.name (.subr f.isTask ret fs nreq nms)
          registerFunBody f
    if let .dpiImport _ _ _ _ f := it then discard (predeclareImport f)

def hasEnum : DataType Pos → Bool
  | .enum .. => true
  | .struct _ _ _ ms _ => ms.attach.any fun | ⟨.mk t _ _, _⟩ => hasEnum t
  | _ => false
decreasing_by have := List.sizeOf_lt_of_mem ‹_›; simp_wf; simp at this; omega

/-- Declare the nets and variables of a scope before checking its
items, so that procedural code can refer to them before their
declaration.  The declarations are elaborated again in order. -/
def predeclareData (items : List (Item Pos)) : TC Unit := do
  for it in items do
    let d? : Option (Decl Pos) := match it with
      | .decl (.var c lt dt ds) => some (.var c lt dt (ds.map ({ · with init := none })))
      | .decl (.net nt _ dt _ ds) => some (.net nt {} dt [] (ds.map ({ · with init := none })))
      | _ => none
    if let some d := d? then
      -- enum types declare their constants; those are not predeclared
      let (dt, ds, isNet) := match d with
        | .var _ _ dt ds => (dt, ds, false)
        | .net _ _ dt _ ds => (dt, ds, true)
        | _ => (DataType.void, [], false)
      unless hasEnum dt do
        -- on an error, the state is restored and the item is skipped; the
        -- names are declared after the `try`, which keeps the state
        -- before it (a scope updated in it would be copied)
        let syms ← try
            let (_, t) ← elabType dt
            let sc ← currentScope
            ds.filterMapM fun x => do
              if sc.contains x.name then return none
              let (_, us) ← unpackedDims x.udims
              return some (x.name, withUdims t us)
          catch _ => pure []
        for (x, t) in syms do
          if !(← currentScope).contains x then
            declare x (.var t isNet)
            allowRedeclaration x

/-- Declare named sequences and properties and class names before
checking the items of a scope (16.8, 8.27). -/
def predeclareNames (items : List (Item Pos)) : TC Unit := do
  for it in items do
    match it with
    | .svaDecl d =>
      if !(← currentScope).contains d.name then
        declare d.name (.svaDecl d)
        allowRedeclaration d.name
    | .classDecl cd =>
      if !(← currentScope).contains cd.name then
        declare cd.name (.classT cd.name)
        allowRedeclaration cd.name
    | _ => pure ()

/-! ### Generate constructs (27.4–27.6) -/

/-- New value of a genvar after the iteration step of a generate loop. -/
def genStep (v : String) (cur : Int) (step : Expr Pos) : TC Int := withScope do
  declare v (.genvar (some cur))
  -- the new value of `v` as in an assignment to an integer genvar
  -- (27.4, 11.4.1)
  let genvarTy := Ty.atom .integer true
  match step with
  | .assign p op (.ident q none w) r =>
    unless w == v do error s!"the step of a generate loop must assign '{v}' (27.4)"
    let rhs ← match op.toBinOp? with
      | none => pure r
      | some b => pure (Expr.binary p b (.ident q none w) r)
    constInt (← evalConstAt genvarTy rhs) genvarTy
  | .incDec p op (.ident q none w) =>
    unless w == v do error s!"the step of a generate loop must assign '{v}' (27.4)"
    let one : Expr Pos := .lit p (.int { size := none, based := false, signed := true,
                                         base := .dec, digits := "1" })
    let b := if op == .preInc || op == .postInc then BinOp.add else BinOp.sub
    constInt (← evalConstAt genvarTy (.binary p b (.ident q none w) one)) genvarTy
  | _ => error "unsupported generate loop step"

/-- A `localparam` for the value of a genvar in an unrolled loop
iteration (27.4). -/
def genvarParam (p : Pos) (v : String) (val : Int) : Item Pos :=
  .decl (.param true (.atom .int none) [{ name := v, udims := [], init := some (intLitExpr p val), ann := p }])

/-! ### Classes (Clause 8) -/

/-! ### Items -/


/-! ### Design units and packages -/

/-- The data type of a port of a user-defined nettype (6.6.7), or of an
`interconnect` port (6.6.8, 23.2.2.3: no data type, no `signed`, no
default value); `true` for an interconnect port.  Other ports keep `t`. -/
def portNettype (nt : Option NetType) (dt : Option (DataType Pos)) (t : Ty)
    (d : Declarator Pos) : TC (Ty × Bool) := withPos d.ann do
  match nt with
  | some (.user sc n) =>
    match ← lookup sc n with
    | some (.nettype t _) => return (t, false)
    | _ => error s!"'{n}' is not a nettype (6.6.7)"
  | some .interconnect =>
    match dt with
    | none | some (.implicit none _) => pure ()
    | some (.implicit (some _) _) => error s!"interconnect port '{d.name}' declared with a signing (23.2.2.1)"
    | some _ => error s!"interconnect port '{d.name}' with a data type: an interconnect has no data type (6.6.8)"
    if d.init.isSome then error s!"interconnect port '{d.name}' with a default value (23.2.2.4)"
    return (t, true)
  | _ => return (t, false)

/-- For a port `n` of an unresolved user-defined nettype (6.6.7), just
declared: record it among `Env.unresolvedNets`; `true` if it is one. -/
def unresolvedPort (nt : Option NetType) (n : String) : TC Bool := do
  let some (.user sc m) := nt | return false
  let some (.nettype _ none) ← lookup sc m | return false
  let sid := (← get).scopeIds.headD 0
  modify fun e => { e with unresolvedNets := e.unresolvedNets.insert (sid, n) }
  return true

/-- Declare the interface port `n` of the interface `i` (25.3), or the
array of interface ports with the dimensions `ds` (25.4) and its elements
`n[k]`.  Returns the annotated dimensions and the type of the port. -/
def declareIntfPort (n i : String) (mp : Option String) (ds : List (Dim Pos)) :
    TC (List (Dim Ann) × Ty) := do
  if ds.isEmpty then
    declare n (.intfInst i mp)
    return ([], .intf i mp)
  let (uda, us) ← unpackedDims ds
  let rs ← us.mapM fun
    | .range r => pure r
    | _ => error s!"invalid dimension of the array of interface ports '{n}': a range or a size (25.4)"
  let t := withUdims (.intf i mp) us
  declare n (.intfArr t)
  for (s, _) in instIndices rs do declare (n ++ s) (.intfInst i mp)
  return (uda, t)

/-- ANSI port declarations (23.2.2.2), with the inheritance of omitted
direction, kind and type from the previous port (23.2.2.3), and
interface ports (25.3). -/
def ansiPorts (ps : List (Port Pos)) : TC (List (Port Ann) × List PortSig) := do
  let mut out : Array (Port Ann) := #[]
  let mut sigs : Array (PortSig) := #[]
  let mut prev : Option (Dir × Option (DataType Pos) × Option NetType × Bool) := none
  for p in ps do
    setPos p.d.ann
    -- the interface that the port is connected to, for a specialization
    -- (`intfArgs`)
    let act := match (← get).overrides.lookup ("." ++ p.d.name) with
      | some (.type (.intf j jm)) => some (j, jm)
      | _ => none
    if let some (i, mp) := p.intf then
      let (iname, mp') := match act with
        | some (j, jm) => (j, mp.orElse fun _ => jm)
        | none => (i.getD "*", mp)
      if let some i := i then
        match (← get).units.get? i with
        | some u =>
          unless u.kind == .interface do error s!"'{i}' is not an interface"
          if let some m := mp then
            unless (u.modports.lookup m).isSome do error s!"interface '{i}' has no modport '{m}'"
        | none => error s!"unknown interface '{i}'"
      let (uda, t) ← declareIntfPort p.d.name iname mp' p.d.udims
      out := out.push { dir := none, nt := none, isVar := false, dt := none,
                        d := { name := p.d.name, udims := uda, init := none, ann := .same t },
                        intf := p.intf : Port Ann }
      sigs := sigs.push { name := p.d.name, dir := .inout, ty := t : PortSig }
      prev := none
      continue
    let inherit := p.dir.isNone && p.dt.isNone && p.nt.isNone && !p.isVar
    let (dir, dt, nt, isVar) := match inherit, prev with
      | true, some (d, dt, nt, v) => (d, dt, nt, v)
      | _, _ =>
        let d : Dir := p.dir.getD ((prev.map (fun x => x.1)).getD Dir.inout)
        (d, p.dt, p.nt, p.isVar)
    prev := some (dir, dt, nt, isVar)
    let (dta, t) ← match dt with
      | some dt => do
        let (a, t) ← elabType dt
        pure (some a, t)
      | none => pure (none, Ty.logic true false [])
    if let .intf i mp := t then
      -- `I x`: an interface port named by its interface (25.3)
      let (i', mp') := match act with
        | some (j, jm) => (j, mp.orElse fun _ => jm)
        | none => (i, mp)
      let (uda, t) ← declareIntfPort p.d.name i' mp' p.d.udims
      out := out.push { dir := none, nt := none, isVar := false, dt := dta,
                        d := { name := p.d.name, udims := uda, init := none, ann := .same t },
                        intf := some (some i, mp) : Port Ann }
      sigs := sigs.push { name := p.d.name, dir := .inout, ty := t : PortSig }
      prev := none
      continue
    let isNet := nt.isSome || (!isVar && dir != Dir.ref && match dt with
      | some (.implicit ..) | none => true
      | _ => dir == Dir.input || dir == Dir.inout)
    let (t, ic) ← portNettype nt dt t p.d
    let d ← declarator t p.d (fun t => if ic then .interconnect t else .var t isNet)
    -- a variable input port is driven by the port (6.5); so is an input
    -- port of an unresolved nettype (6.6.7)
    if dir == Dir.input && (!isNet || (← unresolvedPort nt p.d.name)) then
      recordDriver DriverKind.input (.ident p.d.ann none p.d.name)
    -- a net port without a net type has the net type of
    -- `default_nettype (22.8, 23.2.2.3)
    let dflt : Option NetType := (← get).implicitNet
    let pnt : Option NetType := match p.nt, nt, dflt with
      | none, none, some dn => if isNet && !ic && dn != NetType.wire then some dn else none
      | _, _, _ => p.nt
    out := out.push { dir := p.dir, nt := pnt, isVar := p.isVar, dt := dta, d : Port Ann }
    sigs := sigs.push { name := p.d.name, dir, ty := d.ann.self, interconnect := ic,
                        isVar := !isNet : PortSig }
  return (out.toList, sigs.toList)

/-- The port identifiers of a non-ANSI port expression (23.2.2.1). -/
def portRefNames : Expr α → List String
  | .ident _ _ n => [n]
  | .select _ b _ | .range _ b _ _ | .indexed _ b _ _ _ => portRefNames b
  | .concat _ es => (es.attach.map fun ⟨x, _⟩ => portRefNames x).flatten
  | _ => []
decreasing_by all_goals (try have := List.sizeOf_lt_of_mem ‹_›); simp_wf; omega

/-- The net declaration of an implicit net `n` of type `t` and net type
`nt` (6.10, 22.8). -/
def implicitNetDecl (nt : NetType) (n : String) (t : Ty) : Item Ann :=
  .decl (.net nt {} (.implicit none []) []
    [{ name := n, udims := [], init := none, ann := .same t }])

/-- Run `k`, which checks the items of a scope; the implicit nets it
declares get a net declaration before the items if their net type (the
`` `default_nettype ``) is not `wire`, so that the net type is in the
annotated tree (6.10, 22.8). -/
def withImplicitNets (k : TC (List (Item Ann))) : TC (List (Item Ann)) := do
  let saved := (← get).implicitNets
  modify fun e => { e with implicitNets := [] }
  let is ← k
  let ns := (← get).implicitNets.reverse
  modify fun e => { e with implicitNets := saved }
  match (← get).implicitNet with
  | some nt => return ns.map (fun (n, t) => implicitNetDecl nt n t) ++ is
  | none => return is

/-- The port declarations of a non-ANSI unit (23.2.2.1) whose ports are
nets without a net type and without a net declaration in the body `body`
get the net type `nt` of `` `default_nettype `` (22.8, 23.2.2.3). -/
def defaultPortNets (nt : NetType) (body : List (Item Pos)) (is : List (Item Ann)) :
    List (Item Ann) :=
  let declared : List String := body.flatMap fun
    | .decl (.var _ _ _ ds) | .decl (.net _ _ _ _ ds) => ds.map (·.name)
    | _ => []
  is.flatMap fun
    | .portDecl dir none false dt ds =>
      let net := dir == .input || dir == .inout || dt matches .implicit ..
      if !net || dir == .ref then [.portDecl dir none false dt ds] else
      let (dflt, rest) := ds.partition fun d => !declared.contains d.name
      (if dflt.isEmpty then [] else [.portDecl dir (some nt) false dt dflt]) ++
      (if rest.isEmpty then [] else [.portDecl dir none false dt rest])
    | it => [it]

/-- Modports declared in the items of an interface. -/
def modportsOf (is : List (Item α)) : List (String × List (Dir × String)) :=
  is.attach.flatMap fun
    | ⟨.modport n ps imps, _⟩ => [(n, ps ++ imps.map (Dir.inout, ·))]
    | ⟨.genRegion is, _⟩ => modportsOf is
    | _ => []
termination_by is
decreasing_by have := List.sizeOf_lt_of_mem ‹_›; simp_wf; simp at this; omega

/-- Check the generate block `b` (named `name`) of a conditional or loop
generate construct with `m`.  In the default mode, parameters have their
default values, which need not be those of any instance, and a block that
is not selected is not elaborated (27.3, 27.5): an error in the block is
not reported here but left to the elaboration of the design
(`checkSourceEnv`), and the block is kept empty. -/
def deferGen (name : String) (b : GenBlock Pos) (m : TC (GenBlock Ann)) (isArray := false) :
    TC (GenBlock Ann) := do
  if (← expanding) then m else
  try m catch _ =>
    modify fun e => { e with deferred := e.deferred + 1 }
    let .mk n _ := b
    let base := (name.splitOn "[").headD name
    let id := String.intercalate "." ((← get).path.reverse ++ [name])
    addBlockScope id {}
    if !(← currentScope).contains base then declare base (.block id (isArray || base != name))
    return .mk n []

/-- Run `m`, a constant evaluation for a generate construct with
`select`; `none` if the value is beyond the constant evaluator: the value
of a parameter is unknown (a parameter of `c`, or one that the error of
`m` names), or the expression is not supported.  Other errors, such as
a genvar with x or z bits (27.4), are errors, and so are all in `unroll`
mode. -/
def genValue? (c : Expr Pos) (m : TC α) : TC (Option α) := do
  if (← get).unroll then return some (← m)
  try some <$> m catch e =>
    let noValue (s : Option String) (n : String) : TC Bool := do
      return (← lookup s n) matches some (.param _ none)
    if ← c.idents.anyM fun (_, s, n) => noValue s n then return none
    if (e.splitOn "unsupported constant expression").length > 1 then return none
    -- the names quoted in the error
    let quoted := ((e.splitOn "'").zipIdx.filter (·.2 % 2 == 1)).map (·.1)
    if ← quoted.anyM (noValue none) then return none
    throw e

/-- The key of the specialization of unit `m` with parameter values
`vals` (23.10). -/
def specKey (m : String) (vals : List (String × ParamVal)) : String :=
  s!"{m}#({String.intercalate "," (vals.map fun (n, v) => s!"{n}={v.key}")})"

/-- The key in `Env.classes` of the covergroup type `n` declared in the
current scope (19.3).  It is qualified by the scope of the declaration,
so that covergroups of one name in different scopes are different
types, and a class, package or covergroup of the name elsewhere is not
affected (3.13, 23.9, 26.3): `p::n` in a package `p`, `$unit::n` in the
compilation unit, and in a module, interface or program the path of the
enclosing generate blocks, as in the ids of blocks (`m.n`, `m.g.n`;
`m#(W=8).n` in a specialization), without the indices of generate loops
(the default mode checks the body of a loop once).  A covergroup
embedded in a class `C` has the key `C::n` (`classSig`). -/
def coverKeyHere (n : String) : TC String := do
  let e ← get
  if e.curUnit.isSome then
    let path := match e.path.reverse, e.overrides with
      | m :: rest, ov@(_ :: _) => specKey m ov :: rest
      | p, _ => p
    let strip (c : String) : String := (c.splitOn "[").headD c
    return String.intercalate "." ((path.take 1 ++ (path.drop 1).map strip) ++ [n])
  if let some (p, _) := e.curPackage then return s!"{p}::{n}"
  return s!"$unit::{n}"

/-- Run `m` in the default mode, without `select` (`Env.fallback`). -/
def withoutSelect (m : TC α) : TC α := do
  let e0 ← get
  -- the hierarchy below is not known (defparams, 23.10.1)
  if e0.select && e0.dp.active then
    modify fun e => { e with dp := { e.dp with unsure := e.dp.unsure.push (e.dp.inst ++ e.path.reverse.drop 1) } }
  modify fun e => { e with select := false, fallback := true }
  let r ← m
  modify fun e => { e with select := e0.select, fallback := e0.fallback }
  return r

/-- The components of the hierarchical name of a defparam (23.6), with
the constant indices of instance arrays and generate loops (`g[1]`). -/
def dpName : Expr Pos → TC (List String)
  | .ident _ none n => pure [n]
  | .member _ b n => do return (← dpName b) ++ [n]
  | .select _ b i => do
    let cs ← dpName b
    let k ← evalConst i
    match cs.reverse with
    | c :: rest => return rest.reverse ++ [s!"{c}[{k}]"]
    | [] => return cs
  | e => withPos e.ann (error "a defparam assigns a hierarchical parameter name (23.10.1)")

/-- The parameters of a unit that an instance can override (23.2.3,
23.10): its parameter port list, or without one, the `parameter`
declarations of its body. -/
def overridable (m : Module Pos) : List (Decl Pos) :=
  if !m.params.isEmpty then m.params else
  m.items.filterMap fun | .decl d@(.param false ..) | .decl d@(.typeParam false ..) => some d | _ => none

/-! ### `defparam` with hierarchical targets (23.10.1, 23.10.4.1)

With defparams that `Rewrite` does not resolve (`DefparamState.active`),
the elaboration of the design from the top-level units records the
absolute path of every instance and generate block and every defparam
(`DefparamRec`); `resolveDefparams` resolves the targets to instance paths,
and the design is elaborated again with these values until they no longer
change (`checkSourceEnv`). -/

def dpJoin (p : List String) : String := String.intercalate "." p

/-- Run `m`; in a pass that only collects defparams
(`DefparamState.probe`), an error gives `dflt`. -/
def probeCatch (dflt : α) (m : TC α) : TC α := do
  if (← get).dp.probe then try m catch _ => pure dflt else m

/-- The absolute path of the current scope (an instance and the generate
blocks in it). -/
def dpScope : TC (List String) := do
  let e ← get
  return e.dp.inst ++ e.path.reverse.drop 1

/-- Record a scope of the design: an instance of `unit`, or a generate
block. -/
def dpAddPath (path : List String) (unit : Option String) (level : Nat) : TC Unit :=
  modify fun e => { e with dp := { e.dp with paths := e.dp.paths.push { path, unit, level } } }

/-- The parameter values `vals` of an instance of `md`, with the values
`dv` of the defparams that target it, which take precedence (23.10.3). -/
def dpMerge (md : Module Pos) (vals dv : List (String × ParamVal)) : List (String × ParamVal) :=
  let ok := (Rewrite.overridableNames md).filter (!·.2) |>.map (·.1)
  let dv := dv.filter (ok.contains ·.1)
  vals.filter (fun (n, _) => !dv.any (·.1 == n)) ++ dv

/-- The part of the key of the specialization of the instance `x` for the
defparams that target instances below it: two instances of a unit with
the same parameter values differ if these do. -/
def dpBelow (vals : Std.HashMap String (List (String × ParamVal))) (x : String) : String :=
  let pre := x ++ "."
  let es := vals.fold (fun acc k vs =>
    if k.startsWith pre then
      acc ++ vs.map fun (n, v) => s!"{(k.drop pre.length).toString}.{n}={v.key}"
    else acc) ([] : List String)
  if es.isEmpty then "" else "{" ++ String.intercalate "," (es.toArray.qsort (· < ·)).toList ++ "}"

/-- The defparam state for the elaboration of the instance `x` of unit
`m` (an array of instances if `isArr`). -/
def dpEnter (x : List String) (m : String) (isArr : Bool) : TC DefparamState := do
  let e ← get
  let inGen := e.path.length > 1
  return { e.dp with inst := x, chain := (x.length, m) :: e.dp.chain,
                     fence := if isArr then x.length else if inGen then x.length - 1 else e.dp.fence,
                     level := e.dp.level + (e.path.length - 1), atInst := true,
                     -- the instance that a bind directive creates (23.11)
                     bound := if e.dp.underBind && e.dp.bound == 0 then x.length else e.dp.bound }

/-- The defparams and scopes met in the elaboration of an instance with
the state `st` (`dpEnter`), relative to the instance. -/
def dpRelative (st : DefparamState) (rs : Array DefparamRec) (ps : Array DefparamPath) :
    Array DefparamRec × Array DefparamPath :=
  let n := st.inst.length
  (rs.map fun r => { r with origin := r.origin.drop n,
                            chain := (r.chain.filter (·.1 > n)).map fun (k, u) => (k - n, u),
                            fence := if r.fence > n then r.fence - n else 0,
                            bound := if r.bound > n then r.bound - n else 0,
                            level := r.level - st.level },
   ps.map fun q => { q with path := q.path.drop n, level := q.level - st.level })

/-- Record the defparams and scopes `c` of a specialization (`dpRelative`)
for a further instance of it with the state `st`. -/
def dpReplay (st : DefparamState) (c : Array DefparamRec × Array DefparamPath) : TC Unit := do
  let n := st.inst.length
  let rs := c.1.map fun r => { r with origin := st.inst ++ r.origin,
                                      chain := r.chain.map (fun (k, u) => (k + n, u)) ++ st.chain,
                                      fence := if r.fence > 0 then r.fence + n else st.fence,
                                      bound := if r.bound > 0 then r.bound + n else st.bound,
                                      level := r.level + st.level }
  let ps := c.2.map fun q => { q with path := st.inst ++ q.path, level := q.level + st.level }
  modify fun e => { e with dp := { e.dp with found := e.dp.found ++ rs, paths := e.dp.paths ++ ps } }

/-! ### Bind directives (23.11)

A bind directive adds the instances of its `bind_instantiation` to its
target scopes, as if they were instantiated at the end of these scopes.
The targets are kept in two tables of the environment
(`DefparamState.bindUnits`: the instances bound into all instances of a
unit; `bindInsts`: those bound into single instances, by instance path),
and `checkUnit` elaborates the instances of the tables at the end of the
unit it checks (`boundInst`), in every mode: so the bound instances are
ordinary `inst` items of the annotated units, also for the simulator and
the synthesis.

A directive of the compilation unit without target instances is entered
into `bindUnits` when it is checked.  The others are recorded by the
elaboration of the design like defparams with hierarchical targets
(`DefparamRec.bind`), `resolveBinds` resolves their target instances, and
the design is elaborated again with the tables until they no longer
change (`checkSourceEnv`). -/

/-- The part of the key of the specialization of the instance `x` for the
instances bound into it and into the instances below it: two instances
of a unit with the same parameter values differ if these do. -/
def bindBelow (binds : Std.HashMap String (Array BoundInst)) (x : String) : String :=
  if binds.isEmpty then "" else
  let pre := x ++ "."
  let es := binds.fold (fun acc k bs =>
    if k == x || k.startsWith pre then
      acc ++ bs.toList.map fun b => s!"{(k.drop x.length).toString}<{b.key}"
    else acc) ([] : List String)
  if es.isEmpty then "" else "[" ++ String.intercalate "," (es.toArray.qsort (· < ·)).toList ++ "]"

/-- The error that the instance of the module or program `m` cannot be
bound into the interface `u` (A.1.4 with footnote 4 of A.10): if the
target scope is an interface, or the target instance is an instance of
one, the instantiation is one of an interface (or of a checker). -/
def bindIntfMsg (env : Env) (u m : String) : Option String :=
  let kind (x : String) := (env.unitDecls.get? x).map (·.kind)
  if kind u == some UnitKind.interface && kind m != some UnitKind.interface then
    some s!"only an interface (or a checker) can be bound into the interface '{u}': '{m}' is a {((kind m).map (·.name)).getD "unit"} (23.11; A.1.4, footnote 4 of A.10)"
  else none

/-- The targets of the bind directive `bind t [: ts] m #(ps) is;` (23.11,
A.1.4): the instances it adds, its target scope, and the hierarchical
names of its target instances.  With `ts`, `t` is the target scope.
Without, `t` is a target instance, or, if it is the name of a design
unit, a target scope; in a design unit, such a name is both, and an
instance of that name takes precedence (`BindInfo.orInst`,
`resolveBinds`).  The target scope is a module or an interface, and `m`
a module, an interface or a program (the usual lookup of a definition
name); only an interface is bound into an interface.

The user-defined type names that are the values of type parameters of
`m` are visible in the scope of the directive (23.11); the types they
denote here are recorded in the instances (`BoundInst.types`). -/
def bindTargets (p : Pos) (t : Expr Pos) (ts : Option (List (Expr Pos))) (m : String)
    (ps : List (ParamConn Pos)) (is : List (Instance Pos)) :
    TC (BindInfo × List (List String)) := do
  let env ← get
  let simple := match t with
    | .ident _ none n => some n
    | _ => none
  let text ← match simple with
    | some n => pure n
    | none => do pure (dpJoin (← dpName t))
  let some md := env.unitDecls.get? m | do
    if env.udps.contains m then
      error s!"bind '{text}': '{m}' is a user-defined primitive; a bind directive instantiates a module, an interface or a program (23.11)"
    error s!"bind '{text}': module, interface or program '{m}' not found (checkers are not supported) (23.11)"
  -- the type names in the values of the type parameters
  let formals := Rewrite.overridableNames md
  let mut types : List (Option String × String × Ty) := []
  for (c, k) in ps.zipIdx do
    let name? : Option (String × Option String × String) := match c with
      | .ordered (.ident _ s x) =>
        formals[k]?.bind fun (f, isType) => if isType then some (f, s, x) else none
      | .named f (some (.ident _ s x)) => if formals.lookup f == some true then some (f, s, x) else none
      | .orderedType (.named s x _ _) => some ((formals[k]?.map (·.1)).getD "", s, x)
      | .namedType f (.named s x _ _) => some (f, s, x)
      | _ => none
    if let some (f, s, x) := name? then
      match ← typeName? (.ident p s x) with
      | some ty => types := types ++ [(s, x, ty)]
      | none =>
        error s!"bind '{text}': '{(s.map (· ++ "::")).getD ""}{x}', the value of the type parameter '{f}' of '{m}', is not a type name that is visible in the scope of the bind directive (23.11)"
  -- two instances of the directive with one name clash in every target
  -- scope (23.11, 3.13)
  for (i, k) in is.zipIdx do
    if (is.take k).any (·.name == i.name) then
      error s!"bind '{text}': the directive creates two instances named '{i.name}' in its target scope (23.11)"
  let insts := is.map fun i =>
    { pos := p, target := text, module := m, params := ps, inst := i, types : BoundInst }
  let scope (n : String) : TC Unit :=
    match (env.unitDecls.get? n).map (·.kind) with
    | some UnitKind.program =>
      error s!"bind '{text}': the target scope '{n}' is a program, not a module or an interface (23.11)"
    | some _ =>
      match bindIntfMsg env n m with
      | some msg => error s!"bind '{text}': {msg}"
      | none => pure ()
    | none => do
      if env.udps.contains n then
        error s!"bind '{text}': the target scope '{n}' is a user-defined primitive, not a module or an interface (23.11)"
      error s!"bind '{text}': the target scope '{n}' is not found (23.11)"
  match simple, ts with
  | some n, some xs =>
    scope n
    return ({ scope := some n, all := false, insts }, ← xs.mapM dpName)
  | some n, none =>
    if env.unitDecls.contains n then
      -- in a design unit, the name is also looked up as the name of an
      -- instance (23.8), which takes precedence (23.11, 23.9); the checks
      -- of the target scope are those of `resolveBinds`.  In the
      -- compilation-unit scope, the only instance of that name is that
      -- of a top-level unit `n` (3.12.1, 23.3.1), the only instance of `n`
      if env.curUnit.isSome then
        return ({ scope := some n, all := true, insts, orInst := true }, [[n]])
      scope n
      -- the new instance would itself be a target of the directive
      if n == m then
        error s!"bind '{text}': '{m}' cannot be bound into itself: the directive would bind into the instances it creates (23.11)"
      return ({ scope := some n, all := true, insts }, [])
    -- an instance of the scope of the directive, or an upward name (23.8)
    if env.curUnit.isNone then
      if env.udps.contains n then
        error s!"bind '{text}': the target scope '{n}' is a user-defined primitive, not a module or an interface (23.11)"
      error s!"bind '{text}': the target is not found (23.11)"
    return ({ scope := none, all := false, insts }, [[n]])
  | none, _ => return ({ scope := none, all := false, insts }, [← dpName t])

/-- For an error `msg` of the instantiation of a bind directive in its
target scope (`DefparamState.inBind`): if it says that a name is not
declared, and a declaration of the name is not visible to the directive
by the rules of 23.11, the message with this reason. -/
def bindHiddenNote (msg : String) : TC String := do
  let env ← get
  let some sid := bindScope? env | return msg
  let has (x : String) : Bool := (msg.splitOn x).length > 1
  -- the names quoted in the message
  let quoted := ((msg.splitOn "'").zipIdx.filter (·.2 % 2 == 1)).map (·.1)
  let k := (env.scopeIds.findIdx? (· == sid)).getD 0
  for q in quoted do
    unless has s!"undeclared identifier '{q}'" || has s!"'{q}' is not declared" ||
        has s!"undeclared function '{q}'" || has s!"unknown type '{q}'" ||
        has s!"'{q}', the value of the type parameter" do continue
    match env.importedAt.get? (sid, q) with
    | some (pk, _, false) =>
      if !env.wildImported.contains (sid, q) && (env.scopes[k]?.any (·.contains q)) then
        return s!"{msg}: a bind directive does not import '{q}' through the wildcard import of the package '{pk}' in its target scope (23.11)"
    | _ => pure ()
    if (env.scopes.drop (k + 1)).any (·.contains q) then
      return s!"{msg}: '{q}' is declared in, or imported into, the compilation-unit scope, which is not visible in a bind directive (23.11)"
  return msg

/-- The error that a bind directive binds into the instance `inst`
(`inside`: into an instance in or below `inst`), which is, or is below, the instance created by a bind directive whose path has
the length `bound` (`DefparamState.bound`; 0: not known, as in the
default mode; then `self`, as in `DefparamState.bindSelf`).  23.11 forbids binding underneath the scope of another
bind instantiation; this includes a directive with a target scope that
binds into all instances of a unit, one of which is below a bound
instance. -/
def underBindMsg (inst : List String) (bound : Nat) (self : String) (inside : Bool := false) :
    String :=
  if bound == 0 || inst.length < bound then
    match self.splitOn "." with
    | [u, n] => s!"the target scope is, or is below, the instance '{n}' that a bind directive creates in '{u}': no bind directive can bind underneath it (23.11)"
    | _ => "the target scope is, or is below, an instance created by a bind directive (23.11)"
  else if inside then
    s!"the target is in '{dpJoin inst}', which is, or is below, the instance '{dpJoin (inst.take bound)}' created by a bind directive: no bind directive can bind underneath it (23.11)"
  else if inst.length == bound then
    s!"the target '{dpJoin inst}' is an instance created by a bind directive, which no bind directive can bind into (23.11)"
  else
    s!"the target '{dpJoin inst}' is below the instance '{dpJoin (inst.take bound)}' created by a bind directive: no bind directive can bind underneath it (23.11)"

/-- `m`, an item of a scope into which bind directives add the instances
`bound` (23.11), with a note for an error that the name of one of these
instances is not declared: they are elaborated at the end of the scope,
after the items that need the names they refer to when they are
elaborated (declarations, parameter values, generate conditions; a
hierarchical reference to a parameter of such an instance is not a
constant expression there anyway, 23.11). -/
def boundNote (bound : Array BoundInst) (m : TC α) : TC α :=
  if bound.isEmpty then m else
  tryCatch m fun e => do
    match bound.find? fun b => (e.splitOn s!"undeclared identifier '{b.inst.name}'").length > 1 with
    | some b =>
      throw s!"{e}: '{b.inst.name}' is the instance that the bind directive at {b.pos} adds at the end of the scope (23.11)"
    | none => throw e

/-- The parameters and enum names that the declaration `d` declares, with
the unscoped names that their values refer to. -/
def constDeps (d : Decl Pos) : List (String × List String) :=
  let names (e : Expr Pos) : List String :=
    e.idents.filterMap fun (_, s, n) => if s.isNone then some n else none
  let enumDeps : DataType Pos → List (String × List String)
    | .enum _ items _ => items.map fun | .mk n v => (n, (v.map names).getD [])
    | _ => []
  match d with
  | .param _ dt ds => enumDeps dt ++ ds.map fun x => (x.name, (x.init.map names).getD [])
  | .var _ _ dt _ | .typedef dt .. => enumDeps dt
  | _ => []

/-- `m`, the elaboration of `d`, one of the declarations `ds` of a scope:
if it fails as the value of a parameter `p` refers to a name declared
later, whose value depends on `p`, the error is that of the cycle. -/
def cycleNote (ds : List (Decl Pos)) (d : Decl Pos) (m : TC α) : TC α :=
  match d with
  | .param _ _ ps => tryCatch m fun e => do
    let deps := ds.flatMap constDeps
    for p in ps do
      let mut seen : List String := []
      let mut todo := ((constDeps d).lookup p.name).getD []
      unless todo.any fun n => (e.splitOn s!"undeclared identifier '{n}'").length > 1 do continue
      -- each step adds a name of `deps` to `seen`
      for _ in [0:deps.length + 1] do
        let next := (todo.filter fun n => (deps.lookup n).isSome && !seen.contains n).eraseDups
        seen := seen ++ next
        todo := next.flatMap fun n => (deps.lookup n).getD []
      if seen.contains p.name then
        withPos p.ann do
          let id := ".".intercalate ((← designPath) ++ [p.name])
          error s!"cyclic dependency when elaborating {id}"
    throw e
  | _ => m

/-- Elaborate (with `check`) an instance that a bind directive adds to
the current scope (23.11), like an instantiation at the end of the scope.
Its name must not be a name of the scope (`others`: the other instances
bound into the scope), the scope must not be, or be below, an instance
that a bind directive created, and only an interface is bound into an
interface (A.1.4).  The instantiation sees the declarations of the
target scope and the names imported into it, but neither the
compilation-unit scope nor the wildcard import candidates that no
reference of the target scope has imported (`DefparamState.inBind`); the
type names in the values of type parameters denote types that match
those of the scope of the directive. -/
def boundInst (check : Item Pos → TC (Item Ann)) (others : List BoundInst) (b : BoundInst) :
    TC (Item Ann) :=
  withPos b.pos <| withWhere s!"bind '{b.target}'" do
    let env ← get
    if env.dp.underBind then error (underBindMsg env.dp.inst env.dp.bound env.dp.bindSelf)
    let unit := (env.curUnit.map (·.1)).getD ""
    if let some msg := bindIntfMsg env unit b.module then error msg
    -- the names of the module name space of the target scope (3.13),
    -- and the names imported into it (26.3): not a wildcard import
    -- candidate that is not imported, which the instance hides
    let sid := env.scopeIds.headD 0
    let n := b.inst.name
    let imp := env.importedAt.get? (sid, n)
    let candidate := imp.any (!·.2.2) && !env.wildImported.contains (sid, n)
    if (← currentScope).contains n && !candidate then
      let whence := match others.find? (·.inst.name == n) with
        | some a =>
          if a.pos == b.pos then
            ": the directive binds into the scope more than once (it is in a unit with several instances)"
          else s!" by the bind directive at {a.pos}"
        | none => match imp with
          | some (pk, _, _) => s!": it is imported from the package '{pk}' (26.3)"
          | none => ""
      error s!"the instance name '{n}' is already declared in the target scope{whence} (23.11)"
    modify fun e => { e with dp := { e.dp with underBind := true, bindSelf := s!"{unit}.{n}",
                                               inBind := some sid } }
    let r ← tryCatch (do
        for (s, x, t) in b.types do
          let name := s!"{(s.map (· ++ "::")).getD ""}{x}"
          match ← typeName? (.ident b.pos s x) with
          | some t' =>
            unless t.matching t' do
              error s!"'{name}', the value of the type parameter of '{b.module}', is {describe t} in the scope of the bind directive and {describe t'} in the target scope: the types do not match (23.11, 6.22.1)"
          | none =>
            error s!"'{name}', the value of the type parameter of '{b.module}', is not a type name that is visible in the target scope (23.11)"
        check (.inst b.pos b.module b.params [b.inst]))
      fun msg => do throw (← bindHiddenNote msg)
    modify fun e => { e with dp := { e.dp with underBind := false, bindSelf := "", inBind := none } }
    return r

/-! ### Arrays of instances (23.3.2, 23.3.3)

In unroll mode (`Env.unroll`), each element of an array of module or
interface instances is an instance of its own, named `n[i]` (or
`n[i][j]` for a multi-dimensional array, 23.3.2), whose connections are
its parts of the connections of the array (23.3.3). -/

/-- An element of an array of instances: its name, its position in each
dimension (0 for the left index), its position among all elements (the
last dimension varies fastest), the number of elements, and the
dimensions of the array. -/
structure InstElem where
  name  : String
  pos   : List Nat
  flat  : Nat
  count : Nat
  dims  : List Rng
  deriving Inhabited

/-- The elements of the array of instances `n` with the dimensions `ds`,
from the left index to the right index of each dimension (23.3.2). -/
def instElems (n : String) (ds : List Rng) : List InstElem :=
  let count := ds.foldl (fun a r => a * r.width) 1
  (instIndices ds).zipIdx.map fun ((s, pos), flat) => { name := n ++ s, pos, flat, count, dims := ds }

/-- The dimensions of an array of instances (23.3.2): constant ranges
`[l:r]` or sizes `[n]`. -/
def instDims (n : String) (ds : List (Dim Pos)) : TC (List Rng) := do
  let (_, us) ← unpackedDims ds
  us.mapM fun
    | .range r => pure r
    | _ => error s!"invalid dimension of the array of instances '{n}': a range or a size (23.3.2)"

/-- In unroll mode, the ports of the element `n` (its name in the current
scope) of an array of instances of `m` with the parameter value
assignments `ps` and the connections `cs`, as the instance item finds
them: those of the element's own parameterization (`Env.instUnits`), else
those of the specialization elaborated by `checkSourceEnv` for its
parameter values and defparams (23.10.1), else those of the default
parameterization. -/
def elemPorts (m : String) (ps : List (ParamConn Pos)) (cs : List (PortConn Pos)) (n : String) :
    TC (List PortSig) := do
  let env ← get
  let path := String.intercalate "." (env.path.reverse ++ [n])
  if let some ui := (env.instUnits.get? path).bind env.units.get? then
    return ui.ports.getD []
  let some u0 := env.units.get? m | return []
  let some md := env.unitDecls.get? m | return u0.ports.getD []
  let iv ← intfArgs (u0.ports.orElse fun _ => intfPortSigs env md) cs
  let vals ← try paramVals (overridable md) ps (lenient := true) catch _ => pure []
  let x := dpJoin ((← dpScope) ++ [n])
  let dv := env.dp.vals
  let (vals, below) := if env.dp.active && !env.fallback then
      (dpMerge md vals ((dv.get? x).getD []), dpBelow dv x ++ bindBelow env.dp.bindInsts x)
    else (vals, "")
  match env.units.get? (specKey m (vals ++ iv) ++ below) with
  | some u => return u.ports.getD []
  | none => return u0.ports.getD []

/-- The self-determined type of `e` (with its implicit nets, 6.10), without
changing the state; `none` if `e` does not type check (the connection
reports the error). -/
def probeType (e : Expr Pos) : TC (Option Ty) := do
  let s ← get
  let t ← try some <$> (do declareImplicit e; pure (← infer e).ann) catch _ => pure none
  set s
  return t

/-- The bits `[off, off + w)` (counted from the LSB) of the connection `e`
of an array of instances (23.3.3): a bit-select or part-select of a net or
variable (or of a part-select of one), or a concatenation of the parts
of its operands; for an input port (`lv = false`), any other expression
shifted right by `off` and cast to `w` bits. -/
def sliceConn (fuel : Nat) (e : Expr Pos) (off w : Nat) (lv : Bool) : TC (Expr Pos) := do
  let fuel + 1 := fuel | error depthLimitMsg
  let p := e.ann
  let lit := intLitExpr p
  let some t ← probeType e | return e
  if off == 0 && w == t.width then return e
  if let .concat _ es := e then
    -- the operands from the LSB up; the parts most significant first
    let mut parts : List (Expr Pos) := []
    let mut lo := 0
    for x in es.reverse do
      let xw := ((← probeType x).map (·.width)).getD 0
      let a := max off lo
      let b := min (off + w) (lo + xw)
      if a < b then parts := (← sliceConn fuel x (a - lo) (b - a) lv) :: parts
      lo := lo + xw
    return match parts with
      | [x] => x
      | _ => .concat p parts
  -- the base, the index of its least significant element, the direction
  -- of the indices and the width of an element of the first dimension
  let base? : Option (Expr Pos × Int × Int × Nat) ← match e, t with
    | .range _ b m l, _ => do
      match ← probeType b with
      | some (.logic _ _ [r]) =>
        if isLv b then
          let vl ← evalConst l
          discard (evalConst m)
          pure (some (b, vl, if r.msb ≥ r.lsb then 1 else -1, 1))
        else pure none
      | _ => pure none
    | _, .logic _ _ (r :: rs) =>
      pure (if isLv e then some (e, r.lsb, if r.msb ≥ r.lsb then 1 else -1, dimsWidth rs) else none)
    | _, .packedArr el (r :: rs) =>
      pure (if isLv e then some (e, r.lsb, if r.msb ≥ r.lsb then 1 else -1, el.width * dimsWidth rs)
        else none)
    | _, .packedArr .. => pure none
    | _, t => pure (if isLv e && t.isIntegral then some (e, 0, 1, 1) else none)
  match base? with
  | some (b, lsb, dir, ew) =>
    if ew > 0 && off % ew == 0 && w % ew == 0 then
      let ix (k : Nat) := lit (lsb + dir * (k : Int))
      let j := off / ew
      let n := w / ew
      return if n == 1 then .select p b (ix j) else .range p b (ix (j + n - 1)) (ix j)
  | none => pure ()
  -- (a limitation of the elaboration of the elements in unroll mode)
  if lv && !(← get).unroll then return e
  if lv then
    error s!"the connection of an output or inout port of an array of instances is split over the instances (23.3.3): splitting it is only supported for integral nets and variables, their bit-selects and part-selects (at the boundaries of the elements of a packed array), and concatenations of these"
  return .castPrimary p (lit w) (.binary p .shr e (lit off))

/-- The element at the position `k` (0 for the left index) of the
expression `x`, an unpacked array with the range `r`.  An element of a
slice `b[m:l]`, `b[s +: w]` or `b[s -: w]` (7.4.6) is an element of `b`. -/
def elemAtPos (x : Expr Pos) (r : Rng) (k : Nat) : TC (Expr Pos) := do
  let sel (b : Expr Pos) (i : Int) : Expr Pos := .select x.ann b (intLitExpr x.ann i)
  let up? (b : Expr Pos) : TC (Option Rng) := do
    match ← probeType b with
    | some (.unpacked _ (.range br)) => return some br
    | _ => return none
  match x with
  | .range _ b _ _ =>
    let some br ← up? b | return sel x (r.atPos k)
    if r.width > 1 && (br.msb ≥ br.lsb) != (r.msb ≥ r.lsb) then
      error s!"the bounds {r.toString} of the slice are not in the order of the range {br.toString} of the array (7.4.6)"
    return sel b (r.atPos k)
  | .indexed _ b st up _ =>
    let some br ← up? b | return sel x (r.atPos k)
    let s ← evalConst st
    let lo := if up then s else s - (r.width : Int) + 1
    return sel b (if br.msb ≥ br.lsb then lo + r.width - 1 - k else lo + k)
  | _ => return sel x (r.atPos k)

/-- The element `el` of a connection `e` of type `t` that is an unpacked
array whose leading unpacked dimensions have the sizes of the dimensions
of the array of instances (23.3.3.5). -/
def unpackedElem? (e : Expr Pos) (t : Ty) (el : InstElem) : TC (Option (Expr Pos)) :=
  go e t el.dims el.pos
where
  go (x : Expr Pos) (t : Ty) : List Rng → List Nat → TC (Option (Expr Pos))
    | [], _ => return some x
    | d :: ds, k :: ks => do
      match t with
      | .unpacked inner (.range r) =>
        if r.width == d.width then go (← elemAtPos x r k) inner ds ks
        else return none
      | _ => return none
    | _, [] => return none

/-- The connection of the port `p` of the element `el` of an array of
instances for the connection `e` of the array (23.3.3): the whole
connection if it has the type or the bit length of the port; its bits
for the element if it has the bit length of the port times the number of
instances (the leftmost bits for the element with the left index); the
element of an unpacked array, or of an array of interface instances,
whose dimensions are those of the array of instances (23.3.3.5). -/
def elemConn (el : InstElem) (p : PortSig) (e : Expr Pos) : TC (Expr Pos) := withPos e.ann do
  if p.empty || p.interconnect then return e
  let some t ← probeType e | return e
  if let some (pds, _) := p.ty.intfArr? then
    let some (ds, _) := t.intfArr? | return e
    let ws (ds : List Rng) := ds.map (·.width)
    if ws ds == ws pds then return e
    if ws ds == ws (el.dims ++ pds) then
      if let some x ← unpackedElem? e t el then return x
    let dims (ds : List Rng) := String.join (ds.map Rng.toString)
    let (what, one) := if pds.isEmpty then ("interface port", "one interface instance") else
      ("array of interface ports", s!"an array with the dimensions {dims pds} of the port")
    let conn := if ds.isEmpty then "one interface instance" else
      s!"an array of interface instances with the dimensions {dims ds}"
    error s!"the {what} '{p.name}' of an array of instances with the dimensions {dims el.dims} is connected to {conn}: it must be {one}, or an array with the dimensions {dims (el.dims ++ pds)} (23.3.3.5)"
  if t == p.ty then return e
  if t.isIntegral && p.ty.isIntegral then
    let (w, pw) := (t.width, p.ty.width)
    -- an unbased unsized literal takes the width of the port (5.7.1)
    if w == pw || e matches .lit _ (.unbased _) then return e
    if w == pw * el.count then
      return ← sliceConn (w + 2) e (pw * (el.count - 1 - el.flat)) pw (p.dir != .input)
    let what := if p.name.isEmpty then "a port" else s!"port '{p.name}'"
    let bits (n : Nat) := if n == 1 then "1 bit" else s!"{n} bits"
    error s!"the connection of {what} of an array of {el.count} instances has {bits w}: it must have the {bits pw} of the port, or {bits (pw * el.count)} to be split over the instances (23.3.3)"
  return (← unpackedElem? e t el).getD e

/-- The connections of the element `el` of an array of instances with
the ports `ports` for the connections `cs` of the array (23.3.3); `.name`
and `.*` connections (23.3.2.3, 23.3.2.4) become named connections. -/
def elemConns (el : InstElem) (ports : List PortSig) (cs : List (PortConn Pos)) :
    TC (List (PortConn Pos)) := do
  let pos := (← get).pos
  let psA := ports.toArray
  let byName : Std.HashMap String PortSig := ports.foldl (fun m p => m.insertIfNew p.name p) {}
  let named : Std.HashSet String := Std.HashSet.ofList (cs.filterMap fun
    | .named n _ | .namedImplicit n => some n | _ => none)
  let mut out : Array (PortConn Pos) := #[]
  for (c, k) in cs.zipIdx do
    match c with
    | .ordered (some e) =>
      match psA[k]? with
      | some p => out := out.push (.ordered (some (← elemConn el p e)))
      | none => out := out.push c
    | .named n (some e) =>
      match byName.get? n with
      | some p => out := out.push (.named n (some (← elemConn el p e)))
      | none => out := out.push c
    | .namedImplicit n =>
      if (← lookup none n).isNone then error s!"implicit connection '.{n}': '{n}' is not declared"
      match byName.get? n with
      | some p => out := out.push (.named n (some (← elemConn el p (.ident pos none n))))
      | none => out := out.push c
    | .wildcard =>
      -- the ports not connected by name whose names are declared here
      -- (23.3.2.4)
      for p in ports do
        if p.name.isEmpty || named.contains p.name then continue
        if (← lookup none p.name).isSome then
          out := out.push (.named p.name (some (← elemConn el p (.ident pos none p.name))))
    | c => out := out.push c
  return out.toList

/-- The connection `e` of an array of interface ports with the dimensions
`ds` as an assignment pattern of its elements (nested for several
dimensions), from the left index to the right index: the elements of an
array of interface instances or of a slice of one are bound pairwise.
What does not have these dimensions is kept, for `portConn` to report. -/
def intfElemPattern (e : Expr Pos) : List Rng → TC (Expr Pos)
  | [] => return e
  | r :: rs => withPos e.ann do
    match e with
    | .pattern p items =>
      let xs ← items.mapM fun
        | .repl _ n xs => do
          return (List.replicate (← evalConst n).toNat xs).flatten
        | x@(.keyDefault ..) | x@(.keyIndex ..) | x@(.keyMember ..) =>
          withPos x.ann (error "an assignment pattern with keys as the connection of an array of interface ports is not supported")
        | x => return [x]
      let xs := xs.flatten
      if xs.length != r.width then return e
      return .pattern p (← xs.mapM fun x => intfElemPattern x rs)
    | _ =>
      match ← probeType e with
      | some (.unpacked _ (.range q)) =>
        if q.width != r.width then return e
        return .pattern e.ann (← (List.range r.width).mapM fun k => do
          intfElemPattern (← elemAtPos e q k) rs)
      | _ => return e

/-- In unroll mode, the connections `cs` of an instance of a unit with the
ports `ports`, those of arrays of interface ports (25.4) by assignment
patterns of interface instances (`intfElemPattern`); a `.name` connection
of such a port, or one by `.*`, becomes a named connection. -/
def intfArrConns (ports : List PortSig) (cs : List (PortConn Pos)) : TC (List (PortConn Pos)) := do
  let isArr (p : PortSig) : Bool := p.ty.intfArr?.any (!·.1.isEmpty)
  unless ports.any isArr do return cs
  let env ← get
  let pos := env.pos
  let psA := ports.toArray
  let conv (p? : Option PortSig) (e : Expr Pos) : TC (Expr Pos) := do
    let some p := p? | return e
    let some (ds@(_ :: _), _) := p.ty.intfArr? | return e
    let x ← intfElemPattern e ds
    let tys ← try intfLeafTys x catch _ => pure []
    if let .intf j _ :: rest := tys then
      for t in rest do
        if let .intf k _ := t then
          if unitBase j == unitBase k && j != k && intfParamKey env j != intfParamKey env k then
            withPos e.ann (error s!"the elements of the array of interface ports '{p.name}' are connected to instances of the interface '{unitBase j}' with different parameter values (25.3)")
    return x
  let byName (n : String) := ports.find? (·.name == n)
  let named := cs.filterMap fun
    | .named n _ | .namedImplicit n => some n | _ => none
  let mut out : Array (PortConn Pos) := #[]
  for (c, k) in cs.zipIdx do
    match c with
    | .ordered (some e) => out := out.push (.ordered (some (← conv psA[k]? e)))
    | .named n (some e) => out := out.push (.named n (some (← conv (byName n) e)))
    | .namedImplicit n =>
      if (byName n).any isArr && (← lookup none n).isSome then
        out := out.push (.named n (some (← conv (byName n) (.ident pos none n))))
      else out := out.push c
    | .wildcard =>
      for p in ports do
        if isArr p && !named.contains p.name && (← lookup none p.name).isSome then
          out := out.push (.named p.name (some (← conv (some p) (.ident pos none p.name))))
      out := out.push c
    | c => out := out.push c
  return out.toList

/-- The terminals of a gate, switch or UDP instance `gi` (28.3.6, 29.3):
`outs` tells for each terminal whether it is an output or inout terminal
(a net lvalue, driven like by a continuous assignment) or an input (an
expression).  An identifier that is not declared is an implicit net
(6.10).  Each terminal has one bit, or, for an array of `n` instances, one
or `n` bits (28.3.6). -/
def terminals (what : String) (gi : GateInst Pos) (outs : List Bool) :
    TC (GateInst Ann) := do
  let (ra, n) ← match gi.range with
    | some (m, l) => do
      let ma ← annSelf m
      let la ← annSelf l
      let vm ← evalConst m
      let vl ← evalConst l
      pure (some (ma, la), (vm - vl).natAbs + 1)
    | none => pure (none, 1)
  let fm ← formals
  let ts ← (gi.terms.zip outs).zipIdx.mapM fun ((t, out), i) => withPos t.ann do
    if t matches .empty _ then error s!"terminal {i + 1} of the {what} instance is empty (28.3.6)"
    let ta ← if out then do
        let lt ← inferNetLvalue t
        recordDriver .cont t
        pure (propagateSelf fm lt)
      else do
        if t matches .ident _ none _ then declareImplicit t
        annSelf t
    let some w := ta.ann.self.ws?.map (·.1) |
      error s!"terminal {i + 1} of the {what} instance has type {describe ta.ann.self}, which is not integral (28.3.6)"
    unless w == 1 || w == n do
      error s!"terminal {i + 1} of the {what} instance has {w} bits; {
        if n == 1 then "it must have 1 bit" else s!"it must have 1 or {n} bits for an array of {n} instances"} (28.3.6)"
    pure ta
  return { pos := gi.pos, name := gi.name, range := ra, terms := ts }

/-- A gate or switch instance of type `k` (Clause 28): the number of
terminals and which of them are outputs (28.4–28.10). -/
def gateInst (k : String) (c : GateClass) (gi : GateInst Pos) : TC (GateInst Ann) :=
  withPos gi.pos do
  let nt := gi.terms.length
  let need (ok : Bool) (what : String) : TC Unit := unless ok do
    error s!"a '{k}' instance has {what} terminals, not {nt} ({
      match c with
      | .nInput => "28.4" | .nOutput => "28.5" | .enable => "28.6" | .mos => "28.7"
      | .pass | .passEn => "28.8" | .cmos => "28.9" | .pull => "28.10"})"
  match c with
  | .nInput | .nOutput => need (nt ≥ 2) "at least two"
  | .enable | .mos | .passEn => need (nt == 3) "three"
  | .cmos => need (nt == 4) "four"
  | .pass => need (nt == 2) "two"
  | .pull => need (nt == 1) "one"
  let outs := (List.range nt).map fun i =>
    match c with
    | .nOutput => i + 1 < nt
    | .pass | .passEn => i < 2
    | _ => i == 0
  terminals s!"'{k}'" gi outs

/-- Number of the next generate construct in the current scope (27.6). -/
def genNumber : TC Nat := do
  let n := (← get).counter + 1
  modify fun e => { e with counter := n }
  return n

def blockName (b : GenBlock Pos) (n : Nat) : String :=
  match b with
  | .mk (some name) _ => name
  | .mk none _ => s!"genblk{n}"

/-- A sequence or property declaration: the body is elaborated with each
formal as a variable of its type (`logic` if untyped); a body that
cannot be elaborated without its actual arguments is elaborated at each
instance only. -/
def svaDeclAnn (d : SvaDecl Pos) : TC (SvaDecl Ann) := do
  svaLocalsCheck d
  let r ← try
      withScope do
        -- an untyped formal may be bound to a local variable (16.10)
        modify fun e => { e with svaLocals := d.ports.map (·.name) ++ e.svaLocals }
        let ports ← d.ports.mapM fun p => do
          let (kind, t) ← match p.kind with
            | .data dt => do
              let (a, t) ← elabType dt
              pure (SvaPortKind.data a, t)
            | .untyped => pure (.untyped, Ty.logic true false [])
            | .sequence => pure (.sequence, Ty.logic true false [])
            | .property => pure (.property, Ty.logic true false [])
          declare p.name (.var t false)
          pure { kind, name := p.name, dflt := none, ann := some (.same t) : SvaPort Ann }
        let dis ← d.disableIff.mapM svaBool
        -- a property is no sequence, also if its body is one (16.8)
        if !d.isProperty then
          if let .bool e := d.body then
            if let some (p, d', _) ← svaInstance? e then
              if d'.isProperty then
                withPos p (error "sequence required, but got property")
        let body ← svaElab d.body
        modify fun e => { e with svaLocals := e.svaLocals.drop d.ports.length }
        pure (some { pos := d.pos, isProperty := d.isProperty, name := d.name, ports,
                     disableIff := dis, body : SvaDecl Ann })
    catch e =>
      if d.ports.all (fun p => p.kind matches .data _) then throw e
      pure none
  match r with
  | some x => return x
  | none =>
    let ports := d.ports.map fun p =>
      { kind := .untyped, name := p.name, dflt := none : SvaPort Ann }
    return { pos := d.pos, isProperty := d.isProperty, name := d.name, ports,
             disableIff := none, body := .bool (.ident ⟨.void, .void⟩ none "<elaborated per instance>") }

/-- The pure virtual methods of class `c`, its base classes and its
interface classes, with the class declaring them and their signatures
(8.21, 8.26). -/
def pureMethods (env : Env) (c : String) : List (String × String × Sym) :=
  go (env.classes.size + 1) c
where
  /-- `fuel`: the number of classes bounds the depth of the (acyclic)
  class hierarchy -/
  go : Nat → String → List (String × String × Sym)
  | 0, _ => []
  | fuel + 1, c =>
    match env.classes.get? c with
    | some ci =>
      let own := ci.quals.toList.filterMap fun (n, q) =>
        if q.isPure then (ci.members.get? n).map fun s => (n, c, s) else none
      own ++ (ci.base.map (go fuel)).getD [] ++ ci.ifaces.flatMap (go fuel)
    | none => []

/-- The implementation of method `n` in class `c` or a base class. -/
def implementation? (env : Env) (c n : String) : Option Sym :=
  go (env.classes.size + 1) c
where
  /-- `fuel`: the number of classes bounds the depth of the (acyclic)
  class hierarchy -/
  go : Nat → String → Option Sym
  | 0, _ => none
  | fuel + 1, c =>
    match env.classes.get? c with
    | some ci =>
      match ci.members.get? n with
      | some s@(.subr ..) =>
        if (ci.quals.get? n).any (·.isPure) then ci.base.bind (go fuel ·) else some s
      | _ => ci.base.bind (go fuel ·)
    | none => none

def sameSig : Sym → Sym → Bool
  | .subr t1 r1 f1 _ _, .subr t2 r2 f2 _ _ => t1 == t2 && decide (r1 = r2) && decide (f1 = f2)
  | _, _ => false

/-- Every pure virtual method that class `c` inherits has one prototype
(8.26.6); a non-virtual class implements each of them with a method of
the same prototype (8.21, 8.26.2). -/
def checkImplemented (c : String) (isAbstract : Bool) : TC Unit := do
  let env ← get
  -- pure constraints (18.5.2): the qualifiers without a member symbol
  let rec pureCons (k : String) (fuel : Nat) : List (String × String) :=
    match fuel, env.classes.get? k with
    | f + 1, some ci =>
      (ci.quals.toList.filterMap fun (n, q) =>
        if q.isPure && (ci.members.get? n).isNone then some (n, k) else none) ++
      ((ci.base.map (pureCons · f)).getD [])
    | _, _ => []
  let rec hasCons (k n : String) (fuel : Nat) : Bool :=
    match fuel, env.classes.get? k with
    | f + 1, some ci =>
      (ci.members.get? n).isNone && (ci.quals.get? n).any (!·.isPure) ||
        ci.base.any (hasCons · n f)
    | _, _ => false
  unless isAbstract do
    for (n, d) in pureCons c 100 do
      unless hasCons c n 100 do
        error s!"class '{c}' does not implement the pure constraint '{n}' of '{d}' (18.5.2); a class with unimplemented constraints must be virtual"
  let ms := pureMethods env c
  for (n, d, s) in ms do
    if let some (_, d', _) := ms.find? fun (n', _, s') => n' == n && !sameSig s s' then
      error s!"class '{c}' inherits the method '{n}' with different prototypes from '{d}' and '{d'}' (8.26.6)"
    match implementation? env c n with
    | some impl =>
      unless sameSig impl s do
        error s!"method '{n}' of class '{c}' does not match the prototype of '{n}' in '{d}' (8.26.2)"
    | none =>
      unless isAbstract do
        error s!"class '{c}' does not implement the pure virtual method '{n}' of '{d}' (8.21, 8.26.2); a class with unimplemented methods must be virtual"

/-- A class with a parameter without a default (8.25): the generic class
has no values for it, so only its specializations are elaborated; if
the generic class cannot be elaborated, it is kept without members. -/
def classNoDefault (cd : ClassDecl Pos) : Bool :=
  cd.params.any fun
    | .param _ _ ds => ds.any (·.init.isNone)
    | .typeParam _ _ none _ => true
    | _ => false

/-- The declaration part of a class declaration: the class, its default
specialization, and the specializations requested while it was only
forward declared (6.18). -/
def classDeclSig (cd : ClassDecl Pos) : TC Unit := withPos cd.pos <|
  withWhere s!"class '{cd.name}'" do
  if let some (.classT _) := (← currentScope).get? cd.name then
    unless (← get).redeclarable.contains cd.name do
      error s!"class '{cd.name}' is already declared"
  -- the built-in methods `randomize`, `rand_mode` and `constraint_mode`
  -- cannot be overridden (18.6.1, 18.8, 18.9)
  for it in cd.items do
    if let .method _ f := it then
      if ["randomize", "rand_mode", "constraint_mode"].contains f.name then
        withPos f.ann (error s!"the built-in method '{f.name}' cannot be overridden (18.6.1, 18.8, 18.9)")
  -- a class declared again (in another elaboration of the unit that
  -- declares it, with other parameter values): its specializations are
  -- elaborated again, in the new scopes of the declaration
  if ((← get).classDecls.get? cd.name).isSome then
    let stale := (← get).classes.toList.filterMap fun (k, _) =>
      if k.startsWith (cd.name ++ "#(") || k.startsWith (cd.name ++ "::") then some k else none
    modify fun e => { e with classes := stale.foldl (·.erase ·) e.classes }
  modify fun e => { e with classDecls := e.classDecls.insert cd.name (cd, e.scopes) }
  if !(← currentScope).contains cd.name || (← get).redeclarable.contains cd.name then
    declare cd.name (.classT cd.name)
  if classNoDefault cd then
    tryCatch (classSig cd cd.name []) fun _ => do
      let ci : ClassInfo := { name := cd.name, base := none, isVirtual := cd.isVirtual,
                              members := {}, isInterface := cd.isInterface }
      modify fun e => { e with classes := e.classes.insert cd.name ci }
  else classSig cd cd.name []
  let (mine, rest) := (← get).pendingSpecs.partition (·.1 == cd.name)
  modify fun e => { e with pendingSpecs := rest }
  let names : List String := cd.params.flatMap fun
    | .param false _ ds => ds.map (·.name)
    | .typeParam false n _ _ => [n]
    | _ => []
  for (_, key, vals) in mine do
    if ((← get).classes.get? key).isSome then continue
    let mut named := []
    let mut i := 0
    for (n?, v) in vals do
      match n? with
      | some n => named := named ++ [(n, v)]
      | none =>
        let some n := names[i]? | error s!"too many parameter assignments for class '{cd.name}'"
        named := named ++ [(n, v)]
      i := i + 1
    let canon ← canonicalKey cd named
    if canon != key then
      modify fun e => { e with classAlias := e.classAlias.insert canon key,
                               classSame := (e.classSame.insert canon key).insert key canon }
    classSig cd key (← fullParamVals cd named)

/-- A forward type declaration among `is` is resolved in the same scope
(6.18). -/
def checkForwardTypes (is : List (Item Pos)) : TC Unit := do
  for it in is do
    if let .decl (.forwardType n p) := it then
      if let some (.classT _) := (← currentScope).get? n then
        if ((← get).classDecls.get? n).isNone then
          withPos p (error s!"the forward type declaration of '{n}' is not resolved to a data type in the same scope (6.18)")


/-- The names of the instances and named generate blocks among `is`
(also in generate regions), which hierarchical names may refer to
before their declaration (23.6, 23.8). -/
def scopeItemNames : Nat → List (Item Pos) → List String
  | 0, _ => []
  | fuel + 1, is => is.foldr (fun it acc =>
    match it with
    | .inst _ _ _ insts => insts.map (·.name) ++ acc
    | .genRegion xs => scopeItemNames fuel xs ++ acc
    | .genFor _ _ _ _ _ (.mk (some n) _) | .genBlock (.mk (some n) _) => n :: acc
    | .genIf _ t e =>
      let ns := (match t with | .mk (some n) _ => [n] | _ => []) ++
        (match e with | some (.mk (some n) _) => [n] | _ => [])
      ns ++ acc
    | .genCase _ cs => (cs.filterMap fun | .mk _ (.mk n _) => n) ++ acc
    | _ => acc) []

/-- The name of the named block of a procedural statement that is
declared in the enclosing scope (9.3.4, 3.13). -/
def procBlockName : Stmt Pos → Option String
  | .block n .. => n
  | .timed _ (.block n ..) => n
  | _ => none

/-- The names that the items `is` of a scope declare (in a generate
region, too) with the positions of their declarations, if known, and
whether they are subroutines; the other names that these items declare
are checked by `declare`. -/
def scopeDeclNames : Nat → List (Item Pos) → List (String × Pos × Bool)
  | 0, _ => []
  | fuel + 1, is => is.flatMap fun it =>
    match it with
    | .subroutine f => [(f.name, f.ann, true)]
    | .dpiImport p _ _ _ f => [(f.name, p, true)]
    | .genRegion xs => scopeDeclNames fuel xs
    | .classDecl cd => [(cd.name, cd.pos, false)]
    | .covergroup cg => [(cg.name, cg.pos, false)]
    | .svaDecl d => [(d.name, d.pos, false)]
    | .clocking p (some n) .. => [(n, p, false)]
    | .modport n .. => [(n, {}, false)]
    | .initial s | .final s | .always _ s => ((procBlockName s).map (·, {}, false)).toList
    | _ => (scopeItemNames 16 [it]).map (·, {}, false)

/-- No subroutine of the scope with the items `is` has the name of
another subroutine or of a block, class, sequence, property, clocking
block or modport of the scope: they share its name space (3.13).
Subroutines are declared ahead of the items (`predeclareSubroutines`),
so a second declaration of the name would otherwise go unnoticed. -/
def checkSubroutineNames (is : List (Item Pos)) : TC Unit := do
  -- each name with the position of its first declaration and of its
  -- first declaration as a subroutine
  let mut seen : Std.HashMap String (Pos × Option Pos) := {}
  for (n, p, isSubr) in scopeDeclNames 16 is do
    match seen.get? n with
    | some (first, firstSubr) =>
      let other := if isSubr then some first else firstSubr
      if let some q := other then
        -- at the later declaration, if its position is known
        withPos (if p.line != 0 then p else q) <|
          error s!"'{n}' is already declared in this scope"
      if isSubr && firstSubr.isNone then seen := seen.insert n (first, some p)
    | none => seen := seen.insert n (p, if isSubr then some p else none)

/-- Can the check of an item be deferred to the end of its scope? -/
def deferrableItem : Item Pos → Bool
  | .initial _ | .final _ | .always .. | .contAssign .. | .assertion .. | .concurrent _ => true
  -- a net declaration assignment (the net is predeclared)
  | .decl (.net ..) => true
  | _ => false

/-- The items `is` with the block events of their covergroups resolved
(`Cover.resolveBlockEvents`), also in generate regions. -/
def resolveBlockEvents : Nat → List (Item Ann) → TC (List (Item Ann))
  | 0, is => pure is
  | fuel + 1, is => is.mapM fun
    | .covergroup cg =>
      -- (when only the defparams are collected, a block of an item that
      -- failed may be missing)
      if Cover.unresolvedEvents cg then
        probeCatch (.covergroup cg) do pure (.covergroup (← Cover.resolveBlockEvents cg))
      else pure (.covergroup cg)
    | .genRegion xs => do pure (.genRegion (← resolveBlockEvents fuel xs))
    | it => pure it

mutual

def itemF (fuel : Nat) (it : Item Pos) : TC (Item Ann) := do
  match fuel with
  | 0 => error depthLimitMsg
  | fuel + 1 =>
  match it with
  | .decl d =>
    -- no `automatic` outside of a procedural context (A.2.1.3, footnote 14
    -- of A.10)
    if let .var _ (some .automatic) _ ds := d then
      if let some x := ds.head? then
        withPos x.ann (error s!"variable '{x.name}' declared automatic outside of a procedural context (6.21, A.10)")
    return .decl (← decl d)
  | .intfPortDecl p _ _ ds =>
    -- interface port declarations of the port list of a non-ANSI unit
    -- are taken out before the items are checked (`nonAnsiIntfPorts`)
    setPos p
    let n := (ds.head?.map (·.name)).getD ""
    error s!"interface port '{n}' is not in the port list of a non-ANSI header (23.2.2.1, 25.5)"
  | .portDecl dir nt isVar dt ds =>
    if let some d := ds.head? then setPos d.ann
    let (dta, t) ← elabType dt
    let dsa ← ds.mapM fun d => withPos d.ann do
      let (uda, us) ← unpackedDims d.udims
      let (t, ic) ← portNettype nt (some dt) t d
      let full := withUdims t us
      -- without a net type, a port is a net if it has no data type or is
      -- an input or inout port (23.2.2.3); a later declaration of the
      -- port in the body may make it a variable (23.2.2.1)
      let isNet := nt.isSome || (!isVar && dir != .ref &&
        (dt matches .implicit .. || dir == .input || dir == .inout))
      declare d.name (if ic then .interconnect full else .var full isNet)
      allowRedeclaration d.name
      if dir == .input && (← unresolvedPort nt d.name) then
        recordDriver .input (.ident d.ann none d.name)
      let init ← match d.init with
        | some x => pure (some (← annAssign full x))
        | none => pure none
      pure { name := d.name, udims := uda, init, ann := .same full : Declarator Ann }
    return .portDecl dir nt isVar dta dsa
  | .contAssign st delay as =>
    let da ← delay.mapM annSelf
    let asa ← as.mapM fun a => do
      let (l, r) ← assignment a.lhs a.rhs inferNetLvalue
      recordDriver .cont a.lhs
      unless st.isDefault do
        -- a continuous assignment to a variable takes no drive strength
        -- (A.6.1)
        for (s, n) in lvRoots a.lhs do
          if let some (.var _ false) ← lookup s n then
            withPos a.lhs.ann (error s!"drive strength in a continuous assignment to the variable '{n}': only nets take a drive strength (10.3.4, A.6.1)")
      pure { lhs := l, rhs := r : Assignment Ann }
    return .contAssign st da asa
  | .initial s => return .initial (← withWhere "initial" (stmt s))
  | .final s =>
    -- only the statements allowed in a function (9.2.3)
    let inFunc := (← get).inFunc
    modify fun e => { e with inFunc := true }
    let sa ← withWhere "final" (withStmtCtx (fun _ => { proc := "final" }) (stmt s))
    modify fun e => { e with inFunc := inFunc }
    return .final sa
  | .always k s => withWhere "always" <| withStmtCtx (fun _ => { proc := alwaysName k }) do
    if k == .always_ff then
      -- one and only one event control (9.2.2.4)
      let n := eventControls elabDepthLimit s
      if n != 1 then
        error s!"an always_ff procedure with {n} event controls (9.2.2.4): it shall contain one and only one event control"
    -- the clock of a procedural concurrent assertion (16.14.6)
    let saved := (← get).procClock
    if let .timed (.event evs) _ := s then
      if evs.any (·.edge.isSome) then
        let t ← timing (.event evs)
        modify fun e => { e with procClock := some t }
    let sa ← stmt s
    modify fun e => { e with procClock := saved }
    return .always k sa
  | .subroutine f => return .subroutine (← subroutine f)
  | .inst p m ps insts =>
    if (← get).unroll && insts.any (!·.udims.isEmpty) then
      -- in unroll mode, each element of an array of instances is an
      -- instance of its own (23.3.2), with its part of the connections
      -- (23.3.3)
      let mut psa : List (ParamConn Ann) := []
      let mut out : Array (Instance Ann) := #[]
      for i in insts do
        let elems ← if i.udims.isEmpty then pure [i] else
          withPos p <| withWhere s!"instance of '{m}'" do
            let els := instElems i.name (← instDims i.name i.udims)
            els.mapM fun el => do
              let ports ← elemPorts m ps i.conns el.name
              pure { i with name := el.name, udims := [], conns := ← elemConns el ports i.conns }
        for e in elems do
          match ← itemF fuel (.inst p m ps [e]) with
          | .inst _ _ pa ia => psa := pa; out := out ++ ia
          | _ => pure ()
        -- the name of an array of module instances denotes its first
        -- element, so that the elements `n[i]` are found by hierarchical
        -- references (23.6); that of an array of interface instances is
        -- an unpacked array of interfaces
        unless i.udims.isEmpty do
          if let some s := (← currentScope).get? ((elems.head?.map (·.name)).getD "") then
            let s ← match s with
              | .intfInst k mp => do
                pure (.intfArr (withUdims (.intf k mp) ((← instDims i.name i.udims).map .range)))
              | s => pure s
            withPos p (declare i.name s)
      return .inst p m psa out.toList
    withPos p <| withWhere s!"instance of '{m}'" do
    let some u0 := (← get).units.get? m | error s!"module '{m}' not found"
    -- a type parameter without a default needs a type (6.20.3, 23.10); a
    -- defparam cannot give it
    if let some md := (← get).unitDecls.get? m then
      let given (k : Nat) (n : String) : Bool := ps.zipIdx.any fun
        | (.ordered _, j) | (.orderedType _, j) => j == k
        | (.named n' v, _) => n' == n && v.isSome
        | (.namedType n' _, _) => n' == n
      let noDflt := (overridable md).filterMap fun
        | .typeParam false n none _ => some n
        | _ => none
      for ((n, _), k) in (Rewrite.overridableNames md).zipIdx do
        if noDflt.contains n && !given k n then
          error s!"type parameter '{n}' of '{m}' has no default type and is not given a type (6.20.3)"
    -- an assignment pattern as a parameter value takes the type of the
    -- parameter (10.9, 23.10)
    let pTys : List (String × Ty) ← match (← get).unitDecls.get? m with
      | some md =>
        try
          let vs ← paramVals (overridable md) ps (lenient := true)
          pure (vs.filterMap fun | (n, .value _ t) => some (n, t) | _ => none)
        catch _ => pure []
      | none => pure []
    let pNames := (((← get).unitDecls.get? m).map fun md => (Rewrite.overridableNames md).map (·.1)).getD []
    let psa ← ps.zipIdx.mapM fun (c, k) => do
      let typed (n : String) (e : Expr Pos) : TC (Option (Expr Ann)) := do
        if let .pattern .. := e then
          if let some t := pTys.lookup n then return some (← annAssign t e)
        return none
      match c with
      | .ordered e =>
        match ← typed (pNames.getD k "") e with
        | some ea => pure (ParamConn.ordered ea)
        | none => paramConnAnn c
      | .named n (some e) =>
        match ← typed n e with
        | some ea => pure (ParamConn.named n (some ea))
        | none => paramConnAnn c
      | _ => paramConnAnn c
    -- the interfaces connected to interface ports, if all instances of
    -- the item have the same ones
    let envI ← get
    let sig := u0.ports.orElse fun _ => (envI.unitDecls.get? m).bind (intfPortSigs envI)
    let ivs ← insts.mapM fun i => intfArgs sig i.conns
    let ivKey := fun (v : List (String × ParamVal)) => v.map fun (n, x) => (n, x.key)
    let iv := match ivs with
      | v :: rest => if rest.all (ivKey · == ivKey v) then v else []
      | [] => []
    if let some k := u0.nparams then
      if (ps.filter (fun | .ordered .. | .orderedType .. => true | _ => false)).length > k then
        error s!"too many parameter assignments: '{m}' has {k} parameter(s)"
    -- an instance with parameter overrides refers to a specialization of
    -- the unit, elaborated on demand with the overridden values (23.10)
    -- with `select`, every instance does, also one without overrides
    let sel0 := (← get).select
    if (← get).fallback then modify fun e => { e with unsure := e.unsure.insert m }
    -- the absolute path of the instance, for defparams (23.10.1); then
    -- each item has one instance (`Rewrite.splitInsts`)
    let dpOn := (sel0 || (← get).unroll) && (← get).dp.active && !(← get).fallback
    let iname := (insts.head?.map (·.name)).getD ""
    let xpath := (← dpScope) ++ [iname]
    let isArr := insts.any (!·.udims.isEmpty)
    -- the elements of an array of instances (23.3.2, 28.3.5), and
    -- whether defparams or bind directives target them
    let elems ← if dpOn && sel0 && isArr then do
        let dv := (← get).dp.vals
        let bi := (← get).dp.bindInsts
        match insts with
        | [i] =>
          let ds := (← unpackedDims i.udims).2
          let rs := ds.filterMap fun (d : UDim) => match d with
            | .range r => some r
            | _ => none
          if rs.length != ds.length then pure [] else
          -- the indices of the elements, `[k1][k2]...` for several
          -- dimensions (23.3.2)
          let suffixes := rs.foldr (fun (r : Rng) (acc : List String) =>
            let lo := min r.msb r.lsb
            (List.range (max r.msb r.lsb - lo + 1).toNat).flatMap fun (k : Nat) =>
              acc.map fun sfx => s!"[{lo + k}]{sfx}") [""]
          pure <| suffixes.map fun sfx =>
            let xk := xpath.dropLast ++ [s!"{i.name}{sfx}"]
            let x := dpJoin xk
            (xk, dv.contains x || !(dpBelow dv x).isEmpty || !(bindBelow bi x).isEmpty)
        | _ => pure []
      else pure []
    -- if defparams target all elements, the array is the first one
    let xbase := match elems with
      | (xk, _) :: _ => if elems.all (·.2) then xk else xpath
      | [] => xpath
    let (unitKey, u) ← if (← get).unroll then
        -- the specialization elaborated by `checkSourceEnv`, if any, for
        -- the first pass of `Sim.elabInst`
        match (← get).unitDecls.get? m with
        | none => pure (m, u0)
        | some md =>
          let vals ← paramVals (overridable md) ps (lenient := true)
          let x := dpJoin xpath
          let dv := (← get).dp.vals
          let bi := (← get).dp.bindInsts
          let (vals, below) :=
            if dpOn then (dpMerge md vals ((dv.get? x).getD []), dpBelow dv x ++ bindBelow bi x)
            else (vals, "")
          let key := specKey m (vals ++ iv) ++ below
          match (← get).units.get? key with
          | some u => pure (key, u)
          | none => pure (m, u0)
      else if ps.isEmpty && iv.isEmpty && !sel0 then pure (m, u0) else
      match (← get).unitDecls.get? m with
      | none => pure (m, u0)
      | some md => instSpecF fuel m md u0 ps (if dpOn then some (xbase, isArr) else none) iv
    if dpOn && sel0 then
      let lv := (← get).dp.level + ((← get).path.length - 1)
      if !isArr then dpAddPath xpath (some m) lv
      -- an element that defparams target is elaborated as a
      -- specialization of its own (the ports are those of the array)
      for (xk, targeted) in elems do
        dpAddPath xk (some m) lv
        if targeted && xk != xbase then
          if let some md := (← get).unitDecls.get? m then
            discard <| instSpecF fuel m md u0 ps (some (xk, true)) iv
    -- in a pass that collects defparams, an error here does not drop the
    -- defparams of the instance
    probeCatch () do
      if let some ports := u.ports then
        for i in insts do
          let k := (i.conns.filter (· matches .ordered _)).length
          if k > ports.length then
            error s!"too many port connections: '{m}' has {ports.length} port(s), got {k}"
    let vals ← if (← get).unroll then
        match (← get).unitDecls.get? m with
        | some md => do pure ((← paramVals (overridable md) ps) ++ iv)
        | none => pure []
      else pure []
    let isa ← probeCatch [] <| insts.mapM fun i => do
      let (uda, _) ← unpackedDims i.udims
      let path := String.intercalate "." ((← get).path.reverse ++ [i.name])
      -- in unroll mode, the ports of the instance's own parameterization
      -- in unroll mode, the unit with the instance's own parameterization
      let env ← get
      let (unitKey, u) := if env.unroll then
          match env.instUnits.get? path with
          | some k => match env.units.get? k with
            | some ui => (k, ui)
            | none => (unitKey, u)
          | none => (unitKey, u)
        else (unitKey, u)
      let ports := u.ports
      -- the ports by position and by name (the first of each name)
      let portIx := ports.map fun ps =>
        (ps.toArray, ps.foldl (fun m p => m.insertIfNew p.name p) ({} : Std.HashMap String PortSig))
      -- the bit lengths of the connections of an array of instances
      -- (23.3.3), checked for its first element
      if let (false, some ps) := (i.udims.isEmpty, ports) then
        if let some el := (instElems i.name (← instDims i.name i.udims)).head? then
          discard (elemConns el ps i.conns)
      -- each element of an array of interface ports is bound to an
      -- interface instance of its own (25.4)
      let i ← match env.unroll, ports with
        | true, some ps => pure { i with conns := ← intfArrConns ps i.conns }
        | _, _ => pure i
      let mut cs : Array (PortConn Ann) := #[]
      let mut idx := 0
      let mut seen : Std.HashSet String := {}
      for c in i.conns do
        match c with
        | .named n _ | .namedImplicit n =>
          if seen.contains n then error s!"port '{n}' is connected twice (23.3.2)"
          seen := seen.insert n
        | _ => pure ()
        cs := cs.push (← portConn portIx idx c i.conns (!i.udims.isEmpty))
        idx := idx + 1
      -- in the instantiation of a bind directive, `.*` does not connect
      -- the ports whose names are declared only where the directive does
      -- not see them (23.11: the compilation-unit scope, wildcard import
      -- candidates that are not imported): `.*` becomes `.name` for the
      -- other ports, and these ports are not connected (23.3.2.4)
      if (bindScope? env).isSome && i.conns.any (· matches .wildcard) then
        let open_ := (ports.getD []).filter fun p => !p.name.isEmpty && !seen.contains p.name
        let hidden ← open_.filterM fun p => do
          return (← lookup none p.name).isNone && env.scopes.any (·.contains p.name)
        unless hidden.isEmpty do
          let shown ← open_.filterM fun p => do return (← lookup none p.name).isSome
          cs := cs.filter (!· matches .wildcard) ++ (shown.map (PortConn.namedImplicit ·.name)).toArray
          seen := hidden.foldl (·.insert ·.name) seen
      -- `.*` connects the output ports not connected by name (23.3.2.4)
      if i.conns.any (· matches .wildcard) then
        for p in ports.getD [] do
          if p.dir == .output && !seen.contains p.name && !p.name.isEmpty then
            recordDriver .port (.ident (← get).pos none p.name)
      let sym ← if u.kind != .interface then pure (.inst unitKey)
        else if i.udims.isEmpty then pure (.intfInst unitKey none)
        else pure (.intfArr (withUdims (.intf unitKey none) ((← instDims i.name i.udims).map .range)))
      declare i.name sym
      -- the elements of an array of interface instances, for references
      -- to them (25.3, 23.3.2); in unroll mode, each element is an
      -- instance item of its own
      if u.kind == .interface && !i.udims.isEmpty then
        for el in instElems i.name (← instDims i.name i.udims) do
          declare el.name (.intfInst unitKey none)
      if (← get).unroll then
        modify fun e => { e with instances := e.instances.push (path, m, vals) }
      pure { name := i.name, udims := uda, conns := cs.toList : Instance Ann }
    return .inst p m psa isa
  | .genRegion is => return .genRegion (← itemsF fuel is (blockEvents := false))
  | .genFor declGv v init c step body => withWhere s!"generate loop over '{v}'" do
    let c0 := (← get).counter
    let n ← genNumber
    let name := match body with
      | .mk (some b) _ => b
      | .mk none _ => s!"genblk{n}"
    if (← expanding) then
      -- the values of the genvar (27.4); unknown if the constant evaluator
      -- cannot compute them
      let mut vals : Option (Array Int) := some #[]
      match ← genValue? init (evalConst init) with
      | none => vals := none
      | some v0 =>
        let mut cur := v0
        -- at most 100001 values: the loop reports an error before it ends
        for _ in [0:100002] do
          -- the condition is true if it is 1, not x or z (12.4)
          let ok? ← genValue? c (withScope do
            declare v (.genvar (some cur))
            constTrue c)
          match ok? with
          | none => vals := none; break
          | some false => break
          | some true =>
            vals := vals.map (·.push cur)
            if (vals.map (·.size)).getD 0 > 100000 then error "generate loop does not terminate (27.4)"
            match ← genValue? step (genStep v cur step) with
            | none => vals := none; break
            | some x => cur := x
      let some vs := vals | do
        -- checked as in the default mode
        modify fun e => { e with counter := c0, where_ := e.where_.drop 1 }
        let r ← withoutSelect (itemF fuel it)
        modify fun e => { e with where_ := s!"generate loop over '{v}'" :: e.where_ }
        return r
      let mut out : Array (Item Ann) := #[]
      for cur in vs do
        let .mk _ is := body
        let blk ← genBlockNamedF fuel s!"{name}[{cur}]" (.mk (some s!"{name}[{cur}]")
          (genvarParam init.ann v cur :: is))
        out := out.push (.genBlock blk)
      return .genRegion out.toList
    let r ← withScope do
      let ia ← annSelf init
      let iv ← evalConst init
      -- the body is annotated for the first iteration
      declare v (.genvar (some iv))
      let ca ← annSelf c
      let sa ← annSelf step
      let blk ← deferGen name body (genBlockNamedF fuel name body (isArray := true)) (isArray := true)
      return .genFor declGv v ia ca sa blk
    -- the block name belongs to the enclosing scope, not the genvar's
    let id := String.intercalate "." ((← get).path.reverse ++ [name])
    if !(← currentScope).contains name then declare name (.block id true)
    return r
  | .genIf c t e =>
    -- a condition that the constant evaluator cannot compute: checked as
    -- in the default mode
    if (← get).select then
      if (← genValue? c (constTrue c)).isNone then return ← withoutSelect (itemF fuel it)
    let n ← genNumber
    -- a branch that is only a conditional generate construct, as in `else
    -- if`, is not a generate block of its own (27.5): the nested construct
    -- belongs to the enclosing scope, with the number of the outer
    -- construct for its unnamed blocks (27.6)
    let nested (b : GenBlock Pos) : Option (Item Pos) := match b with
      | .mk none [it@(.genIf ..)] | .mk none [it@(.genCase ..)] => some it
      | _ => none
    let inScope (it : Item Pos) : TC (Item Ann) := do
      modify fun e => { e with counter := n - 1 }
      itemF fuel it
    if (← expanding) then
      let b := if (← constTrue c) then some t else e
      match b with
      | some b =>
        match nested b with
        | some it => return .genRegion [← inScope it]
        | none => return .genBlock (← genBlockNamedF fuel (blockName b n) b)
      | none => return .genRegion []
    let ca ← annSelf c
    -- both branches are checked: their writes are exclusive (6.5)
    let alt ← freshUid
    let branch (k : Nat) (b : GenBlock Pos) : TC (GenBlock Ann) :=
      withAlt alt k (match nested b with
        | some it => do return .mk none [← inScope it]
        | none => deferGen (blockName b n) b (genBlockNamedF fuel (blockName b n) b))
    let ta ← branch 0 t
    let ea ← match e with
      | some e => pure (some (← branch 1 e))
      | none => pure none
    return .genIf ca ta ea
  | .genCase e cs =>
    let c0 := (← get).counter
    let n ← genNumber
    let (e, labels) ← typeCase e (cs.map fun | .mk ls _ => ls)
    let cs := (cs.zip labels).map fun | (.mk _ b, ls) => GenCaseItem.mk ls b
    let (ea, lsa) ← caseExprs e labels
    if (← expanding) then
      -- the expression and the labels at their common type, compared
      -- with `===` (27.5, 12.5); an expression or label that the constant
      -- evaluator cannot compute: checked as in the default mode
      let unknown ← do
        if (← genValue? e (withPos e.ann (evalAnn ea))).isNone then pure true
        else (cs.zip lsa).anyM fun (c, las) => match c with
          | .mk ls _ => (ls.zip las).anyM fun (l, la) => do
            return (← genValue? l (withPos l.ann (evalAnn la))).isNone
      if unknown then
        modify fun e => { e with counter := c0 }
        return ← withoutSelect (itemF fuel it)
      let v ← withPos e.ann (evalAnn ea)
      let mut chosen : Option (GenBlock Pos) := none
      for (c, las) in cs.zip lsa do
        match c with
        | .mk ls b =>
          if chosen.isNone then
            for (l, la) in ls.zip las do
              if CEval.caseMatchV .case v (← withPos l.ann (evalAnn la)) then chosen := some b
      if chosen.isNone then
        chosen := cs.findSome? fun | .mk [] b => some b | _ => none
      match chosen with
      | some b => return .genBlock (← genBlockNamedF fuel (blockName b n) b)
      | none => return .genRegion []
    let mut out := []
    let alt ← freshUid
    let mut k := 0
    for (c, ls) in cs.zip lsa do
      match c with
      | .mk _ b => out := out ++ [GenCaseItem.mk ls (← withAlt alt k (deferGen (blockName b n) b (genBlockNamedF fuel (blockName b n) b)))]
      k := k + 1
    return .genCase ea out
  | .genBlock b =>
    let n ← genNumber
    return .genBlock (← genBlockNamedF fuel (blockName b n) b)
  | .elabTask n as =>
    let asa ← as.mapM fun a => do return propagateSelf (← formals) (← inferArg a)
    if (← expanding) && (n == "$error" || n == "$fatal") then
      withPos ((as.head?.map (·.ann)).getD {}) (error s!"elaboration task {n} (20.11)")
    return .elabTask n asa
  | .assertion l s => return .assertion l (← withWhere "assertion" (stmt s))
  | .concurrent c => return .concurrent (← concAssert stmt c)
  | .svaDecl d => withPos d.pos <| withWhere s!"declaration of '{d.name}'" do
    if !(← currentScope).contains d.name then declare d.name (.svaDecl d)
    return .svaDecl (← svaDeclAnn d)
  | .defaultClocking ev =>
    -- one default clocking per module, interface, program or checker
    -- (14.12)
    if (← atUnitLevel) && (← get).defaultClock.isSome then
      let p0 := (← get).pos
      let p := match ev with
        | .event (x :: _) => x.e.ann
        | _ => p0
      withPos p (error "a second default clocking in the same unit (14.12)")
    -- `default clocking name;` takes the event of the clocking block (14.12)
    let t ← match ev with
      | .event [{ edge := none, e := .ident p none n, iff := none }] =>
        match (← get).clockings.get? n with
        | some t => pure t
        | none =>
          if let some (.block ..) ← lookup none n then timing ev
          else withPos p (error s!"'{n}' is not a clocking block (14.12)")
      | _ => timing ev
    modify fun e => { e with defaultClock := some t }
    return .defaultClocking t
  | .clocking p name isGlobal ev skews sigs => withPos p do
    let t ← timing ev
    let skA ← skews.mapM annSelf
    -- the clockvars (14.3): an input is read only; each stands for a signal
    -- of the enclosing scope, or for the expression `= e`
    let (sigsA, sc) ← withScope do
      let mut out := []
      for s in sigs do
        let ea ← withPos s.pos do
          match s.e with
          | some x => pure (some (← annSelf x))
          | none =>
            if (← lookup none s.name).isNone then
              error s!"clockvar '{s.name}' of a clocking block: '{s.name}' is not declared (14.3)"
            pure none
        let ty ← match ea with
          | some x => pure x.ann.self
          | none => pure (← annSelf (.ident s.pos none s.name)).ann.self
        let skA ← s.skews.mapM annSelf
        out := out ++ [{ pos := s.pos, dir := s.dir, name := s.name, e := ea, skews := skA : ClockingSig Ann }]
        if (← currentScope).contains s.name then
          withPos s.pos (error s!"clockvar '{s.name}' is declared twice (14.3)")
        declare s.name (if s.dir == .input then .constVar ty else .var ty false)
      return (out, ← currentScope)
    if let some n := name then
      registerBlock n sc
      modify fun e => { e with clockings := e.clockings.insert n t }
    let _ := isGlobal
    return .clocking p name isGlobal t skA sigsA
  | .dpiImport p sp pr cn f => withPos p <| withWhere s!"DPI import '{f.name}'" do
    if !f.isTask && f.ret matches .implicit none [] then
      error "an imported function must declare its result type or void (35.5.5)"
    let (reta, ret) ← elabType f.ret
    unless f.isTask || dpiResultOk ret do
      error s!"the result type {describe ret} of an imported function is not a small value: void, byte, shortint, int, longint, real, shortreal, chandle, string, or a scalar bit or logic (35.5.5)"
    let (_, fs, nreq, nms) ← subroutineSig f
    let ports ← withScope do
      f.ports.mapM fun q => withPos q.d.ann do
        if q.dir == .ref then
          error s!"argument '{q.d.name}' of an imported subroutine: 'ref' cannot be used in import declarations (35.5.4)"
        let (dta, t) ← elabType q.dt
        let d ← declarator t q.d (fun t => .var t false)
        unless dpiFormalOk d.ann.self do
          error s!"argument '{q.d.name}' of an imported subroutine has type {describe d.ann.self}, which DPI cannot pass (35.5.6)"
        pure { dir := q.dir, dt := dta, d : TfPort Ann }
    -- a second import of the name into the scope is a redeclaration (35.5.4)
    declare f.name (.subr f.isTask ret fs nreq nms)
    let _ := sp
    return .dpiImport p sp pr cn
      { isTask := f.isTask, lifetime := f.lifetime, ret := reta, name := f.name, ports,
        decls := [], body := [], ann := .same ret }
  | .dpiExport p sp cn isTask n => withPos p do
    -- the exported subroutine is declared in the same scope (35.5.4);
    -- it may follow the export declaration
    let _ := (sp, cn)
    match (← currentScope).get? n with
    | some (.subr t ret fs _ _) =>
      if t != isTask then
        error s!"export of '{n}' as a {if isTask then "task" else "function"}: it is a {if t then "task" else "function"} (35.5.4)"
      unless t || dpiResultOk ret do
        error s!"the result type {describe ret} of an exported function is not a small value (35.5.5)"
      if fs.any (· matches .unpacked _ .dynamic) then
        error s!"an exported subroutine cannot have dynamic array arguments (35.5.6)"
    | _ => error s!"'{n}' is not a {if isTask then "task" else "function"} declared in this scope (35.5.4)"
    return .dpiExport p sp cn isTask n
  | .defaultDisable x =>
    -- one default disable iff per module, interface or program (16.15)
    if (← atUnitLevel) && (← get).defaultDisable.isSome then
      withPos x.ann (error "a second default disable iff in the same unit (16.15)")
    let xa ← svaBool x
    modify fun e => { e with defaultDisable := some xa }
    return .defaultDisable xa
  | .modport n ports imports =>
    for (_, x) in ports do
      if (← lookup none x).isNone then error s!"modport '{n}': '{x}' is not declared in the interface (25.5)"
    for x in imports do
      match ← lookup none x with
      | some (.subr ..) => pure ()
      | _ => error s!"modport '{n}': '{x}' is not a subroutine of the interface (25.5)"
    return .modport n ports imports
  | .classDecl cd => return .classDecl (← classDeclF fuel cd)
  | .covergroup cg => withPos cg.pos do
    -- a covergroup type (19.3): a type of handles, as a class, with a
    -- key qualified by the scope (`coverKeyHere`)
    let key ← coverKeyHere cg.name
    covergroupSig key cg
    declare cg.name (.classT key)
    return .covergroup (← covergroupBody key cg)
  | .pkgExport p pk x => withPos p do
    -- a package item (A.1.11), checked with the package (26.6)
    let env ← get
    unless env.curPackage.any (·.2 == env.scopes.length) do
      error "a package export declaration is only allowed in a package (26.6, A.1.11)"
    modify fun e => { e with pkgExports := e.pkgExports ++ [(p, pk, x)] }
    return .pkgExport p pk x
  | .defparam p as => withPos p <| withWhere "defparam" do
    -- the targets in the scope of the defparam were resolved by
    -- `Rewrite.scope`, which moved the values to the parameter value
    -- assignments of the instances; with other targets, the elaboration
    -- of the design records all defparams (`resolveDefparams`)
    let asa ← as.mapM fun (l, r) => do
      if let some n ← nonConstRef? r then
        withPos r.ann (error s!"the value of a defparam is a constant expression: '{n}' is not a constant (23.10.1)")
      let ra ← annSelf r
      let e ← get
      if e.select && e.dp.active && !e.fallback && !e.unroll then withPos l.ann do
        let cs ← dpName l
        let some prm := cs.getLast? | error "a defparam needs a parameter name (23.10.1)"
        if (← typeName? r).isSome then
          error s!"'{prm}': a defparam cannot set a type parameter (6.20.3)"
        -- the value is evaluated in the scope of the defparam (23.10.1)
        let (v, t) ← evalConstV r
        let origin ← dpScope
        let rec_ : DefparamRec :=
          { pos := l.ann, text := String.intercalate "." cs, origin, chain := e.dp.chain,
            fence := if e.path.length > 1 then origin.length else e.dp.fence,
            level := e.dp.level + (e.path.length - 1), comps := cs.dropLast, param := prm,
            value := .value v t, refs := r.idents.filterMap fun (_, sc, n) => if sc.isNone then some n else none,
            bound := e.dp.bound }
        modify fun e => { e with dp := { e.dp with found := e.dp.found.push rec_ } }
      pure (l, ra)
    return .defparam p asa
  | .bind p t ts m ps is => withPos p do
    -- the instantiation is elaborated in the target scopes (`boundInst`);
    -- here, the directive is checked and recorded for `resolveBinds`
    let e ← get
    -- the simulator and the synthesis use the tables of `checkSourceEnv`
    if e.unroll then return .bind p t ts m ps is
    let (info, targets) ← bindTargets p t ts m ps is
    if e.fallback then
      -- the scopes of this part of the design are not known; reported by
      -- `checkSourceEnv` (an error here would be one of a generate block
      -- in the default mode, which is not reported, `deferGen`)
      modify fun e => { e with dp := { e.dp with bindLost := e.dp.bindLost.push p } }
      return .bind p t ts m ps is
    let inUnit := e.curUnit.isSome
    let origin ← if inUnit then dpScope else pure []
    let record (cs : List String) : DefparamRec :=
      let text := if cs.isEmpty then info.scope.getD "" else dpJoin cs
      { pos := p, text, origin, chain := if inUnit then e.dp.chain else [], fence := 0,
        level := if inUnit then e.dp.level + (e.path.length - 1) else 0, comps := cs,
        param := "", value := default, refs := [],
        bind := some { info with insts := info.insts.map ({ · with target := text }) } }
    let recs := if info.all && !info.orInst then [record []] else targets.map record
    if !inUnit && info.all then
      -- a directive of the compilation unit that binds into all instances
      -- of a unit
      let u := info.scope.getD ""
      modify fun e => { e with dp := { e.dp with
        bindUnits := e.dp.bindUnits.insert u ((e.dp.bindUnits.getD u #[]) ++ info.insts.toArray) } }
    else if !inUnit || (e.select && e.dp.active) then
      modify fun e => { e with dp := { e.dp with found := e.dp.found ++ recs.toArray } }
    return .bind p t ts m ps is
  | .gate p k st d is => withPos p <| withWhere s!"'{k}' instance" do
    let some c := gateClass? k | error s!"unknown gate type '{k}'"
    let da ← d.mapM annSelf
    let isa ← is.mapM (gateInst k c)
    return .gate p k st da isa
  | .udpInst p u st d is => withPos p <| withWhere s!"instance of UDP '{u}'" do
    let some ud := (← get).udps.get? u | error s!"UDP '{u}' not found"
    let da ← d.mapM annSelf
    let isa ← is.mapM fun gi => withPos gi.pos do
      if gi.terms.length != ud.ports.length then
        error s!"UDP '{u}' has {ud.ports.length} terminals, not {gi.terms.length} (29.3, A.5.4)"
      terminals s!"UDP '{u}'" gi (gi.terms.zipIdx.map fun (_, i) => i == 0)
    return .udpInst p u st da isa
  | .timeunits p u pr => return .timeunits p u pr
  | .udp u => return .udp u

/-- The specialization of unit `md` (`u0`: its default
parameterization) for an instance with the parameter value assignments
`ps` (23.10), elaborated on demand; `dp`: with defparams with
hierarchical targets, the absolute path of the instance and whether it
is an array of instances (23.10.1). -/
def instSpecF (fuel : Nat) (m : String) (md : Module Pos) (u0 : UnitInfo) (ps : List (ParamConn Pos))
    (dp : Option (List String × Bool)) (iv : List (String × ParamVal) := []) :
    TC (String × UnitInfo) := do
  match fuel with
  | 0 => error depthLimitMsg
  | fuel + 1 =>
        let sel0 := (← get).select
        -- values that `evalConst` cannot represent (4-state, real) and
        -- runaway recursive instantiation (generate branches are not
        -- selected here) fall back to the default parameterization
        let vals ← paramVals (overridable md) ps (lenient := true)
        -- with such a value, the specialization is checked in the default
        -- mode (its generate constructs may depend on the value)
        let unknown := vals.length < (ps.filter (!· matches .named _ none)).length
        let sel := sel0 && !unknown
        if sel0 && unknown then modify fun e => { e with unsure := e.unsure.insert m }
        -- the values of the defparams that target the instance, and those
        -- that target instances below it (23.10.1)
        let (vals, below) ← match dp with
          | some (xpath, _) => do
            let e ← get
            let x := dpJoin xpath
            unless sel do
              modify fun e => { e with dp := { e.dp with unsure := e.dp.unsure.push xpath } }
            pure (dpMerge md vals ((e.dp.vals.get? x).getD []),
                  dpBelow e.dp.vals x ++ bindBelow e.dp.bindInsts x)
          | none => pure (vals, "")
        -- the interfaces connected to the interface ports (`intfArgs`)
        let vals := vals ++ iv
        let dpSt ← match dp with
          | some (xpath, isArr) => some <$> dpEnter xpath m isArr
          | none => pure none
        if vals.isEmpty && !sel then pure (m, u0) else
        let key := specKey m vals ++ below
        -- with `select`, a specialization of the default mode is
        -- elaborated again
        let env1 ← get
        let cached := (env1.units.get? key).filter fun _ =>
          !sel || env1.elaboratedKeys.contains key
        match cached with
        | some u =>
          -- the defparams and scopes of the specialization, for this
          -- instance
          if let some st := dpSt then
            if let some c := env1.dp.cache.get? key then dpReplay st c
          -- a specialization with bound instances (in it, or below it)
          -- cannot be below an instance created by a bind directive (23.11)
          if let some (q, tx) := env1.dp.bindHit.get? key then
            if env1.dp.underBind then
              withPos q <| withWhere s!"bind '{tx}'" <|
                error (underBindMsg ((dpSt.map (·.inst)).getD []) ((dpSt.map (·.bound)).getD 0) env1.dp.bindSelf true)
            modify fun e => { e with dp := { e.dp with bindCount := e.dp.bindCount + 1, bindLast := (q, tx) } }
          -- a specialization that refers to a parameter of the instance
          -- created by a bind directive that it is in, in a constant
          -- expression: not elsewhere (23.11)
          if let some (q, self, msg) := env1.dp.bindRefHit.get? key then
            unless env1.dp.underBind && env1.dp.bindSelf == self do withPos q (error msg)
            modify fun e => { e with dp := { e.dp with bindRefs := e.dp.bindRefs + 1,
                                                       bindRefLast := (q, self, msg) } }
          pure (key, u)
        | none =>
          let env ← get
          if sel && env.specDepth ≥ 64 then
            error s!"instantiation of '{m}' is nested too deeply (recursive instantiation?)"
          if env.specDepth ≥ 8 && !sel then pure (m, u0) else
          let base := env.curUnit.map (·.2) |>.getD env.scopes.length
          modify fun e => { e with scopes := e.scopes.drop (e.scopes.length - base),
                                   scopeIds := e.scopeIds.drop (e.scopes.length - base),
                                   overrides := vals, specDepth := e.specDepth + 1,
                                   curClass := none, retTy := none, procClock := none,
                                   inFork := false, inFunc := false, stmtCtx := {}, select := sel,
                                   fallback := e.fallback || (sel0 && !sel),
                                   -- an error in the unit is reported in its context
                                   where_ := if sel then [] else e.where_ }
          if let some st := dpSt then modify fun e => { e with dp := st }
          let r ← try some <$> checkUnitF fuel md catch e =>
            -- an error that only shows in a nested specialization is
            -- reported for the default parameterization, if at all;
            -- with `select`, the specialization is the one elaborated
            -- (also if it is checked in the default mode)
            if env.specDepth > 0 && !sel0 then pure none else throw e
          modify fun e => { e with scopes := env.scopes, scopeIds := env.scopeIds,
                                   overrides := env.overrides, select := env.select,
                                   fallback := env.fallback,
                                   specDepth := env.specDepth, curClass := env.curClass,
                                   retTy := env.retTy, procClock := env.procClock, inFork := env.inFork,
                                   inFunc := env.inFunc, stmtCtx := env.stmtCtx,
                                   where_ := env.where_, pos := env.pos,
                                   redeclarable := env.redeclarable }
          -- the units with bound instances in the specialization (23.11)
          if (← get).dp.bindCount > env.dp.bindCount && r.isSome then
            modify fun e => { e with dp := { e.dp with bindHit := e.dp.bindHit.insert key e.dp.bindLast } }
          if (← get).dp.bindRefs > env.dp.bindRefs && r.isSome then
            modify fun e => { e with dp := { e.dp with bindRefHit := e.dp.bindRefHit.insert key e.dp.bindRefLast } }
          if let some st := dpSt then
            let e ← get
            -- the defparams and scopes met in the specialization
            let c := dpRelative st (e.dp.found.extract env.dp.found.size e.dp.found.size)
              (e.dp.paths.extract env.dp.paths.size e.dp.paths.size)
            modify fun e => { e with dp := { e.dp with inst := env.dp.inst, chain := env.dp.chain,
                                                       fence := env.dp.fence, level := env.dp.level,
                                                       bound := env.dp.bound, atInst := false,
                                                       cache := if r.isSome then e.dp.cache.insert key c else e.dp.cache } }
          match r with
          | none => pure (m, u0)
          | some (ma, sigs, sc) =>
            let info := { u0 with ports := sigs, scope := sc }
            modify fun e => { e with units := e.units.insert key info,
                                     elaborated := if sel then (key, ma) :: e.elaborated else e.elaborated,
                                     elaboratedKeys := if sel then e.elaboratedKeys.insert key else e.elaboratedKeys }
            pure (key, info)

/-- A class declaration (Clause 8): the default specialization is
elaborated, and the property initializers and method bodies are checked
in the scope of the class. -/
def classDeclF (fuel : Nat) (cd : ClassDecl Pos) : TC (ClassDecl Ann) := do
  match fuel with
  | 0 => error depthLimitMsg
  | fuel + 1 =>
  classDeclSig cd
  classDeclBodyOrStubF fuel cd

/-- `classDeclBody`; for a class with a parameter without a default
whose generic class cannot be checked, the class without members. -/
def classDeclBodyOrStubF (fuel : Nat) (cd : ClassDecl Pos) : TC (ClassDecl Ann) := do
  match fuel with
  | 0 => error depthLimitMsg
  | fuel + 1 =>
  if classNoDefault cd then
    tryCatch (classDeclBodyF fuel cd) fun _ =>
      pure { pos := cd.pos, isVirtual := cd.isVirtual, name := cd.name, params := [], base := none,
             baseArgs := [], items := [], isInterface := cd.isInterface }
  else classDeclBodyF fuel cd

/-- The checking part of a class declaration: property initializers and
method bodies in the scope of the class. -/
def classDeclBodyF (fuel : Nat) (cd : ClassDecl Pos) : TC (ClassDecl Ann) :=
  match fuel with
  | 0 => error depthLimitMsg
  | fuel + 1 => withPos cd.pos <|
  withWhere s!"class '{cd.name}'" do
  let env ← get
  let savedScopes := env.scopes
  let savedClass := env.curClass
  let savedRedecl := env.redeclarable
  let savedGeneric := env.genericTypes
  modify fun e => { e with scopes := classScope e cd.name :: e.scopes, curClass := some cd.name,
                           scopeIds := e.uid :: e.scopeIds, uid := e.uid + 1, redeclarable := {},
                           genericTypes := cd.params.any (· matches .typeParam ..) }
  -- every member of the class scope may be checked again in order
  for (k, _) in (classScope (← get) cd.name).toList do allowRedeclaration k
  let paramsA ← cd.params.mapM fun d => withScope (decl d)
  let baseA ← match cd.base with
    | some (b, ps) => pure (some (b, ← ps.mapM paramConnAnn))
    | none => pure none
  let baseArgsA ← cd.baseArgs.mapM annSelf
  let implA ← cd.implements.mapM fun (i, ps) => do pure (i, ← ps.mapM paramConnAnn)
  let mut itemsA := []
  -- methods of a class with type parameters are checked as far as the
  -- default types allow (8.25), as are those of a specialization when
  -- asked for (`ClassDecl.stubs`); the names of those kept with their
  -- signatures only are recorded
  let lenient := cd.params.any (· matches .typeParam ..) || cd.stubs.isSome
  let mut stubNames : List String := []
  for it in cd.items do
    match it with
    | .prop q d =>
      match d with
      | .var c lt dt ds =>
        if cd.isInterface then
          error s!"property in interface class '{cd.name}': only pure virtual methods, types and parameters are allowed (8.26)"
        let (dta, t) ← elabType dt
        -- types that cannot be random (18.4)
        if q.isRand then withPos ((ds.head?.map (·.ann)).getD cd.pos) do
          let what := if q.isRandc then "randc" else "rand"
          match t with
          | .struct _ .union false _ _ =>
            error s!"an unpacked union cannot be declared {what} (18.4)"
          | .struct _ .taggedUnion _ _ _ =>
            error s!"a tagged union cannot be declared {what} (18.4)"
          | _ => pure ()
          if q.isRandc then
            match t with
            | .real _ => error "a real variable cannot be declared randc (18.4)"
            | .cls _ => error "an object handle cannot be declared randc (18.4)"
            | .struct _ .struct false _ _ => error "an unpacked structure cannot be declared randc (18.4)"
            | _ => pure ()
        let dsa ← ds.mapM fun x => withPos x.ann do
          let (uda, us) ← unpackedDims x.udims
          let full := withUdims t us
          let init ← match x.init with
            | some i => pure (some (← annAssign full i))
            | none => pure none
          pure { name := x.name, udims := uda, init, ann := .same full : Declarator Ann }
        itemsA := itemsA ++ [ClassItem.prop q (.var c lt dta dsa)]
      | d => itemsA := itemsA ++ [ClassItem.prop q (← decl d)]
    | .method q f =>
      if q.isPure then error s!"pure virtual method '{f.name}' with a body (8.21)"
      methodQuals q f
      -- `super.new(...)` is the first statement of a constructor (8.15)
      let superNew := fun (st : Stmt Pos) => match st with
        | .expr (.methodCall _ (.ident _ none "super") "new" _) _ => true
        | _ => false
      if f.name == "new" then
        if (f.body.drop 1).any superNew then
          withPos f.ann <| error s!"'super.new' is not the first statement of the constructor of '{cd.name}' (8.15)"
      else if f.body.any superNew then
        withPos f.ann <| error s!"'super.new' in method '{f.name}', which is not a constructor (8.15)"
      if cd.isInterface then
        error s!"method '{f.name}' with a body in interface class '{cd.name}': only pure virtual methods are allowed (8.26)"
      let consts := if f.name == "new" then
          cd.items.flatMap fun
            | .prop _ (.var true _ _ ds) => (ds.filter (·.init.isNone)).map (·.name)
            -- an embedded covergroup is constructed here (19.4)
            | .covergroup cg => ["covergroup " ++ cg.name]
            | _ => []
        else []
      modify fun e => { e with ctorConsts := consts }
      -- the instance constants that the bins of an embedded covergroup
      -- use are initialized before the covergroup is constructed (19.5)
      if f.name == "new" then
        Cover.ctorOrder (cd.items.filterMap fun | .covergroup cg => some cg | _ => none)
          (consts.filter fun n => !n.startsWith "covergroup ") f.body
      -- in the generic body of a class with type parameters, a method is
      -- checked only as far as the default types allow: an expression may
      -- depend on the actual types, such as `T::f()` or `m.f()` for a
      -- property `T m` with the default `T = int` (8.25); a method that
      -- does not check with the defaults is kept with its signature only
      let fa ← if lenient then
          match ← tryCatch (some <$> subroutine f) fun _ => pure none with
          | some fa => pure fa
          | none =>
            stubNames := stubNames ++ [f.name]
            subroutineStub f
        else subroutine f
      modify fun e => { e with ctorConsts := [] }
      itemsA := itemsA ++ [ClassItem.method q fa]
    | .proto q f =>
      methodQuals q f
      unless cd.isVirtual || cd.isInterface do
        error s!"pure virtual method '{f.name}' in a non-virtual class (8.21)"
      let (reta, rt) ← elabType f.ret
      let proto : Subroutine Ann :=
        ⟨f.isTask, f.lifetime, reta, f.name, [], [], [], .same rt⟩
      itemsA := itemsA ++ [ClassItem.proto q proto]
    | .constraint q n p body =>
      if q.isPure && !cd.isVirtual then
        error s!"pure constraint '{n}' in a non-virtual class (18.5.2)"
      -- the constraint expressions are checked in the scope of the class
      -- (18.5); in the generic body of a class with type parameters, as
      -- far as the default types allow (as for methods)
      let check := withWhere s!"constraint '{n}'" do
        consItems (some (cd.name, (← get).scopes.length)) body
      let bodyA ← if lenient then
          tryCatch check fun _ => pure []
        else check
      itemsA := itemsA ++ [ClassItem.constraint q n p bodyA]
    | .cls icd =>
      -- a nested class (8.23), declared by `classSig` under `C::name`; it
      -- has no implicit access to the non-static properties and methods
      -- of the class
      let e ← get
      let outer := e.scopes.headD {}
      let visible := outer.foldl (fun acc k v =>
        match v with
        | .var .. | .constVar _ | .subr .. =>
          if ((memberDecl? e cd.name k).map (·.2.isStatic)).getD true then acc.insert k v else acc
        | _ => acc.insert k v) ({} : Scope)
      modify fun e => { e with scopes := visible :: e.scopes.drop 1 }
      let ia ← classDeclBodyF fuel { icd with name := cd.name ++ "::" ++ icd.name }
      modify fun e' => { e' with scopes := e.scopes }
      itemsA := itemsA ++ [ClassItem.cls { ia with name := icd.name }]
    | .covergroup cg =>
      -- an embedded covergroup (19.4), declared by `classSig` under
      -- `C::name`: it samples the properties of the object
      if cd.isInterface then
        withPos cg.pos <| error s!"covergroup in interface class '{cd.name}': only pure virtual methods, types and parameters are allowed (8.26)"
      itemsA := itemsA ++ [ClassItem.covergroup (← covergroupBody (cd.name ++ "::" ++ cg.name) cg)]
  -- no circular `solve ... before` orderings among the constraints of the
  -- class (18.5.9)
  unless lenient do
    checkSolveOrder (cd.items.flatMap fun | .constraint _ _ _ b => b | _ => [])
  modify fun e => { e with scopes := savedScopes, scopeIds := env.scopeIds, curClass := savedClass,
                           redeclarable := savedRedecl, genericTypes := savedGeneric }
  checkImplemented cd.name (cd.isVirtual || cd.isInterface)
  return { pos := cd.pos, isVirtual := cd.isVirtual, name := cd.name, params := paramsA,
           base := baseA, baseArgs := baseArgsA, items := itemsA,
           isInterface := cd.isInterface, implements := implA,
           stubs := if lenient then some stubNames else none }

def itemsF (fuel : Nat) (is : List (Item Pos)) (deferSubroutines : Bool := false)
    (bound : Array BoundInst := #[]) (blockEvents : Bool := true) : TC (List (Item Ann)) := do
  match fuel with
  | 0 => error depthLimitMsg
  | fuel + 1 =>
  checkSubroutineNames is
  predeclareNames is
  predeclareSubroutines is
  predeclareData is
  -- imported subroutines whose signature uses types declared later are
  -- declared as soon as those types are
  let mut pending := is.filterMap fun | .dpiImport _ _ _ _ f => some f | _ => none
  pending ← pending.filterM fun f => do return !(← predeclareImport f)
  -- likewise the subroutines whose signature uses types declared later
  -- in the scope (a function returning a typedef of the scope that is
  -- called before its declaration)
  let undeclared (fs : List (Item Pos)) : TC (List (Item Pos)) :=
    fs.filterM fun | .subroutine f => do return !(← currentScope).contains f.name | _ => pure false
  let mut pendingSubs ← undeclared is
  let mut retry := false
  -- the bodies of the classes are checked after the other items, so that
  -- they may use classes declared later (forward declarations, 6.18)
  let mut out : Array (Option (Item Ann)) := #[]
  let mut bodies : Array (Nat × Item Pos) := #[]
  -- procedural code and continuous assignments that refer to instances or
  -- generate blocks declared later in the scope are checked at its end
  let later := scopeItemNames 16 is ++ bound.toList.map (·.inst.name)
  let mut deferred : Array (Nat × Item Pos) := #[]
  for it in is do
    unless pending.isEmpty do
      pending ← pending.filterM fun f => do return !(← predeclareImport f)
    -- after any item (a type, a parameter, a class, ...), but not before
    -- the declaration of the subroutine itself, which declares it anyway
    if retry && !pendingSubs.isEmpty then
      let own := match it with | .subroutine g => some g.name | _ => none
      predeclareSubroutines (pendingSubs.filter fun
        | .subroutine f => some f.name != own
        | _ => false)
      pendingSubs ← undeclared pendingSubs
    retry := true
    match it with
    | .classDecl cd =>
      classDeclSig cd
      bodies := bodies.push (out.size, it)
      out := out.push none
    -- in a package, subroutine bodies too (they have no hierarchical
    -- names to be resolved in order)
    | .subroutine _ =>
      if deferSubroutines then
        -- the signature, if it uses types declared since the
        -- predeclaration (for constant function calls, 13.4.3)
        predeclareSubroutines [it]
        bodies := bodies.push (out.size, it)
        out := out.push none
      else out := out.push (← probeCatch none (some <$> itemF fuel it))
    | _ =>
      let mut done := false
      if !later.isEmpty && deferrableItem it then
        try
          let a ← itemF fuel it
          out := out.push (some a)
          done := true
        catch e =>
          if later.any fun n => (e.splitOn s!"undeclared identifier '{n}'").length > 1 then
            deferred := deferred.push (out.size, it)
            out := out.push none
            done := true
      if !done then
        let r := boundNote bound (itemF fuel it)
        out := out.push (← probeCatch none (some <$> match it with
          | .decl d => cycleNote (is.filterMap fun | .decl d => some d | _ => none) d r
          | _ => r))
  let body (it : Item Pos) : TC (Item Ann) :=
    match it with
    | .classDecl cd => do pure (Item.classDecl (← classDeclBodyOrStubF fuel cd))
    | it => itemF fuel it
  -- the instances that bind directives add to the scope (23.11), as if
  -- they were instantiated at its end: after its other items, which
  -- import the wildcard import candidates that the instances then see,
  -- except for the items that refer to the instances
  unless bound.isEmpty do
    let bs := bound.toList
    let refers (e : String) (xs : List BoundInst) : Bool :=
      xs.any fun b => (e.splitOn s!"undeclared identifier '{b.inst.name}'").length > 1
    let mut late : Array (Nat × Item Pos) := #[]
    for (i, it) in deferred do
      let r ← try some <$> probeCatch none (some <$> itemF fuel it) catch e =>
        if refers e bs then pure none else throw e
      match r with
      | some a => out := out.set! i a
      | none => late := late.push (i, it)
    deferred := late
    late := #[]
    for (i, it) in bodies do
      let r ← try some <$> body it catch e => if refers e bs then pure none else throw e
      match r with
      | some a => out := out.set! i (some a)
      | none => late := late.push (i, it)
    bodies := late
    -- the order of the directives does not matter (23.11): an instance
    -- that refers to one of a later directive is elaborated after it
    let base := out.size
    let mut again : List (BoundInst × Nat) := []
    for (b, k) in bs.zipIdx do
      let r ← try some <$> probeCatch none (some <$> boundInst (itemF fuel) (bs.take k) b) catch e =>
        if refers e (bs.drop (k + 1)) then pure none else throw e
      match r with
      | some a => out := out.push a
      | none =>
        out := out.push none
        again := again ++ [(b, k)]
    for (b, k) in again do
      out := out.set! (base + k)
        (← probeCatch none (some <$> boundInst (itemF fuel) (bs.take k ++ bs.drop (k + 1)) b))
  for (i, it) in deferred do
    out := out.set! i (← probeCatch none (some <$> itemF fuel it))
  for (i, it) in bodies do
    out := out.set! i (some (← body it))
  checkForwardTypes is
  let res := out.toList.filterMap id
  -- the block events of the covergroups of the scope (19.3), resolved at
  -- its end: also those of a generate region, which has no scope (27.3)
  if blockEvents then resolveBlockEvents 16 res else return res


/-- A generate block (27.5); its scope is registered under `name` for
hierarchical references (27.6). -/
def genBlockNamedF (fuel : Nat) (name : String) (b : GenBlock Pos) (isArray : Bool := false) :
    TC (GenBlock Ann) := do
  match fuel with
  | 0 => error depthLimitMsg
  | fuel + 1 =>
  match b with
  | .mk n is =>
    let savedCounter := (← get).counter
    -- the default clocking and disable iff of a generate block apply in
    -- the block only (14.12, 16.15)
    let savedDefaults := ((← get).defaultClock, (← get).defaultDisable)
    modify fun e => { e with path := name :: e.path, counter := 0 }
    -- in unroll mode, an unnamed block gets its implicit name (27.6)
    let n := if (← expanding) then some name else n
    let (r, sc) ← withScope do
      let ia ← withImplicitNets (itemsF fuel is)
      return (GenBlock.mk n ia, ← currentScope)
    modify fun e => { e with path := e.path.drop 1, counter := savedCounter,
                             defaultClock := savedDefaults.1, defaultDisable := savedDefaults.2 }
    -- a scope of the design, for defparams (23.10.1)
    let e ← get
    if e.select && e.dp.active && !e.fallback then
      dpAddPath ((← dpScope) ++ [name]) none (e.dp.level + e.path.length)
    -- the scope of a loop block `name[i]` is reachable as `name[...]`
    let base := (name.splitOn "[").headD name
    -- in a specialization (parameter values other than the defaults), the
    -- id starts with the specialization, so that the blocks of the
    -- specializations of one module are different scopes
    let path := match (← get).path.reverse, (← get).overrides with
      | m :: rest, ov@(_ :: _) => specKey m ov :: rest
      | p, _ => p
    let id := String.intercalate "." (path ++ [name])
    addBlockScope id sc
    if !(← currentScope).contains base then
      declare base (.block id (isArray || base != name))
    return r

/-- Check a module, interface or program.  Returns the annotated unit,
its port signatures, and the scope of its body. -/
def checkUnitF (fuel : Nat) (m : Module Pos) : TC (Module Ann × List PortSig × Scope) :=
  match fuel with
  | 0 => error depthLimitMsg
  | fuel + 1 => withPos m.pos <|
  withWhere s!"{m.kind.name} '{m.name}'" do
  -- the fields restored afterwards; not the whole state, which would
  -- share (and so copy on update) every table updated in the unit
  let e0 ← get
  let saved := (e0.path, e0.counter, e0.defaultClock, e0.defaultDisable, e0.curUnit,
    e0.drivers, e0.genAlt, e0.implicitNet, e0.implicitNets, e0.timeScale)
  -- the instances that bind directives add to the unit (23.11): to all
  -- instances of the unit, and to the instance that is elaborated
  let bound := (e0.dp.bindUnits.getD m.name #[]) ++
    (if e0.dp.atInst then e0.dp.bindInsts.getD (dpJoin e0.dp.inst) #[] else #[])
  if e0.dp.atInst || !bound.isEmpty then
    modify fun e => { e with dp := { e.dp with
      atInst := false,
      boundNames := bound.foldl (fun s b => s.insert s!"{m.name}.{b.inst.name}") e.dp.boundNames,
      bindCount := if bound.isEmpty then e.dp.bindCount else e.dp.bindCount + 1,
      bindLast := match bound[0]? with
        | some b => (b.pos, b.target)
        | none => e.dp.bindLast } }
  modify fun e => { e with redeclarable := {}, defaultClock := none, defaultDisable := none,
                           drivers := [], genAlt := [],
                           path := [m.name], counter := 0,
                           curUnit := some (m.name, e.scopes.length),
                           implicitNet := m.implicitNet, implicitNets := [],
                           timeScale := Sim.timeScaleOf m.items m.timescale e.cuTime }
  let r ← withScope do
    let ia ← m.imports.mapM decl
    let pa ← m.params.mapM fun d => cycleNote m.params d (decl d)
    if m.ansi then
      let (ports, sigs) ← ansiPorts m.ports
      let is ← withImplicitNets (itemsF fuel m.items (bound := bound))
      return ({ pos := m.pos, kind := m.kind, name := m.name, imports := ia, params := pa,
                ansi := true, ports, items := is, lifetime := m.lifetime,
                timescale := m.timescale : Module Ann }, sigs, ← currentScope)
    else
      -- interface ports (A.2.1.2, 25.3): declared like those of an ANSI
      -- header, before the items
      let env0 ← get
      let isIntf := fun n => (env0.units.get? n).any (·.kind == .interface)
      let (ips, items) := nonAnsiIntfPorts isIntf m.ports m.items
      let mut ipTys : Std.HashMap String Ty := {}
      for (n, i, mp, ds) in ips do
        match (← get).units.get? i with
        | some u =>
          unless u.kind == .interface do error s!"'{i}' is not an interface"
          if let some x := mp then
            unless (u.modports.lookup x).isSome do error s!"interface '{i}' has no modport '{x}'"
        | none => error s!"unknown interface '{i}'"
        let (i', mp') := match (← get).overrides.lookup ("." ++ n) with
          | some (.type (.intf j jm)) => (j, mp.orElse fun _ => jm)
          | _ => (i, mp)
        let (_, t) ← declareIntfPort n i' mp' ds
        ipTys := ipTys.insert n t
      let is ← withImplicitNets (itemsF fuel items (bound := bound))
      let is := match m.implicitNet with
        | some nt => if nt == .wire then is else defaultPortNets nt items is
        | none => is
      let dirs := portDirs m.items
      -- each port has exactly one direction declaration, and only ports
      -- in the port list have one (23.2.2.1)
      -- the port identifiers referenced by the port list
      let refs : List String := (m.ports.map fun p => match p.pexpr with
        | none => [p.d.name]
        | some (some e) => portRefNames e
        | some none => []).flatten
      let refs : Std.HashSet String := Std.HashSet.ofList refs
      let mut seen : Std.HashSet String := {}
      for (n, _) in dirs do
        if seen.contains n then error s!"port '{n}' has more than one direction declaration"
        unless refs.contains n do error s!"'{n}' is declared as a port but is not in the port list"
        seen := seen.insert n
      -- the directions by name (the first of each name, as `lookup`)
      let dirs : Std.HashMap String Dir := dirs.foldl (fun m (n, d) => m.insertIfNew n d) {}
      let mut ports : Array (Port Ann) := #[]
      let mut sigs : Array (PortSig) := #[]
      for p in m.ports do
        let n := p.d.name
        match p.pexpr with
        | none =>
          if let some t := ipTys.get? n then
            let (i, mp) := match t.intfArr? with
              | some (_, .intf i mp) => (some i, mp)
              | _ => (none, none)
            ports := ports.push { dir := none, nt := none, isVar := false, dt := none,
                                  d := { name := n, udims := [], init := none, ann := .same t },
                                  intf := some (i, mp) : Port Ann }
            sigs := sigs.push { name := n, dir := .inout, ty := t : PortSig }
            continue
          match ← lookup none n, dirs.get? n with
          | some (.var t isNet), some dir =>
            ports := ports.push { dir := none, nt := none, isVar := false, dt := none,
                                  d := { name := n, udims := [], init := none, ann := .same t } : Port Ann }
            sigs := sigs.push { name := n, dir, ty := t, isVar := !isNet : PortSig }
          | some (.interconnect t), some dir =>
            ports := ports.push { dir := none, nt := none, isVar := false, dt := none,
                                  d := { name := n, udims := [], init := none, ann := .same t } : Port Ann }
            sigs := sigs.push { name := n, dir, ty := t, interconnect := true : PortSig }
          | _, _ => withPos p.d.ann (error s!"port '{n}' has no port declaration")
        | some none =>
          ports := ports.push { dir := none, nt := none, isVar := false, dt := none, pexpr := some none,
                                d := { name := n, udims := [], init := none, ann := .same .void } : Port Ann }
          sigs := sigs.push { name := n, dir := .inout, ty := .void, empty := true : PortSig }
        | some (some e) =>
          let (portA, sg) ← withPos p.d.ann do
            -- `.x(e)`, `{a, b}`, `a[i]`: all port identifiers of the
            -- expression have the same direction (23.2.2.1)
            let mut dir? : Option Dir := none
            for r in portRefNames e do
              match dirs.get? r with
              | some d =>
                if let some d' := dir? then
                  unless d == d' do error s!"port expression with ports of different directions ('{r}')"
                dir? := some d
              | none => error s!"port '{r}' has no port declaration"
            let some dir := dir? | error "empty port expression"
            let ea ← annSelf e
            let t := ea.ann.self
            unless t.isIntegral do
              error s!"port expressions other than a port identifier must be integral, not {describe t}"
            pure (({ dir := none, nt := none, isVar := false, dt := none, pexpr := some (some ea),
                     d := { name := n, udims := [], init := none, ann := .same t } : Port Ann }),
                  ({ name := n, dir, ty := t, inner := some ea : PortSig }))
          ports := ports.push (portA)
          sigs := sigs.push (sg)
      return ({ pos := m.pos, kind := m.kind, name := m.name, imports := ia, params := pa,
                ansi := false, ports := ports.toList, items := is, lifetime := m.lifetime,
                timescale := m.timescale : Module Ann }, sigs.toList, ← currentScope)
  -- multiple drivers of variables (6.5)
  unless (← get).dp.probe do checkDrivers (← get).drivers.reverse.toArray
  let (path, counter, defaultClock, defaultDisable, curUnit, drivers, genAlt, implicitNet,
    implicitNets, timeScale) := saved
  modify fun e => { e with path, counter, defaultClock, defaultDisable, curUnit, drivers, genAlt,
                           implicitNet, implicitNets, timeScale }
  return r

end

/-- An annotated module item (see `itemF`). -/
def item (it : Item Pos) : TC (Item Ann) := itemF elabDepthLimit it

/-- The specialization of unit `md` for an instance (see `instSpecF`). -/
def instSpec (m : String) (md : Module Pos) (u0 : UnitInfo) (ps : List (ParamConn Pos))
    (dp : Option (List String × Bool)) (iv : List (String × ParamVal) := []) :
    TC (String × UnitInfo) :=
  instSpecF elabDepthLimit m md u0 ps dp iv

/-- A class declaration (see `classDeclF`). -/
def classDecl (cd : ClassDecl Pos) : TC (ClassDecl Ann) := classDeclF elabDepthLimit cd

/-- See `classDeclBodyOrStubF`. -/
def classDeclBodyOrStub (cd : ClassDecl Pos) : TC (ClassDecl Ann) :=
  classDeclBodyOrStubF elabDepthLimit cd

/-- The checking part of a class declaration (see `classDeclBodyF`). -/
def classDeclBody (cd : ClassDecl Pos) : TC (ClassDecl Ann) := classDeclBodyF elabDepthLimit cd

/-- The body of the class specialization `key` (8.25), checked in the
scopes of the declaration of its class with the parameter values of the
specialization (`Env.classes` has its members), for the simulator: a
specialization has no annotated body otherwise.  The generic class `C`
of a class with type parameters is the specialization with the default
values; its body checked with the declaration may keep only the
signatures of methods that depend on the types (8.25), so it is checked
again here. -/
def specializationBody (key : String) : TC (ClassDecl Ann) := do
  let g := (key.splitOn "#(").headD key
  let some (cd, declScopes) := (← get).classDecls.get? g | error s!"unknown class '{g}'"
  let env ← get
  modify fun e => { e with scopes := declScopes, scopeIds := [], redeclarable := {},
                           genericTypes := false, curClass := none }
  let r ← classDeclBody { cd with name := key, params := [], stubs := some [] }
  modify fun e => { e with scopes := env.scopes, scopeIds := env.scopeIds,
                           redeclarable := env.redeclarable, genericTypes := env.genericTypes,
                           curClass := env.curClass }
  return r

/-- What the simulator needs to know about a class beyond its annotated
declaration: the key of its base class (a specialization `B#(...)` has
its own key) and the values of its parameters (8.25). -/
structure ClassFacts where
  base   : Option String := none
  consts : List (String × Sim.Val × Ty) := []
  deriving Inhabited

/-- The facts of the classes of `env`, by class key. -/
def classFacts (env : Env) : Std.HashMap String ClassFacts :=
  env.classes.fold (fun m k ci =>
    m.insert k { base := ci.base,
                 consts := ci.members.toList.filterMap fun
                   | (n, .param t (some v)) => some (n, v, t)
                   | _ => none }) {}

/-- The annotated bodies of the specializations of the classes of `env`,
and of the generic classes with type parameters (`specializationBody`),
by class key.  A specialization may request others; a specialization
whose body does not check is left out. -/
def specializationBodies (env : Env) : List (String × ClassDecl Ann) := Id.run do
  let mut env := env
  let mut done : Std.HashSet String := {}
  let mut out : Array (String × ClassDecl Ann) := #[]
  for _ in [0:1000] do
    -- nested classes are checked with their enclosing class
    let nested (k : String) := (k.splitOn ")::").length > 1 || (!k.contains '#' && k.contains ':')
    let generic := env.classDecls.toList.filterMap fun (k, (cd, _)) =>
      if !nested k && !classNoDefault cd && cd.params.any (· matches .typeParam ..) then some k else none
    let specs := env.classes.toList.filterMap fun (k, _) =>
      if k.contains '#' && !nested k then some k else none
    let todo := (generic ++ specs).filter (!done.contains ·)
    if todo.isEmpty then break
    for k in todo do
      done := done.insert k
      match (specializationBody k).run env with
      | .ok (d, env') =>
        env := env'
        out := out.push (k, d)
      | .error _ => pure ()
  -- keys that denote the same specialization (8.25)
  for (a, b) in env.classSame.toList do
    if let some (_, d) := out.find? (·.1 == b) then
      if !out.any (·.1 == a) then out := out.push (a, d)
  return out.toList

/-- The annotated items of a scope (see `itemsF`). -/
def items (is : List (Item Pos)) (deferSubroutines : Bool := false) : TC (List (Item Ann)) :=
  itemsF elabDepthLimit is deferSubroutines

/-- A generate block (see `genBlockNamedF`). -/
def genBlockNamed (name : String) (b : GenBlock Pos) (isArray : Bool := false) :
    TC (GenBlock Ann) :=
  genBlockNamedF elabDepthLimit name b isArray

/-- Check a module, interface or program (see `checkUnitF`). -/
def checkUnit (m : Module Pos) : TC (Module Ann × List PortSig × Scope) :=
  checkUnitF elabDepthLimit m

/-- The limit of the nesting of the specializations of interfaces for
virtual interface types (`intfSpecializeImpl`): the limit of
`Env.specDepth` for them, which every nested specialization increments. -/
def intfSpecLimit : Nat := 8

/-- See `intfSpecialize`: elaborate interface `md` with the parameter
values `vals`, as the specialization of an instance with these values
(see the `inst` item), in a scope of its own outside of the current unit
or package.  The specializer of the nested specializations is
`intfSpecializeImpl fuel`; with `intfSpecializeImpl intfSpecLimit` as the
specializer at the top (`checkSourceEnv`), the fuel is never exhausted
before `env.specDepth` reaches `intfSpecLimit`, where no specialization
is elaborated anyway. -/
def intfSpecializeImpl : Nat → IntfSpecializer
  | 0, _, _, core => return (none, core)
  | fuel + 1, md, vals, core => do
  let env : Env := Env.ofCore core (intfSpecializeImpl fuel)
  let some u0 := env.units.get? md.name | return (none, core)
  if env.specDepth ≥ intfSpecLimit then return (none, core)
  let base := (env.curUnit.map (·.2)).getD 1
  let env1 := { env with scopes := env.scopes.drop (env.scopes.length - base),
                         scopeIds := env.scopeIds.drop (env.scopes.length - base),
                         overrides := vals, specDepth := env.specDepth + 1,
                         curClass := none, curPackage := none, retTy := none, procClock := none,
                         inFork := false, inFunc := false, stmtCtx := {},
                         genericTypes := false }
  let ((_, sigs, sc), env2) ← (checkUnit md).run env1
  let env3 := { env2 with scopes := env.scopes, scopeIds := env.scopeIds,
                          overrides := env.overrides, curUnit := env.curUnit,
                          specDepth := env.specDepth, curClass := env.curClass,
                          curPackage := env.curPackage,
                          retTy := env.retTy, procClock := env.procClock, inFork := env.inFork,
                          inFunc := env.inFunc, stmtCtx := env.stmtCtx,
                          genericTypes := env.genericTypes,
                          where_ := env.where_, pos := env.pos,
                          redeclarable := env.redeclarable, drivers := env.drivers }
  return (some { u0 with ports := sigs, scope := sc }, env3.toCore)

/-- The declarations of package `pk` that other scopes can import or
reference (26.3, 26.6), from the scope `sc` of its body: its own
declarations, and the imported declarations that it exports.  Checks the
package exports (26.6). -/
def exportedScope (pk : String) (sc : Scope) : TC Scope := do
  let env ← get
  let sid := env.scopeIds.headD 0
  -- the names imported into the package, with the package and the
  -- original declaration; a name hidden by a later declaration is not
  -- imported (26.3)
  let imported (n : String) : Option (String × String) :=
    match env.importedAt.get? (sid, n) with
    | some (q, o, _) => some (q, o)
    | none => none
  let originIn (q n : String) : String := (env.exportOrigin.get? s!"{q}::{n}").getD s!"{q}::{n}"
  let mut exported : List String := []
  for (p, q?, x?) in env.pkgExports do
    if let some q := q? then
      if (env.packages.lookup q).isNone then withPos p <| error s!"unknown package '{q}' in a package export (26.6)"
    match q?, x? with
    | none, _ =>
      -- `export *::*`: all imported declarations
      for (n, _) in sc.toList do
        if (imported n).isSome then exported := n :: exported
    | some q, none =>
      -- `export q::*`: the declarations imported from `q` (26.6)
      let qsc := ((env.packages.lookup q).getD {})
      for (n, _) in sc.toList do
        if let some (_, o) := imported n then
          if qsc.contains n && originIn q n == o then exported := n :: exported
    | some q, some x =>
      let qsc := ((env.packages.lookup q).getD {})
      unless qsc.contains x do
        withPos p <| error s!"package '{q}' has no member '{x}' to export (26.6)"
      match imported x with
      | some (_, o) =>
        unless o == originIn q x do
          withPos p <| error s!"'{q}::{x}' is exported, but '{x}' is imported from another declaration (26.6)"
        exported := x :: exported
      | none => withPos p <| error s!"'{q}::{x}' is exported, but '{x}' is not imported into package '{pk}' (26.6)"
  let mut out : Scope := {}
  for (n, s) in sc.toList do
    match imported n with
    | none => out := out.insert n s
    | some (_, o) =>
      if exported.contains n then
        out := out.insert n s
        modify fun e => { e with exportOrigin := e.exportOrigin.insert s!"{pk}::{n}" o }
  return out

def checkPackage (p : Package Pos) : TC (Package Ann) := withPos p.pos <|
  withWhere s!"package '{p.name}'" do
  let (is, sc) ← withScope do
    let ts := (← get).timeScale
    modify fun e => { e with curPackage := some (p.name, e.scopes.length), pkgExports := [],
                             timeScale := Sim.timeScaleOf p.items p.timescale e.cuTime }
    let is ← items p.items (deferSubroutines := true)
    modify fun e => { e with curPackage := none, timeScale := ts }
    return (is, ← exportedScope p.name (← currentScope))
  modify fun e => { e with packages := (p.name, sc) :: e.packages }
  return { pos := p.pos, name := p.name, items := is, lifetime := p.lifetime,
           timescale := p.timescale }

/-- Units instantiated by the items of a unit, also by its bind
directives (23.11). -/
def instantiated (is : List (Item α)) : List String :=
  is.attach.flatMap fun
    | ⟨.inst _ m _ _, _⟩ => [m]
    -- a bind directive is an instantiation statement, too (23.3.1, 23.11)
    | ⟨.bind _ _ _ m _ _, _⟩ => [m]
    | ⟨.genRegion is, _⟩ => instantiated is
    | ⟨.genFor _ _ _ _ _ (.mk _ is), _⟩ => instantiated is
    | ⟨.genIf _ (.mk _ t) e, _⟩ =>
      instantiated t ++ (match e with | some (.mk _ is) => instantiated is | none => [])
    | ⟨.genCase _ cs, _⟩ => cs.attach.flatMap fun | ⟨.mk _ (.mk _ is), _⟩ => instantiated is
    | ⟨.genBlock (.mk _ is), _⟩ => instantiated is
    | _ => []
termination_by is
decreasing_by all_goals item_decr

/-- The units that are instantiated in a source text: by the items of its
units, and by the bind directives of the compilation unit (23.11).  The
other modules and programs are the top-level units (23.3.1). -/
def instantiatedUnits (src : SourceText α) : List String :=
  src.flatMap fun
    | .module m => instantiated m.items
    | .item (.bind _ _ _ m _ _) => [m]
    | _ => []

/-- Order design units so that interfaces come first and instantiated
units precede the units that instantiate them (for port signatures and
hierarchical references); `bound`: the units that bind directives
instantiate in a unit (23.11). -/
def unitOrder (ms : List (Module Pos)) (bound : String → List String := fun _ => []) :
    List (Module Pos) := Id.run do
  -- the first unit of each name, as `find?` would
  let byName : Std.HashMap String (Module Pos) := ms.foldl (fun m u => m.insertIfNew u.name u) {}
  let mut done : Std.HashSet String := {}
  let mut out : Array (Module Pos) := #[]
  let rec visit (fuel : Nat) (m : Module Pos) (done : Std.HashSet String) (out : Array (Module Pos)) :
      Std.HashSet String × Array (Module Pos) :=
    match fuel with
    | 0 => (done, out)
    | fuel + 1 =>
    if done.contains m.name then (done, out) else
    let done := done.insert m.name
    let (done, out) := (instantiated m.items ++ bound m.name).foldl (fun (d, o) n =>
      match byName.get? n with
      | some c => visit fuel c d o
      | none => (d, o)) (done, out)
    (done, out.push m)
  for m in ms.filter (·.kind == .interface) ++ ms.filter (·.kind != .interface) do
    (done, out) := visit 1000 m done out
  return out.toList

/-- Register the design units of a source text. -/
def registerUnits (src : SourceText Pos) (env : Env) : Env :=
  src.foldl (fun env d => match d with
    | .module m =>
      let k := m.params.foldl (fun k d => match d with
        | .param false _ ds => k + ds.length
        | .typeParam false .. => k + 1
        | _ => k) 0
      { env with
        units := env.units.insert m.name
          { kind := m.kind, nparams := if m.params.isEmpty then none else some k,
            modports := if m.kind == .interface then modportsOf m.items else [] }
        unitDecls := env.unitDecls.insert m.name m }
    | _ => env) env

/-- The parameters without a default value of a unit (6.20.2) that
`known` does not override; a unit with such a parameter is not
implicitly instantiated as a top-level unit. -/
def missingParams (m : Module Pos) (known : List (String × ParamVal)) : List (String × Pos) :=
  ((overridable m).flatMap fun
    | .param false _ ds => ds.filterMap fun x =>
      if x.init.isNone then some (x.name, x.ann) else none
    | .typeParam false n none p => [(n, p)]
    | _ => []).filter fun (n, _) => (known.lookup n).isNone

/-- A parameter override of a top-level unit, e.g. from the command
line: the unit (all top-level units if `none`), the parameter, and the
value (a constant expression or a type). -/
structure TopParam where
  unit : Option String
  name : String
  value : Expr Pos

/-- The target instance of the defparam `r` in the scopes `paths` of the
design (23.8): the first component of the name is looked up in the scope
of the defparam and the enclosing scopes of its unit (a downward name),
then in the scopes of the enclosing instances and their units (an upward
name, which may also start with the name of the unit of an enclosing
instance), then among the top-level units.  Per 23.10.4.1 and 23.10.4.2,
a defparam is resolved as early as possible: with the scopes of at most
as many generate blocks as the defparam is in, then with one more, and
so on.

With `instOnly`, the first component is looked up as the name of an
instance only (23.8 a to c), not as the name of a unit: the name of the
unit of an enclosing instance and the name of a top-level unit do not
match, and a generate block of that name gives `none` (for a bind
directive whose target is also the name of a design unit, 23.11). -/
def dpTarget (paths : Std.HashMap String DefparamPath) (maxLevel : Nat) (tops : List String)
    (r : DefparamRec) (instOnly : Bool := false) : Option (List String) := Id.run do
  let n0 := (r.chain.head?.map (·.1)).getD 0
  let some c0 := r.comps.head? | return some (r.origin.take n0)
  if c0 == "$root" then return some r.comps.tail
  for lv in [r.level : maxLevel + 1] do
    let ok (q : List String) : Bool := (paths.get? (dpJoin q)).any (·.level ≤ lv)
    -- with `instOnly`, the scope found is an instance
    let found (q : List String) : Option (List String) :=
      if instOnly && !(paths.get? (dpJoin (q.take (q.length - r.comps.length + 1)))).any (·.unit.isSome)
      then none else some q
    -- downwards from the scope of the defparam or an enclosing scope
    for j in [0 : r.origin.length - n0 + 1] do
      let k := r.origin.length - j
      if ok (r.origin.take k ++ [c0]) then return found (r.origin.take k ++ r.comps)
    -- upwards
    for ((len, u), i) in r.chain.zipIdx do
      if !instOnly && c0 == u then return some (r.origin.take len ++ r.comps.tail)
      let pl := (r.chain[i+1]?.map (·.1)).getD 0
      for j in [0 : len - pl] do
        let k := len - 1 - j
        if k == 0 then
          if !instOnly && tops.contains c0 then return some r.comps
        else if ok (r.origin.take k ++ [c0]) then return found (r.origin.take k ++ r.comps)
  return none

/-- The values of the defparams met in a pass of the elaboration of the
design (`env.dp`), by target instance.  With `strict`, a defparam whose
target is not found, is not a parameter of an instance that a defparam
can set, or is outside of the generate block or array of instances of
the defparam is an error; otherwise it is ignored (but a target that
does not exist yet is kept: it may exist with the values). -/
def resolveDefparams (env : Env) (tops : List String) (order : String → Nat) (strict : Bool) :
    Except String (Std.HashMap String (List (String × ParamVal))) := do
  let paths : Std.HashMap String DefparamPath :=
    env.dp.paths.foldl (fun m q => m.insert (dpJoin q.path) q) {}
  let maxLevel := env.dp.paths.foldl (fun m q => max m q.level) 0
  let unsure := env.dp.unsure.toList.map dpJoin
  let isUnsure (t : List String) : Bool :=
    (List.range (t.length + 1)).any fun k => unsure.contains (dpJoin (t.take k))
  let mut sel : Array (DefparamRec × String) := #[]
  for r in env.dp.found do
    -- bind directives: `resolveBinds`
    if r.bind.isSome then continue
    let fail (msg : String) : Except String Unit :=
      if strict then throw s!"{r.pos}: type error: defparam '{r.text}': {msg}" else pure ()
    let n0 := (r.chain.head?.map (·.1)).getD 0
    match dpTarget paths maxLevel tops r with
    | none =>
      unless isUnsure r.origin do
        fail s!"'{r.comps.headD ""}' is not found (23.8, 23.10.1)"
    | some t =>
      let tx := dpJoin t
      if r.fence > 0 && !(t.length > r.fence && t.take r.fence == r.origin.take r.fence) then
        fail s!"'{tx}' is outside of the generate block or array of instances '{dpJoin (r.origin.take r.fence)}' of the defparam, which cannot change parameters outside of it (23.10.1)"
      else if r.bound > 0 && t.take r.bound != r.origin.take r.bound then
        fail s!"'{tx}' is outside of the instance '{dpJoin (r.origin.take r.bound)}' created by a bind directive: a defparam in or below that instance cannot change parameters outside of it (23.11)"
      else if t == r.origin.take n0 && r.refs.contains r.param then
        fail s!"the value depends on the parameter '{r.param}' that the defparam sets (23.10.1)"
      else match paths.get? tx with
        | some q =>
          match q.unit.bind env.unitDecls.get? with
          | some md =>
            match (Rewrite.allParamNames md).find? (·.1 == r.param) with
            | none =>
              let spec := md.items.any fun
                | .decl (.var true _ _ ds) => ds.any (·.name == r.param)
                | _ => false
              if spec then
                fail s!"'{r.param}' is a specparam of '{md.name}', which a defparam cannot set (6.20.5)"
              else fail s!"'{md.name}' has no parameter '{r.param}' (23.10.1)"
            | some (_, true, _) =>
              fail s!"'{r.param}' is a type parameter of '{md.name}', which a defparam cannot set (6.20.3)"
            | some (_, false, true) =>
              fail s!"'{r.param}' is a local parameter of '{md.name}', which a defparam cannot set (6.20.4)"
            | some _ => sel := sel.push (r, tx)
          | none => fail s!"'{tx}' is a generate block, not an instance (23.10.1)"
        | none =>
          if !strict then sel := sel.push (r, tx)
          else unless isUnsure t do fail s!"there is no instance '{tx}' (23.10.1)"
  -- the last defparam of a parameter in the source text wins (23.10.1):
  -- units in the order of the source text, then by position
  let key (r : DefparamRec) : Nat :=
    (order ((r.chain.head?.map (·.2)).getD "") * 2 ^ 32 + r.pos.line) * 2 ^ 32 + r.pos.col
  let sorted := sel.qsort (fun a b => key a.1 < key b.1)
  let mut out : Std.HashMap String (List (String × ParamVal)) := {}
  let mut last : Std.HashMap String DefparamRec := {}
  for (r, tx) in sorted do
    let k := s!"{tx}.{r.param}"
    if let some q := last.get? k then
      -- one defparam in instances of a unit that set different values
      if strict && q.pos == r.pos && q.value.key != r.value.key then
        throw s!"{r.pos}: type error: defparam '{r.text}': the instances of the defparam set different values ({q.value.key} and {r.value.key}) of '{tx}.{r.param}' (23.10.1)"
    last := last.insert k r
    out := out.insert tx (((out.get? tx).getD []).filter (·.1 != r.param) ++ [(r.param, r.value)])
  return out.fold (fun m k vs => m.insert k (vs.toArray.qsort (fun a b => a.1 < b.1)).toList) {}

/-- The instances that the bind directives met in a pass of the
elaboration of the design (`env.dp.found`) add (23.11): those bound into
all instances of a unit, by unit (with those of `units`, the directives
of the compilation unit), and those bound into single instances, by
instance path.  The target instances are resolved like the targets of
defparams (`dpTarget`, 23.8).  With `strict`, a target instance that is
not found, is not an instance of a module or an interface, or is not an
instance of the target scope of its directive is an error; otherwise the
directive is ignored (but a target that does not exist yet is kept). -/
def resolveBinds (env : Env) (tops : List String) (units : Std.HashMap String (Array BoundInst))
    (strict : Bool) :
    Except String (Std.HashMap String (Array BoundInst) × Std.HashMap String (Array BoundInst)) := do
  let paths : Std.HashMap String DefparamPath :=
    env.dp.paths.foldl (fun m q => m.insert (dpJoin q.path) q) {}
  let maxLevel := env.dp.paths.foldl (fun m q => max m q.level) 0
  let unsure := env.dp.unsure.toList.map dpJoin
  let isUnsure (t : List String) : Bool :=
    (List.range (t.length + 1)).any fun k => unsure.contains (dpJoin (t.take k))
  let mut units := units
  let mut insts : Std.HashMap String (Array BoundInst) := {}
  -- a directive is recorded once for each instance of its unit
  let mut seen : Std.HashSet String := {}
  for r in env.dp.found do
    let some b := r.bind | continue
    let id := s!"{r.pos}@{dpJoin r.origin}>{r.text}"
    if seen.contains id then continue
    seen := seen.insert id
    let fail (msg : String) : Except String Unit :=
      if strict then throw s!"{r.pos}: type error: bind '{r.text}': {msg}" else pure ()
    if b.all && !b.orInst then
      let u := b.scope.getD ""
      units := units.insert u (units.getD u #[] ++ b.insts.toArray)
      continue
    -- `bind name instantiation;` in a design unit, where `name` is the
    -- name of a design unit: if it is also the name of an instance
    -- (23.8), the instances are bound into that instance only (23.11;
    -- instance names take precedence, 23.9); otherwise into all
    -- instances of the unit
    let target := dpTarget paths maxLevel tops r b.orInst
    if b.orInst && target.isNone then
      let u := b.scope.getD ""
      if (env.unitDecls.get? u).any (·.kind == .program) then
        fail s!"the target scope '{u}' is a program, not a module or an interface (23.11)"
      else if b.insts.any (·.module == u) then
        fail s!"'{u}' cannot be bound into itself: the directive would bind into the instances it creates (23.11)"
      else if let some msg := b.insts.findSome? fun i => bindIntfMsg env u i.module then fail msg
      else units := units.insert u (units.getD u #[] ++ b.insts.toArray)
      continue
    -- the target scope of a list of target instances
    let scope := if b.orInst then none else b.scope
    match target with
    | none => fail s!"the target instance is not found (23.8, 23.11)"
    | some t =>
      let tx := dpJoin t
      match paths.get? tx with
      | some q =>
        match q.unit with
        | none => fail s!"'{tx}' is a generate block, not an instance (23.11)"
        | some u =>
          if (env.unitDecls.get? u).any (·.kind == .program) then
            fail s!"'{tx}' is an instance of the program '{u}': the target of a bind directive is a module or an interface (23.11)"
          else if scope.any (· != u) then
            fail s!"'{tx}' is an instance of '{u}', not of the target scope '{scope.getD ""}' (23.11)"
          else if let some msg := b.insts.findSome? fun i => bindIntfMsg env u i.module then
            fail s!"'{tx}' is an instance of an interface: {msg}"
          else insts := insts.insert tx (insts.getD tx #[] ++ b.insts.toArray)
      | none =>
        if !strict then insts := insts.insert tx (insts.getD tx #[] ++ b.insts.toArray)
        else if isUnsure t then
          fail s!"the target instance '{tx}' is in a part of the design that is elaborated with default parameter values (a parameter value or a generate condition cannot be computed), which is not supported (23.11)"
        else fail s!"there is no instance '{tx}' (23.11)"
  return (units, insts)

/-- A canonical form of bind tables, for comparison. -/
def bindSig (t : Std.HashMap String (Array BoundInst) × Std.HashMap String (Array BoundInst)) :
    List String :=
  let sig (pre : String) (m : Std.HashMap String (Array BoundInst)) : List String :=
    m.fold (fun acc k bs => acc ++ bs.toList.map fun b => s!"{pre}{k}<{b.key}") []
  (sig "u:" t.1 ++ sig "i:" t.2).toArray.qsort (· < ·) |>.toList

/-- A canonical form of defparam values, for comparison. -/
def dpSig (m : Std.HashMap String (List (String × ParamVal))) : List String :=
  (m.fold (fun acc k vs => acc ++ vs.map fun (n, v) => s!"{k}.{n}={v.key}") ([] : List String)
    ).toArray.qsort (· < ·) |>.toList

/-- Type check a source text.  Packages and compilation-unit items are
checked first (in order); then the design units, interfaces first and
instantiated units before the units that instantiate them.  `params`
override parameters of the top-level units (23.10).  Returns the
annotated source text and the final environment. -/
def checkSourceEnv (src : SourceText Pos) (params : List TopParam := [])
    (logTypes : Bool := false) (top : Option String := none) :
    Except String (SourceText Ann × Env) := do
  -- modules, interfaces and programs share the definitions name space;
  -- packages have a name space of their own (3.13)
  let mut defs : Std.HashSet String := {}
  for d in src do
    let some (n, p) := (match d with
      | .module m => some (m.name, m.pos)
      | .package p => some ("package " ++ p.name, p.pos)
      | .item _ => none) | continue
    if defs.contains n then throw s!"{p}: type error: duplicate definition of '{(n.dropPrefix "package ").toString}' (3.13)"
    defs := defs.insert n
  let hier := Rewrite.needsHier src
  let src ← Rewrite.source src
  let mut env : Env := { registerUnits src {} with dp := { active := hier },
                                                   intfSpec := intfSpecializeImpl intfSpecLimit,
                                                   typeLog := if logTypes then some [] else none }
  -- the time unit and precision of the compilation unit (3.14.2.3)
  let cuItems := src.filterMap fun | .item i => some i | _ => none
  let cu := Sim.cuTimeOf cuItems
  env := { env with cuTime := cu, timeScale := Sim.timeScaleOf cuItems none cu }
  -- user-defined primitives (29) share the definitions name space
  for d in src do
    if let .item (.udp u) := d then
      if defs.contains u.name then
        throw s!"{u.pos}: type error: duplicate definition of '{u.name}' (3.13)"
      defs := defs.insert u.name
      env := { env with udps := env.udps.insert u.name u }
  -- a preliminary scope of each interface, for virtual interfaces in
  -- classes of the compilation unit and packages (25.9); computed again
  -- below, with the packages
  let pre (m : Module Pos) : TC Scope := withScope do
    for d in m.params do
      try discard (decl d) catch _ => pure ()
    -- the ANSI ports (23.2.2.2); a port without a data type is a logic
    for p in m.ports do
      if p.intf.isSome then continue
      -- declared after the `try` (see `predeclareData`)
      let t? ← try
          let t ← match p.dt with
            | some dt => pure (← elabType dt).2
            | none => pure (Ty.logic true false [])
          let (_, us) ← unpackedDims p.d.udims
          pure (some (withUdims t us))
        catch _ => pure none
      if let some t := t? then
        if !(← currentScope).contains p.d.name then
          declare p.d.name (.var t (p.nt.isSome || !p.isVar))
          allowRedeclaration p.d.name
    predeclareNames m.items
    predeclareSubroutines m.items
    predeclareData m.items
    currentScope
  let mut early : List String := []
  for d in src do
    if let .module m := d then
      if m.kind == .interface then
        if let .ok (sc, _) := (pre m).run env then
          env := { env with units := env.units.modify m.name fun u => { u with scope := some sc } }
          early := m.name :: early
  let ((), env') ← (withWhere "compilation unit" (checkSubroutineNames cuItems)).run env
  env := env'
  let mut done : Array (Option (Description Ann)) := #[]
  for d in src do
    match d with
    | .package p =>
      let (pa, env') ← (checkPackage p).run env
      env := env'; done := done.push (some (.package pa))
    | .item i =>
      let (ia, env') ← (withWhere "compilation unit" (item i)).run env
      env := env'; done := done.push (some (.item ia))
    | .module _ => done := done.push none
  let cuItems := src.filterMap fun | .item i => some i | _ => none
  let ((), env') ← (withWhere "compilation unit" (checkForwardTypes cuItems)).run env
  env := env'
  let ms := src.filterMap fun | .module m => some m | _ => none
  -- parameter overrides of the top-level units (23.3.1, 23.10)
  let used : Std.HashSet String := Std.HashSet.ofList (instantiatedUnits src)
  -- with a selected top-level unit (`--top`), the errors of the other
  -- units that are not instantiated are not reported: they are not part of
  -- the design (23.3.1)
  let tops := ms.filter fun m => m.kind != .interface &&
    (!used.contains m.name || top == some m.name)
  for tp in params do
    if let some u := tp.unit then
      unless tops.any (·.name == u) do
        throw s!"{tp.value.ann}: error: '{u}' is not a top-level module (parameter override {u}.{tp.name})"
    let applies := tops.filter fun m =>
      tp.unit.all (· == m.name) &&
      (overridable m).any fun
        | .param _ _ ds => ds.any (·.name == tp.name)
        | .typeParam _ n _ _ => n == tp.name
        | _ => false
    if applies.isEmpty then
      throw s!"{tp.value.ann}: error: no top-level module has a parameter '{tp.name}'"
  for m in tops do
    let conns := params.filter (fun tp => tp.unit.all (· == m.name)) |>.filterMap fun tp =>
      if (overridable m).any (fun
          | .param _ _ ds => ds.any (·.name == tp.name)
          | .typeParam _ n _ _ => n == tp.name
          | _ => false)
      then some (ParamConn.named tp.name (some tp.value)) else none
    if conns.isEmpty then continue
    let (vals, _) ← (withWhere s!"parameter override of '{m.name}'"
      (paramVals (overridable m) conns)).run env
    env := { env with topParams := env.topParams.insert m.name vals }
  -- a preliminary scope of each unit (its parameters, subroutines, nets
  -- and variables), for hierarchical references between units that refer
  -- to each other (23.6, 23.8); replaced when the unit is checked
  for m in ms do
    match (pre m).run env with
    | .ok (sc, _) =>
      env := { env with units := env.units.modify m.name fun u =>
        if u.scope.isNone || early.contains m.name then { u with scope := some sc } else u }
    | .error _ => pure ()
  -- the default mode: each unit with its default parameter values (the
  -- top-level units with those of `params`), for the annotated tree and
  -- for the scopes of hierarchical references between units
  let mut results : Std.HashMap String (Module Ann) := {}
  let mut deferredUnits : List String := []
  let mut failed : List (Module Pos × String) := []
  -- (a unit is checked after the units that the bind directives of the
  -- compilation unit instantiate in it, 23.11)
  let cuBound := env.dp.bindUnits
  for m in unitOrder ms (fun u => (cuBound.getD u #[]).toList.map (·.module)) do
    match (checkUnit m).run { env with overrides := (env.topParams.get? m.name).getD [], deferred := 0 } with
    | .ok ((ma, sigs, sc), env') =>
      env := { env' with units := env'.units.modify m.name fun u => { u with ports := sigs, scope := sc } }
      results := results.insert m.name ma
      if env'.deferred > 0 then deferredUnits := m.name :: deferredUnits
    | .error e => failed := failed ++ [(m, e)]
  -- further attempts, for upward hierarchical references (23.8), until
  -- no more units can be checked
  let mut pending := failed
  let mut progress := true
  -- each pass with progress checks one more unit
  for _ in [0:failed.length + 1] do
    unless progress && !pending.isEmpty do break
    progress := false
    let mut next := []
    for (m, _) in pending do
      match (checkUnit m).run { env with overrides := (env.topParams.get? m.name).getD [], deferred := 0 } with
      | .ok ((ma, sigs, sc), env') =>
        env := { env' with units := env'.units.modify m.name fun u => { u with ports := sigs, scope := sc } }
        results := results.insert m.name ma
        if env'.deferred > 0 then deferredUnits := m.name :: deferredUnits
        progress := true
      | .error e => next := next ++ [(m, e)]
    pending := next
  -- the elaboration of the design (23.3.1, 27.3, 27.5): each top-level
  -- unit with its parameter values, and each instance, recursively, with
  -- the values of the instance; only the selected generate blocks are
  -- elaborated
  env := { env with select := true, elaborated := [], elaboratedKeys := {}, deferred := 0 }
  -- a unit with a parameter without a default is not implicitly
  -- instantiated (6.20.2), unless -P gives the values
  let missing (m : Module Pos) := missingParams m ((env.topParams.get? m.name).getD [])
  let elabTops := tops.filter (missing · |>.isEmpty)
  if elabTops.isEmpty then
    if let some m := tops.head? then
      if let some (n, p) := (missing m).head? then
        throw s!"{p}: type error in {m.kind.name} '{m.name}': no top-level module: '{m.name}' is not instantiated, and it is not implicitly instantiated because its parameter '{n}' has no default value; give the value with -P (6.20.2, 23.3.1)"
  -- one elaboration of the design, with the values `dv` of the defparams
  -- with hierarchical targets (23.10.1); with `probe`, only to collect
  -- the defparams
  let runTops (env : Env) (probe : Bool) (dv : Std.HashMap String (List (String × ParamVal)))
      (bt : Std.HashMap String (Array BoundInst) × Std.HashMap String (Array BoundInst)) :
      Env × List (Module Pos × String) := Id.run do
    let mut env := { env with dp := { env.dp with probe, vals := dv, bindUnits := bt.1, bindInsts := bt.2 } }
    let mut topFailed : List (Module Pos × String) := []
    let mut topRuns : List (Module Pos) := unitOrder elabTops
    let mut progress := true
    -- each pass with progress elaborates one more top-level unit
    for _ in [0:topRuns.length + 1] do
      unless progress && !topRuns.isEmpty do break
      progress := false
      topFailed := []
      for m in topRuns do
        let ovs := (env.topParams.get? m.name).getD []
        let env0 := { env with overrides := if env.dp.active then dpMerge m ovs ((dv.get? m.name).getD []) else ovs,
                               where_ := [], specDepth := 0 }
        let env0 := if env.dp.active then
            { env0 with dp := { env0.dp with inst := [m.name], chain := [(1, m.name)], fence := 0, level := 0,
                                             bound := 0, atInst := true, underBind := false,
                                             paths := env0.dp.paths.push { path := [m.name], unit := some m.name, level := 0 } } }
          else env0
        match (checkUnit m).run env0 with
        | .ok ((ma, sigs, sc), env') =>
          env := { env' with units := env'.units.modify m.name fun u => { u with ports := sigs, scope := sc },
                             elaborated := (m.name, ma) :: env'.elaborated,
                             elaboratedKeys := env'.elaboratedKeys.insert m.name }
          progress := true
        | .error e => topFailed := topFailed ++ [(m, e)]
      topRuns := topFailed.map (·.1)
    return (env, topFailed)
  let topNames := tops.map (·.name)
  let order (u : String) : Nat := (ms.findIdx? (·.name == u)).getD 0
  let mut topFailed : List (Module Pos × String) := []
  if !env.dp.active then
    (env, topFailed) := runTops env false {} (cuBound, {})
  else
    -- defparams with hierarchical targets (23.10.1, 23.10.4.1): the design
    -- is elaborated with the values of the defparams of the previous pass
    -- until they do not change (a pass that fails only collects the
    -- defparams, ignoring errors); likewise with the instances that the
    -- bind directives of the previous pass add (23.11)
    let base := env
    let mut dv : Std.HashMap String (List (String × ParamVal)) := {}
    let mut bt : Std.HashMap String (Array BoundInst) × Std.HashMap String (Array BoundInst) :=
      (cuBound, {})
    let mut probe := true
    let mut converged := false
    let mut finished := false
    let mut iter := 0
    let mut firstPos : Pos := {}
    -- the 17th pass reports that the values do not converge
    for _ in [0:17] do
      if finished then break
      if iter ≥ 16 then
        if env.dp.found.any (·.bind.isSome) then
          throw s!"{firstPos}: type error: the elaboration of the design does not converge: the instances that the bind directives add, or the values of the defparams, change the bind directives, the defparams or their targets (23.10.4.1, 23.11)"
        throw s!"{firstPos}: type error: the values of the defparams do not converge: a defparam changes a parameter that its own value or target depends on (23.10.4.1)"
      iter := iter + 1
      let (e1, failed1) := runTops base probe dv bt
      env := e1
      let dv1 ← resolveDefparams e1 topNames order false
      let bt1 ← resolveBinds e1 topNames cuBound false
      let same := dpSig dv1 == dpSig dv && bindSig bt1 == bindSig bt
      if let some r := e1.dp.found[0]? then firstPos := r.pos
      if !probe then
        if failed1.isEmpty then
          if same then
            topFailed := []; finished := true
          else
            dv := dv1; bt := bt1; converged := false
        else if converged then
          -- the values are a fixed point of the collecting passes
          topFailed := failed1; finished := true
        else
          -- the defparams of a pass that fails may be incomplete
          probe := true
      else
        converged := same
        if !same then
          dv := dv1
          bt := bt1
        probe := false
    if topFailed.isEmpty then
      discard <| resolveDefparams env topNames order true
      discard <| resolveBinds env topNames cuBound true
      if let some p := env.dp.bindLost[0]? then
        throw s!"{p}: type error: a bind directive in a part of the design that is elaborated with default parameter values (a parameter value or a generate condition cannot be computed) is not supported (23.11)"
  if let some (_, e) := (topFailed.filter fun (m, _) => top.all (· == m.name)).head? then throw e
  -- a unit that is instantiated only in generate blocks that are not
  -- selected is not part of the design and is not elaborated (27.5), and
  -- a unit with a parameter without a default is not implicitly
  -- instantiated (6.20.2); the errors of the other units that are not
  -- elaborated (interfaces that are not instantiated, units instantiated
  -- with `fallback`) are those of the default mode
  let reached : Std.HashSet String := Std.HashSet.ofList (env.elaborated.map (unitBase ·.1))
  -- and those of the units they instantiate
  let mut unsure := env.unsure
  let mut todo := unsure.toList
  -- each pass but the first adds the units instantiated by a unit not
  -- seen before
  for _ in [0:env.unitDecls.size + 2] do
    if todo.isEmpty then break
    let mut next := []
    for n in todo do
      if let some md := env.unitDecls.get? n then
        for c in instantiated md.items do
          unless unsure.contains c do
            unsure := unsure.insert c
            next := c :: next
    todo := next
  for (m, e) in pending do
    if reached.contains m.name || !(missingParams m []).isEmpty then continue
    if (!used.contains m.name && top.all (· == m.name)) || unsure.contains m.name then throw e
  env := { env with select := false, overrides := [] }
  -- the first elaborated specialization of each unit
  let firstSpec : Std.HashMap String (Module Ann) :=
    -- (the list is latest first: an older one replaces a later one)
    env.elaborated.foldl (fun m (k, ma) => m.insert (unitBase k) ma) {}
  let deferredSet : Std.HashSet String := Std.HashSet.ofList deferredUnits
  -- a unit with more bound instances (23.11) in an elaborated
  -- specialization than in the default mode (the directives that are
  -- resolved in the elaboration of the design): the first elaborated
  -- specialization with the most bound instances
  let boundPos : Std.HashSet String :=
    let add (s : Std.HashSet String) (m : Std.HashMap String (Array BoundInst)) :=
      m.fold (fun s _ bs => bs.foldl (fun s b => s.insert (toString b.pos)) s) s
    add (add {} env.dp.bindUnits) env.dp.bindInsts
  let nBound (ma : Module Ann) : Nat :=
    if boundPos.isEmpty then 0 else
    (ma.items.filter fun | .inst p .. => boundPos.contains (toString p) | _ => false).length
  let boundSpec : Std.HashMap String (Nat × Module Ann) :=
    if boundPos.isEmpty then {} else
    env.elaborated.foldl (fun m (k, ma) =>
      let n := nBound ma
      if n > 0 && (m.get? (unitBase k)).all (·.1 ≤ n) then m.insert (unitBase k) (n, ma) else m) {}
  let mut out : Array (Description Ann) := #[]
  for (d, a) in src.zip done.toList do
    match d, a with
    | _, some a => out := out.push a
    | .module m, none =>
      -- the annotated unit of the default mode, or else (an error or a
      -- deferred generate block there) the first elaborated one
      let spec := firstSpec.get? m.name
      if let some (n, ea) := boundSpec.get? m.name then
        if n > ((results.get? m.name).map nBound).getD 0 then
          out := out.push (.module ea)
          continue
      match results.get? m.name, spec with
      | some ma, none => out := out.push (.module ma)
      | some ma, some ea =>
        out := out.push (.module (if deferredSet.contains m.name then ea else ma))
      | none, some ea => out := out.push (.module ea)
      | none, none => pure ()
    | _, none => pure ()
  return (out.toList, env)

def checkSource (src : SourceText Pos) : Except String (SourceText Ann) :=
  (·.1) <$> checkSourceEnv src

end SV
