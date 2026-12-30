/-
  Elaboration of sequences and properties (16.6–16.15).

  * Instances of named sequences and properties are expanded by the
    rewriting algorithm of F.4.1: the actual arguments are substituted for
    the formal arguments in the body of the declaration.
  * Boolean operands are typed as self-determined expressions and must be
    integral (16.6).
  * Each node is classified as a sequence or a property; operators that
    require sequence operands (`##`, repetition, `intersect`, `within`,
    `throughout`, `first_match`, the antecedent of `|->`/`|=>`, and the
    operands of `#-#`/`#=#`) reject property operands (16.9, 16.12).
  * Delay and repetition ranges are constant expressions with
    `0 ≤ lo ≤ hi` (16.7, 16.9.2).
-/
import elaboration.Expr

namespace SV

open TC

/-! ## Substitution of actual arguments (F.4.1) -/

def substTiming (σ : String → Option (Expr Pos)) : Timing Pos → Timing Pos
  | .delay e => .delay (substExpr σ e)
  | .star => .star
  | .event evs => .event (evs.map fun ev =>
      { ev with e := substExpr σ ev.e, iff := ev.iff.map (substExpr σ) })
  | .repeat_ n ev => .repeat_ (substExpr σ n) (substTiming σ ev)

def substRange (σ : String → Option (Expr Pos)) (r : SRange Pos) : SRange Pos :=
  { lo := substExpr σ r.lo, hi := r.hi.map (·.map (substExpr σ)) }

/-- The part of a substitution that applies within expressions. -/
def substBool (σ : String → Option (Sva Pos)) (n : String) : Option (Expr Pos) :=
  match σ n with
  | some (.bool e) => some e
  | _ => none

/-- Substitute actual arguments (sequences, properties, or expressions)
for formal arguments. -/
def substSva (σ : String → Option (Sva Pos)) : Sva Pos → Sva Pos :=
  let σe := substBool σ
  let rec go : Sva Pos → Sva Pos
    | s@(.bool (.ident _ none n)) => (σ n).getD s
    | .bool e => .bool (substExpr σe e)
    | .inst p n as => .inst p n (as.map go)
    | .delay l r s =>
      .delay (match l with | some l => some (go l) | none => none) (substRange σe r) (go s)
    | .rep k s r => .rep k (go s) (substRange σe r)
    | .and_ l r => .and_ (go l) (go r)
    | .or_ l r => .or_ (go l) (go r)
    | .intersect l r => .intersect (go l) (go r)
    | .within l r => .within (go l) (go r)
    | .throughout c s => .throughout (go c) (go s)
    | .firstMatch s => .firstMatch (go s)
    | .clocked ev s => .clocked (substTiming σe ev) (go s)
    | .strong s => .strong (go s)
    | .weak s => .weak (go s)
    | .not_ p => .not_ (go p)
    | .implication o l r => .implication o (go l) (go r)
    | .followedBy o l r => .followedBy o (go l) (go r)
    | .implies l r => .implies (go l) (go r)
    | .iff l r => .iff (go l) (go r)
    | .ifElse c t e =>
      .ifElse (substExpr σe c) (go t) (match e with | some e => some (go e) | none => none)
    | .nexttime s n p => .nexttime s (n.map (substExpr σe)) (go p)
    | .always s r p => .always s (r.map (substRange σe)) (go p)
    | .eventually s r p => .eventually s (r.map (substRange σe)) (go p)
    | .until s o l r => .until s o (go l) (go r)
    | .abort a sy c p => .abort a sy (substExpr σe c) (go p)
    | .matchItems s is => .matchItems (go s) (is.map (substExpr σe))
    | .locals ds s => .locals (ds.map fun
        | .var c lt dt xs => .var c lt dt (xs.map fun x => { x with init := x.init.map (substExpr σe) })
        | d => d) (go s)
    termination_by s => sizeOf s
    decreasing_by all_goals sv_decreasing
  go

/-! ## Classification -/

/-- Is this (elaborated) node a sequence, rather than a property
(16.12)? -/
def Sva.isSeq : Sva α → Bool
  | .bool _ | .delay .. | .rep .. | .intersect .. | .within .. | .throughout ..
  | .firstMatch _ | .matchItems .. => true
  | .and_ l r | .or_ l r => l.isSeq && r.isSeq
  | .clocked _ s | .locals _ s => s.isSeq
  | _ => false

/-! ## Elaboration -/

/-- The termination proofs of `svaElabD` and `lvFlow`: the measure is the
remaining depth of instance expansion, then the size. -/
macro "sva_decreasing" : tactic =>
  `(tactic| first
    | decreasing_tactic
    | decreasing_with first | omega | (simp_all; omega) | (simp; omega))

def svaTiming (t : Timing Pos) : TC (Timing Ann) := do
  match t with
  | .delay e => return .delay (← annSelf e)
  | .star => return .star
  | .repeat_ n ev =>
    -- `repeat (n) @ev`: the count is integral (9.4.5)
    let na ← annSelf n
    unless na.ann.self.isIntegral do
      withPos n.ann (error s!"repeat count has non-integral type {describe na.ann.self}")
    return .repeat_ na (← svaTiming ev)
  | .event evs =>
    return .event (← evs.mapM fun ev => do
      let e ← annSelf ev.e
      -- an edge of a real value is not defined (Table 9-2, 6.12)
      if ev.edge.isSome && e.ann.self.isReal then
        withPos ev.e.ann (error s!"edge event control on an expression of type {describe e.ann.self} (9.4.2)")
      let iff ← match ev.iff with
        | some x => pure (some (← annSelf x))
        | none => pure none
      pure { edge := ev.edge, e, iff })

/-- A delay, repetition or cycle range (16.7, 16.9.2, 16.12.11): constant
bounds with `0 ≤ lo ≤ hi`; `what` is what they give, for the errors. -/
def svaRange (what : String) (r : SRange Pos) : TC (SRange Ann) := do
  let lo ← annSelf r.lo
  let lv ← evalConst r.lo
  if lv < 0 then withPos r.lo.ann (error s!"{what} must not be negative")
  let hi ← match r.hi with
    | none => pure none
    | some none => pure (some none)
    | some (some h) =>
      let ha ← annSelf h
      let hv ← evalConst h
      if hv < lv then withPos h.ann (error "the upper bound of a range is below its lower bound")
      pure (some (some ha))
  return { lo, hi }

/-- A Boolean operand (16.6): integral. -/
def svaBool (e : Expr Pos) : TC (Expr Ann) := do
  let ea ← annSelf e
  unless ea.ann.self.isIntegral do
    withPos e.ann (error s!"a Boolean expression in a sequence or property must be integral (16.6), not {describe ea.ann.self}")
  return ea

/-- Fill the formal arguments of a sequence or property instance, applying
omitted and empty actuals' defaults (16.8). -/
def svaActuals (p : Pos) (d : SvaDecl Pos) (as : List (Sva Pos)) :
    TC (List (Sva Pos)) := withPos p do
  if as.length > d.ports.length then
    error s!"too many arguments to '{d.name}'"
  let mut out : List (Sva Pos) := []
  let mut i := 0
  for port in d.ports do
    let a? : Option (Sva Pos) := match as[i]? with
      | some (Sva.bool (Expr.empty _)) => none
      | a => a
    let a ← match a?, port.dflt with
      | some a, _ => pure a
      | none, some x => pure x
      | none, none => error s!"missing argument '{port.name}' of '{d.name}' (16.8)"
    out := out ++ [a]
    i := i + 1
  return out

/-- Expand an instance of a named sequence or property: bind the formals
to the actuals or their defaults (16.8).

The local variables of the body and the `local input` formals get names
that are unique in the nest of instances (`x depth`; a space does
not occur in identifiers, unlike `#`, which can occur in an escaped
identifier, 5.6.1), so that they do not capture the names in the actual
arguments, or those in the bodies of the instances in this body. -/
def svaExpand (depth : Nat) (p : Pos) (d : SvaDecl Pos) (as : List (Sva Pos)) : TC (Sva Pos) := withPos p do
  let actuals ← svaActuals p d as
  let fresh (n : String) : String := s!"{n} {depth}"
  let renamed (n : String) : String × Sva Pos := (n, .bool (.ident p none (fresh n)))
  let mut binds : List (String × Sva Pos) := []
  -- `local input` formals of a data type: local variables initialized
  -- with the actual argument when the instance starts (16.8.2, 16.10)
  let mut formals : List (Decl Pos) := []
  let mut i : Nat := 0
  for port in d.ports do
    let a := actuals[i]!
    match port.kind, a with
    | SvaPortKind.data dt, Sva.bool e =>
      if port.localIn then
        formals := formals ++ [.var false none dt [{ name := fresh port.name, udims := [], init := some e, ann := p }]]
        binds := binds ++ [renamed port.name]
      else binds := binds ++ [(port.name, a)]
    | _, _ => binds := binds ++ [(port.name, a)]
    i := i + 1
  let body ← match d.body with
    | .locals ds x => do
      let mut ds' : List (Decl Pos) := []
      for dd in ds do
        match dd with
        | .var c lt dt xs =>
          let mut xs' : List (Declarator Pos) := []
          for v in xs do
            -- the initial value may refer to the variables declared before
            let σ := binds
            xs' := xs' ++ [{ v with name := fresh v.name,
                                    init := v.init.map (substExpr (substBool (σ.lookup ·))) }]
            binds := renamed v.name :: binds
          ds' := ds' ++ [.var c lt dt xs']
        | dd => ds' := ds' ++ [dd]
      let σ := binds
      pure (.locals ds' (substSva (σ.lookup ·) x))
    | b =>
      let σ := binds
      pure (substSva (σ.lookup ·) b)
  return if formals.isEmpty then body else .locals formals body

/-- A named sequence or property instance `e`, if any, with its actual
arguments, which are smaller than `.bool e` (for the termination of
`lvFlow`). -/
def svaInstanceS? (e : Expr Pos) :
    TC (Option (Pos × SvaDecl Pos × List {a : Sva Pos // sizeOf a < sizeOf (Sva.bool e)})) := do
  match he : e with
  | .call p none n as =>
    match ← lookup none n with
    | some (.svaDecl d) =>
      return some (p, d, (sized as).map fun ⟨x, h⟩ => ⟨.bool x, by subst he; simp at h ⊢; omega⟩)
    | _ => return none
  | .ident p none n =>
    match ← lookup none n with
    | some (.svaDecl d) => return some (p, d, [])
    | _ => return none
  | _ => return none

/-- A named sequence or property instance `e`, if any. -/
def svaInstance? (e : Expr Pos) : TC (Option (Pos × SvaDecl Pos × List (Sva Pos))) := do
  return (← svaInstanceS? e).map fun (p, d, as) => (p, d, as.map (·.1))

/-- The identifier of `d`, a sequence or property of an enclosing scope, as
the Verilog front end of EBMC gives it in its messages. -/
def svaIdentifier (d : SvaDecl Pos) : TC String := do
  let e ← get
  -- the number of scopes from the outermost one to that of `d`
  let level := e.scopes.length - (e.scopes.findIdx fun sc =>
    match sc.get? d.name with
    | some (.svaDecl d') => d'.pos == d.pos
    | _ => false)
  let unitLevel := (e.curUnit.map (·.2)).getD 0 + 1
  if level < unitLevel then return s!"Verilog::$unit::{d.name}"
  -- the generate blocks around the use of `d` that are not around `d`
  let path ← designPath
  let inner := (e.path.length - 1) - (level - unitLevel)
  return s!"Verilog::$root.{".".intercalate (path.take (path.length - inner) ++ [d.name])}"

/-- A local variable declaration of a sequence or property
(`assertion_variable_declaration`, 16.10): the variables are declared in
the current scope, each after its initializer, which may refer to the
local variables declared before it. -/
def svaLocalDecl (d : Decl Pos) : TC (Decl Ann) := do
  match d with
  | .var c lt dt xs => withPos ((xs.head?.map (·.ann)).getD {}) do
    if c || lt.isSome then
      error "a local variable of a sequence or property cannot be const, static or automatic (16.10)"
    let (dta, t) ← elabType dt
    if t matches .event | .chandle | .void | .cls _ | .intf .. then
      error s!"a local variable of a sequence or property cannot have type {describe t} (16.10, 16.6)"
    let xsa ← xs.mapM fun x => withPos x.ann do
      let (uda, us) ← unpackedDims x.udims
      let t := us.foldr (fun d t => Ty.unpacked t d) t
      let init ← x.init.mapM (annAssign t)
      declare x.name (.var t false)
      modify fun e => { e with svaLocals := x.name :: e.svaLocals }
      pure { name := x.name, udims := uda, init, ann := Ann.same t : Declarator Ann }
    return .var c lt dta xsa
  | _ => error "only local variable declarations are allowed in a sequence or property (16.10)"

/-- A sequence match item (16.10, 16.11): an assignment, increment or
decrement of a local variable, or a call of a task, a void function or a
system task. -/
def svaMatchItem (e : Expr Pos) : TC (Expr Ann) := withPos e.ann do
  match e with
  | .assign _ _ l _ | .incDec _ _ l =>
    let locals := (← get).svaLocals
    for (s, n) in lvRoots l do
      unless s.isNone && locals.contains n do
        error s!"'{n}' is not a local variable: a sequence match item may only assign local variables (16.10)"
    annSelf e
  | .call _ s n as =>
    match ← lookupSubr s n with
    | some (.subr isTask ret fs nreq nms) =>
      unless isTask || ret == .void do
        error s!"function '{n}' returns a value: a sequence match item may only call tasks, void functions and system tasks (16.11)"
      let ats ← callArgs s!"'{n}'" fs nreq true as nms
      return propagateSelf (← formals) (.call ret s n ats)
    | _ => error s!"undeclared subroutine '{n}'"
  | .sysCall _ n _ =>
    unless isSysTask n do
      error s!"system function '{n}' as a sequence match item: only system tasks may be called (16.11)"
    annSelf e
  | .methodCall .. => annSelf e
  | _ => error "invalid sequence match item (16.10, 16.11)"

def svaElabD (depth : Nat) (s : Sva Pos) : TC (Sva Ann) := do
  if depth > 64 then error "recursive sequence or property instances (16.8)"
  let rec seqOp (what : String) (x : Sva Ann) : TC (Sva Ann) := do
    unless x.isSeq do error s!"the operand of {what} must be a sequence"
    return x
  match s with
  | .bool e =>
    match ← svaInstance? e with
    | some (p, d, as) => expandInst p d as
    | none => return .bool (← svaBool e)
  | .inst p n as =>
    match ← lookup none n with
    | some (.svaDecl d) => expandInst p d as
    | _ => withPos p (error s!"'{n}' is not a sequence or property")
  | .delay l r rhs =>
    let la ← match l with
      | some x => some <$> do seqOp "##" (← svaElabD depth x)
      | none => pure none
    return .delay la (← svaRange "delay" r) (← seqOp "##" (← svaElabD depth rhs))
  | .rep k x r => return .rep k (← seqOp "a repetition" (← svaElabD depth x)) (← svaRange "number of repetitions" r)
  | .and_ l r => return .and_ (← svaElabD depth l) (← svaElabD depth r)
  | .or_ l r => return .or_ (← svaElabD depth l) (← svaElabD depth r)
  | .intersect l r =>
    return .intersect (← seqOp "intersect" (← svaElabD depth l)) (← seqOp "intersect" (← svaElabD depth r))
  | .within l r => return .within (← seqOp "within" (← svaElabD depth l)) (← seqOp "within" (← svaElabD depth r))
  | .throughout c x =>
    let ca ← svaElabD depth c
    unless ca matches .bool _ do error "the left operand of throughout must be a Boolean expression (16.9.9)"
    return .throughout ca (← seqOp "throughout" (← svaElabD depth x))
  | .firstMatch x => return .firstMatch (← seqOp "first_match" (← svaElabD depth x))
  | .clocked ev x => return .clocked (← svaTiming ev) (← svaElabD depth x)
  | .strong x => return .strong (← seqOp "strong" (← svaElabD depth x))
  | .weak x => return .weak (← seqOp "weak" (← svaElabD depth x))
  | .not_ p => return .not_ (← svaElabD depth p)
  | .implication o l r =>
    return .implication o (← seqOp (if o then "|->" else "|=>") (← svaElabD depth l)) (← svaElabD depth r)
  | .followedBy o l r =>
    return .followedBy o (← seqOp (if o then "#-#" else "#=#") (← svaElabD depth l)) (← svaElabD depth r)
  | .implies l r => return .implies (← svaElabD depth l) (← svaElabD depth r)
  | .iff l r => return .iff (← svaElabD depth l) (← svaElabD depth r)
  | .ifElse c t e => return .ifElse (← svaBool c) (← svaElabD depth t) (← match e with
    | some e => some <$> svaElabD depth e
    | none => pure none)
  | .nexttime st n p =>
    let na ← n.mapM fun x => do
      let v ← evalConst x
      if v < 0 then withPos x.ann (error "number of clock ticks must not be negative")
      annSelf x
    return .nexttime st na (← svaElabD depth p)
  | .always st r p => return .always st (← r.mapM (svaRange "number of clock ticks")) (← svaElabD depth p)
  | .eventually st r p => return .eventually st (← r.mapM (svaRange "number of clock ticks")) (← svaElabD depth p)
  | .until st o l r => return .until st o (← svaElabD depth l) (← svaElabD depth r)
  | .abort a sy c p => return .abort a sy (← svaBool c) (← svaElabD depth p)
  | .matchItems x is =>
    let xa ← seqOp "a list of sequence match items" (← svaElabD depth x)
    return .matchItems xa (← is.mapM svaMatchItem)
  | .locals ds x => withScope do
    let saved := (← get).svaLocals
    let dsa ← ds.mapM svaLocalDecl
    let xa ← svaElabD depth x
    modify fun e => { e with svaLocals := saved }
    return .locals dsa xa
termination_by (65 - depth, sizeOf s)
decreasing_by all_goals sva_decreasing
where
  expandInst (p : Pos) (d : SvaDecl Pos) (as : List (Sva Pos)) : TC (Sva Ann) := do
    if d.disableIff.isSome then
      withPos p (error s!"property '{d.name}' with 'disable iff' used as an operand (16.12.1)")
    let body ← svaExpand depth p d as
    if h : depth + 1 > 64 then
      -- the error is for the declaration: without the 64 enclosing instances
      modify fun e => { e with where_ := e.where_.drop depth }
      let id ← svaIdentifier d
      withPos p (error s!"recursive property/sequence `{id}' is not supported")
    else withWhere s!"instance of '{d.name}'" (svaElabD (depth + 1) body)
  termination_by (65 - depth, 0)
  decreasing_by all_goals sva_decreasing

/-- Elaborate a sequence or property expression. -/
def svaElab (s : Sva Pos) : TC (Sva Ann) := svaElabD 0 s

/-- Elaborate the property of a concurrent assertion: a top-level instance
of a named property may carry a `disable iff` (16.12.1).  Returns the
disable condition of the instance, if any, and the property. -/
def svaTop (s : Sva Pos) : TC (Option (Expr Pos) × Sva Ann) := do
  let inst? ← match s with
    | .bool e => svaInstance? e
    | .inst p n as =>
      match ← lookup none n with
      | some (.svaDecl d) => pure (some (p, d, as))
      | _ => pure none
    | _ => pure none
  match inst? with
  | some (p, d, as) =>
    if d.disableIff.isSome then
      let actuals ← svaActuals p d as
      let body ← svaExpand 0 p d as
      -- the disable condition may refer to formals too; use the same
      -- defaulted actuals as the property body
      let dis := d.disableIff.map fun x =>
        substExpr (fun n => match (d.ports.map (·.name)).zip actuals |>.lookup n with
          | some (.bool e) => some e
          | _ => none) x
      return (dis, ← withWhere s!"instance of '{d.name}'" (svaElabD 1 body))
    return (none, ← svaElab s)
  | none => return (none, ← svaElab s)


/-! ## Local variable flow (16.10, F.5.4) -/

/-- The sets of F.5.4 of a sequence: the local variables that flow out
of it, that it assigns (`sample`), and that it blocks. -/
structure LvSets where
  flow   : List String
  sample : List String
  block  : List String

private def lvUnion (a b : List String) : List String := a ++ b.filter (!a.contains ·)
private def lvInter (a b : List String) : List String := a.filter b.contains
private def lvDiff (a b : List String) : List String := a.filter (!b.contains ·)

/-- References in `e` to the local variables `locals` must be to
assigned ones (`x`). -/
def lvRefs (check : Bool) (locals x : List String) (e : Expr Pos) : TC Unit := do
  unless check do return
  for (p, s, n) in e.idents do
    if s.isNone && locals.contains n && !x.contains n then
      withPos p (error s!"local variable '{n}' is referenced where it is unassigned (16.10, F.5.4)")

/-- The value of a constant bound, if it can be computed. -/
private def lvConst? (e : Expr Pos) : TC (Option Int) :=
  tryCatch (some <$> evalConst e) fun _ => pure none

/-- Whether a sequence admits an empty match (16.12.22), as far as it
can be decided without expanding instances. -/
def svaNullable : Sva Pos → TC Bool
  | .rep .consecutive x r => do
    if (← lvConst? r.lo) == some 0 then return true
    svaNullable x
  | .rep _ _ r => do return (← lvConst? r.lo) == some 0
  | .delay (some l) _ x => do return (← svaNullable l) && (← svaNullable x)
  | .and_ l r | .intersect l r => do return (← svaNullable l) && (← svaNullable r)
  | .or_ l r => do return (← svaNullable l) || (← svaNullable r)
  | .within _ r => svaNullable r
  | .throughout _ x | .firstMatch x | .clocked _ x | .locals _ x => svaNullable x
  | _ => pure false

/-- The local variable flow of F.5.4 through `s`, given the local
variables `locals` in scope and the assigned ones `x` flowing in; with
`check`, references to unassigned local variables are errors (16.10).
Instances of named sequences are not expanded: a local variable passed
as an entire actual argument flows out of the instance if the formal
does (16.10). Property operators pass the flow into their operands
(the consequent of `|->` gets the flow out of the antecedent). -/
def lvFlow (check : Bool) (depth : Nat) (locals x : List String) (s : Sva Pos) :
    TC LvSets := do
  let refs := lvRefs check locals
  match s with
  | .bool e =>
    match ← svaInstanceS? e with
    | some (p, d, as) => inst p d _ as
    | none => refs x e; return ⟨x, [], []⟩
  | .inst p n as =>
    match ← lookup none n with
    | some (.svaDecl d) => inst p d _ (sized as)
    | _ =>
      for q in as do discard (lvFlow check depth locals x q)
      return ⟨x, [], []⟩
  | .matchItems r items =>
    if ← svaNullable r then
      withPos ((items.head?.map Expr.ann).getD {}) (error
        "a sequence with match items must not admit an empty match (16.10, 16.11, 16.12.22)")
    let a ← lvFlow check depth locals x r
    let mut cur := a.flow
    let mut assigned : List String := []
    for it in items do
      match it with
      | .assign _ op l rhs =>
        refs cur rhs
        -- an operator assignment reads its target (16.10)
        if op != .eq then refs cur l
        else
          match l with
          | .ident .. => pure ()
          | _ => refs cur l
        for (sc, n) in lvRoots l do
          if sc.isNone then
            cur := lvUnion cur [n]; assigned := lvUnion assigned [n]
      | .incDec _ _ l =>
        refs cur l
        for (sc, n) in lvRoots l do
          if sc.isNone then
            cur := lvUnion cur [n]; assigned := lvUnion assigned [n]
      | e => refs cur e
    return ⟨cur, lvUnion a.sample assigned, lvDiff a.block assigned⟩
  | .delay none _ r => lvFlow check depth locals x r
  | .delay (some l) _ r =>
    let a ← lvFlow check depth locals x l
    let b ← lvFlow check depth locals a.flow r
    let f0 ← lvFlow false depth locals [] r
    return ⟨b.flow, lvUnion a.sample b.sample, lvUnion (lvDiff a.block f0.flow) b.block⟩
  | .rep .consecutive r rng =>
    let lo := (← lvConst? rng.lo).getD 1
    let hi : Option Int ← match rng.hi with
      | none => pure (some lo)
      | some none => pure none
      | some (some h) => lvConst? h
    if lo == 0 && hi == some 0 then return ⟨x, [], []⟩
    let a ← lvFlow check depth locals x r
    -- the second and later iterations start with the flow of the first
    if hi.all (· ≥ 2) then discard (lvFlow check depth locals a.flow r)
    if lo == 0 then return ⟨lvInter x a.flow, a.sample, a.block⟩
    return a
  | .rep _ r _ => lvFlow check depth locals x r
  | .or_ l r =>
    let a ← lvFlow check depth locals x l
    let b ← lvFlow check depth locals x r
    return ⟨lvInter a.flow b.flow, lvUnion a.sample b.sample, lvUnion a.block b.block⟩
  | .and_ l r | .intersect l r | .within l r =>
    let a ← lvFlow check depth locals x l
    let b ← lvFlow check depth locals x r
    let blk := lvUnion (lvUnion a.block b.block) (lvInter a.sample b.sample)
    return ⟨lvDiff (lvUnion a.flow b.flow) blk, lvUnion a.sample b.sample, blk⟩
  | .throughout c r => discard (lvFlow check depth locals x c); lvFlow check depth locals x r
  | .firstMatch r | .strong r | .weak r => lvFlow check depth locals x r
  | .clocked ev r =>
    let es : List (Expr Pos) := match ev with
      | .event evs => evs.flatMap fun e => e.e :: e.iff.toList
      | .delay e => [e]
      | _ => []
    if check then
      for e in es do
        for (p, sc, n) in e.idents do
          if sc.isNone && locals.contains n then
            withPos p (error s!"local variable '{n}' in a clocking event (16.10)")
    lvFlow check depth locals x r
  | .locals ds r =>
    let mut names : List String := []
    let mut init : List String := []
    for d in ds do
      if let .var _ _ _ xs := d then
        for v in xs do
          if let some e := v.init then
            -- an initializer may read the local variables initialized before
            lvRefs check (locals ++ names) (lvDiff x (names ++ [v.name]) ++ init) e
            init := init ++ [v.name]
          names := names ++ [v.name]
    let a ← lvFlow check depth (locals ++ names) (lvDiff x names ++ init) r
    return ⟨lvUnion (lvInter x names) (lvDiff a.flow names), lvDiff a.sample names,
            lvDiff a.block names⟩
  | .implication _ l r | .followedBy _ l r =>
    let a ← lvFlow check depth locals x l
    discard (lvFlow check depth locals a.flow r)
    return ⟨x, [], []⟩
  | .not_ p | .nexttime _ _ p | .always _ _ p | .eventually _ _ p =>
    discard (lvFlow check depth locals x p)
    return ⟨x, [], []⟩
  | .implies l r | .iff l r | .until _ _ l r =>
    discard (lvFlow check depth locals x l)
    discard (lvFlow check depth locals x r)
    return ⟨x, [], []⟩
  | .ifElse c t e =>
    refs x c
    discard (lvFlow check depth locals x t)
    if let some e := e then discard (lvFlow check depth locals x e)
    return ⟨x, [], []⟩
  | .abort _ _ c p =>
    refs x c
    discard (lvFlow check depth locals x p)
    return ⟨x, [], []⟩
termination_by (17 - depth, sizeOf s, 1)
decreasing_by all_goals sva_decreasing
where
  /-- An instance of `d` with the actual arguments `as`, which are smaller
  than `lim`. -/
  inst (_p : Pos) (d : SvaDecl Pos) (lim : Nat) (as : List {a : Sva Pos // sizeOf a < lim}) :
      TC LvSets := do
    let mut bound : List (String × String) := []
    for (port, ⟨a, _⟩) in d.ports.zip as do
      match a with
      | .bool e@(.ident _ none v) =>
        if locals.contains v then bound := bound ++ [(port.name, v)]
        else lvRefs check locals x e
      | .bool e => lvRefs check locals x e
      | _ => discard (lvFlow check depth locals x a)
    if bound.isEmpty || depth > 16 then return ⟨x, [], []⟩
    let b ← lvFlow false (depth + 1) [] [] d.body
    let outs := bound.filterMap fun (f, v) => if b.flow.contains f then some v else none
    return ⟨lvUnion x outs, outs, []⟩
  termination_by (17 - depth, lim, 0)
  decreasing_by all_goals sva_decreasing

/-- The checks of 16.10 on a sequence or property declaration: local
variables have names other than the formals, and are assigned before
they are referenced (F.5.4). -/
def svaLocalsCheck (d : SvaDecl Pos) : TC Unit := withPos d.pos do
  if let .locals ds _ := d.body then
    for dd in ds do
      if let .var _ _ _ xs := dd then
        for v in xs do
          if d.ports.any (·.name == v.name) then
            withPos v.ann (error s!"local variable '{v.name}' has the name of a formal argument of '{d.name}' (16.10)")
  discard (lvFlow true 0 [] [] d.body)

end SV
