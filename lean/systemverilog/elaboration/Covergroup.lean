/-
  Elaboration of covergroup declarations (Clause 19 of IEEE 1800-2017,
  A.2.11): the formal arguments, the coverage event, the coverage
  options, the coverpoints with their bins and the crosses with their
  bins selections.  The covergroup type itself, with its predefined
  members, is a class (`Cover.lean`).

  What is checked:

  * the formal arguments (no `output` or `inout`, 19.3) and the arguments
    of `with function sample` (19.8.1), which are visible in the whole
    covergroup but may only be used in the expression of a coverpoint
    and in a guard;
  * the clocking event (9.4.2); the block event expressions `@@(...)`:
    what their names denote (a named block, a task, a function or a
    class method, `Cover.blockTarget`), resolved at the end of the scope
    of the declaration, or at once in a class;
  * `option.m = e` and `type_option.m = e`: the members that the level
    (covergroup, coverpoint, cross) has in Table 19-2 and Table 19-4,
    the type of the value (19.10), that the value of a type option is a
    constant expression (19.7.1), and that no option is set twice (19.7);
  * coverpoints: an integral expression (19.5), assignment compatible
    with the type of the coverpoint if one is given; the guards
    `iff ( e )`;
  * bins: values and ranges (`$` for the bounds of the type; integral or
    real, 19.5.7), the array size, `with` filters with the iterator
    `item` (19.5.1.1), set expressions that are arrays (19.5.1.2),
    transitions with their repetitions (none of the length 0; none of an
    unbounded length in an array of bins or in ignored or illegal bins,
    19.5.2, 19.5.5, 19.5.6), `default` and `default sequence`; no two
    bins of a name;
  * crosses: items that are coverpoints of the covergroup or integral
    variables (an implicit coverpoint, 19.6); bins selections with
    `binsof`, `intersect`, `!`, `&&`, `||`, `with` and `matches`
    (19.6.1, 19.6.1.2) and cross set expressions of the type
    `CrossQueueType` (19.6.1.3, 19.6.1.4); function declarations in a
    cross are not supported.

  The expressions of bins (`covergroup_expression`, A.2.11 with footnote
  28 of A.10) are evaluated when the covergroup is constructed.  Their
  variables are the arguments of the covergroup that are not `ref`
  arguments and the constants of the class of an embedded covergroup;
  everything else in them is a constant expression (19.5, `covExpr`).
-/
import elaboration.Stmt
import elaboration.Cover

namespace SV

open TC

namespace Cover

/-- What the expressions of a covergroup are checked with: the names
of the arguments of the sample function (19.8.1), and of the `ref` and
of the other formal arguments of the covergroup (19.5). -/
structure Ctx where
  sn   : List String := []
  refs : List String := []
  args : List String := []

/-- An argument of the sample function (`sn`) may only be used in the
expression of a coverpoint and in a guard (19.8.1): not in `e`, an
expression of bins or of an option.  (The iterator `item` of a `with`
expression and the items of a cross in a `with` expression of a bins
selection hide an argument of the same name.) -/
def noSampleArg (sn : List String) (what : String) (hidden : List String) (e : Expr Pos) : TC Unit := do
  for (p, sc, n) in e.idents do
    if sc.isNone && sn.contains n && !hidden.contains n then
      withPos p <| error s!"argument '{n}' of the sample function is used in {what}: it can only be used in the expression of a coverpoint and in a guard (19.8.1)"

/-- The system functions that a constant system function call may
call (11.2.1): the conversion functions of 20.5, the data query
functions of 20.6, the array query functions of 20.7, the mathematical
functions of 20.8 and the bit vector functions of 20.9. -/
def constSysFuns : List String :=
  ["$rtoi", "$itor", "$realtobits", "$bitstoreal", "$shortrealtobits", "$bitstoshortreal",
   "$signed", "$unsigned", "$cast", "$typename", "$bits", "$isunbounded",
   "$dimensions", "$unpacked_dimensions", "$left", "$right", "$low", "$high", "$increment",
   "$size", "$clog2", "$ln", "$log10", "$exp", "$sqrt", "$pow", "$floor", "$ceil", "$sin",
   "$cos", "$tan", "$asin", "$acos", "$atan", "$atan2", "$hypot", "$sinh", "$cosh", "$tanh",
   "$asinh", "$acosh", "$atanh", "$countbits", "$countones", "$onehot", "$onehot0",
   "$isunknown"]

/-- The names of the system functions that `e` calls. -/
def sysCalls (e : Expr Pos) : List (Pos × String) :=
  (match e with
   | .sysCall p n _ => [(p, n)]
   | _ => []) ++ e.children.attach.flatMap fun ⟨x, _⟩ => sysCalls x
termination_by sizeOf e
decreasing_by exact Expr.sizeOf_lt_of_mem_children ‹_›

/-- The functions `[scope::]name` that `e` calls. -/
def funCalls (e : Expr Pos) : List (Pos × Option String × String) :=
  (match e with
   | .call p sc n _ => [(p, sc, n)]
   | _ => []) ++ e.children.attach.flatMap fun ⟨x, _⟩ => funCalls x
termination_by sizeOf e
decreasing_by exact Expr.sizeOf_lt_of_mem_children ‹_›

/-- A `covergroup_expression` (A.2.11, footnote 28): the variables that
it may use are the non-ref arguments of the covergroup and the constants
of the enclosing class of an embedded covergroup; everything else is a
constant expression (19.5).  Its system function calls are constant
system function calls, and the functions that it calls have no
`output`, `inout` or non-const `ref` arguments.  `hidden` are the names
that the expression declares (`item`, the items of a cross). -/
def covExpr (c : Ctx) (what : String) (hidden : List String) (e : Expr Pos) : TC Unit := do
  noSampleArg c.sn what hidden e
  let allowed := "only constant expressions, constants of the enclosing class and non-ref arguments of the covergroup can be used (19.5)"
  for (p, sc, n) in e.idents do
    if sc.isNone && hidden.contains n then continue
    let isArg := sc.isNone && c.args.contains n
    let isRef := sc.isNone && c.refs.contains n
    match ← lookup sc n with
    | some (.var _ isNet) =>
      if isRef then
        withPos p <| error s!"ref argument '{n}' of the covergroup is used in {what}: {allowed}"
      unless isArg do
        withPos p <| error s!"{if isNet then "net" else "variable"} '{n}' is used in {what}: {allowed}"
    | some (.inst _) | some (.intfInst ..) | some (.intfArr _) | some (.block ..) =>
      -- a hierarchical name is not a constant expression (11.2.1)
      withPos p <| error s!"a hierarchical name through '{n}' is used in {what}: {allowed}"
    | some (.constVar _) =>
      if isRef then
        withPos p <| error s!"ref argument '{n}' of the covergroup is used in {what}: {allowed}"
      let env ← get
      unless isArg || env.curClass.any (fun k => (memberDecl? env k n).isSome) do
        withPos p <| error s!"const variable '{n}' is used in {what}: {allowed}"
    | _ => pure ()
  for (p, n) in sysCalls e do
    unless constSysFuns.contains n do
      withPos p <| error s!"'{n}' is called in {what}: only constant system function calls are allowed (19.5, 11.2.1)"
  for (p, sc, n) in funCalls e do
    let some (.funBody k) ← lookup sc (funBodyName n) | continue
    let some fd := (← get).funDecls.get? k | continue
    for q in fd.f.ports do
      let dir? := match q.dir with
        | .output => some "an output"
        | .inout => some "an inout"
        | .ref => if q.isConst then none else some "a ref"
        | .input => none
      if let some dir := dir? then
        withPos p <| error s!"function '{n}' is called in {what}: its argument '{q.d.name}' is {dir} argument; a function in an expression of bins has only input and const ref arguments (19.5)"

/-- A guard `iff ( e )` (19.5, 19.6): a condition. -/
def guard (clause what : String) : Option (Expr Pos) → TC (Option (Expr Ann))
  | none => pure none
  | some e => withPos e.ann do
    let ea ← annSelf e
    unless ea.ann.self.isNumeric do
      error s!"the condition of the guard of {what} has type {describe ea.ann.self} ({clause})"
    pure (some ea)

/-- `coverage_option` (19.7): the option of the level `l`, with a value
of its type; the value of a type option is a constant expression
(19.7.1). -/
def option (c : Ctx) (l : Level) (o : CovOption Pos) : TC (CovOption Ann) := withPos o.pos do
  let pfx := if o.isType then "type_option" else "option"
  noSampleArg c.sn s!"the value of '{pfx}.{o.name}'" [] o.value
  let ms := if o.isType then typeOptionMembers l else optionMembers l
  let some t := ms.lookup o.name |
    error s!"'{pfx}.{o.name}' is not a coverage {if o.isType then "type " else ""}option of a {l.text} ({if o.isType then "19.7.1" else "19.7"})"
  if o.isType then
    if let some n ← nonConstRef? o.value then
      withPos o.value.ann <| error s!"the value of 'type_option.{o.name}' is not a constant expression: '{n}' is a variable (19.7.1)"
  let v ← annAssign t o.value
  -- a weight is a non-negative integer (19.7, Table 19-1; 19.7.1,
  -- Table 19-3): a constant value is checked here, others when the
  -- covergroup is constructed or the coverage is computed (`svsim`)
  if o.name == "weight" then
    let w? ← tryCatch (some <$> evalConst o.value) fun _ => pure none
    if let some w := w? then
      -- the value as an `int`, the type of the option (19.10)
      let u := w % 4294967296
      let w := if u ≥ 2147483648 then u - 4294967296 else u
      if w < 0 then
        withPos o.value.ann <| error s!"'{pfx}.weight' is {w}: a weight is a non-negative integer ({if o.isType then "19.7.1, Table 19-3" else "19.7, Table 19-1"})"
  return { pos := o.pos, isType := o.isType, name := o.name, value := v }

/-- No option is set more than once in a covergroup, coverpoint or
cross (19.7). -/
def noDuplicateOptions (where_ : String) (os : List (CovOption Pos)) : TC Unit := do
  let mut seen : List (Bool × String) := []
  for o in os do
    if seen.contains (o.isType, o.name) then
      withPos o.pos <| error s!"'{if o.isType then "type_option" else "option"}.{o.name}' is set more than once in {where_} (19.7)"
    seen := (o.isType, o.name) :: seen

/-- An integral covergroup expression (A.2.11). -/
def intExpr (c : Ctx) (what : String) (e : Expr Pos) : TC (Expr Ann) := withPos e.ann do
  covExpr c what [] e
  let ea ← annSelf e
  unless ea.ann.self.isIntegral do
    error s!"{what} has the non-integral type {describe ea.ann.self} (19.5)"
  pure ea

/-- A value of bins: an integral or real covergroup expression, which is
cast to the type of the coverpoint (19.5.7). -/
def valExpr (c : Ctx) (what : String) (e : Expr Pos) : TC (Expr Ann) := withPos e.ann do
  covExpr c what [] e
  let ea ← annSelf e
  unless ea.ann.self.isIntegral || ea.ann.self matches .real _ do
    error s!"{what} has type {describe ea.ann.self}: an integral or real value is expected (19.5.7)"
  pure ea

/-- `covergroup_range_list` (A.2.11) for a coverpoint of type `t`:
values, and ranges `[lo:hi]` whose bounds may be `$` (the lowest and the
highest value of `t`, 19.5.1; footnote 25 of A.10).  A range is kept as
a `rangeItem` of its two self-determined bounds. -/
def rangeList (c : Ctx) (what : String) (t : Ty) (items : List (Expr Pos)) :
    TC (List (Expr Ann)) :=
  items.mapM fun
    | .rangeItem p lo hi => withPos p do
      let bound (x : Expr Pos) : TC (Expr Ann) :=
        if x matches .dollar _ then pure (.dollar (Ann.same t)) else valExpr c s!"a bound of {what}" x
      let la ← bound lo
      let ha ← bound hi
      if (lo matches .dollar _) && (hi matches .dollar _) then
        error s!"both bounds of a range of {what} are '$' (19.5.1)"
      pure (.rangeItem (Ann.same t) la ha)
    | x => valExpr c s!"a value of {what}" x

/-- `with ( e )` of a bins declaration (19.5.1.1): a condition on the
iterator `item` of the type of the coverpoint. -/
def filter (c : Ctx) (what : String) (t : Ty) (e : Expr Pos) : TC (Expr Ann) :=
  withPos e.ann <| withScope do
  covExpr c s!"the 'with' expression of {what}" ["item"] e
  declare "item" (.var t false)
  let ea ← annSelf e
  unless ea.ann.self.isNumeric do
    error s!"the 'with' expression of {what} has type {describe ea.ann.self} (19.5.1.1)"
  pure ea

/-- `set_covergroup_expression` (19.5.1.2): an array, not an associative
one, whose elements are assignment compatible with the type of the
coverpoint. -/
def setExpr (c : Ctx) (what : String) (e : Expr Pos) : TC (Expr Ann) := withPos e.ann do
  covExpr c s!"the set expression of {what}" [] e
  let ea ← annSelf e
  match ea.ann.self with
  | .unpacked _ (.assoc _) =>
    error s!"the set expression of {what} is an associative array: associative arrays are not permitted (19.5.1.2)"
  | .unpacked et _ =>
    unless et.isIntegral || et matches .real _ do
      error s!"the set expression of {what} is an array of {describe et}: the elements are not assignment compatible with the type of the coverpoint (19.5.1.2)"
  | st => error s!"the set expression of {what} has type {describe st}: an array is expected (19.5.1.2)"
  pure ea

/-- Is `e` an expression of an array type?  (`( e )` is then a set
expression in parentheses, not a transition.) -/
def isArrayExpr (e : Expr Pos) : TC Bool := do
  if e matches .rangeItem .. then return false
  tryCatch (do return (← annSelf e).ann.self matches .unpacked ..) fun _ => pure false

/-- A bins declaration of the coverpoint `cp` of type `t` (19.5). -/
def bins (c : Ctx) (cp : String) (t : Ty) (b : CovBins Pos) : TC (CovBins Ann) :=
  withPos b.pos do
  let what := s!"{b.kind.text} '{b.name}'"
  let array ← match b.array with
    | none => pure none
    | some none => pure (some none)
    | some (some n) => do pure (some (some (← intExpr c s!"the number of {what}" n)))
  -- `( e )` for an array `e` is a set expression (A.2.11)
  let rhs0 ← match b.rhs with
    | .trans [[⟨[x], none⟩]] => do
      if ← isArrayExpr x then pure (BinsRhs.setExpr x) else pure b.rhs
    | r => pure r
  let rhs ← match rhs0 with
    | .ranges items w =>
      let ia ← rangeList c what t items
      let wa ← w.mapM (filter c what t)
      pure (BinsRhs.ranges ia wa)
    | .cpWith n w =>
      unless n == cp do
        error s!"'{n} with (...)' in {what}: '{n}' is not the coverpoint that declares the bins{if cp.startsWith "<" then "" else s!", '{cp}'"} (19.5.1.1)"
      pure (.cpWith n (← filter c what t w))
    | .setExpr e => pure (.setExpr (← setExpr c what e))
    | .trans sets =>
      for set in sets do
        -- a single value, or one that is repeated once (19.5.2)
        if let [ti] := set then
          let once ← match ti.rep with
            | none => pure true
            | some (_, lo, _) => tryCatch (do return (← evalConst lo) == 1) fun _ => pure false
          if once then
            error s!"a transition of {what} has the length 0: it is a single set of values{if ti.rep.isSome then " that is repeated once" else ""} (19.5.2)"
        for ti in set do
          if let some (k, _, _) := ti.rep then
            unless k == .consecutive do
              let rep := if k == .goto then "goto repetition '[->'" else "nonconsecutive repetition '[='"
              -- a bin for each transition needs transitions of a bounded length
              if b.array.isSome then
                error s!"{b.kind.text} '{b.name}[]' has a transition with a {rep}: an array of bins needs transitions of a bounded length (19.5.2)"
              if b.kind != .bins then
                error s!"{what} has a transition with a {rep}: the transitions of {b.kind.text} have a bounded length ({if b.kind == .ignore then "19.5.5" else "19.5.6"})"
      let sa ← sets.mapM fun set => set.mapM fun ti => do
        let ia ← rangeList c s!"a transition of {what}" t ti.items
        let rep ← match ti.rep with
          | none => pure none
          | some (k, lo, hi) => do
            let la ← intExpr c s!"a repetition count of {what}" lo
            let ha ← hi.mapM (intExpr c s!"a repetition count of {what}")
            pure (some (k, la, ha))
        pure ({ items := ia, rep } : TransItem Ann)
      pure (.trans sa)
    | .default =>
      if b.kind == .ignore then
        error s!"ignore_bins '{b.name}' cannot be 'default' (19.5)"
      pure .default
    | .defaultSeq =>
      if b.kind == .ignore then
        error s!"ignore_bins '{b.name}' cannot be 'default sequence' (19.5)"
      pure .defaultSeq
  let iff ← guard "19.5" what b.iff
  return { pos := b.pos, wildcard := b.wildcard, kind := b.kind, name := b.name, array, rhs, iff }

/-- No two bins (or coverpoints, crosses) of the same name. -/
def noDuplicates (what where_ clause : String) (names : List (Pos × String)) : TC Unit := do
  let mut seen : List String := []
  for (p, n) in names do
    if seen.contains n then
      withPos p <| error s!"{what} '{n}' is already declared in {where_} ({clause})"
    seen := n :: seen

/-- A coverpoint with the name `name` (19.5). -/
def point (c : Ctx) (name : String) (cp : Coverpoint Pos) : TC (Coverpoint Ann) :=
  withPos cp.pos do
  -- the type of the coverpoint: the one given, to which the expression
  -- is converted as in an assignment, or that of the expression
  let (dta, ea, t) ← match cp.dt with
    | some dt =>
      let (dta, t) ← elabType dt
      unless t.isIntegral do
        error s!"{pointText name} has the non-integral type {describe t} (19.5)"
      let ea ← annAssign t cp.e
      -- "a coverage point specifies an integral expression"
      unless ea.ann.self.isIntegral do
        withPos cp.e.ann <| error s!"the expression of {pointText name} has type {describe ea.ann.self}: a coverpoint is integral (19.5)"
      pure (some dta, ea, t)
    | none => do
      let ea ← annSelf cp.e
      pure (none, ea, ea.ann.self)
  unless t.isIntegral do
    withPos cp.e.ann <| error s!"the expression of {pointText name} has type {describe t}: a coverpoint is integral (19.5)"
  let iff ← guard "19.5" (pointText name) cp.iff
  noDuplicates "bins" (pointText name) "19.5" (cp.items.filterMap fun
    | .bins b => some (b.pos, b.name)
    | _ => none)
  noDuplicateOptions (pointText name) (cp.items.filterMap fun
    | .option o => some o
    | _ => none)
  let items ← cp.items.mapM fun
    | .option o => do pure (CpItem.option (← option c .point o))
    | .bins b => do pure (CpItem.bins (← bins c name t b))
  return { pos := cp.pos, dt := dta, label := cp.label, e := ea, iff, items, ann := Ann.same t, name }

/-- The implicit coverpoint that a cross declares for the variable `n`
(19.6). -/
def implicitPoint (x : String) (p : Pos) (n : String) : TC (Coverpoint Ann) := withPos p do
  match ← lookup none n with
  | some (.var ..) | some (.constVar _) | some (.param ..) =>
    let ea ← annSelf (.ident p none n)
    unless ea.ann.self.isIntegral do
      error s!"item '{n}' of {x} is a variable of type {describe ea.ann.self}: an integral variable is expected (19.6)"
    return { pos := p, dt := none, label := none, e := ea, iff := none, items := [],
             ann := Ann.same ea.ann.self, name := n, implicit := true }
  | _ => error s!"item '{n}' of {x} is not a coverpoint of the covergroup or a variable (19.6)"

/-- `matches n` of a bins selection (19.6.1.2, 19.6.1.4): a positive
number of value tuples, or `$` for all. -/
def matchesNum (c : Ctx) : Expr Pos → TC (Expr Ann)
  | .dollar _ => pure (Expr.dollar (Ann.same Ty.int) : Expr Ann)
  | n => intExpr c "the number of a 'matches' clause of a bins selection" n

/-- The type `CrossValType` of a cross with the items `items` (19.6.1.3):
an unpacked structure with a member for each coverpoint of the cross,
with its name and type.  `CrossQueueType` is a queue of it. -/
def crossValTy (items : List (String × Ty)) : Ty :=
  .struct (some "CrossValType") .struct false false (Members.ofList items)

/-- A cross set expression `e [ matches m ]` of a cross with the items
`items` (19.6.1.4): a queue of `CrossValType` elements, the
`CrossQueueType` of the cross (19.6.1.3). -/
def selectSet (c : Ctx) (items : List (String × Ty × List String)) (p : Pos) (e : Expr Pos)
    (m : Option (Expr Pos)) : TC (SelectExpr Ann) := withPos p do
  covExpr c "the cross set expression of a bins selection" [] e
  let valTy := crossValTy (items.map fun (n, t, _) => (n, t))
  let ea ← annAssign (.unpacked valTy .queue) e
  pure (.setExpr p ea (← m.mapM (matchesNum c)))

/-- `select_expression` of the bins of the cross `x` (19.6.1): `items`
are the items of the cross with the types of their coverpoints and the
names of their bins. -/
def select (c : Ctx) (xname x : String) (items : List (String × Ty × List String)) :
    SelectExpr Pos → TC (SelectExpr Ann)
  | .binsof p cp bin isect => withPos p do
    let some (t, bs) := items.lookup cp |
      error s!"binsof({cp}): '{cp}' is not an item of {x} (19.6.1)"
    if let some b := bin then
      unless bs.contains b do
        error s!"binsof({cp}.{b}): coverpoint '{cp}' has no bins '{b}' (19.6.1)"
    let ia ← isect.mapM (rangeList c s!"the intersect list of binsof({cp})" t)
    pure (.binsof p cp bin ia)
  | .not s => do pure (.not (← select c xname x items s))
  | .and l r => do pure (.and (← select c xname x items l) (← select c xname x items r))
  | .or l r => do pure (.or (← select c xname x items l) (← select c xname x items r))
  | .withE p s e m => withPos p do
    let sa ← select c xname x items s
    covExpr c "the 'with' expression of a bins selection" (items.map (·.1)) e
    -- the items of the cross are the values of their coverpoints
    let ea ← withScope do
      for (n, t, _) in items do declare n (.var t false)
      let ea ← annSelf e
      unless ea.ann.self.isNumeric do
        error s!"the 'with' expression of a bins selection has type {describe ea.ann.self} (19.6.1.2)"
      pure ea
    pure (.withE p sa ea (← m.mapM (matchesNum c)))
  | .name p n => withPos p do
    if n == xname then return .name p n
    -- another identifier is a cross set expression (A.2.11), if it is
    -- declared
    if (← lookup none n).isNone then
      error s!"'{n}' in a bins selection of {x} is not the name of the cross (19.6.1.2)"
    selectSet c items p (.ident p none n) none
  | .setExpr p e m => selectSet c items p e m

/-- A cross with the name `name` (19.6); `points` are the coverpoints of
the covergroup (also the implicit ones) with their types and the names
of their bins. -/
def cross (c : Ctx) (name : String) (points : List (String × Ty × List String))
    (x : Cross Pos) : TC (Cross Ann) := withPos x.pos do
  let what := crossText name (x.items.map (·.2))
  let items ← x.items.mapM fun (p, n) => do
    let some (t, bs) := points.lookup n |
      withPos p <| error s!"item '{n}' of {what} is not a coverpoint of the covergroup or a variable (19.6)"
    pure (n, t, bs)
  let iff ← guard "19.6" what x.iff
  noDuplicates "bins" what "19.6.1" (x.body.filterMap fun
    | .bins b => some (b.pos, b.name)
    | _ => none)
  noDuplicateOptions what (x.body.filterMap fun
    | .option o => some o
    | _ => none)
  -- `CrossValType` and `CrossQueueType` are implicit typedefs in the
  -- body of the cross (19.6.1.3)
  let valTy := crossValTy (items.map fun (n, t, _) => (n, t))
  let body ← withScope do
    declare "CrossValType" (.typedef valTy)
    declare "CrossQueueType" (.typedef (.unpacked valTy .queue))
    x.body.mapM fun
      | .option o => do pure (CrossItem.option (← option c .cross o))
      | .bins b => withPos b.pos do
        let sel ← select c name what items b.sel
        let iff ← guard "19.6" s!"{b.kind.text} '{b.name}'" b.iff
        pure (CrossItem.bins { pos := b.pos, kind := b.kind, name := b.name, sel, iff })
      | .func f => withPos f.ann <|
        error s!"function '{f.name}' in the body of {what}: function declarations in a cross are not supported (19.6.1.4)"
  return { pos := x.pos, label := x.label, items := x.items, iff, body, name }

/-- The formal arguments `ps` of a covergroup or of its sample function:
declared as variables in the current scope. -/
def ports (ps : List (TfPort Pos)) : TC (List (TfPort Ann)) :=
  ps.mapM fun p => do
    let (dta, t) ← elabType p.dt
    let d ← declarator t p.d (fun t => if p.isConst then .constVar t else .var t false)
    pure { dir := p.dir, dt := dta, d, isConst := p.isConst : TfPort Ann }

/-- The signature of formal arguments (`Cover.Formals`). -/
def formals (cg : Covergroup Pos) (ps : List (TfPort Pos)) : TC Formals := do
  let (_, fs, nreq, nms) ← subroutineSig
    { isTask := false, lifetime := none, ret := .void, name := "new", ports := ps, decls := [],
      body := [], ann := cg.pos }
  pure (fs, nreq, nms)

/-- The identifiers of the expressions of bins of a bins selection. -/
def selectIdents : SelectExpr Pos → List String
  | .binsof _ _ _ isect => (isect.getD []).flatMap fun e => e.idents.map (·.2.2)
  | .not s => selectIdents s
  | .and l r | .or l r => selectIdents l ++ selectIdents r
  | .withE _ s e m =>
    selectIdents s ++ e.idents.map (·.2.2) ++ (m.map fun x => x.idents.map (·.2.2)).getD []
  | .name .. => []
  | .setExpr _ e m => e.idents.map (·.2.2) ++ (m.map fun x => x.idents.map (·.2.2)).getD []

/-- The identifiers of the expressions of bins (`covergroup_expression`)
of the covergroup `cg`. -/
def binsIdents (cg : Covergroup Pos) : List String :=
  let ids (e : Expr Pos) : List String := e.idents.map (·.2.2)
  cg.items.flatMap fun
    | .option _ => []
    | .point cp => cp.items.flatMap fun
      | .option _ => []
      | .bins b =>
        (match b.array with | some (some n) => ids n | _ => []) ++
        (match b.rhs with
         | .ranges items w => items.flatMap ids ++ (w.map ids).getD []
         | .cpWith _ w => ids w
         | .setExpr e => ids e
         | .trans sets => sets.flatMap fun set => set.flatMap fun ti =>
             ti.items.flatMap ids ++
             (match ti.rep with
              | some (_, lo, hi) => ids lo ++ (hi.map ids).getD []
              | none => [])
         | .default | .defaultSeq => [])
    | .cross x => x.body.flatMap fun
      | .bins b => selectIdents b.sel
      | _ => []

/-- The statements of `s`, in the order of the source. -/
def stmtsOf : Nat → Stmt α → List (Stmt α)
  | 0, s => [s]
  | fuel + 1, s => s :: s.kids.flatMap (stmtsOf fuel)

/-- The position of the assignment `s` to the property `n` (`n = ...` or
`this.n = ...`), if it is one. -/
def assignsTo (n : String) : Stmt Pos → Option Pos
  | .blocking lhs _ _ _ | .expr (.assign _ _ lhs _) _ =>
    match lhs with
    | .ident p none m | .member p (.ident _ none "this") m => if m == n then some p else none
    | _ => none
  | _ => none

/-- The constructor `body` of a class with the embedded covergroups
`cgs` and the instance constants `consts` (8.19).  The initializer of
an instance constant that an expression of bins of a covergroup uses
"shall appear before the referring covergroup constructor call", and
not together with it "in the body of any looping statement" or
fork-join_none (19.5). -/
def ctorOrder (cgs : List (Covergroup Pos)) (consts : List String) (body : List (Stmt Pos)) :
    TC Unit := do
  let all := body.flatMap (stmtsOf elabDepthLimit)
  for cg in cgs do
    let used := (binsIdents cg).eraseDups.filter (consts.contains ·)
    let some newPos := all.findSome? (assignsTo cg.name) | continue
    let newIdx := (all.findIdx? fun s => (assignsTo cg.name s).isSome).getD 0
    for k in used do
      let some initIdx := all.findIdx? fun s => (assignsTo k s).isSome | continue
      if initIdx > newIdx then
        withPos newPos <| error s!"the embedded covergroup '{cg.name}' is constructed before the initializer of the instance constant '{k}', which an expression of its bins uses (19.5)"
      for s in all do
        let what? := match s with
          | .forLoop .. | .whileLoop .. | .doWhile .. | .repeatLoop .. | .forever .. | .foreach .. =>
            some "a looping statement"
          | .block _ (some .join_none) .. => some "a fork-join_none"
          | _ => none
        let some what := what? | continue
        let sub := stmtsOf elabDepthLimit s
        if let some q := sub.findSome? (assignsTo cg.name) then
          if sub.any fun x => (assignsTo k x).isSome then
            withPos q <| error s!"the embedded covergroup '{cg.name}' is constructed in the body of {what} that also has the initializer of the instance constant '{k}', which an expression of its bins uses (19.5)"

end Cover

/-! ### Block event expressions (19.3) -/

namespace Cover

/-- `begin X` or `end X`, for messages. -/
def blockText (ev : BlockEvent α) : String :=
  s!"{if ev.isBegin then "begin" else "end"} {consName ev.name}"

/-- What a symbol denotes, for messages. -/
def symWhat : Sym → String
  | .var _ true => "a net"
  | .var _ false => "a variable"
  | .constVar _ => "a constant"
  | .param .. => "a parameter"
  | .typedef _ => "a type"
  | .enumConst .. => "an enum constant"
  | .genvar _ => "a genvar"
  | .subr .. => "a subroutine"
  | .inst _ => "an instance"
  | .intfInst .. => "an interface instance"
  | .intfArr _ => "an array of interface instances"
  | .block .. => "a generate block or a clocking block"
  | .svaDecl _ => "a sequence or property"
  | .classT _ => "a type"
  | .nettype .. => "a nettype"
  | .interconnect _ => "an interconnect net"
  | .letDecl _ => "a let declaration"
  | .letActual _ => "an argument of a let"
  | .funBody _ => "a function"

/-- The hierarchical name `e` of a block event as the simulator resolves
it: the names as written, the indices of selects (of arrays of generate
blocks or instances) annotated. -/
def pathAnn : Expr Pos → TC (Expr Ann)
  | .ident _ s n => pure (.ident (Ann.same .void) s n)
  | .member _ b f => do pure (.member (Ann.same .void) (← pathAnn b) f)
  | .select _ b i => do pure (.select (Ann.same .void) (← pathAnn b) (← annSelf i))
  | e => withPos e.ann <| error s!"'{consName e}' is not a hierarchical name (19.3, A.2.11)"

/-- What the name of the block event `ev` denotes (19.3, A.2.11): a
named block (9.3.4), a task or function, or a method of a class, in the
current scope.  In a class (an embedded covergroup, 19.4), a name of a
method of the class is the method of the object of the covergroup. -/
def blockTarget (ev : BlockEvent α) : TC (BlockTarget Ann) := withPos ev.name.ann do
  let what := s!"the block event '{blockText ev}'"
  let notOne (d : String) : TC (BlockTarget Ann) :=
    error s!"{what}: '{consName ev.name}' is {d}, not a named block, task, function or class method (19.3)"
  -- the method `m` of class `c`: through the handle `obj`, or of the class
  let method (c m : String) (obj : Option (Expr Ann)) : TC (BlockTarget Ann) := do
    let env ← get
    if let some l := (env.classes.get? c).bind (·.cover) then
      error s!"{what}: '{m}' is a member of the {l.text} '{c}': the methods of a covergroup are built-in, they have no statements (19.8)"
    match classMember? env c m with
    | some (.subr ..) => pure ()
    | some s => discard (notOne s!"{symWhat s} of class '{c}'")
    | none => error s!"{what}: class '{c}' has no method '{m}' (19.3)"
    if let some msg := memberVisible env c m then error s!"{what}: {msg}"
    let decl := memberDecl? env c m
    -- a static method has no object (8.10): any call
    let obj := if (decl.any (·.2.isStatic)) then none else obj
    if obj.isSome then return .method c m obj
    let some (owner, q) := decl |
      error s!"{what}: '{m}' is a method of an interface class: it has no statements (8.26)"
    if q.isPure then
      error s!"{what}: '{owner}::{m}' is a pure virtual method: it has no statements (8.21)"
    return .method owner m none
  -- a name that a scope declares
  let ofSym (s : Sym) : TC (BlockTarget Ann) := do
    match s with
    | .block id _ =>
      let env ← get
      if env.stmtBlocks.contains id then return .block (← pathAnn ev.name)
      let last := (id.splitOn ".").getLast?.getD id
      notOne (if env.clockings.contains last then "a clocking block (14.3)" else "a generate block (27.6)")
    | .subr isTask .. => return .subr isTask (← pathAnn ev.name)
    | s => notOne (symWhat s)
  match ev.name with
  | .ident _ (some sc) n =>
    -- `class_scope method_identifier`
    let env ← get
    if sc == "$unit" || (env.packages.lookup sc).isSome then
      error s!"{what}: '{sc}::{n}' is a member of a package: a block event names a task or function by its hierarchical name, and a method by its class (19.3, A.2.11)"
    match ← canonScope (some sc) with
    | some k =>
      if (env.classes.get? k).isSome then method k n none
      else error s!"{what}: '{sc}' is not a class (19.3, A.2.11)"
    | none => error s!"{what}: '{sc}' is not a class (19.3, A.2.11)"
  | .ident p none n =>
    let env ← get
    -- a method of the class of an embedded covergroup (19.4)
    if let some c := env.curClass then
      if let some (.subr ..) := classMember? env c n then
        return ← method c n (some (← annSelf (.ident p none "this")))
    match ← lookup none n with
    | some s => ofSym s
    | none => error s!"{what}: '{n}' is not declared (19.3)"
  | .member _ b f =>
    let bt ← inferMemberPrefix b
    match bt.ann with
    | .cls c => method c f (some (← annSelf b))
    | .scope _ | .intf .. =>
      match ← memberSym bt.ann f with
      | some s => ofSym s
      | none => error s!"{what}: '{consName b}' has no member '{f}' (19.3)"
    | t => error s!"{what}: '{consName b}' is of type {describe t}, not a scope or a class handle (19.3)"
  | .select .. => notOne "an element of an array of generate blocks or instances"
  | e => error s!"{what}: '{consName e}' is not a hierarchical name (19.3, A.2.11)"

/-- The block events of `cg` resolved in the current scope (19.3). -/
def resolveBlockEvents (cg : Covergroup Ann) : TC (Covergroup Ann) :=
  match cg.event with
  | .block evs => withPos cg.pos <| withWhere s!"covergroup '{cg.name}'" do
    let evs ← evs.mapM fun ev => do
      match ev.target with
      | .unresolved => pure { ev with target := ← blockTarget ev }
      | _ => pure ev
    return { cg with event := .block evs }
  | _ => pure cg

/-- Does `cg` have a block event that is not resolved yet? -/
def unresolvedEvents (cg : Covergroup Ann) : Bool :=
  match cg.event with
  | .block evs => evs.any (·.target matches .unresolved)
  | _ => false

end Cover

/-- The covergroup type of the declaration `cg` (19.3), with the key
`key`: its classes (`Cover.classInfos`). -/
def covergroupSig (key : String) (cg : Covergroup Pos) : TC Unit := withPos cg.pos <|
  withWhere s!"covergroup '{cg.name}'" do
  let newSig ← Cover.formals cg (cg.ports.getD [])
  let sampleSig ← Cover.formals cg (match cg.event with | .sample ps => ps | _ => [])
  modify fun e => { e with classes := Cover.register e.classes key cg newSig sampleSig }

/-- The body of the covergroup declaration `cg` with the key `key`
(19.3–19.7), in the scope of the declaration. -/
def covergroupBody (key : String) (cg : Covergroup Pos) : TC (Covergroup Ann) := withPos cg.pos <|
  withWhere s!"covergroup '{cg.name}'" <| withScope do
  -- the formal arguments (19.3)
  for p in cg.ports.getD [] do
    if p.dir == .output || p.dir == .inout then
      withPos p.d.ann <| error s!"argument '{p.d.name}' of the covergroup is an {if p.dir == .output then "output" else "inout"}: only input and ref arguments are allowed (19.3)"
  let portsA ← (cg.ports.getD []).mapM fun p => do pure (← Cover.ports [p]).head!
  -- the coverage event (19.3)
  let event ← match cg.event with
    | .none => pure CovEvent.none
    | .clocking ev => do pure (CovEvent.clocking (← timing ev))
    | .sample ps =>
      for p in ps do
        if (cg.ports.getD []).any (·.d.name == p.d.name) then
          withPos p.d.ann <| error s!"argument '{p.d.name}' of the sample function has the name of an argument of the covergroup (19.8.1)"
        if p.dir == .output || p.dir == .inout then
          withPos p.d.ann <| error s!"argument '{p.d.name}' of the sample function is an {if p.dir == .output then "output" else "inout"}: only input and ref arguments are allowed (19.8.1)"
      pure (CovEvent.sample (← ps.mapM fun p => do pure (← Cover.ports [p]).head!))
    | .block evs =>
      -- resolved in the scope of the declaration (`Cover.blockTarget`):
      -- in a class now, where its methods are declared; otherwise at the
      -- end of the scope (`itemsF`), so that the named blocks of the
      -- procedures of the scope are declared
      let evs : List (BlockEvent Ann) := evs.map fun ev =>
        { pos := ev.pos, isBegin := ev.isBegin, name := ev.name }
      if (← get).curClass.isSome then
        pure (CovEvent.block (← evs.mapM fun ev => do
          pure { ev with target := ← Cover.blockTarget ev }))
      else pure (CovEvent.block evs)
  let cx : Cover.Ctx :=
    { sn := match cg.event with
        | .sample ps => ps.map (·.d.name)
        | _ => [],
      refs := ((cg.ports.getD []).filter (·.dir == .ref)).map (·.d.name),
      args := ((cg.ports.getD []).filter (·.dir != .ref)).map (·.d.name) }
  -- no option is set twice (19.7)
  Cover.noDuplicateOptions s!"covergroup '{cg.name}'" (cg.items.filterMap fun
    | .option o => some o
    | _ => none)
  -- the names of the coverpoints and crosses
  let named : List (Pos × String) := cg.items.zipIdx.filterMap fun
    | (.point cp, i) => some (cp.pos, Cover.pointName i cp)
    | (.cross x, i) => some (x.pos, Cover.crossName i x)
    | _ => none
  for (p, n) in named do
    if Cover.reserved.contains n then
      withPos p <| error s!"'{n}' cannot be the name of a coverpoint or cross: it is a predefined member of a covergroup (19.7, 19.8)"
  Cover.noDuplicates "coverpoint or cross" s!"covergroup '{cg.name}'" "19.5" named
  -- the coverpoints, in order; a cross sees all coverpoints
  let binNames (cp : Coverpoint Pos) : List String := cp.items.filterMap fun
    | .bins b => some b.name
    | _ => none
  let mut points : Array (String × Ty × List String) := #[]
  let mut pointsA : Array (Nat × Coverpoint Ann) := #[]
  for (it, i) in cg.items.zipIdx do
    if let .point cp := it then
      let name := Cover.pointName i cp
      let a ← Cover.point cx name cp
      points := points.push (name, a.ann.self, binNames cp)
      pointsA := pointsA.push (i, a)
  let crossNames := cg.items.zipIdx.filterMap fun
    | (.cross x, i) => some (Cover.crossName i x)
    | _ => none
  let mut items : Array (CovItem Ann) := #[]
  for (it, i) in cg.items.zipIdx do
    match it with
    | .option o => items := items.push (.option (← Cover.option cx .group o))
    | .point _ =>
      if let some (_, a) := pointsA.find? (·.1 == i) then items := items.push (.point a)
    | .cross x =>
      let name := Cover.crossName i x
      -- the implicit coverpoints of the variables of the cross (19.6)
      let what := Cover.crossText name (x.items.map (·.2))
      for (p, n) in x.items do
        if crossNames.contains n then
          withPos p <| error s!"item '{n}' of {what} is a cross: the items of a cross are coverpoints or variables (19.6)"
        unless points.any (·.1 == n) do
          let a ← Cover.implicitPoint what p n
          points := points.push (n, a.ann.self, [])
          items := items.push (.point a)
      items := items.push (.cross (← Cover.cross cx name points.toList x))
  return { pos := cg.pos, name := cg.name, ports := cg.ports.map fun _ => portsA, event,
           items := items.toList, ann := Ann.same (.cls key) }

end SV
