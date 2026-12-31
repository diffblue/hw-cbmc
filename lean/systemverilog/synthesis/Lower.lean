/-
  Lowering of expressions and symbolic execution of statements
  (see `Synth.lean` for the state, `README.md` for the rules).

  `cE e` is the node of the value of the integral expression `e` at its
  final type; `cA e` the value of any synthesized expression (unpacked
  arrays and structures as aggregates of nodes).  Statements update the
  procedure state `SynSt.p`.
-/
import synthesis.Synth
import synthesis.Props
import simulation.Build

namespace SV.Synth

open SV SV.Rtl

/-- A target of an assignment: bits `[off, off+w)` of variable `var`
receive bits `[voff, voff+w)` of the assigned value, if `cond` holds (an
element selected by a variable index). -/
structure LT where
  var  : Nat
  off  : Off
  w    : Nat
  cond : Option Nat
  voff : Nat

instance : Inhabited Off := ⟨.c 0⟩
instance : Inhabited LT := ⟨{ var := 0, off := .c 0, w := 0, cond := none, voff := 0 }⟩

/-- Convert the node `n` of a node's self-determined type to its final
type (11.8.2): extended with the signedness of the final type, as
`svsim` does. -/
def toFinalN (n : Nat) (a : Ann) : SM Nat := do
  match a.final.intInfo? with
  | some fi => if fi.width == 0 then return n else resize n fi.width a.final.signed
  | none => return n

def bitLen (n : Nat) : Nat := if n = 0 then 1 else Nat.log2 n + 1

/-- The relative position `t = i - base` (or `base - i` if `neg`) of an
index node `i` (signed if `si`), as a signed vector wide enough, and the
1-bit node `0 ≤ t ≤ span`. -/
def relIndex (i : Nat) (si : Bool) (base : Int) (neg : Bool) (span : Nat) : SM (Nat × Nat) := do
  let wi ← wOf i
  let w := max wi (max (bitLen base.natAbs) (bitLen span)) + 2
  let x ← resize i w si
  let b ← cnst (ofInt base w) w
  let t ← if neg then mk (.bin .sub b x) w else mk (.bin .sub x b) w
  -- 0 ≤ t ≤ span as an unsigned comparison of the signed value
  let ok ← mk (.cmp .ule t (← cnst span w)) 1
  return (t, ok)

/-- `t * k` for a non-negative `t` (a shift amount). -/
def scaleIdx (t : Nat) (k : Nat) : SM Nat := do
  if k == 1 then return t
  let wt ← wOf t
  let w := wt + bitLen k
  let t' ← resize t w false
  mk (.bin .mul t' (← cnst k w)) w

/-- The dimensions of a type for the array query functions (20.7):
unpacked dimensions first, then packed ones. -/
def queryDims (t : Ty) : List Rng :=
  match t with
  | .unpacked e (.range r) => r :: (match e with
    | .unpacked e2 (.range r2) => r2 :: packedDims e2
    | e => packedDims e)
  | t => packedDims t
where
  packedDims (t : Ty) : List Rng :=
    match t with
    | .logic _ _ ds => ds
    | .packedArr e ds => ds ++ (match e with
      | .logic _ _ ds2 => ds2
      | e => if e.isIntegral then [⟨(e.width : Int) - 1, 0⟩] else [])
    | t => if t.isIntegral then [⟨(t.width : Int) - 1, 0⟩] else []

/-- `$clog2` (20.8.1). -/
def clog2 (n : Nat) : Nat := if n ≤ 1 then 0 else bitLen (n - 1)

/-- The number of one bits of `n` (`$countones`, 20.9): a sum of the
bits at a width that holds the count. -/
def popCount (n : Nat) : SM Nat := do
  let w ← wOf n
  let rw := bitLen w
  let mut acc ← zero rw
  for k in [0:w] do
    let b ← mk (.extract n k) 1
    acc ← mk (.bin .add acc (← resize b rw false)) rw
  return acc

/-- The latch enable for the written bits `df` of a range: a 1-bit node if
all bits are written together. -/
def enableOf (df : Nat) : SM Nat := do
  match ← opOf? df with
  | some (.repl _ c) => return c
  | _ => if (← wOf df) == 1 then return df else return df

/-- The maximal runs of one bits of `m` below `w`: `(lo, width)`. -/
def runs (m w : Nat) : List (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  let mut start : Option Nat := none
  for k in [0:w + 1] do
    let b := k < w && m.testBit k
    match start, b with
    | none, true => start := some k
    | some s, false => out := out.push (s, k - s); start := none
    | _, _ => pure ()
  return out.toList

/-- Run `m` with `alive` restricted by `c`. -/
def underCond (c : Option Nat) (m : SM Unit) : SM Unit := do
  match c with
  | none => m
  | some c =>
    let a := (← get).p.alive
    let a' ← andN a c
    modifyP fun p => { p with alive := a' }
    m
    modifyP fun p => { p with alive := a }

/-- Resolve a callee: functions are not hidden by the result variable of
the function being inlined (13.4.1). -/
def lookupFunc (pkg : Option String) (n : String) : SM (Option Ent) := do
  let s ← get
  if pkg.isNone then
    if let some e := s.frames.findSome? (fun f => match f.get? n with
        | some e@(.func ..) => some e
        | _ => none) then return some e
    if let some e@(.func ..) := lookupChain s.scopes s.cur n then return some e
  lookup pkg n

/-! ### Side effects of the parts of covergroups that synthesis skips (19)

Synthesis skips the statements that construct, sample or configure
covergroups, so it must not skip a side effect with them.  A part of an
expression has a side effect if it writes a variable that is not local to
the function being checked (an assignment or increment operator), calls a
task, a method, a system function or task other than the pure ones and
those that only print, or a function that has one (or that has an output,
inout or ref argument), or contains `new`.  The variables local to a
function are its arguments, its return variable, and the variables that
are automatic: those of an automatic function, those declared
`automatic`, and loop variables (12.7); writing a static variable of a
function is a side effect, since the next call can read it (13.3.1). -/

/-- The nesting budget of `exprEffect` (expressions, statements and
calls); deeper nesting, e.g. a recursive function, counts as a side
effect. -/
def effectFuel : Nat := 4096

/-- The root variable of the lvalue `e` (`x` of `x[i].m`), if it is a
simple identifier. -/
def lvalueRoot? : Expr Ann → Option String
  | .ident _ none n => some n
  | .select _ b _ | .range _ b _ _ | .indexed _ b _ _ _ | .member _ b _ => lvalueRoot? b
  | _ => none

/-- The function `[pkg::]n` called in scope `sid` (`none`: the current
scope). -/
def calledFunc (sid : Option Nat) (pkg : Option String) (n : String) : SM (Option Ent) := do
  match sid, pkg with
  | some sc, none =>
    match lookupChain (← get).scopes sc n with
    | some e@(.func ..) => return some e
    | _ => lookup none n
  | _, _ => lookupFunc pkg n

/-- The built-in methods of an object of type `t` that only read it
(7.12, 6.16, 6.19.5): those of enums, strings and arrays, not those of
classes.  Methods that change the object (`delete`, `push_back`, `sort`,
`putc`, ...) and the `first`/`last`/`next`/`prev` of associative arrays,
which write their argument (7.9.4 to 7.9.7), are not. -/
def pureBuiltinMethod (t : Ty) (n : String) : Bool :=
  match t with
  | .enum .. => ["name", "first", "last", "next", "prev", "num"].contains n
  | .string =>
    ["len", "getc", "toupper", "tolower", "compare", "icompare", "substr", "atoi", "atohex",
     "atooct", "atobin", "atoreal"].contains n
  | .unpacked .. =>
    ["size", "num", "exists", "sum", "product", "and", "or", "xor", "min", "max", "unique",
     "unique_index", "find", "find_index", "find_first", "find_first_index", "find_last",
     "find_last_index"].contains n
  | _ => false

/-- A described side effect `m` of a call of the function `f`: `m` itself
if it is already about a call of a function (so that a chain of calls, or
a recursive function, is not described once for each call). -/
def callEffect (f : String) (m : String) : String :=
  if m.startsWith "a call of the function" then m else s!"a call of the function '{f}' ({m})"

/-- Does the expression `e` mention the simple identifier `n`? -/
def mentions (n : String) : Nat → Expr Ann → Bool
  | 0, _ => true
  | fuel + 1, e =>
    match e with
    | .ident _ none m => m == n
    | e => e.children.any (mentions n fuel)

mutual
/-- A part of the expression `e` that may have a side effect, described,
or `none`.  `locals` are the variables whose writes are not side effects
(those of the function being checked); calls are looked up in scope `sid`
(`none`: the current scope). -/
def exprEffect (fuel : Nat) (sid : Option Nat) (locals : List String) (e : Expr Ann) :
    SM (Option String) := do
  match fuel with
  | 0 => return some "calls nested too deeply"
  | fuel + 1 =>
    let own ← match e with
      | .incDec _ _ x =>
        pure (if (lvalueRoot? x).any locals.contains then none
              else some "an increment or decrement operator")
      | .assign _ _ l _ =>
        pure (if (lvalueRoot? l).any locals.contains then none else some "an assignment operator")
      | .call _ pkg n _ => do
        match ← calledFunc sid pkg n with
        | some (.func f fs) => subEffect fuel f fs
        | _ => pure (some s!"a call of the subroutine '{n}'")
      | .methodCall _ o n _ | .withCall _ o n _ _ =>
        pure (if pureBuiltinMethod o.ann.self n then none else some s!"a call of the method '{n}'")
      | .ident _ pkg n => do
        -- a function called without parentheses (13.5.5)
        if pkg.isNone && locals.contains n then pure none
        else match ← calledFunc sid pkg n with
          | some (.func f fs) => subEffect fuel f fs
          | _ => pure none
      | .sysCall _ n _ =>
        pure (if pureSysFuns.contains n then none else some s!"a call of {n}")
      | .newObj .. | .newArray .. | .newCopy .. => pure (some "a 'new' expression")
      | _ => pure none
    if own.isSome then return own
    for c in e.children do
      if let some m ← exprEffect fuel sid locals c then return some m
    return none
termination_by structural fuel

/-- A part of the statement `s` of a function, in scope `sid`, that may
have a side effect (see `exprEffect`).  `auto`: the function is
automatic, so the variables of its blocks are too. -/
def stmtEffect (fuel : Nat) (sid : Nat) (auto : Bool) (locals : List String) (s : Stmt Ann) :
    SM (Option String) := do
  match fuel with
  | 0 => return some "calls nested too deeply"
  | fuel + 1 =>
    let ex (e : Expr Ann) := exprEffect fuel (some sid) locals e
    let exs (es : List (Expr Ann)) : SM (Option String) := do
      for e in es do
        if let some m ← ex e then return some m
      return none
    let write (l : Expr Ann) : SM (Option String) := do
      match lvalueRoot? l with
      | some n =>
        if locals.contains n then exs (lvalueOperands l)
        else return some s!"an assignment to '{n}'"
      | none => return some "an assignment to a variable that is not local to the function"
    match s with
    | .null | .brk | .cont => return none
    | .blocking l _ ctl r =>
      if ctl.isSome then return some "a timing control"
      if let some m ← write l then return some m
      ex r
    | .expr (.sysCall a n args) _ =>
      if printSysTasks.contains n then exs args
      else ex (.sysCall a n args)
    | .expr e _ => ex e
    | .ifStmt _ c t e =>
      if let some m ← ex c then return some m
      if let some m ← stmtEffect fuel sid auto locals t then return some m
      match e with
      | some e => stmtEffect fuel sid auto locals e
      | none => return none
    | .caseStmt _ _ _ e items =>
      if let some m ← ex e then return some m
      for it in items do
        let .mk ls b := it
        if let some m ← exs ls then return some m
        if let some m ← stmtEffect fuel sid auto locals b then return some m
      return none
    | .block _ par decls body =>
      if par.isSome then return some "a fork-join block"
      let mut locals := locals
      for d in decls do
        if let .var _ lt _ xs := d then
          for x in xs do
            if let some i := x.init then
              if let some m ← exprEffect fuel (some sid) locals i then return some m
            if auto || lt == some .automatic then locals := x.name :: locals
      for b in body do
        if let some m ← stmtEffect fuel sid auto locals b then return some m
      return none
    | .forLoop init c step body =>
      let mut locals := locals
      for i in init do
        match i with
        | .decl _ d =>
          if let some e := d.init then
            if let some m ← exprEffect fuel (some sid) locals e then return some m
          -- a loop variable declared in the loop is automatic (12.7.1)
          locals := d.name :: locals
        | .assign l r =>
          if let some m ← exprEffect fuel (some sid) locals r then return some m
          match lvalueRoot? l with
          | some n => if !locals.contains n then
              return some s!"an assignment to '{n}'"
          | none => return some "an assignment to a variable that is not local to the function"
      if let some c := c then
        if let some m ← exprEffect fuel (some sid) locals c then return some m
      for e in step do
        if let some m ← exprEffect fuel (some sid) locals e then return some m
      stmtEffect fuel sid auto locals body
    | .whileLoop c b | .doWhile b c | .repeatLoop c b =>
      if let some m ← ex c then return some m
      stmtEffect fuel sid auto locals b
    | .forever b => stmtEffect fuel sid auto locals b
    | .foreach arr vars b =>
      if let some m ← ex arr then return some m
      -- the loop variables are automatic (12.7.3)
      stmtEffect fuel sid auto (vars.filterMap id ++ locals) b
    | .ret _ (some e) => ex e
    | .ret _ none => return none
    | .nonblocking .. => return some "a nonblocking assignment"
    | .timed .. | .wait .. | .waitFork => return some "a timing control"
    | _ => return some "a statement that synthesis does not analyze"
termination_by structural fuel

/-- What a call of the function `f`, declared in scope `sid`, may do as a
side effect (see `exprEffect`), described, or `none`. -/
def subEffect (fuel : Nat) (f : Subroutine Ann) (sid : Nat) : SM (Option String) := do
  match fuel with
  | 0 => return some "calls nested too deeply"
  | fuel + 1 =>
    if f.isTask then return some s!"a call of the task '{f.name}'"
    if f.ports.any (·.dir != .input) then
      return some s!"a call of the function '{f.name}', which has an output, inout or ref argument"
    -- the default values of the arguments, evaluated for an omitted
    -- argument (13.5.3)
    for p in f.ports do
      if let some i := p.d.init then
        if let some m ← exprEffect fuel (some sid) [] i then
          return some (callEffect f.name m)
    let auto := f.lifetime == some .automatic
    let mut locals : List String := f.name :: f.ports.map (·.d.name)
    let mut statics : List String := []
    for d in f.decls do
      if let .var _ lt _ xs := d then
        for x in xs do
          if let some i := x.init then
            if let some m ← exprEffect fuel (some sid) locals i then
              return some (callEffect f.name m)
          if auto || lt == some .automatic then locals := x.name :: locals
          else if x.init.isNone then statics := x.name :: statics
    -- a static variable without an initializer that every call assigns
    -- before it reads it, by one of the assignments that the body starts
    -- with, keeps no state between calls (13.3.1)
    let mut seen : List (Expr Ann) := []
    for b in f.body do
      match b with
      | .blocking (.ident _ none n) .eq none r =>
        if statics.contains n && !(r :: seen).any (mentions n fuel) then
          locals := n :: locals
        seen := r :: seen
      | _ => break
    for b in f.body do
      if let some m ← stmtEffect fuel sid auto locals b then
        return some (callEffect f.name m)
    return none
termination_by structural fuel
end

/-- The first part with a possible side effect of the expressions `es`,
evaluated in the current scope (see `exprEffect`). -/
def effectOfList (es : List (Expr Ann)) : SM (Option String) := do
  for e in es do
    if let some m ← exprEffect effectFuel none [] e then return some m
  return none

/-- A statement or declaration of a covergroup that synthesis skips:
an error if the parts `es` that it skips have a side effect (19.3,
19.7, 19.8), else the warning `msg`.  `what` names the parts. -/
def skipCover (msg what clause : String) (es : List (Expr Ann)) : SM Unit := do
  match ← effectOfList es with
  | some x =>
    serr s!"{what} {x}, which may have a side effect: synthesis skips the statements of covergroups, so it would skip the side effect ({clause})"
  | none => swarn msg

/-- The construction `e` of a covergroup of type `ty`, which synthesis
skips: an error if the declaration of the covergroup has a part with a
possible side effect (`coverFx`), as the construction would let it
sample (19.3). -/
def skipCoverNew (ty : Ty) (e : Expr Ann) : SM Unit := do
  let .newObj .. := e | return
  let .cls k := ty | return
  if let some m := (← get).coverFx.get? k then
    serr s!"the covergroup '{k}' has {m}, which may have a side effect: synthesis skips the construction and the sampling of covergroups, so it would skip the side effect (19.3)"

/-- The constructions of covergroups in the initializer `e` of a variable
of another type, e.g. an array or a structure of covergroup handles: each
is skipped as the construction of a covergroup instance (19.3). -/
def skipCoverNews (fuel : Nat) (e : Expr Ann) : SM Unit := do
  match fuel with
  | 0 => serr "an initializer nested too deeply"
  | fuel + 1 =>
    if let .newObj _ _ args := e then
      if ← isCoverTy e.ann.self then
        skipCover "covergroup instances are ignored by synthesis (19)"
          "the construction of a covergroup has" "19.3" args
        skipCoverNew e.ann.self e
    for c in e.children do skipCoverNews fuel c
termination_by structural fuel

/-- Can a value of type `t` hold a covergroup handle: is it a covergroup
handle, or an unpacked array or a structure with one? -/
def tyHasCover : Nat → Ty → SM Bool
  | 0, _ => pure true
  | k + 1, t => do
    match t with
    | .cls c => return (← get).covers.contains c
    | .unpacked e _ => tyHasCover k e
    | .struct _ _ _ _ ms =>
      for (_, mt) in ms.toList do
        if ← tyHasCover k mt then return true
      return false
    | _ => return false

/-- The constructions of covergroups in the initializer `e` of a variable
of type `t` that is not a covergroup handle (19.3): only searched for if
`t` can hold a handle. -/
def skipCoverNewsIn (t : Ty) (e : Expr Ann) : SM Unit := do
  if ← tyHasCover aggFuel t then skipCoverNews effectFuel e

/-- The call of the method `n` of a covergroup, coverpoint or cross with
the arguments `args` (19.8), on an object with the operands `obj`
(`lvalueOperands`; none for a call on the type): `get_coverage` and
`get_inst_coverage` write their arguments (the numbers of covered bins
and of bins), which is not synthesized; the other methods are skipped,
with their arguments. -/
def skipCoverMethod (n : String) (obj args : List (Expr Ann)) : SM Unit := do
  if (n == "get_coverage" || n == "get_inst_coverage") && args.any (!· matches .empty _) then
    serr s!"the method '{n}' of a covergroup writes its arguments (the numbers of covered bins and of bins), which is not synthesized (19.8)"
  else
    skipCover s!"the method '{n}' of a covergroup is ignored by synthesis (19.8)"
      s!"the call of the method '{n}' of a covergroup has" "19.8" (obj ++ args)

/-- The expressions of the covergroup declaration `cg` that its
construction and sampling evaluate (19.3, 19.5, 19.6, 19.7): the default
values of its arguments and of the arguments of `sample`, the clocking
event, the options, the coverpoint and cross expressions, guards and
bins. -/
def coverDeclExprs (cg : Covergroup Ann) : List (Expr Ann) :=
  let ports := (cg.ports.getD []).filterMap (·.d.init)
  let ev := match cg.event with
    | .sample ps => ps.filterMap (·.d.init)
    | .clocking (.event evs) => evs.flatMap fun ev => ev.e :: ev.iff.toList
    | _ => []
  let rec sel : Nat → SelectExpr Ann → List (Expr Ann)
    | 0, _ => []
    | k + 1, s => match s with
      | .binsof _ _ _ i => i.getD []
      | .not s => sel k s
      | .and l r | .or l r => sel k l ++ sel k r
      | .withE _ s e m => sel k s ++ [e] ++ m.toList
      | .setExpr _ e m => e :: m.toList
      | .name .. => []
  let items := cg.items.flatMap fun
    | .option o => [o.value]
    | .point cp =>
      cp.e :: cp.iff.toList ++ cp.items.flatMap fun
        | .option o => [o.value]
        | .bins b =>
          b.iff.toList ++ ((b.array.bind id).toList) ++ match b.rhs with
            | .ranges is f => is ++ f.toList
            | .cpWith _ f => [f]
            | .setExpr e => [e]
            | .trans sets => sets.flatMap fun ts => ts.flatMap fun t =>
                t.items ++ (match t.rep with
                  | some (_, a, b) => a :: b.toList
                  | none => [])
            | .default | .defaultSeq => []
    | .cross x =>
      x.iff.toList ++ x.body.flatMap fun
        | .option o => [o.value]
        | .bins b => b.iff.toList ++ sel 64 b.sel
        | .func _ => []
  ports ++ ev ++ items

/-- Record the covergroup declaration `cg` (`noteCover`), and whether it
has a part with a possible side effect (`coverFx`), in the current
scope. -/
def noteCoverDecl (cg : Covergroup Ann) : SM Unit := do
  noteCover cg
  let .cls k := cg.ann.self | return
  if let some m ← effectOfList (coverDeclExprs cg) then
    modify fun s => { s with coverFx := s.coverFx.insert k m }

/-- Narrow the targets `bs` (each a whole value of width `wb`) to bits
`[off, off+w)`, clipped to the value. -/
def clip (bs : List LT) (off : Int) (w wb : Nat) : SM (List LT) := do
  let lo := max off 0
  let hi := min (off + w) wb
  if lo ≥ hi then return []
  let mut out := []
  for t in bs do
    match t.off with
    | .c lo0 =>
      out := out ++ [{ t with off := .c (lo0 + lo.toNat), w := (hi - lo).toNat,
                              voff := t.voff + (lo - off).toNat }]
    | .d .. => serr "nested variable selects in an lvalue are not synthesized"
  return out

/-- The default (0) value of the shape of `x`. -/
def defaultAgg (x : Agg Nat) : SM (Agg Nat) := do
  x.mapM aggFuel fun n => do zero (← wOf n)

/-- Bits `[off, off+w)` of `n`. -/
def bitsOf (n off w : Nat) : SM Nat := mk (.extract n off) w

/-- The `real` with the value of the `shortreal` `n`, which is exact
(IEEE 754 binary32 to binary64). -/
def widenReal (n : Nat) : SM Nat := do
  let sign ← bitsOf n 31 1
  let exp ← bitsOf n 23 8
  let man ← bitsOf n 0 23
  -- `man * 2^29` with the exponent `e`
  let pack (e m : Nat) : SM Nat := do mk (.concat [sign, e, m]) 64
  let man52 ← mk (.shift .shl (← resize man 52 false) (← cnst 29 6)) 52
  let normal ← pack (← mk (.bin .add (← resize exp 11 false) (← cnst 896 11)) 11) man52
  let special ← pack (← cnst 2047 11) man52
  -- zero, or a subnormal number `man * 2^-149`: the leading 1 at bit `k`
  let mut small ← pack (← zero 11) (← zero 52)
  for k in [0:23] do
    let m ← mk (.shift .shl (← resize man 52 false) (← cnst (52 - k) 6)) 52
    small ← muxN (← bitsOf man k 1) (← pack (← cnst (874 + k) 11) m) small
  let r ← muxN (← mk (.redAnd exp) 1) special normal
  muxN (← mk (.redOr exp) 1) r small

/-- The bits of the real (`shortreal` if `short`) nearest to the integral
value `n`, rounded to even in the case of a tie, as in constant
expressions and by `svsim`. -/
def intToReal (n : Nat) (signed short : Bool) : SM Nat := do
  let (e, p) := if short then (8, 24) else (11, 53)
  let bias := 2 ^ (e - 1) - 1
  let wn ← wOf n
  if wn > bias then
    serr s!"the conversion of an integral value of {wn} bits to a real type is not synthesized"
    return ← zero (e + p)
  let sign ← if signed then bitsOf n (wn - 1) 1 else zero1
  let abs ← muxN sign (← mk (.neg n) wn) n
  let nonzero ← mk (.redOr abs) 1
  -- shift the leading 1 to the top; there are at least two bits below the
  -- `p` bits of the significand
  let w := max wn (p + 2)
  let mut m ← resize abs w false
  let mut exp ← cnst (bias + w - 1) e
  for i in (List.range (Nat.log2 (w - 1) + 1)).reverse do
    let s := 2 ^ i
    let z ← notN (← mk (.redOr (← bitsOf m (w - s) s)) 1)
    m ← muxN z (← mk (.shift .shl m (← cnst s (i + 1))) w) m
    exp ← muxN z (← mk (.bin .sub exp (← cnst s e)) e) exp
  let guard ← bitsOf m (w - p - 1) 1
  let sticky ← mk (.redOr (← bitsOf m 0 (w - p - 1))) 1
  let odd ← bitsOf m (w - p) 1
  let up ← andN guard (← orN sticky odd)
  -- a carry out of the significand increments the exponent
  let wr := e + p - 1
  let r ← mk (.concat [exp, ← bitsOf m (w - p) (p - 1)]) wr
  let r ← mk (.bin .add r (← resize up wr false)) wr
  muxN nonzero (← mk (.concat [sign, r]) (wr + 1)) (← zero (wr + 1))

/-- The value `v` as a value for a target of the shape of `t`: if `t` is
a real, `v` is converted to its type (6.12.1, 10.7).  `signed` is the
signedness of an integral `v`. -/
def fitReal (t : Agg β) (signed : Bool) (v : Agg Nat) : SM (Agg Nat) := do
  let some (_, short) := realLeaf? t | return v
  let ofFloat (f : Float) : SM (Agg Nat) := do
    if short then return real32 (← cnst f.toFloat32.toBits.toNat 32)
    else return real64 (← cnst f.toBits.toNat 64)
  match realLeaf? v, v with
  | some (n, true), _ => if short then return v else return real64 (← widenReal n)
  | some (n, false), _ =>
    if !short then return v
    if let some c := ← constOf? n then return ← ofFloat (Float.ofBits c.toUInt64)
    serr "the conversion of a real value to shortreal is not synthesized"
    return real32 (← zero 32)
  | none, .leaf n =>
    if let some c := ← constOf? n then
      return ← ofFloat (Sim.Val.toReal (.bv ⟨← wOf n, c, 0⟩) signed)
    let r ← intToReal n signed short
    if short then return real32 r else return real64 r
  | none, _ => return v

/-- `==` of two reals of the same format (11.4.5, IEEE 754): NaN is not
equal to any value, and the two zeros are equal. -/
def eqReal (x y : Agg Nat) : SM Nat := do
  match realLeaf? x, realLeaf? y with
  | some (a, s1), some (b, s2) =>
    if s1 != s2 then serr "comparison of reals of different types"; return ← zero1
    let (w, m) := if s1 then (32, 23) else (64, 52)
    let nan ← andN (← mk (.redAnd (← bitsOf a m (w - 1 - m))) 1) (← mk (.redOr (← bitsOf a 0 m)) 1)
    let same ← andN (← mk (.cmp .eq a b) 1) (← notN nan)
    let zeros ← notN (← mk (.redOr (← bitsOf (← orN a b) 0 (w - 1))) 1)
    orN same zeros
  | _, _ => serr "comparison of a real with a value that is not a real"; zero1

/-- An unpacked array or structure of fixed size: a type whose values are
flattened (`Agg`). -/
def isFlatAgg : Ty → Bool
  | .unpacked _ (.range _) => true
  | .struct _ .struct false _ _ => true
  | _ => false

/-- A type with a member or an element that is an unpacked union.  The
members of an unpacked union are separate variables, so whether two of
them are equal is not known. -/
def hasUnpackedUnion (fuel : Nat) (t : Ty) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 => match t with
    | .unpacked e _ => hasUnpackedUnion fuel e
    | .struct _ .struct false _ ms => ms.toList.any fun (_, mt) => hasUnpackedUnion fuel mt
    | .struct _ _ false _ _ => true
    | _ => false

/-- A type with a member or an element of a real type. -/
def hasReal (fuel : Nat) (t : Ty) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 => match t with
    | .real _ => true
    | .unpacked e _ => hasReal fuel e
    | .struct _ _ false _ ms => ms.toList.any fun (_, mt) => hasReal fuel mt
    | _ => false

/-- Whether two aggregates of the same type are equal (7.2.2, 7.4.3,
11.4.5): 1 bit, the conjunction over the leaves. -/
def eqAgg (x y : Agg Nat) : SM Nat := do
  let xs := x.leaves aggFuel
  let ys := y.leaves aggFuel
  if xs.length != ys.length then
    serr "comparison of operands of different shapes"
    return ← zero1
  let mut r ← one1
  for (a, b) in xs.zip ys do
    let w := max (← wOf a) (← wOf b)
    r ← andN r (← mk (.cmp .eq (← resize a w false) (← resize b w false)) 1)
  return r

/-- The bits `b` of a value are x: these bits are arbitrary for model
checking, and 0 in constants (`noFree`); the other bits are those of
`a`, which is 0 where `b` is 1. -/
def fillX (a b : Nat) : SM Nat := do
  if (← isConst0 b) || (← get).noFree then return a
  orN a (← andN b (← freeNode (← wOf a)))

/-- The default value of type `t` (Table 7-1) in the shape of `x`, a value
of that type: 0 for 2-state types, x for 4-state types. -/
def defaultOf (fuel : Nat) (t : Ty) (x : Agg Nat) : SM (Agg Nat) := do
  let fuel + 1 := fuel | outOfFuel
  match t, x with
  | _, .leaf n =>
    let w ← wOf n
    return .leaf (← fillX (← zero w) (← if t.fs then cnst (Rtl.mask w) w else zero w))
  | .unpacked e _, .arr r es => return .arr r (← es.mapM (defaultOf fuel e))
  | .struct _ _ _ _ ms, .strct ns fs =>
    let mut out := #[]
    for ((_, mt), f) in ms.toList.toArray.zip fs do out := out.push (← defaultOf fuel mt f)
    return .strct ns out
  | _, _ => serr "a default value of this type is not synthesized"; return x
termination_by structural fuel

/-- The result, of type `t`, of a conditional operator on unpacked
operands whose condition is ambiguous (11.4.11): the operand if both are
equal.  Otherwise, arrays are combined element by element, where an
element that differs is the default value of its type (Table 7-1), and a
structure is the default value of its type. -/
def mergeAgg (t : Ty) (x y : Agg Nat) : SM (Agg Nat) := do
  if hasUnpackedUnion aggFuel t then
    serr "a conditional operator on unpacked unions with an x or z condition is not synthesized"
    return x
  if hasReal aggFuel t && !t.isReal then
    serr "a conditional operator on aggregates of reals with an x or z condition is not synthesized"
    return x
  if t.isReal then
    let eq ← eqReal x y
    return ← x.mapM aggFuel fun n => do muxN eq n (← zero (← wOf n))
  let pick (t : Ty) (x y : Agg Nat) : SM (Agg Nat) := do
    let eq ← eqAgg x y
    return (← Agg.zipM aggFuel (fun a b => muxN eq a b) x (← defaultOf aggFuel t x)).getD x
  match t, x, y with
  | .unpacked e _, .arr r xs, .arr _ ys => return .arr r (← (xs.zip ys).mapM fun (a, b) => pick e a b)
  | _, _, _ => pick t x y

/-- The truth value of a 4-state value (12.4): whether it is true (a bit is
1), and whether it is ambiguous (no bit is 1 and a bit is x). -/
def truthX (v : Nat × Nat) : SM (Nat × Nat) := do
  let t ← truth v.1
  return (t, ← andN (← notN t) (← truth v.2))

/-- Element `t` (a position) of `es`, leaf by leaf. -/
def amuxAgg (t : Nat) (es : List (Agg Nat)) : SM (Agg Nat) := do
  match es with
  | [] => return .leaf (← zero 1)
  | e0 :: _ =>
    -- the leaves of the elements, position by position
    let leaves := es.map (·.leaves aggFuel)
    let n := (e0.leaves aggFuel).length
    let mut outs : Array Nat := #[]
    for j in [0:n] do
      let col := leaves.map fun l => l[j]?.getD 0
      let w ← wOf (col.headD 0)
      outs := outs.push (← mk (.amux t col (← zero w)) w)
    -- rebuild the shape of the first element
    return (Agg.fill aggFuel e0 outs.toList).1

/-- The variables assigned by the step of a `for` loop. -/
def stepVars (step : List (Expr Ann)) : SM (List Nat) := do
  let mut out := []
  for x in step do
    let lhs? := match x with
      | .incDec _ _ l => some l
      | .assign _ _ l _ => some l
      | _ => none
    if let some (.ident _ s n) := lhs? then
      if let some (.var (.leaf v) _) ← lookup s n then out := out ++ [v]
  return out

namespace Lower

/-- An index expression without side effects (it may be evaluated twice). -/
def pureIdx (fuel : Nat) (e : Expr Ann) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match e with
    | .lit .. | .ident .. => true
    | .select _ b i => pureIdx fuel b && pureIdx fuel i
    | .range _ b m l => pureIdx fuel b && pureIdx fuel m && pureIdx fuel l
    | .indexed _ b st _ w => pureIdx fuel b && pureIdx fuel st && pureIdx fuel w
    | .member _ b _ | .unary _ _ b | .castSimple _ _ b | .castSign _ _ b | .castConst _ b => pureIdx fuel b
    | .binary _ _ l r => pureIdx fuel l && pureIdx fuel r
    | .cond _ c t f => pureIdx fuel c && pureIdx fuel t && pureIdx fuel f
    | _ => false

/-- Write the default member values (7.2.2) in the variable `ag` of type
`ty`; `v`: the value of all of it. -/
def writeDefaults (fuel : Nat) (ty : Ty) (ag : Agg Nat) (v : Option Sim.Val := none) : SM Unit := do
  let fuel + 1 := fuel | outOfFuel
  let leaf (var x : Nat) : SM Unit := do
    let w := (← varInfo var).width
    writeLeaf var (.c 0) w (← cnst x w) true (fresh := true)
  match v, ty, ag with
  | none, .unpacked et _, .arr _ es =>
    if et.hasDefault then for e in es do writeDefaults fuel et e
  | none, .struct _ .struct false _ ms, .strct _ fs =>
    for ((_, mt), d, f) in ms.toList.zip (ms.dflts.zip fs.toList) do
      writeDefaults fuel mt f (d.map (·.toVal))
  | none, _, _ =>
    if ty.hasDefault then serr s!"the default member values of type '{ty}' are not synthesized (7.2.2)"
  | some (.arr vs), .unpacked et _, .arr _ es =>
    for (x, e) in vs.toList.zip es.toList do writeDefaults fuel et e (some x)
  | some (.strct vs), .struct _ .struct false _ ms, .strct _ fs =>
    for ((_, mt), x, f) in ms.toList.zip (vs.toList.zip fs.toList) do
      writeDefaults fuel mt f (some x)
  | some (.bv x), _, .leaf var => leaf var (x.a &&& (x.a ^^^ x.b))  -- x is 0
  | some (.real r), _, _ =>
    match realLeaf? ag with
    | some (var, short) => leaf var (if short then r.toFloat32.toBits.toNat else r.toBits.toNat)
    | none => serr s!"a default member value of type '{ty}' is not synthesized (7.2.2)"
  | _, _, _ => serr s!"a default member value of type '{ty}' is not synthesized (7.2.2)"
termination_by structural fuel

mutual

/-- The variables denoted by `e` if it is a variable, or a chain of
selects with constant indices and members of one: an element is then read
without reading the whole aggregate. -/
def varPath (fuel : Nat) (e : Expr Ann) : SM (Option (Agg Nat)) := do
  let fuel + 1 := fuel | outOfFuel
  match e with
  | .ident _ s n =>
    match ← lookup s n with
    | some (.var ag _) => return some ag
    | _ => return none
  | .select _ b i =>
    if Sim.isScopeTy b.ann.self || !pureIdx 64 i then return none
    let .unpacked _ (.range _) := b.ann.self | return none
    let some (.arr r es) ← varPath fuel b | return none
    let iv ← cE fuel i
    let some v ← constOf? iv | return none
    let wiv ← wOf iv
    let k := if i.ann.final.signed then toInt v wiv else (v : Int)
    let p := Sim.arrPos (.range r) k
    return if p ≥ 0 then es[p.toNat]? else none
  | .member _ b f =>
    if Sim.isScopeTy b.ann.self then return none
    let some (.strct _ fs) ← varPath fuel b | return none
    match Sim.memberIndex b.ann.self f with
    | some (k, _) => return fs[k]?
    | none => return none
  | _ => return none
termination_by structural fuel

/-- Resolve a hierarchical name or a name of a generate block (23.6). -/
def hierEnt (fuel : Nat) (e : Expr Ann) : SM (Option Ent) := do
  let fuel + 1 := fuel | outOfFuel
  match e with
  | .ident _ s n =>
    match ← lookup s n with
    | some x => return some x
    | none =>
      if s.isSome then return none
      let st ← get
      return (upward st.scopes st.cur n).map Ent.scope
  | .member _ b f =>
    match ← hierEnt fuel b with
    | some (.scope sid) => return (← get).scopes[sid]?.bind (·.names.get? f)
    | _ => return none
  | .select _ b i =>
    let some k ← constIntOf fuel i | return none
    match b with
    | .ident _ s n => lookup s s!"{n}[{k}]"
    | .member _ bb f =>
      match ← hierEnt fuel bb with
      | some (.scope sid) => return (← get).scopes[sid]?.bind (·.names.get? s!"{f}[{k}]")
      | _ => return none
    | _ => return none
  | _ => return none
termination_by structural fuel

/-- The value of a constant integral expression. -/
def constIntOf (fuel : Nat) (e : Expr Ann) : SM (Option Int) := do
  let fuel + 1 := fuel | outOfFuel
  let n ← cE fuel e
  let wn ← wOf n
  match ← constOf? n with
  | some v => return some (if e.ann.final.signed then toInt v wn else v)
  | none => return none
termination_by structural fuel

/-- The value of an entity used as an expression of type `a`. -/
def entValue (fuel : Nat) (en : Ent) (a : Ann) (n : String) : SM (Agg Nat) := do
  let fuel + 1 := fuel | outOfFuel
  match en with
  | .var ag _ =>
    match ag with
    | .leaf v => return .leaf (← toFinalN (← readLeaf v) a)
    | ag => ag.mapM aggFuel readLeaf
  | .const ag _ _ =>
    match ag with
    | .leaf c => return .leaf (← toFinalN c a)
    | ag => return ag
  | .func f sid =>
    match ← callSub fuel f sid [] with
    | some (.leaf r) => return .leaf (← toFinalN r a)
    | some r => return r
    | none => return .leaf (← zero a.final.width)
  | .bad why =>
    serr s!"'{n}': {why}"
    return .leaf (← zero a.final.width)
  | .scope _ =>
    serr s!"'{n}' is not a value"
    return .leaf (← zero a.final.width)
termination_by structural fuel

/-- The value of an expression of any synthesized type at its final
type: a leaf for an integral type. -/
def cA (fuel : Nat) (e : Expr Ann) (elem := false) : SM (Agg Nat) := do
  let fuel + 1 := fuel | outOfFuel
  let a := e.ann
  if !elem && a.final.isIntegral then return .leaf (← cE fuel e)
  match e with
  | .ident _ s n =>
    match ← lookup s n with
    | some en => entValue fuel en a n
    | none =>
      serr s!"unknown identifier '{n}'"
      return .leaf (← zero 1)
  | .select _ b i =>
    if Sim.isScopeTy b.ann.self then
      match ← hierEnt fuel e with
      | some en => return ← entValue fuel en a (Sim.hierName e)
      | none => serr "unresolved hierarchical reference"; return .leaf (← zero 1)
    if let some ag ← varPath fuel e then return ← ag.mapM aggFuel readLeaf
    match ← cA fuel b, b.ann.self with
    | .arr r es, .unpacked _ (.range _) =>
      let iv ← cE fuel i
      match ← constOf? iv with
      | some v =>
        let wiv ← wOf iv
        let k := if i.ann.final.signed then toInt v wiv else (v : Int)
        let p := Sim.arrPos (.range r) k
        match (if p ≥ 0 then es[p.toNat]? else none) with
        | some x => return x
        | none => return ← defaultAgg (es[0]?.getD (.leaf 0))
      | none =>
        let neg := r.msb > r.lsb
        let (t, _) ← relIndex iv i.ann.final.signed r.msb neg (r.width - 1)
        return ← amuxAgg t es.toList
    | _, _ =>
      serr s!"select of a value of type '{b.ann.self}' is not synthesized"
      return .leaf (← zero 1)
  | .member _ b f =>
    if Sim.isScopeTy b.ann.self then
      match ← hierEnt fuel e with
      | some en => return ← entValue fuel en a (Sim.hierName e)
      | none => serr "unresolved hierarchical reference"; return .leaf (← zero 1)
    if let some ag ← varPath fuel e then return ← ag.mapM aggFuel readLeaf
    match ← cA fuel b, b.ann.self with
    | .strct _ fs, t =>
      match Sim.memberIndex t f with
      | some (k, _) => return (fs[k]?).getD (.leaf (← zero 1))
      | none => serr s!"no member '{f}'"; return .leaf (← zero 1)
    | _, _ => serr s!"member '{f}' is not synthesized"; return .leaf (← zero 1)
  | .cond _ c t f =>
    let (cn, cx) ← condX fuel c
    let mut tv ← cA fuel t
    let mut fv ← cA fuel f
    if let .real k := a.final then
      let to : Agg Nat := if k == .shortreal then real32 0 else real64 0
      tv ← fitReal to t.ann.final.signed tv
      fv ← fitReal to f.ann.final.signed fv
    match ← Agg.zipM aggFuel (fun x y => muxN cn x y) tv fv with
    | some r =>
      if ← isConst0 cx then return r
      let m ← mergeAgg a.final tv fv
      return (← Agg.zipM aggFuel (fun x y => muxN cx x y) m r).getD r
    | none => serr "conditional operator with operands of different shapes"; return tv
  | .pattern _ items => patternA fuel a.self items
  | .uconcat _ items =>
    let mut es := #[]
    for x in items do
      match ← cA fuel x, x.ann.self with
      | .arr _ ys, .unpacked .. => es := es ++ ys
      | v, _ => es := es.push v
    let r : Rng := ⟨0, (es.size : Int) - 1⟩
    return .arr r es
  | .call _ s n args =>
    match ← lookupFunc s n with
    | some (.func f sid) =>
      match ← callSub fuel f sid args with
      | some r => return r
      | none => return .leaf (← zero 1)
    | _ => serr s!"unknown function '{n}'"; return .leaf (← zero 1)
  | .methodCall a o n args =>
    if !Sim.isScopeTy o.ann.self then
      serr s!"the method '{n}' is not synthesized"; return .leaf (← zero 1)
    match ← hierEnt fuel (.member a o n) with
    | some (.func f sid) =>
      match ← callSub fuel f sid args with
      | some r => return r
      | none => return .leaf (← zero 1)
    | _ => serr s!"unknown function '{Sim.hierName o}.{n}'"; return .leaf (← zero 1)
  | .castPrimary _ _ x | .castConst _ x =>
    if a.final.isReal != x.ann.final.isReal then
      serr s!"casts from '{x.ann.final}' to '{a.final}' are not synthesized"
    cA fuel x
  | .lit _ l =>
    match (← get).mc.nondet, Sim.evalLit l a, a.final with
    | true, .real f, .real k =>
      if k == .shortreal then return real32 (← cnst f.toFloat32.toBits.toNat 32)
      else return real64 (← cnst f.toBits.toNat 64)
    | _, _, _ =>
      serr s!"expressions of type '{a.final}' are not synthesized"
      return .leaf (← zero 1)
  | .unary _ .minus x =>
    let v ← cA fuel x
    if !a.final.isReal || (realLeaf? v).isNone then
      serr s!"expressions of type '{a.final}' are not synthesized"
      return .leaf (← zero 1)
    -- the sign bit
    v.mapM aggFuel fun n => do
      let w ← wOf n
      mk (.bin .xor n (← cnst (2 ^ (w - 1)) w)) w
  | _ =>
    serr s!"expressions of type '{a.final}' are not synthesized"
    return .leaf (← zero 1)
termination_by structural fuel

/-- An assignment pattern of an unpacked type (10.9). -/
def patternA (fuel : Nat) (t : Ty) (items : List (Expr Ann)) : SM (Agg Nat) := do
  let fuel + 1 := fuel | outOfFuel
  let itemVal (x : Expr Ann) (et : Ty) : SM (Agg Nat) := do
    match ← cA fuel x with
    | .leaf n => return .leaf (← resize n (max 1 et.width) x.ann.final.signed)
    | v => return v
  match t with
  | .unpacked et (.range r) =>
    let dflt ← match ← allocShape fuel et with
      | some d => pure d
      | none => serr s!"assignment pattern of type '{t}'"; return .leaf (← zero 1)
    let mut es : Array (Agg Nat) := Array.replicate r.width dflt
    for it in items do
      if let .keyDefault _ x := it then
        let v ← itemVal x et
        es := Array.replicate r.width v
    let mut i := 0
    for it in items do
      match it with
      | .keyDefault .. => pure ()
      | .keyIndex _ (.typeArg ..) _ => pure ()
      | .keyIndex _ k x =>
        let some ki ← constIntOf fuel k | serr "non-constant index key in an assignment pattern"
        let p := Sim.arrPos (.range r) ki
        if p ≥ 0 && p.toNat < es.size then es := es.set! p.toNat (← itemVal x et)
      | .repl _ n xs =>
        let some k ← constIntOf fuel n | serr "non-constant replication in an assignment pattern"
        for _ in [0:k.toNat] do
          for x in xs do
            if i < es.size then es := es.set! i (← itemVal x et)
            i := i + 1
      | x =>
        if i < es.size then es := es.set! i (← itemVal x et)
        i := i + 1
    return .arr r es
  | .struct _ _ false _ ms =>
    let l := ms.toList
    let mut vals : Array (Agg Nat) := #[]
    for (_, mt) in l do
      match ← allocShape fuel mt with
      | some d => vals := vals.push d
      | none => serr s!"assignment pattern of type '{t}'"; return .leaf (← zero 1)
    for it in items do
      if let .keyDefault _ x := it then
        let mut j := 0
        for (_, mt) in l do
          vals := vals.set! j (← itemVal x mt)
          j := j + 1
    let mut i := 0
    for it in items do
      match it with
      | .keyDefault .. | .keyIndex _ (.typeArg ..) _ => pure ()
      | .keyMember _ n x =>
        match l.findIdx? (·.1 == n) with
        | some j => vals := vals.set! j (← itemVal x (l[j]!).2)
        | none => pure ()
      | x =>
        if h : i < l.length then vals := vals.set! i (← itemVal x (l[i]).2)
        i := i + 1
    return .strct (l.map (·.1)) vals
  | _ =>
    serr s!"assignment pattern of type '{t}' is not synthesized"
    return .leaf (← zero 1)
termination_by structural fuel

/-- A zero value of the shape of type `t`. -/
def allocShape (fuel : Nat) (t : Ty) : SM (Option (Agg Nat)) := do
  let fuel + 1 := fuel | outOfFuel
  match t.intInfo? with
  | some i => return some (.leaf (← zero i.width))
  | none =>
    match t with
    | .unpacked et (.range r) =>
      let some d ← allocShape fuel et | return none
      return some (.arr r (Array.replicate r.width d))
    | .struct _ _ false _ ms =>
      let mut fs := #[]
      for (_, ft) in ms.toList do
        let some d ← allocShape fuel ft | return none
        fs := fs.push d
      return some (.strct (ms.toList.map (·.1)) fs)
    | _ => return none
termination_by structural fuel

/-- The value of an integral expression at its final type. -/
def cE (fuel : Nat) (e : Expr Ann) : SM Nat := do
  let fuel + 1 := fuel | outOfFuel
  let a := e.ann
  let fw := a.final.width
  let some fi := a.final.intInfo? |
    serr s!"expressions of type '{a.final}' are not synthesized"
    zero 1
  if fi.width == 0 then
    serr "an expression of width 0"
    return ← zero 1
  match e with
  | .lit _ l =>
    match Sim.evalLit l a with
    | .bv x =>
      if x.b != 0 then
        if (← get).mc.nondet && !(← get).noFree then
          -- for model checking: the x and z bits are arbitrary values
          let w := max x.w 1
          let v ← cnst (x.a &&& (Rtl.mask x.w ^^^ x.b)) w
          let n ← orN (← andN (← freeNode w) (← cnst x.b w)) v
          return ← resize n fw a.final.signed
        swarn "x and z bits of constants are don't-care values, synthesized as 0"
      cnst (x.a &&& (Rtl.mask x.w ^^^ x.b)) (max x.w 1) >>= fun n => resize n fw a.final.signed
    | _ => serr "a constant of this type is not synthesized"; zero fw
  | .ident _ s n =>
    match ← lookup s n with
    | some en =>
      match ← entValue fuel en a n with
      | .leaf x => resize x fw a.final.signed
      | _ => serr s!"'{n}' is not an integral value"; zero fw
    | none =>
      -- an enum name (6.19)
      let items := match a.self with
        | .enum _ _ is => is
        | .packedArr (.enum _ _ is) _ => is
        | _ => []
      match items.lookup n with
      | some v =>
        if isEnumXZValue v then serr "enum names with x or z values"
        toFinalN (← cnst (ofInt v a.self.width) (max a.self.width 1)) a
      | none =>
        serr s!"unknown identifier '{n}'"
        zero fw
  | .select _ b i =>
    if Sim.isScopeTy b.ann.self then
      match ← hierEnt fuel e with
      | some en =>
        match ← entValue fuel en a (Sim.hierName e) with
        | .leaf x => return ← resize x fw a.final.signed
        | _ => serr "not an integral value"; return ← zero fw
      | none => serr s!"unresolved hierarchical reference '{Sim.hierName e}'"; return ← zero fw
    match b.ann.self with
    | .unpacked .. =>
      match ← cA fuel e true with
      | .leaf x => toFinalN x a
      | _ => serr "not an integral value"; zero fw
    | .string => serr "strings are not synthesized"; zero fw
    | bt =>
      let nb ← resize (← cE fuel b) (max bt.width 1) bt.signed
      let sw := max a.self.width 1
      let iv ← cE fuel i
      match ← constOf? iv with
      | some v =>
        let wiv ← wOf iv
        let k := if i.ann.final.signed then toInt v wiv else (v : Int)
        match Sim.selLayout bt k with
        | some (off, ew) => toFinalN (← extractPad nb off (max ew 1)) a
        | none => toFinalN (← zero sw) a
      | none =>
        let (r, ew) := Sim.leadDim bt
        let neg := !(r.msb ≥ r.lsb)
        let (t, ok) ← relIndex iv i.ann.final.signed r.lsb neg (r.width - 1)
        let sh ← scaleIdx t ew
        let shifted ← mk (.shift .lshr nb sh) (← wOf nb)
        let x ← extractPad shifted 0 sw
        toFinalN (← muxN ok x (← zero sw)) a
  | .range _ b m l =>
    match b.ann.self with
    | .unpacked .. => serr "slices of unpacked arrays are not synthesized"; zero fw
    | bt =>
      let nb ← resize (← cE fuel b) (max bt.width 1) bt.signed
      let some mi ← constIntOf fuel m | serr "non-constant part-select bounds"; zero fw
      let some li ← constIntOf fuel l | serr "non-constant part-select bounds"; zero fw
      let (off, w) := Sim.rangeLayout bt mi li
      toFinalN (← extractPad nb off (max w 1)) a
  | .indexed _ b st up wd =>
    match b.ann.self with
    | .unpacked .. => serr "slices of unpacked arrays are not synthesized"; zero fw
    | bt =>
      let nb ← resize (← cE fuel b) (max bt.width 1) bt.signed
      let some w ← constIntOf fuel wd | serr "non-constant width of an indexed part-select"; zero fw
      let (r, ew) := Sim.leadDim bt
      let sv ← cE fuel st
      let sw := max a.self.width 1
      match ← constOf? sv with
      | some v =>
        let wsv ← wOf sv
        let s := if st.ann.final.signed then toInt v wsv else (v : Int)
        let (m, l) := if up then (s + w - 1, s) else (s, s - w + 1)
        let (m, l) := if r.msb ≥ r.lsb then (m, l) else (l, m)
        let (off, ww) := Sim.rangeLayout bt m l
        toFinalN (← extractPad nb off (max ww 1)) a
      | none =>
        -- the lowest index of the slice
        let wsv ← wOf sv
        let lowIdx ← if up then pure sv else do
          let wv := wsv + 2
          let x ← resize sv wv st.ann.final.signed
          mk (.bin .sub x (← cnst (ofInt (w - 1) wv) wv)) wv
        let lowSigned := st.ann.final.signed || !up
        let (t, _) ← if r.msb ≥ r.lsb then relIndex lowIdx lowSigned r.lsb false (r.width - 1)
          else do
            -- ascending range: the offset of the highest index
            let wv := (← wOf lowIdx) + 2
            let x ← resize lowIdx wv lowSigned
            let hi ← mk (.bin .add x (← cnst (ofInt (w - 1) wv) wv)) wv
            relIndex hi true r.lsb true (r.width - 1)
        -- a negative offset reads 0
        let wt ← wOf t
        let nonneg ← notN (← mk (.extract t (wt - 1)) 1)
        let sh ← scaleIdx t ew
        let shifted ← mk (.shift .lshr nb sh) (← wOf nb)
        let x ← extractPad shifted 0 sw
        toFinalN (← muxN nonneg x (← zero sw)) a
  | .member _ b f =>
    if Sim.isScopeTy b.ann.self then
      match ← hierEnt fuel e with
      | some en =>
        match ← entValue fuel en a (Sim.hierName e) with
        | .leaf x => return ← resize x fw a.final.signed
        | _ => serr "not an integral value"; return ← zero fw
      | none => serr s!"unresolved hierarchical reference '{Sim.hierName e}'"; return ← zero fw
    match b.ann.self with
    | t@(.struct _ _ true _ _) =>
      let nb ← resize (← cE fuel b) (max t.width 1) false
      match Sim.memberLayout t f with
      | some (off, w, _) => toFinalN (← extractPad nb off (max w 1)) a
      | none => serr s!"no member '{f}'"; zero fw
    | .struct _ _ false _ _ =>
      match ← cA fuel e true with
      | .leaf x => toFinalN x a
      | _ => serr "not an integral value"; zero fw
    | t => serr s!"member '{f}' of type '{t}' is not synthesized"; zero fw
  | .unary _ op x =>
    let v ← cE fuel x
    if op.isArith then
      let bv ← resize v fw a.final.signed
      match op with
      | .minus => mk (.neg bv) fw
      | .bnot => mk (.not bv) fw
      | _ => return bv
    else
      let r ← match op with
        | .lnot => do notN (← truth v)
        | .redAnd => mk (.redAnd v) 1
        | .redNand => do notN (← mk (.redAnd v) 1)
        | .redOr => mk (.redOr v) 1
        | .redNor => do notN (← mk (.redOr v) 1)
        | .redXor => mk (.redXor v) 1
        | .redXnor => do notN (← mk (.redXor v) 1)
        | _ => zero1
      toFinalN r a
  | .binary _ op l r => binary fuel op l r a
  | .cond _ c t f =>
    if (← get).mc.nondet && (← hasX fuel c) then
      let (v, x) ← cX fuel e
      return ← fillX v x
    let cn ← truth (← cE fuel c)
    let tv ← resize (← cE fuel t) fw a.final.signed
    let ev ← resize (← cE fuel f) fw a.final.signed
    muxN cn tv ev
  | .inside _ x set =>
    let xv ← cE fuel x
    let wx ← wOf xv
    let sg := x.ann.final.signed
    let mut res ← zero1
    for it in set do
      let r ← match it with
        | .rangeItem _ lo hi => do
          let ge ← if lo matches .dollar _ then one1 else do
            let lv ← resize (← cE fuel lo) wx sg
            notN (← mk (.cmp (if sg then .slt else .ult) xv lv) 1)
          let le ← if hi matches .dollar _ then one1 else do
            let hv ← resize (← cE fuel hi) wx sg
            notN (← mk (.cmp (if sg then .slt else .ult) hv xv) 1)
          andN ge le
        | it => wildEqItem fuel xv it
      res ← orN res r
    toFinalN res a
  | .concat _ es =>
    if a.self matches .string then serr "strings are not synthesized"; return ← zero fw
    let mut parts := #[]
    for x in es do
      if x.ann.self.width > 0 || x.ann.final.width > 0 then
        parts := parts.push (← cE fuel x)
    if parts.isEmpty then return ← zero fw
    let total ← parts.foldlM (fun s p => do return s + (← wOf p)) 0
    toFinalN (← mk (.concat parts.toList) total) a
  | .repl _ n es =>
    let some k ← constIntOf fuel n | serr "non-constant replication count"; zero fw
    let mut parts := #[]
    for x in es do parts := parts.push (← cE fuel x)
    if parts.isEmpty || k ≤ 0 then return ← zero fw
    let total ← parts.foldlM (fun s p => do return s + (← wOf p)) 0
    let one ← mk (.concat parts.toList) total
    toFinalN (← mk (.repl k.toNat one) (k.toNat * total)) a
  | .call _ s n args =>
    if n == "$signed" || n == "$unsigned" then return ← sysFun fuel n args a
    match ← lookupFunc s n with
    | some (.func f sid) =>
      match ← callSub fuel f sid args with
      | some (.leaf r) => toFinalN (← resize r (max a.self.width 1) f.ann.self.signed) a
      | _ => serr s!"function '{n}' has no integral result"; zero fw
    | _ =>
      serr s!"unknown or unsupported function '{n}'"
      zero fw
  | .sysCall _ n args =>
    -- for model checking: a call with constant arguments is evaluated
    -- with 4-state values, as by the Verilog front end ($isunknown('x))
    match (← get).mc.nondet, constFold4 e with
    | true, some v => cnst v a.final.width
    | _, _ => sysFun fuel n args a
  | .castSimple _ _ x | .castPrimary _ _ x =>
    if !x.ann.final.isIntegral then serr "casts of non-integral values are not synthesized"; return ← zero fw
    let v ← cE fuel x
    toFinalN (← resize v (max a.self.width 1) x.ann.final.signed) a
  | .castSign _ _ x =>
    let v ← cE fuel x
    toFinalN (← resize v (max a.self.width 1) x.ann.final.signed) a
  | .castConst _ x =>
    let v ← cE fuel x
    resize v fw a.final.signed
  | .pattern _ items => toFinalN (← patternPacked fuel a.self items) a
  | .incDec _ op x =>
    let (old, new) ← incDecE fuel op x
    let pre := op == IncDec.preInc || op == IncDec.preDec
    toFinalN (← resize (if pre then new else old)
      (max x.ann.self.width 1) x.ann.self.signed) { a with self := x.ann.self }
  | .assign _ op l r =>
    let v ← assignOpE fuel l op r true
    toFinalN (← resize v (max l.ann.self.width 1) l.ann.self.signed) { a with self := l.ann.self }
  | .stream _ left sl items =>
    let k ← match sl with
      | .empty _ => pure (some 1)
      | .typeArg sa _ => pure (some sa.self.width)
      | x => do
        -- a type name, or a constant
        let isVal := match x with
          | .ident sa _ _ => sa.self.isIntegral && sa.final.isIntegral && sa.self.width != 32
          | _ => true
        let _ := isVal
        match ← constIntOf fuel x with
        | some v => pure (some v.toNat)
        | none => pure none
    let some k := k | serr "streaming concatenation with a non-constant slice size"; zero fw
    let mut parts := #[]
    for x in items do
      if !x.ann.final.isIntegral then
        serr "streaming of unpacked values is not synthesized"; return ← zero fw
      parts := parts.push (← cE fuel x)
    if parts.isEmpty then return ← zero fw
    let total ← parts.foldlM (fun s p => do return s + (← wOf p)) 0
    let bits ← mk (.concat parts.toList) total
    -- right-to-left streaming reverses the order of the slices (11.4.14.2)
    let bits ← if left && k > 0 then do
        let mut sl : Array Nat := #[]
        let mut pos := 0
        for _ in [0:total / k + 1] do
          if pos < total then
            let len := min k (total - pos)
            sl := sl.push (← mk (.extract bits (total - pos - len)) len)
            pos := pos + len
        mk (.concat sl.reverse.toList) total
      else pure bits
    let tw := max a.self.width 1
    let v ← if total < tw then mk (.concat [bits, ← zero (tw - total)]) tw
      else if total > tw then mk (.extract bits (total - tw)) tw else pure bits
    toFinalN v a
  | .methodCall _ o n args =>
    if Sim.isScopeTy o.ann.self then
      -- a subroutine of an interface instance, through a port or a
      -- hierarchical name (25.7)
      match ← hierEnt fuel (.member a o n) with
      | some (.func f sid) =>
        match ← callSub fuel f sid args with
        | some (.leaf r) => toFinalN (← resize r (max a.self.width 1) f.ann.self.signed) a
        | _ => serr s!"function '{n}' has no integral result"; zero fw
      | _ => serr s!"unknown function '{Sim.hierName o}.{n}'"; zero fw
    else serr s!"the method '{n}' is not synthesized"; zero fw
  | .uconcat .. | .newObj .. | .newArray .. | .newCopy .. =>
    serr "dynamic objects are not synthesized"; zero fw
  | .tagged .. | .matchPat .. | .patVar .. | .patWild _ | .guarded .. =>
    serr "tagged unions and pattern matching are not synthesized (11.9, 12.6)"; zero fw
  | .withCall .. => serr "array methods with 'with' are not synthesized (7.12)"; zero fw
  | _ => serr "expression not synthesized"; zero fw
termination_by structural fuel

/-- Whether the 4-state value of `e` has x or z bits that `cX` tracks: a
constant with x or z bits is an operand of `e`. -/
def hasX (fuel : Nat) (e : Expr Ann) : SM Bool := do
  let fuel + 1 := fuel | outOfFuel
  if let some v ← labelBV fuel e then return v.b != 0
  match e with
  | .cond _ c t f => return (← hasX fuel c) || (← hasX fuel t) || (← hasX fuel f)
  | .unary _ .lnot x | .unary _ .bnot x => hasX fuel x
  | .binary _ .land l r | .binary _ .lor l r | .binary _ .band l r | .binary _ .bor l r
  | .binary _ .bxor l r | .binary _ .eq l r | .binary _ .neq l r =>
    if !l.ann.final.isIntegral || !r.ann.final.isIntegral then return false
    return (← hasX fuel l) || (← hasX fuel r)
  | _ => return false
termination_by structural fuel

/-- The 4-state value of an integral expression at its final type: the
bits that are 1, and the bits that are x or z.  Variables are 2-state;
the x and z bits are those of constants, and they are tracked through the
operators in `hasX`. -/
def cX (fuel : Nat) (e : Expr Ann) : SM (Nat × Nat) := do
  let fuel + 1 := fuel | outOfFuel
  let a := e.ann
  let sg := a.final.signed
  let fw := max a.final.width 1
  if !(← hasX fuel e) then return (← resize (← cE fuel e) fw sg, ← zero fw)
  if let some v ← labelBV fuel e then
    let v := v.resize fw sg
    return (← cnst (v.a &&& (Rtl.mask fw ^^^ v.b)) fw, ← cnst v.b fw)
  let sub (x : Expr Ann) (w : Nat) (sg : Bool) : SM (Nat × Nat) := do
    let (v, b) ← cX fuel x
    return (← resize v w sg, ← resize b w sg)
  -- the 1-bit result that is 1 if `t`, 0 if `f`, and x otherwise
  let bit (t f : Nat) : SM (Nat × Nat) := do
    return (← toFinalN t a, ← toFinalN (← notN (← orN t f)) a)
  match e with
  | .cond _ c t f =>
    let (cn, cx) ← condX fuel c
    let (tv, tx) ← sub t fw sg
    let (fv, fx) ← sub f fw sg
    -- ambiguous: a bit is kept if it is the same in both (Table 11-20)
    let mx ← orN (← orN tx fx) (← mk (.bin .xor tv fv) fw)
    let mv ← andN (← andN tv fv) (← notN mx)
    return (← muxN cx mv (← muxN cn tv fv), ← muxN cx mx (← muxN cn tx fx))
  | .unary _ .lnot x =>
    let (t, x) ← truthX (← cX fuel x)
    bit (← notN (← orN t x)) t
  | .unary _ _ x =>
    let (v, b) ← sub x fw sg
    return (← notN (← orN v b), b)
  | .binary _ op l r =>
    if op == .land || op == .lor then
      let (t1, x1) ← truthX (← cX fuel l)
      let (t2, x2) ← truthX (← cX fuel r)
      let f1 ← notN (← orN t1 x1)
      let f2 ← notN (← orN t2 x2)
      if op == .land then bit (← andN t1 t2) (← orN f1 f2)
      else bit (← orN t1 t2) (← andN f1 f2)
    else if op == .eq || op == .neq then
      let w := max (max l.ann.final.width r.ann.final.width) 1
      let sg := l.ann.final.signed && r.ann.final.signed
      let (v1, b1) ← sub l w sg
      let (v2, b2) ← sub r w sg
      let b ← orN b1 b2
      -- different if two known bits differ, equal if all bits are known
      -- and none differs
      let ne ← truth (← andN (← mk (.bin .xor v1 v2) w) (← notN b))
      let eq ← notN (← orN ne (← truth b))
      if op == .eq then bit eq ne else bit ne eq
    else
      let (v1, b1) ← sub l fw sg
      let (v2, b2) ← sub r fw sg
      let b ← orN b1 b2
      match op with
      | .band =>
        -- 0 if a bit is 0, 1 if both are 1
        let v ← andN v1 v2
        return (v, ← andN (← andN (← orN v1 b1) (← orN v2 b2)) (← notN v))
      | .bor =>
        let v ← orN v1 v2
        return (v, ← andN b (← notN v))
      | _ => return (← andN (← mk (.bin .xor v1 v2) fw) (← notN b), b)
  | _ => serr "internal error: x bits of this expression are not tracked"; return (← zero fw, ← zero fw)
termination_by structural fuel

/-- The condition of a conditional operator (11.4.11): whether it is
true, and whether it is ambiguous, for model checking; in synthesis, x and
z bits are don't-care values, and no condition is ambiguous. -/
def condX (fuel : Nat) (c : Expr Ann) : SM (Nat × Nat) := do
  let fuel + 1 := fuel | outOfFuel
  if (← get).mc.nondet && (← hasX fuel c) then truthX (← cX fuel c)
  else return (← truth (← cE fuel c), ← zero1)
termination_by structural fuel

/-- `x ==? item` (11.4.6) for a set member of `inside`: x and z bits of a
constant item are wildcards. -/
def wildEqItem (fuel : Nat) (xv : Nat) (it : Expr Ann) : SM Nat := do
  let fuel + 1 := fuel | outOfFuel
  let wx ← wOf xv
  match litBV? it with
  | some y =>
    let y := y.resize wx false
    let care := Rtl.mask wx ^^^ y.b
    let cm ← cnst care wx
    let l ← andN xv cm
    mk (.cmp .eq l (← cnst (y.a &&& care) wx)) 1
  | none =>
    let iv ← resize (← cE fuel it) wx false
    mk (.cmp .eq xv iv) 1
termination_by structural fuel

/-- Binary operators (11.4), as `svsim` evaluates them. -/
def binary (fuel : Nat) (op : BinOp) (l r : Expr Ann) (a : Ann) : SM Nat := do
  let fuel + 1 := fuel | outOfFuel
  let f := a.final
  let w := max f.width 1
  if op.isArith then
    let x ← resize (← cE fuel l) w f.signed
    let y ← resize (← cE fuel r) w f.signed
    match op with
    | .add => mk (.bin .add x y) w
    | .sub => mk (.bin .sub x y) w
    | .mul => mk (.bin .mul x y) w
    | .div => mk (.bin (if f.signed then .sdiv else .udiv) x y) w
    | .mod => mk (.bin (if f.signed then .smod else .umod) x y) w
    | .band => mk (.bin .and x y) w
    | .bor => mk (.bin .or x y) w
    | .bxor => mk (.bin .xor x y) w
    | _ => do notN (← mk (.bin .xor x y) w)
  else if op.isCompare then
    if (l.ann.final.isReal || r.ann.final.isReal) && (op == .eq || op == .neq) then
      -- shortreal if both are, and otherwise real
      let short := l.ann.final == .real .shortreal && r.ann.final == .real .shortreal
      let to : Agg Nat := if short then real32 0 else real64 0
      let x ← fitReal to l.ann.final.signed (← cA fuel l)
      let y ← fitReal to r.ann.final.signed (← cA fuel r)
      let eq ← eqReal x y
      return ← toFinalN (← if op == .neq then notN eq else pure eq) a
    if isFlatAgg l.ann.final && isFlatAgg r.ann.final then
      -- unpacked arrays and structures (7.2.2, 7.4.3)
      if hasUnpackedUnion aggFuel l.ann.final then
        serr "the comparison of values with unpacked unions is not synthesized"
        return ← zero f.width
      if hasReal aggFuel l.ann.final then
        serr "the comparison of aggregates of reals is not synthesized"
        return ← zero f.width
      let eq ← eqAgg (← cA fuel l) (← cA fuel r)
      return ← toFinalN (← if op == .neq || op == .caseNeq then notN eq else pure eq) a
    if (op == .caseEq || op == .caseNeq) && (← get).mc.nondet then
      -- for model checking: a comparison of constants is evaluated with
      -- 4-state values, as by the Verilog front end
      if let some v := constFold4 (.binary (Ann.same a.self) op l r) then
        return ← toFinalN (← cnst v 1) a
    if (op == .caseEq || op == .caseNeq) && (← get).mc.nondet &&
        ((litBV? l).any (·.b != 0) || (litBV? r).any (·.b != 0)) then
      -- for model checking: a 2-state value is not identical to a
      -- constant with x or z bits
      return ← toFinalN (← cnst (if op == .caseEq then 0 else 1) 1) a
    let lv ← cE fuel l
    let rv ← cE fuel r
    let wl ← wOf lv
    let wr ← wOf rv
    let ww := max wl wr
    let sg := l.ann.final.signed && r.ann.final.signed
    let x ← resize lv ww sg
    let y ← resize rv ww sg
    let res ← match op with
      | .eq | .caseEq => mk (.cmp .eq x y) 1
      | .neq | .caseNeq => do notN (← mk (.cmp .eq x y) 1)
      | .wildEq | .wildNeq => do
        let eq ← match litBV? r with
          | some yb =>
            let yb := yb.resize ww sg
            let care := Rtl.mask ww ^^^ yb.b
            let cm ← cnst care ww
            mk (.cmp .eq (← andN x cm) (← cnst (yb.a &&& care) ww)) 1
          | none => mk (.cmp .eq x y) 1
        if op == .wildEq then pure eq else notN eq
      | .lt => mk (.cmp (if sg then .slt else .ult) x y) 1
      | .le => mk (.cmp (if sg then .sle else .ule) x y) 1
      | .gt => mk (.cmp (if sg then .slt else .ult) y x) 1
      | _ => mk (.cmp (if sg then .sle else .ule) y x) 1
    if (op == .caseEq || op == .caseNeq) && ((litBV? l).any (·.b != 0) || (litBV? r).any (·.b != 0)) then
      swarn "=== and !== with x or z bits compare 2-state values in synthesis"
    toFinalN res a
  else if op.isLogical then
    let tl ← truth (← cE fuel l)
    let tr ← truth (← cE fuel r)
    let res ← match op with
      | .land => andN tl tr
      | .lor => orN tl tr
      | .implies => do orN (← notN tl) tr
      | _ => do notN (← mk (.bin .xor tl tr) 1)
    toFinalN res a
  else
    let x ← resize (← cE fuel l) w f.signed
    let n ← cE fuel r
    match op with
    | .pow => mk (.pow f.signed r.ann.final.signed x n) w
    | .shl | .ashl => mk (.shift .shl x n) w
    | .shr => mk (.shift .lshr x n) w
    | _ => mk (.shift (if f.signed then .ashr else .lshr) x n) w
termination_by structural fuel

/-- An assignment pattern of a packed type (10.9), as a vector of the
type `t`. -/
def patternPacked (fuel : Nat) (t : Ty) (items : List (Expr Ann)) : SM Nat := do
  let fuel + 1 := fuel | outOfFuel
  let itemVal (x : Expr Ann) (et : Ty) : SM Nat := do
    resize (← cE fuel x) (max et.width 1) x.ann.final.signed
  match t with
  | .struct _ k true _ ms =>
    let l := ms.toList
    let mut vals : Array Nat := #[]
    for (_, mt) in l do vals := vals.push (← zero mt.width)
    -- the members in the order in which they are set
    let mut ord : Array Nat := #[]
    for it in items do
      if let .keyDefault _ x := it then
        let mut j := 0
        for (_, mt) in l do
          vals := vals.set! j (← itemVal x mt)
          ord := ord.push j
          j := j + 1
    -- type keys (10.9.2): the members of that type, before member keys
    for it in items do
      if let .keyIndex _ (.typeArg kt _) x := it then
        let mut j := 0
        for (_, mt) in l do
          if decide (mt = kt.self) then
            vals := vals.set! j (← itemVal x mt)
            ord := ord.push j
          j := j + 1
    let mut i := 0
    for it in items do
      match it with
      | .keyDefault .. | .keyIndex _ (.typeArg ..) _ => pure ()
      | .keyMember _ n x =>
        match l.findIdx? (·.1 == n) with
        | some j =>
          vals := vals.set! j (← itemVal x (l[j]!).2)
          ord := ord.push j
        | none => pure ()
      | x =>
        if h : i < l.length then
          vals := vals.set! i (← itemVal x (l[i]).2)
          ord := ord.push i
        i := i + 1
    if k == .struct then return ← mk (.concat vals.toList) (max t.width 1)
    -- the members of a union share the bits from the LSB (7.3.1): a
    -- member set later overrides the ones set before it
    let w := max t.width 1
    let mut acc ← zero w
    for j in ord do
      let mw := max (l.getD j ("", t)).2.width 1
      let v := vals.getD j acc
      acc ← if mw ≥ w then resize v w false
        else mk (.concat [← mk (.extract acc mw) (w - mw), v]) w
    return acc
  | t =>
    let (r, ew) := Sim.leadDim t
    let n := r.width
    let et := Ty.bv ew false t.fs
    let mut es : Array Nat := Array.replicate n (← zero ew)
    for it in items do
      if let .keyDefault _ x := it then
        es := Array.replicate n (← itemVal x et)
    for it in items do
      if let .keyIndex _ (.typeArg kt _) x := it then
        if decide (kt.self = et) then es := Array.replicate n (← itemVal x et)
    let mut i := 0
    for it in items do
      match it with
      | .keyDefault .. | .keyIndex _ (.typeArg ..) _ => pure ()
      | .keyIndex _ k x =>
        let some ki ← constIntOf fuel k | serr "non-constant index key in an assignment pattern"
        let p := if r.msb ≥ r.lsb then r.msb - ki else ki - r.msb
        if p ≥ 0 && p.toNat < n then es := es.set! p.toNat (← itemVal x et)
      | x =>
        if i < n then es := es.set! i (← itemVal x et)
        i := i + 1
    if es.isEmpty then return ← zero (max t.width 1)
    mk (.concat es.toList) (n * max ew 1)
termination_by structural fuel

/-- System functions (Clause 20) that synthesize to logic or constants. -/
def sysFun (fuel : Nat) (n : String) (args : List (Expr Ann)) (a : Ann) : SM Nat := do
  let fuel + 1 := fuel | outOfFuel
  let fw := max a.final.width 1
  let arg0 := args.headD (.empty a)
  match n with
  | "$signed" | "$unsigned" =>
    let v ← cE fuel arg0
    toFinalN (← resize v (max a.self.width 1) arg0.ann.final.signed) a
  | "$clog2" =>
    let v ← cE fuel arg0
    match ← constOf? v with
    | some x => toFinalN (← cnst (clog2 x) (max a.self.width 1)) a
    | none => serr "$clog2 of a non-constant value"; zero fw
  | "$bits" => toFinalN (← cnst (Sim.bitsOf arg0.ann.self) (max a.self.width 1)) a
  | "$countones" => toFinalN (← resize (← popCount (← cE fuel arg0)) (max a.self.width 1) false) a
  | "$onehot" | "$onehot0" =>
    let c ← popCount (← cE fuel arg0)
    let wc ← wOf c
    let r ← if n == "$onehot" then mk (.cmp .eq c (← cnst 1 wc)) 1
      else mk (.cmp .ule c (← cnst 1 wc)) 1
    toFinalN r a
  | "$isunknown" => toFinalN (← zero1) a
  | "$past" | "$rose" | "$fell" | "$stable" | "$changed" | "$sampled" =>
    -- the sampled value functions (16.9.3), in assertions: registers
    if !(← get).inAssert then
      serr s!"the system function {n} is not synthesized outside of assertions"
      return ← zero fw
    let v ← resize (← cE fuel arg0) (max arg0.ann.self.width 1) arg0.ann.final.signed
    if n == "$past" then
      if args.length > 2 then
        serr "$past with a gating expression or a clocking event is not supported"
        return ← zero fw
      let k ← match args[1]? with
        | some d => do
          match ← constIntOf fuel d with
          | some k => if k ≥ 0 then pure k.toNat else do serr "$past with a negative number of ticks"; pure 1
          | none => serr "$past with a non-constant number of ticks"; pure 1
        | none => pure 1
      return ← toFinalN (← resize (← pastOf v k) (max a.self.width 1) arg0.ann.final.signed) a
    if args.length > 1 then
      serr s!"{n} with a clocking event is not supported"
      return ← zero fw
    if n == "$sampled" then return ← toFinalN (← resize v (max a.self.width 1) arg0.ann.final.signed) a
    let r ← match n with
      | "$rose" | "$fell" => do
        let b ← if (← wOf v) == 1 then pure v else mk (.extract v 0) 1
        let pb ← pastOf b 1
        if n == "$rose" then andN b (← notN pb) else andN (← notN b) pb
      | _ => do
        let eq ← mk (.cmp .eq v (← pastOf v 1)) 1
        if n == "$stable" then pure eq else notN eq
    toFinalN r a
  | "$size" | "$left" | "$right" | "$high" | "$low" | "$increment" | "$dimensions"
  | "$unpacked_dimensions" =>
    let dims := queryDims arg0.ann.self
    let k ← match args[1]? with
      | some d => do pure (((← constIntOf fuel d).getD 1).toNat)
      | none => pure 1
    let v : Int := match n, dims[k - 1]? with
      | "$dimensions", _ => dims.length
      | "$unpacked_dimensions", _ =>
        match arg0.ann.self with
        | .unpacked (.unpacked _ _) _ => 2
        | .unpacked _ _ => 1
        | _ => 0
      | "$size", some r => r.width
      | "$left", some r => r.msb
      | "$right", some r => r.lsb
      | "$high", some r => max r.msb r.lsb
      | "$low", some r => min r.msb r.lsb
      | "$increment", some r => if r.msb ≥ r.lsb then 1 else -1
      | _, _ => 0
    toFinalN (← cnst (ofInt v (max a.self.width 1)) (max a.self.width 1)) a
  | _ =>
    serr s!"the system function {n} is not synthesized"
    zero fw
termination_by structural fuel

/-- `++` and `--` (11.4.2): the old and the new value of `x`. -/
def incDecE (fuel : Nat) (op : IncDec) (x : Expr Ann) : SM (Nat × Nat) := do
  let fuel + 1 := fuel | outOfFuel
  let t := x.ann.self
  let w := max t.width 1
  let old ← resize (← cE fuel x) w t.signed
  let one ← cnst 1 w
  let new ← mk (.bin (if op == .preInc || op == .postInc then .add else .sub) old one) w
  assignVal fuel x (.leaf new) t true
  return (old, new)
termination_by structural fuel

/-- `l op= r` (11.4.1), as `svsim` evaluates it; returns the new value of
`l` at its type. -/
def assignOpE (fuel : Nat) (l : Expr Ann) (op : AssignOp) (r : Expr Ann) (blocking : Bool) :
    SM Nat := do
  let fuel + 1 := fuel | outOfFuel
  let lt := l.ann.self
  let wl := max lt.width 1
  match op.toBinOp? with
  | none =>
    let v ← cA fuel r
    assignVal fuel l v r.ann.final blocking
    match v with
    | .leaf n => resize n wl r.ann.final.signed
    | _ => zero wl
  | some b =>
    let rv ← cE fuel r
    let lv ← resize (← cE fuel l) wl lt.signed
    let new ← if b.isShiftPow then
        match b with
        | .shl | .ashl => mk (.shift .shl lv rv) wl
        | .shr => mk (.shift .lshr lv rv) wl
        | .ashr => mk (.shift (if lt.signed then .ashr else .lshr) lv rv) wl
        | _ => mk (.pow lt.signed r.ann.final.signed lv rv) wl
      else do
        let ft := r.ann.final
        let w := max wl (max ft.width 1)
        let sg := ft.signed
        let x ← resize lv w lt.signed
        let y ← resize rv w sg
        let z ← match b with
          | .add => mk (.bin .add x y) w
          | .sub => mk (.bin .sub x y) w
          | .mul => mk (.bin .mul x y) w
          | .div => mk (.bin (if sg then .sdiv else .udiv) x y) w
          | .mod => mk (.bin (if sg then .smod else .umod) x y) w
          | .band => mk (.bin .and x y) w
          | .bor => mk (.bin .or x y) w
          | .bxor => mk (.bin .xor x y) w
          | _ => do notN (← mk (.bin .xor x y) w)
        resize z wl lt.signed
    assignVal fuel l (.leaf new) lt blocking
    return new
termination_by structural fuel

/-- The variables denoted by the "variable part" of an lvalue: idents,
selects and members of unpacked values, hierarchical names; with the
condition of each alternative (an element selected by a variable index). -/
def lvBase (fuel : Nat) (e : Expr Ann) : SM (List (Option Nat × Agg Nat)) := do
  let fuel + 1 := fuel | outOfFuel
  let fromEnt (en : Option Ent) (n : String) : SM (List (Option Nat × Agg Nat)) := do
    match en with
    | some (.var ag _) => return [(none, ag)]
    | some (.bad why) => serr s!"'{n}': {why}"; return []
    | some _ => serr s!"'{n}' cannot be assigned"; return []
    | none => serr s!"unknown variable '{n}'"; return []
  match e with
  | .ident _ s n => fromEnt (← lookup s n) n
  | .select _ b i =>
    if Sim.isScopeTy b.ann.self then return ← fromEnt (← hierEnt fuel e) (Sim.hierName e)
    let alts ← lvBase fuel b
    let iv ← cE fuel i
    let mut out := []
    for (c, ag) in alts do
      match ag with
      | .arr r es =>
        match ← constOf? iv with
        | some v =>
          let wiv ← wOf iv
          let k := if i.ann.final.signed then toInt v wiv else (v : Int)
          let p := Sim.arrPos (.range r) k
          if p ≥ 0 then
            if let some x := es[p.toNat]? then out := out ++ [(c, x)]
        | none =>
          let neg := r.msb > r.lsb
          let (t, _) ← relIndex iv i.ann.final.signed r.msb neg (r.width - 1)
          let wt ← wOf t
          for p in [0:es.size] do
            let eq ← mk (.cmp .eq t (← cnst p wt)) 1
            let c' ← match c with
              | some c0 => andN c0 eq
              | none => pure eq
            if !(← isConst0 c') then out := out ++ [(some c', es[p]!)]
      | _ => serr "select of a non-array in an lvalue"
    return out
  | .member _ b f =>
    if Sim.isScopeTy b.ann.self then return ← fromEnt (← hierEnt fuel e) (Sim.hierName e)
    let alts ← lvBase fuel b
    let mut out := []
    for (c, ag) in alts do
      match ag, Sim.memberIndex b.ann.self f with
      | .strct _ fs, some (k, _) => if let some x := fs[k]? then out := out ++ [(c, x)]
      | _, _ => serr s!"member '{f}' in an lvalue"
    return out
  | _ => serr "unsupported lvalue"; return []
termination_by structural fuel

/-- The bit targets of an integral lvalue. -/
def lvBits (fuel : Nat) (e : Expr Ann) : SM (List LT) := do
  let fuel + 1 := fuel | outOfFuel
  let leafTargets : SM (List LT) := do
    let alts ← lvBase fuel e
    let mut out := []
    for (c, ag) in alts do
      match ag with
      | .leaf v =>
        let vi ← varInfo v
        out := out ++ [{ var := v, off := .c 0, w := vi.width, cond := c, voff := 0 }]
      | _ => serr "an unpacked value assigned as an integral one"
    return out
  match e with
  | .ident .. => leafTargets
  | .select _ b i =>
    if Sim.isScopeTy b.ann.self then return ← leafTargets
    match b.ann.self with
    | .unpacked .. => leafTargets
    | bt =>
      let bs ← lvBits fuel b
      let iv ← cE fuel i
      let mut out := []
      for t in bs do
        match t.off, ← constOf? iv with
        | .c lo0, some v =>
          let wiv ← wOf iv
          let k := if i.ann.final.signed then toInt v wiv else (v : Int)
          if let some (off, ew) := Sim.selLayout bt k then
            if off ≥ 0 && ew > 0 then
              out := out ++ [{ t with off := .c (lo0 + off.toNat), w := ew }]
        | .c lo0, none =>
          let (r, ew) := Sim.leadDim bt
          let neg := !(r.msb ≥ r.lsb)
          let (tt, ok) ← relIndex iv i.ann.final.signed r.lsb neg (r.width - 1)
          let sh ← scaleIdx tt ew
          let ws ← wOf sh
          let sh ← if lo0 > 0 then do
              let w2 := ws + bitLen lo0 + 1
              mk (.bin .add (← resize sh w2 false) (← cnst lo0 w2)) w2
            else pure sh
          if ew > 0 then out := out ++ [{ t with off := .d sh ok, w := ew }]
        | .d .., _ => serr "nested variable selects in an lvalue are not synthesized"
      return out
  | .range _ b m l =>
    let bt := b.ann.self
    let bs ← lvBits fuel b
    let some mi ← constIntOf fuel m | serr "non-constant part-select bounds"; return []
    let some li ← constIntOf fuel l | serr "non-constant part-select bounds"; return []
    let (off, w) := Sim.rangeLayout bt mi li
    clip bs off w (max bt.width 1)
  | .indexed _ b st up wd =>
    let bt := b.ann.self
    let bs ← lvBits fuel b
    let some w ← constIntOf fuel wd | serr "non-constant width of an indexed part-select"; return []
    let sv ← cE fuel st
    let (r, ew) := Sim.leadDim bt
    match ← constOf? sv with
    | some v =>
      let wsv ← wOf sv
      let s := if st.ann.final.signed then toInt v wsv else (v : Int)
      let (m, l) := if up then (s + w - 1, s) else (s, s - w + 1)
      let (m, l) := if r.msb ≥ r.lsb then (m, l) else (l, m)
      let (off, ww) := Sim.rangeLayout bt m l
      clip bs off ww (max bt.width 1)
    | none =>
      let wsv ← wOf sv
      let lowIdx ← if up then pure sv else do
        let wv := wsv + 2
        let x ← resize sv wv st.ann.final.signed
        mk (.bin .sub x (← cnst (ofInt (w - 1) wv) wv)) wv
      let lowSigned := st.ann.final.signed || !up
      let (t, ok) ← if r.msb ≥ r.lsb then relIndex lowIdx lowSigned r.lsb false (r.width - 1)
        else do
          let wv := (← wOf lowIdx) + 2
          let x ← resize lowIdx wv lowSigned
          let hi ← mk (.bin .add x (← cnst (ofInt (w - 1) wv) wv)) wv
          relIndex hi true r.lsb true (r.width - 1)
      let sh ← scaleIdx t ew
      let mut out := []
      for tt in bs do
        match tt.off with
        | .c lo0 =>
          let ws ← wOf sh
          let sh ← if lo0 > 0 then do
              let w2 := ws + bitLen lo0 + 1
              mk (.bin .add (← resize sh w2 false) (← cnst lo0 w2)) w2
            else pure sh
          out := out ++ [{ tt with off := .d sh ok, w := w.toNat * ew }]
        | .d .. => serr "nested variable selects in an lvalue are not synthesized"
      return out
  | .member _ b f =>
    if Sim.isScopeTy b.ann.self then return ← leafTargets
    match b.ann.self with
    | t@(.struct _ _ true _ _) =>
      let bs ← lvBits fuel b
      match Sim.memberLayout t f with
      | some (off, w, _) => clip bs off w (max t.width 1)
      | none => serr s!"no member '{f}'"; return []
    | _ => leafTargets
  | .concat _ es =>
    let total := es.foldl (fun s x => s + x.ann.self.width) 0
    let mut off := total
    let mut out := []
    for x in es do
      let w := x.ann.self.width
      off := off - w
      if w > 0 then
        let ts ← lvBits fuel x
        out := out ++ ts.map fun t => { t with voff := t.voff + off }
    return out
  | _ => serr "unsupported lvalue"; return []
termination_by structural fuel

/-- Assign the value `v` (of type `vty`) to the lvalue `lhs` (10.4, 10.7). -/
def assignVal (fuel : Nat) (lhs : Expr Ann) (v : Agg Nat) (vty : Ty) (blocking : Bool) : SM Unit := do
  let fuel + 1 := fuel | outOfFuel
  if !(← get).inProc then
    serr "assignment in an expression outside of a procedure"
    return
  if lhs.ann.self.isIntegral then
    let .leaf n := v | serr "an unpacked value assigned to an integral variable"; return
    let w := max lhs.ann.self.width 1
    let n ← resize n w vty.signed
    for t in ← lvBits fuel lhs do
      let part ← extractPad n t.voff t.w
      underCond t.cond (writeLeaf t.var t.off t.w part blocking)
  else
    for (c, ag) in ← lvBase fuel lhs do
      let v ← fitReal ag vty.signed v
      let r ← Agg.zipM aggFuel (fun var x => do
          let vi ← varInfo var
          underCond c (writeLeaf var (.c 0) vi.width (← resize x vi.width false) blocking)
          pure 0) ag v
      if r.isNone then serr "assignment of unpacked values of different shapes"
termination_by structural fuel

/-- The variables that the actual `x` of the `ref` argument `tp` of `f`
denotes (13.5.2): a variable, an element of an unpacked array with a
constant index, a member of an unpacked structure.  Anything else is
reported. -/
def refActual (fuel : Nat) (f : Subroutine Ann) (tp : TfPort Ann) (x : Expr Ann) :
    SM (Option (Agg Nat)) := do
  let fuel + 1 := fuel | outOfFuel
  let fty := tp.d.ann.self
  let xty := x.ann.self
  let ag? ← match ← varPath fuel x with
    | some ag => pure (some ag)
    | none =>
      -- a hierarchical name (23.6)
      match ← hierEnt fuel x with
      | some (.var ag _) => pure (some ag)
      | _ => pure none
  match ag? with
  | some ag =>
    if fty.isIntegral != xty.isIntegral || (fty.isIntegral && fty.width != xty.width) then
      serr s!"the actual of the 'ref' argument '{tp.d.name}' of '{f.name}' has another type ('{xty}' for '{fty}', 13.5.2)"
      return none
    return some ag
  | none =>
    serr s!"the actual of the 'ref' argument '{tp.d.name}' of '{f.name}' is not a variable or an element selected by constant indices: not synthesized (13.5.2)"
    return none
termination_by structural fuel

/-- The default of the omitted actual of the `ref` argument `tp` of `f`
(13.5.3), evaluated in the scope of the subroutine. -/
def refDefault (fuel : Nat) (f : Subroutine Ann) (tp : TfPort Ann) : SM (Option (Agg Nat)) := do
  let fuel + 1 := fuel | outOfFuel
  match tp.d.init with
  | some d => refActual fuel f tp d
  | none =>
    serr s!"the 'ref' argument '{tp.d.name}' of '{f.name}' has no actual"
    return none
termination_by structural fuel

/-- Inline a call of function or task `f` declared in scope `sid` (13.3,
13.4, 13.5): the formals and locals are temporaries; inputs are copied
in, outputs copied out; `return` clears `alive` up to the end of the
call; the formals of `ref` arguments are aliases of the actuals (13.5.2).
Returns the value of a function. -/
def callSub (fuel : Nat) (f : Subroutine Ann) (sid : Nat) (args : List (Expr Ann)) :
    SM (Option (Agg Nat)) := do
  let fuel + 1 := fuel | outOfFuel
  -- (the fields of the state that are restored, not the state itself, which
  -- would then be shared)
  let s0 := ((← get).callDepth, (← get).inProc)
  let saved := ((← get).frames, (← get).cur, (← get).retVar, (← get).p.ret, (← get).p.alive)
  if s0.1 ≥ maxCallDepth then
    serr s!"the calls of '{f.name}' are nested more than {maxCallDepth} deep (recursion?)"
    return none
  -- the values of the inputs, and the actuals of the `ref` arguments, in
  -- the context of the caller
  let mut ins : Array (Option (Agg Nat)) := #[]
  let mut refs : Array (Option (Agg Nat)) := #[]
  let mut k := 0
  for tp in f.ports do
    let arg := args[k]?
    k := k + 1
    if tp.dir == .ref then
      ins := ins.push none
      match arg with
      | some x =>
        if x matches .empty _ then refs := refs.push none
        else refs := refs.push (← refActual fuel f tp x)
      | none => refs := refs.push none
      continue
    refs := refs.push none
    match arg with
    | some x =>
      if x matches .empty _ then ins := ins.push none
      else if tp.dir == .input || tp.dir == .inout then
        match ← cA fuel x with
        | .leaf n => ins := ins.push (some (.leaf (← resize n (max tp.d.ann.self.width 1) x.ann.final.signed)))
        | v => ins := ins.push (some v)
      else ins := ins.push none
    | none => ins := ins.push none
  -- the context of the subroutine
  -- the body is executed as a procedure (also for a call in a continuous
  -- assignment or a parameter value)
  modify fun s => { s with frames := [{}], cur := sid, callDepth := s.callDepth + 1, inProc := true }
  let z ← zero1
  modifyP fun p => { p with ret := z }
  let mut formals : Array (TfPort Ann × Option (Agg Nat)) := #[]
  let mut j := 0
  for tp in f.ports do
    let ty := tp.d.ann.self
    if tp.dir == .ref then
      -- `ref` and `const ref` (13.5.2): the formal is an alias of the
      -- actual, whose selects were evaluated at the call; an omitted
      -- actual is the default (13.5.3), in the scope of the subroutine
      let r? ← match refs[j]?.join, args[j]? with
        | some ag, _ => pure (some ag)
        | none, some x => if x matches .empty _ then refDefault fuel f tp else pure none
        | none, none => refDefault fuel f tp
      match r? with
      | some ag =>
        declare tp.d.name (.var ag ty)
        formals := formals.push (tp, some ag)
      | none =>
        -- (reported) a temporary, so that the body is synthesized
        let ag? ← allocVar aggFuel tp.d.name ty false
        match ag? with
        | some ag => declare tp.d.name (.var ag ty)
        | none => declare tp.d.name (.bad (typeWhy ty))
        formals := formals.push (tp, none)
      j := j + 1
      continue
    let ag? ← allocVar aggFuel tp.d.name ty false
    match ag? with
    | some ag =>
      declare tp.d.name (.var ag ty)
      let init ← match ins[j]?.join with
        | some v => pure (some v)
        | none =>
          match tp.d.init with
          | some d => if tp.dir == .output then pure none else some <$> cA fuel d
          | none => pure none
      if let some v := init then
        discard <| Agg.zipM aggFuel (fun var x => do
          let vi ← varInfo var
          writeLeaf var (.c 0) vi.width (← resize x vi.width false) true (fresh := true)
          pure 0) ag v
      else writeDefaults aggFuel ty ag
      formals := formals.push (tp, some ag)
    | none =>
      serr s!"the argument '{tp.d.name}' of '{f.name}': {typeWhy ty}"
      formals := formals.push (tp, none)
    j := j + 1
  -- the result variable
  let rty := f.ann.self
  let rv ← if !f.isTask && !(rty matches .void) then do
      match ← allocVar aggFuel f.name rty false with
      | some ag =>
        declare f.name (.var ag rty)
        writeDefaults aggFuel rty ag
        pure (some ag)
      | none => serr s!"the result of '{f.name}': {typeWhy rty}"; pure none
    else pure none
  modify fun s => { s with retVar := rv.map (·, rty) }
  -- the assertions of the body are named in the scope of the subroutine
  let blocks0 := (← get).blocks
  modify fun s => { s with blocks := [f.name] }
  for d in f.decls do declLocal fuel d false
  for st in f.body do exec fuel st
  modify fun s => { s with blocks := blocks0 }
  -- the result and the outputs
  let res ← match rv with
    | some ag => some <$> ag.mapM aggFuel readLeaf
    | none => pure none
  let mut outs : Array (Expr Ann × Agg Nat × Ty) := #[]
  let mut i := 0
  for (tp, ag?) in formals do
    if tp.dir == .output || tp.dir == .inout then
      if let (some x, some ag) := (args[i]?, ag?) then
        if !(x matches .empty _) then
          outs := outs.push (x, ← ag.mapM aggFuel readLeaf, tp.d.ann.self)
    i := i + 1
  let (fr, cur, rvs, ret, alive) := saved
  modify fun s => { s with frames := fr, cur, retVar := rvs, callDepth := s.callDepth - 1,
                           p := { s.p with ret, alive }, inProc := s0.2 }
  for (x, v, ty) in outs do assignVal fuel x v ty true
  return res
termination_by structural fuel

/-- A declaration in a block or subroutine: temporaries (`static`: a
block variable of a static procedure). -/
def declLocal (fuel : Nat) (d : Decl Ann) (static : Bool) : SM Unit := do
  let fuel + 1 := fuel | outOfFuel
  match d with
  | .var _ lt _ ds =>
    for x in ds do
      let ty := x.ann.self
      let st := static && lt != some .automatic
      match ← allocVar aggFuel x.name ty false (staticLocal := st && x.init.isNone) with
      | some ag =>
        declare x.name (.var ag ty)
        if let some init := x.init then
          let v ← cA fuel init
          discard <| Agg.zipM aggFuel (fun var y => do
            let vi ← varInfo var
            writeLeaf var (.c 0) vi.width (← resize y vi.width init.ann.final.signed) true (fresh := true)
            pure 0) ag v
        -- a static variable has them only once: a read before a write is
        -- reported (`staticReadErr`)
        else if !st then
          if lt == some .static && ty.hasDefault then
            serr s!"the static variable '{x.name}' with default member values is not synthesized (6.21, 7.2.2)"
          else writeDefaults aggFuel ty ag
      | none =>
        if ← isCoverTy ty then
          -- an instance of a covergroup (19.3), with its construction
          skipCover s!"the covergroup instance '{x.name}' is ignored by synthesis (19)"
            s!"the initializer of the covergroup instance '{x.name}' has" "19.3"
            ((x.init.map coverValueParts).getD [])
          if let some i := x.init then skipCoverNew ty i
        else if let some i := x.init then skipCoverNewsIn ty i
        declare x.name (.bad (typeWhy ty))
  | .param _ _ ds =>
    for x in ds do
      let ty := x.ann.self
      match x.init with
      | some init =>
        match ← cA fuel init with
        | .leaf n => declare x.name (.const (.leaf (← resize n (max ty.width 1) init.ann.final.signed)) ty (some init))
        | v => declare x.name (.const v ty (some init))
      | none => declare x.name (.bad "a parameter without a value")
  | _ => pure ()
termination_by structural fuel

/-- Execute a statement. -/
def exec (fuel : Nat) (s : Stmt Ann) : SM Unit := do
  let fuel + 1 := fuel | outOfFuel
  -- nothing takes effect on dead paths; for model checking, the
  -- assertions there are recorded (they hold, as for the Verilog front end)
  if ← isConst0 (← get).p.alive then
    let assertion := match s with
      | .assertion .. | .concurrent _ | .block (some _) none [] [.assertion ..] => true
      | _ => false
    unless assertion && (← get).mc.asserts do return
  match s with
  | .null => pure ()
  | .blocking lhs op ctl rhs =>
    if ← coverRooted lhs then
      skipCoverNew lhs.ann.self rhs
      return ← skipCover "assignments to covergroup instances and their options are ignored by synthesis (19)"
        "the assignment to a covergroup instance or option has" "19.3, 19.7"
        (lvalueOperands lhs ++ coverValueParts rhs)
    if ctl.isSome then swarn "intra-assignment timing controls are ignored by synthesis"
    discard (assignOpE fuel lhs op rhs true)
  | .nonblocking lhs ctl rhs =>
    if ← coverRooted lhs then
      skipCoverNew lhs.ann.self rhs
      return ← skipCover "assignments to covergroup instances and their options are ignored by synthesis (19)"
        "the assignment to a covergroup instance or option has" "19.3, 19.7"
        (lvalueOperands lhs ++ coverValueParts rhs)
    if ctl.isSome then swarn "intra-assignment timing controls are ignored by synthesis"
    discard (assignOpE fuel lhs .eq rhs false)
  | .expr e _ => execExpr fuel e
  | .ifStmt _ c t e =>
    let cn ← truth (← cE fuel c)
    branch cn (exec fuel t) (match e with
      | some e => exec fuel e
      | none => pure ())
  | .caseStmt _ k ins e items =>
    let v ← cE fuel e
    let dflt := items.findSome? fun | .mk [] b => some b | _ => none
    let items := items.filter fun | .mk [] _ => false | _ => true
    -- the items cover all values (checked by enumeration): the last item
    -- needs no condition
    let mut full := false
    if dflt.isNone && !items.isEmpty then
      let mut all ← zero1
      for it in items do
        let .mk ls _ := it
        for l in ls do all ← orN all (← caseMatch fuel k ins v l)
      full := (← constByCases? all) == some 1
    caseChain fuel k ins v items dflt full
  | .block name par decls body =>
    if par.isSome then
      serr "fork-join blocks are not synthesized (9.3.2)"
      return
    -- the label of an immediate assertion (the parser makes the
    -- statement a named block)
    if let (some n, [], [s@(.assertion ..)]) := (name, decls, body) then
      if (← get).mc.asserts then
        modify fun st => { st with propLabel := some n }
        return ← exec fuel s
    let blocks0 := (← get).blocks
    if let some n := name then modify fun st => { st with blocks := n :: st.blocks }
    modify fun s => { s with frames := {} :: s.frames }
    for d in decls do declLocal fuel d true
    for b in body do exec fuel b
    modify fun s => { s with frames := s.frames.drop 1, blocks := blocks0 }
  | .forLoop init c step body => forLoop fuel init c step body
  | .whileLoop c body => loopN fuel (some c) body [] false
  | .doWhile body c => loopN fuel (some c) body [] true
  | .repeatLoop n body =>
    let some k ← constIntOf fuel n | serr "repeat with a non-constant count is not synthesized"
    repeatN fuel k.toNat body
  | .forever body => loopN fuel none body [] false
  | .foreach arr vars body => foreachS fuel arr vars body
  | .timed ctl body =>
    match ctl with
    | .delay _ =>
      swarn "delays are ignored by synthesis"
      exec fuel body
    | _ =>
      serr "event controls inside a procedure are not synthesized (only one clocking event per procedure)"
  | .wait .. => serr "wait statements are not synthesized (9.4.3)"
  | .ret _ e =>
    if let some e := e then
      match (← get).retVar with
      | some (ag, ty) =>
        let v ← cA fuel e
        match ag, v with
        | .leaf var, .leaf n =>
          let vi ← varInfo var
          writeLeaf var (.c 0) vi.width (← resize n vi.width e.ann.final.signed) true
        | _, _ =>
          let _ := ty
          let r ← Agg.zipM aggFuel (fun var x => do
            let vi ← varInfo var
            writeLeaf var (.c 0) vi.width (← resize x vi.width false) true
            pure 0) ag v
          if r.isNone then serr "return of an unpacked value of another shape"
      | none => serr "return with a value outside of a function"
    let p := (← get).p
    let r ← orN p.ret p.alive
    let z ← zero1
    modifyP fun p => { p with ret := r, alive := z }
  | .brk =>
    let p := (← get).p
    let b ← orN p.brk p.alive
    let z ← zero1
    modifyP fun p => { p with brk := b, alive := z }
  | .cont =>
    let z ← zero1
    modifyP fun p => { p with alive := z }
  | .disable n => serr s!"disable '{n}' is not synthesized (9.6.2)"
  | .assertion p k _ c _ _ =>
    if !(← get).mc.asserts then return ← swarn "immediate assertions are not synthesized (ignored)"
    let label := (← get).propLabel
    modify fun st => { st with propLabel := none }
    let core ← ppE (fun e => constIntOf fuel e) synFuel c
    let desc := describe k (← get).propInitial false core
    -- the constructs of the condition that are not synthesized make the
    -- assertion unsupported
    let d0 := (← get).diags.size
    modify fun st => { st with inAssert := true }
    let n ← truth (← cE fuel c)
    modify fun st => { st with inAssert := false }
    match ← takeErrors d0 with
    | some why => recordProp k label p desc (.bad why) false
    | none => recordProp k label p desc (.imm c n) false
  | .concurrent c =>
    if !(← get).mc.asserts then return ← swarn "concurrent assertions are not synthesized (ignored)"
    recordConc (fun e => constIntOf fuel e) c false
  | .procAssign .. => serr "procedural continuous assignments (assign, force) are not synthesized (10.6)"
  | .trigger _ | .ntrigger .. => serr "events are not synthesized (15.5)"
  | .waitFork | .disableFork => serr "fork control is not synthesized (9.6)"
  | .randcase _ | .randsequence .. => serr "randcase and randsequence are not synthesized (18.16, 18.17)"
termination_by structural fuel

/-- A statement that is an expression: calls, `++`, assignments. -/
def execExpr (fuel : Nat) (e : Expr Ann) : SM Unit := do
  let fuel + 1 := fuel | outOfFuel
  match e with
  | .call _ s n args =>
    if (s.map (← get).covers.contains).getD false then
      return ← skipCoverMethod n [] args
    match ← lookupFunc s n with
    | some (.func f sid) => discard (callSub fuel f sid args)
    | _ => serr s!"unknown or unsupported subroutine '{n}'"
  | .sysCall _ n _ =>
    if n == "$readmemh" || n == "$readmemb" then
      serr s!"{n}: initialization of memories from files is not supported"
    else swarn s!"system tasks such as {n} are ignored by synthesis"
  | .incDec _ op x => discard (incDecE fuel op x)
  | .assign _ op l r => discard (assignOpE fuel l op r true)
  | .methodCall a o n args =>
    if Sim.isScopeTy o.ann.self then
      match ← hierEnt fuel (.member a o n) with
      | some (.func f sid) => discard (callSub fuel f sid args)
      | _ => serr s!"unknown subroutine '{Sim.hierName o}.{n}'"
    else if ← coverRooted o then
      skipCoverMethod n (lvalueOperands o) args
    else serr s!"the method '{n}' is not synthesized"
  | e => discard (cE fuel e)
termination_by structural fuel

/-- A case statement (12.5) as a chain of conditions in the order of the
items. -/
def caseChain (fuel : Nat) (k : CaseKind) (ins : Bool) (v : Nat) (items : List (CaseItem Ann))
    (dflt : Option (Stmt Ann)) (full : Bool) : SM Unit := do
  let fuel + 1 := fuel | outOfFuel
  match items with
  | [] => if let some d := dflt then exec fuel d
  | .mk ls b :: rest =>
    if full && rest.isEmpty then return ← exec fuel b
    let mut m ← zero1
    for l in ls do m ← orN m (← caseMatch fuel k ins v l)
    branch m (exec fuel b) (caseChain fuel k ins v rest dflt full)
termination_by structural fuel

/-- Does case item label `l` match the value `v` (12.5, 12.5.1)? x and z
bits of constant labels: wildcards of `casez` (z) and `casex` (x, z), and
of `case inside` (12.5.4); a label of `case` with x or z bits never
matches a 2-state value. -/
def caseMatch (fuel : Nat) (k : CaseKind) (ins : Bool) (v : Nat) (l : Expr Ann) : SM Nat := do
  let fuel + 1 := fuel | outOfFuel
  let wv ← wOf v
  if ins then
    match l with
    | .rangeItem _ lo hi =>
      let sg := l.ann.final.signed
      let ge ← if lo matches .dollar _ then one1 else do
        let lv ← resize (← cE fuel lo) wv sg
        notN (← mk (.cmp (if sg then .slt else .ult) v lv) 1)
      let le ← if hi matches .dollar _ then one1 else do
        let hv ← resize (← cE fuel hi) wv sg
        notN (← mk (.cmp (if sg then .slt else .ult) hv v) 1)
      return ← andN ge le
    | _ => return ← wildEqItem fuel v l
  match ← labelBV fuel l with
  | some y =>
    let w := max wv y.w
    let v' ← resize v w false
    let y := y.resize w false
    let zy := y.b &&& (Rtl.mask w ^^^ y.a)
    let xy := y.b &&& y.a
    let care := match k with
      | .case => Rtl.mask w
      | .casez => Rtl.mask w ^^^ zy
      | .casex => Rtl.mask w ^^^ y.b
    if xy &&& care != 0 || (k == .case && zy != 0) then
      swarn "a case item with x or z bits never matches in synthesis"
      return ← zero1
    let cm ← cnst care w
    mk (.cmp .eq (← andN v' cm) (← cnst (y.a &&& care) w)) 1
  | none =>
    let lv ← cE fuel l
    let w := max wv (← wOf lv)
    mk (.cmp .eq (← resize v w false) (← resize lv w false)) 1
termination_by structural fuel

/-- The 4-state value of a constant case label: a literal, or a
parameter whose initializer is one. -/
def labelBV (fuel : Nat) (l : Expr Ann) : SM (Option Sim.BV) := do
  let fuel + 1 := fuel | outOfFuel
  match litBV? l with
  | some x => return some x
  | none =>
    match l with
    | .ident a s n =>
      match ← lookup s n with
      | some (.const _ ty (some src)) =>
        match ← labelBV fuel src with
        | some x =>
          if x.b == 0 then return none
          let x := x.resize (max ty.width 1) src.ann.final.signed
          return some (x.resize (max a.final.width 1) a.final.signed)
        | none => return none
      | _ => return none
    | _ => return none
termination_by structural fuel

/-- Unroll a `for` loop (12.7.1) while its condition is a constant. -/
def forLoop (fuel : Nat) (init : List (ForInit Ann)) (c : Option (Expr Ann)) (step : List (Expr Ann))
    (body : Stmt Ann) : SM Unit := do
  let fuel + 1 := fuel | outOfFuel
  modify fun s => { s with frames := {} :: s.frames }
  for i in init do
    match i with
    | .decl _ d =>
      let ty := d.ann.self
      match ← allocVar aggFuel d.name ty false with
      | some ag =>
        declare d.name (.var ag ty)
        if let (some x, .leaf var) := (d.init, ag) then
          let vi ← varInfo var
          writeLeaf var (.c 0) vi.width (← resize (← cE fuel x) vi.width x.ann.final.signed) true (fresh := true)
      | none => declare d.name (.bad (typeWhy ty))
    | .assign l r => discard (assignOpE fuel l .eq r true)
  loopN fuel c body step false
  modify fun s => { s with frames := s.frames.drop 1 }
termination_by structural fuel

/-- Unroll a loop: `cond` (none: always true), checked before the body
(after it if `postTest`), and the `step` expressions after the body.  A
variable written by the step that is not a temporary of the loop is
also computed for the paths that left the loop (`break`, `return`), so
that the condition stays a constant. -/
def loopN (fuel : Nat) (cond : Option (Expr Ann)) (body : Stmt Ann) (step : List (Expr Ann))
    (postTest : Bool) : SM Unit := do
  let fuel + 1 := fuel | outOfFuel
  let p0 := (← get).p
  let alive0 := p0.alive
  let brk0 := p0.brk
  -- the variables written by the step
  let ctrl ← stepVars step
  -- their values on the paths that left the loop
  let mut shadow : Std.HashMap Nat Nat := {}
  for v in ctrl do shadow := shadow.insert v (← readLeaf v)
  let mut first := true
  let mut ok := true
  let mut done := false
  for _ in [0:maxIterations + 1] do
    if done then break
    if (← get).iterBudget == 0 then
      serr (if cond.isNone then
          s!"an endless loop ('forever', or 'for' without a condition) is not synthesized: it runs more than {maxIterations} iterations"
        else s!"a loop runs more than {maxIterations} iterations in one procedure")
      ok := false
      done := true
      continue
    modify fun s => { s with iterBudget := s.iterBudget - 1 }
    let alive := (← get).p.alive
    if ← isConst0 alive then
      done := true
      continue
    -- the condition
    if !(postTest && first) then
      if let some c := cond then
        let cv ← truth (← cE fuel c)
        match ← constOf? cv with
        | some 0 =>
          done := true
          continue
        | some _ => pure ()
        | none =>
          serr "a loop whose condition is not a constant is not synthesized (only loops with constant bounds are unrolled)"
          ok := false
          done := true
          continue
    first := false
    let z ← zero1
    modifyP fun p => { p with brk := z }
    exec fuel body
    let p := (← get).p
    -- the paths that continue: neither `break` nor `return`
    let after ← andN alive (← andN (← notN p.brk) (← notN p.ret))
    -- the step, also on the paths that left the loop
    let mut pre : Std.HashMap Nat Nat := {}
    for v in ctrl do pre := pre.insert v (← readLeaf v)
    let o ← one1
    modifyP fun p => { p with alive := o }
    for x in step do execExpr fuel x
    modifyP fun p => { p with alive := after }
    if !(← isConst1 after) then
      for v in ctrl do
        let new ← readLeaf v
        let g := shadow.getD v new
        let pv := pre.getD v new
        shadow := shadow.insert v (← muxN after new (← muxN alive pv g))
    else
      for v in ctrl do shadow := shadow.insert v (← readLeaf v)
  -- the values of the step variables, and the paths after the loop
  if ok then
    for v in ctrl do
      if let some g := shadow.get? v then
        modifyP fun p => { p with env := p.env.modify v fun e => { e with val := g } }
  let p := (← get).p
  let alive' ← andN alive0 (← notN p.ret)
  modifyP fun p => { p with alive := alive', brk := brk0 }
termination_by structural fuel

/-- `repeat (k)`. -/
def repeatN (fuel : Nat) (k : Nat) (body : Stmt Ann) : SM Unit := do
  let fuel + 1 := fuel | outOfFuel
  let brk0 := (← get).p.brk
  let alive0 := (← get).p.alive
  for _ in [0:k] do
    let alive := (← get).p.alive
    if ← isConst0 alive then break
    if (← get).iterBudget == 0 then
      serr s!"a loop runs more than {maxIterations} iterations in one procedure"
      break
    modify fun s => { s with iterBudget := s.iterBudget - 1 }
    let z ← zero1
    modifyP fun p => { p with brk := z }
    exec fuel body
    let p := (← get).p
    let after ← andN alive (← andN (← notN p.brk) (← notN p.ret))
    modifyP fun p => { p with alive := after }
  let p := (← get).p
  let alive' ← andN alive0 (← notN p.ret)
  modifyP fun p => { p with alive := alive', brk := brk0 }
termination_by structural fuel

/-- `foreach` (12.7.3) over the dimensions of a fixed-size array. -/
def foreachS (fuel : Nat) (arr : Expr Ann) (vars : List (Option String)) (body : Stmt Ann) :
    SM Unit := do
  let fuel + 1 := fuel | outOfFuel
  let dims := Sim.foreachDims arr.ann.self none
  if dims.length < vars.length || dims.any List.isEmpty then
    serr "foreach over an array that is not of a fixed size"
    return
  -- the index tuples, the first dimension varying slowest
  let tuples : List (List Int) := (dims.take vars.length).foldr (fun d acc =>
    d.flatMap fun i => acc.map (i :: ·)) [[]]
  modify fun s => { s with frames := {} :: s.frames }
  let mut ids : List (Option Nat) := []
  for v in vars do
    match v with
    | some n =>
      match ← allocVar aggFuel n Ty.int false with
      | some (.leaf id) =>
        declare n (.var (.leaf id) Ty.int)
        ids := ids ++ [some id]
      | _ => ids := ids ++ [none]
    | none => ids := ids ++ [none]
  let brk0 := (← get).p.brk
  let alive0 := (← get).p.alive
  for t in tuples do
    let alive := (← get).p.alive
    if ← isConst0 alive then continue
    if (← get).iterBudget == 0 then continue
    modify fun s => { s with iterBudget := s.iterBudget - 1 }
    for (id?, i) in ids.zip t do
      if let some id := id? then
        writeLeaf id (.c 0) 32 (← cnst (ofInt i 32) 32) true (fresh := true)
    let z ← zero1
    modifyP fun p => { p with brk := z }
    exec fuel body
    let p := (← get).p
    let after ← andN alive (← andN (← notN p.brk) (← notN p.ret))
    modifyP fun p => { p with alive := after }
  let p := (← get).p
  let alive' ← andN alive0 (← notN p.ret)
  modify fun s => { s with p := { s.p with alive := alive', brk := brk0 }, frames := s.frames.drop 1 }
termination_by structural fuel

end

end Lower

end SV.Synth
