/-
  Constant evaluation (11.2.1) on annotated expressions.

  A constant expression is typed like any other expression (`infer` and
  `propagate`), and is then evaluated at the final types of its nodes
  (11.6, 11.8.2), with the 4-state values and operators of the simulator
  (`simulation/Value.lean`): context-determined operators are computed at
  the width of their result, self-determined nodes at their own type and
  then converted to their final type.  So `4'd15 + 4'd1 == 4'd0` is true,
  as at run time.

  `evalA` evaluates an `Expr Ann`.  The values of parameters, enum names
  and genvars come from the environment; the local variables of a
  constant function being interpreted and the calls of constant
  functions (13.4.3) are provided by the caller (`Hooks`, see
  `Expr.lean`).
-/
import elaboration.Env
import simulation.Value

namespace SV.CEval

open SV SV.Sim TC

def clog2 (n : Nat) : Nat := Id.run do
  -- the least `k` with `n ≤ 2 ^ k`, which is at most `n`
  for k in [0:n + 1] do
    if n ≤ 2 ^ k then return k
  return n

/-! ## Helpers (as in `simulation/Exec.lean`) -/

/-- Convert a value of a node's self-determined type to its final type
(11.8.2). -/
def toFinal (v : Val) (self final : Ty) : Val :=
  match v, final.intInfo? with
  | .bv x, some fi =>
    let r := if x.w == fi.width then x else x.resize fi.width final.signed
    .bv (if fi.fs || x.b == 0 || !self.fs then r else r.to2)
  | _, _ => if decide (self = final) then v else convert v self final

def offIn (r : Rng) (i : Int) : Int := if r.msb ≥ r.lsb then i - r.lsb else r.lsb - i

def inRng (r : Rng) (i : Int) : Bool := min r.msb r.lsb ≤ i && i ≤ max r.msb r.lsb

def leadDim (t : Ty) : Rng × Nat :=
  match t with
  | .logic _ _ (r :: rest) => (r, dimsWidth rest)
  | .packedArr e (r :: rest) => (r, e.width * dimsWidth rest)
  | t => (⟨(t.width : Int) - 1, 0⟩, 1)

def selLayout (t : Ty) (i : Int) : Option (Int × Nat) :=
  let (r, ew) := leadDim t
  if inRng r i then some (offIn r i * ew, ew) else none

def rangeLayout (t : Ty) (m l : Int) : Int × Nat :=
  let (r, ew) := leadDim t
  (min (offIn r m) (offIn r l) * ew, ((m - l).natAbs + 1) * ew)

def arrPos (d : UDim) (i : Int) : Int :=
  match d with
  | .range r => if r.msb ≤ r.lsb then i - r.msb else r.msb - i
  | _ => i

def memberLayout (t : Ty) (f : String) : Option (Int × Nat × Ty) :=
  match t with
  | .struct _ k _ _ ms =>
    let l := ms.toList
    match l.findIdx? (·.1 == f) with
    | some idx =>
      let mt := (l[idx]!).2
      if k == .struct then
        some (((l.drop (idx + 1)).foldl (fun s (_, t) => s + t.width) 0 : Nat), mt.width, mt)
      else some (0, mt.width, mt)
    | none => none
  | _ => none

def memberIndex (t : Ty) (f : String) : Option (Nat × Ty) :=
  match t with
  | .struct _ _ _ _ ms =>
    let l := ms.toList
    (l.findIdx? (·.1 == f)).map fun i => (i, (l[i]!).2)
  | _ => none

def lsbOf (v : Val) : Nat :=
  match v with
  | .bv x => if x.w == 0 then 2 else
    match x.bitA 0, x.bitB 0 with
    | false, false => 0 | true, false => 1 | true, true => 2 | false, true => 3
  | .real r => if r != 0 then 1 else 0
  | _ => 2

def truthOf (v : Val) : B3 :=
  match v with
  | .bv x => x.truth
  | .real r => .ofBool (r != 0)
  | .str s => .ofBool (!s.isEmpty)
  | .null => .f
  | _ => .t

def valInt? (v : Val) (signed : Bool) : Option Int :=
  match v with
  | .bv x => if x.b != 0 then none else some (x.toIntS signed)
  | .real r => some (floatToInt r)
  | _ => none

def bitsOf (t : Ty) : Nat :=
  match t with
  | .unpacked e (.range r) => r.width * bitsOf e
  | .struct _ k false _ ms =>
    let ws := ms.toList.attach.map fun ⟨(_, t), _⟩ => bitsOf t
    if k == .struct then ws.foldl (· + ·) 0 else ws.foldl max 0
  | .real .shortreal => 32
  | .real _ => 64
  | t => t.width
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have := Members.sizeOf_lt_of_mem_toList ‹_›; simp_all; omega)

/-- The dimensions of a type for the array query functions (20.7),
slowest varying first; `none` for a dimension that is not fixed-size. -/
def queryDims : Ty → List (Option Rng)
  | .unpacked e (.range r) => some r :: queryDims e
  | .unpacked e _ => none :: queryDims e
  | .logic _ _ [] => [some ⟨0, 0⟩]
  | .logic _ _ ds => ds.map some
  | .packedArr e ds => ds.map some ++ queryDims e
  | t => if t.isIntegral then [some ⟨(t.width : Int) - 1, 0⟩] else []

def unpackedDimCount : Ty → Nat
  | .unpacked e _ => unpackedDimCount e + 1
  | _ => 0

/-- A step of the path from a variable to the part of it that an lvalue
denotes. -/
inductive Sel where
  | bits (off : Int) (w : Nat)
  | elem (i : Int)
  | field (i : Nat)
  deriving Inhabited

def updatePath (old : Val) (path : List Sel) (v : Val) : Val :=
  match path, old with
  | [], _ => v
  | .bits off _ :: _, .bv x => .bv (x.insert off (v.toBV 0))
  | .elem i :: rest, .arr es =>
    if i ≥ 0 && i.toNat < es.size then .arr (es.set! i.toNat (updatePath es[i.toNat]! rest v))
    else old
  | .field i :: rest, .strct fs =>
    if i < fs.size then .strct (fs.set! i (updatePath fs[i]! rest v)) else old
  | _, _ => old

def readPath (v : Val) (path : List Sel) (ty : Ty) : Val :=
  match path, v with
  | [], _ => v
  | .bits off w :: _, .bv x => .bv (x.extract off w)
  | .elem i :: rest, .arr es =>
    if i ≥ 0 && i.toNat < es.size then readPath es[i.toNat]! rest ty else defaultVal ty
  | .field i :: rest, .strct fs => if i < fs.size then readPath fs[i]! rest ty else defaultVal ty
  | _, _ => defaultVal ty

/-- The value of a case item label matches the case expression (12.5):
`===` for `case`, with z or x/z bits as don't-care for `casez`/`casex`;
`==?` and ranges for `case inside` (12.5.4).  Both operands are at their
common final type. -/
def caseMatchV (kind : CaseKind) (v l : Val) : Bool :=
  match v, l with
  | .bv x, .bv y =>
    let w := max x.w y.w
    let x := x.resize w false
    let y := y.resize w false
    match kind with
    | .case => x.caseEq y
    | .casez =>
      let zx := x.b &&& (mask w ^^^ x.a)
      let zy := y.b &&& (mask w ^^^ y.a)
      let care := mask w ^^^ (zx ||| zy)
      (x.a &&& care) == (y.a &&& care) && (x.b &&& care) == (y.b &&& care)
    | .casex =>
      let care := mask w ^^^ (x.b ||| y.b)
      (x.a &&& care) == (y.a &&& care)
  | x, y => x == y

/-! ## Literals for values -/

/-- A sized literal with the bits of `x` (signed if `signed`). -/
def bvLit (p : Pos) (x : BV) (signed : Bool) : Expr Pos :=
  if x.b == 0 then
    .lit p (.int { size := some (max x.w 1), based := true, signed, base := .dec,
                   digits := toString x.a })
  else
    .lit p (.int { size := some (max x.w 1), based := true, signed, base := .bin,
                   digits := if x.w == 0 then "0" else bvDigits x })

/-- An expression of type `t` with the constant value `v`: a sized literal
for an integral value, `$bitstoreal(...)` for a real, a string literal,
and assignment patterns for unpacked arrays and structures.  Used for the
values of parameter overrides (23.10). -/
def valExpr (p : Pos) (v : Val) (t : Ty) : Option (Expr Pos) :=
  match v, t with
  | .bv x, _ =>
    if t.isReal then
      some (.sysCall p "$bitstoreal" [bvLit p (BV.ofNat 64 (v.toReal t.signed).toBits.toNat) false])
    else some (bvLit p x t.signed)
  | .real r, _ => some (.sysCall p "$bitstoreal" [bvLit p (BV.ofNat 64 r.toBits.toNat) false])
  | .str s, _ => some (.lit p (.str s))
  | .arr es, .unpacked et _ => do
    let items ← es.toList.mapM fun e => valExpr p e et
    some (.pattern p items)
  | .strct fs, t@(.struct _ .taggedUnion _ _ ms) => do
    let i ← currentMember? v t
    match _h : ms.toList[i]?, fs[1]? with
    | some (n, .void), _ => some (.tagged p n (.empty p))
    | some (n, mt), some x => some (.tagged p n (← valExpr p x mt))
    | _, _ => none
  | .strct fs, .struct _ _ _ _ ms => do
    let items ← (fs.toList.zip ms.toList).attach.mapM fun ⟨(f, (n, mt)), _⟩ => do
      pure (Expr.keyMember p n (← valExpr p f mt))
    some (.pattern p items)
  | _, _ => none
termination_by sizeOf t
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have := Members.sizeOf_lt_of_mem_toList (List.of_mem_zip ‹_›).2; simp_all; omega)
    | (have := Members.sizeOf_lt_of_mem_toList (List.mem_of_getElem? ‹_›); simp_all; omega)

/-! ## Evaluation -/

/-- What the evaluator needs from its caller: the local variables of the
constant function being interpreted, if any, and the calls of constant
functions (with the values of the actual arguments at their final
types, `none` for an omitted one). -/
structure Hooks where
  local? : String → Option Val := fun _ => none
  /-- in the body of a constant function (13.4.3) -/
  inFun : Bool := false
  call : Option String → String → List (Option (Val × Ty)) → TC Val
  /-- checks of a call before its arguments are evaluated -/
  precheck : Option String → String → TC Unit := fun _ _ => pure ()

instance : Inhabited Hooks := ⟨{ call := fun _ _ _ => pure .null }⟩

def notConst (h : Hooks) (n : String) : TC α :=
  if h.inFun then
    error s!"'{n}' is not a parameter, a function or a local variable of the constant function (13.4.3)"
  else error s!"'{n}' is not a constant"

/-- The value of a parameter, enum name or genvar `[s::]n` of type `t`;
for a parameter whose value could not be evaluated, the error of the
evaluation. -/
def symValue (h : Hooks) (n : String) (sym : Option Sym) (unscoped : Bool := false) :
    TC (Val × Ty) := do
  match sym with
  | some (.param t (some v)) => return (v, t)
  | some (.param _ none) =>
    let env ← get
    if unscoped then
      if let some i := env.scopes.findIdx? (·.contains n) then
        if let some msg := env.paramErrors.get? (env.scopeIds[i]?.getD 0, n) then throw msg
    notConst h n
  | some (.enumConst t v) =>
    if isEnumXZValue v then error s!"enum name '{n}' with an x or z value in a constant expression"
    return (.bv (BV.ofInt t.width v), t)
  | some (.genvar (some v)) => return (.bv (BV.ofInt 32 v), Ty.int)
  | some _ => notConst h n
  | none => error s!"undeclared identifier '{n}'"

def evalLit (l : Literal) (a : Ann) : Val :=
  match l with
  | .int il => toFinal (.bv (litValueIn il a.final)) a.self a.final
  | .real t => toFinal (.real (parseReal t)) a.self a.final
  | .time t => toFinal (.real (parseReal t)) a.self a.final
  | .unbased c =>
    let w := a.final.width
    if a.final.isReal then .real (if c == '1' then 1 else 0)
    else .bv (match c with
      | '0' => BV.zero w | '1' => ⟨w, mask w, 0⟩ | 'z' => BV.allZ w | _ => BV.allX w)
  | .str s => toFinal (.bv (if s.isEmpty then BV.zero 8 else BV.ofStr s)) a.self a.final
  | .null => .null

/-- The largest width of an evaluated constant (an implementation limit:
for example, a part-select `[4*n-1:0]` with an unsigned `n = 0` has
2^32 bits). -/
def constWidthLimit : Nat := 1 <<< 24

def unsupported (what : String := "") : TC α :=
  error (if what.isEmpty then "unsupported constant expression"
         else s!"unsupported constant expression: {what}")

/-- The members of the scope `id` of a `Ty.scope` (as `scopeMembers`). -/
def scopeMembersOf (env : Env) (id : String) : Option Scope :=
  if id.startsWith "unit:" then
    let u := (id.drop 5).toString
    match (env.units.get? u).bind (·.scope), env.curUnit with
    | _, some (cu, base) =>
      if cu == u then env.scopes[env.scopes.length - base - 1]?
      else (env.units.get? u).bind (·.scope)
    | sc, none => sc
  else env.blockScopes.get? id

/-- `sizeOf` of an expression is positive (for the termination proofs
of the evaluator). -/
theorem _root_.SV.Expr.sizeOf_pos [SizeOf α] (e : Expr α) : 0 < sizeOf e := by
  cases e <;> simp <;> omega

/-- The argument `k` of a call, with its membership (for the termination
proofs). -/
def getArg? (args : List (Expr Ann)) (k : Nat) : Option {x // x ∈ args} :=
  match h : args[k]? with
  | some x => some ⟨x, List.mem_of_getElem? h⟩
  | none => none

set_option hygiene false in
/-- The size facts of the termination proofs of the evaluator: an element
of one of the lists `set`, `items`, `xs`, `args`, `es` (as named in the
evaluator) is smaller than the list. -/
macro "ceval_size" : tactic =>
  `(tactic| first
    | omega
    | ((try subst_vars)
       first
       | (simp_all; done)
       | (simp_all; omega)
       | (have := List.sizeOf_lt_of_mem ‹_ ∈ items›
          first | (have := List.sizeOf_lt_of_mem ‹_ ∈ xs›; simp_all; omega) | (simp_all; omega))
       | (have := List.sizeOf_lt_of_mem ‹_ ∈ set›; simp_all; omega)
       | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; simp_all; omega)
       | (have := List.sizeOf_lt_of_mem ‹_ ∈ es›; simp_all; omega)))

/-- The termination proofs of the evaluator: the measure is the size of the
expression, then a rank. -/
macro "ceval_dec" : tactic =>
  `(tactic| first
    | decreasing_tactic
    | (simp_wf; first | (apply Prod.Lex.right; first | decide | omega) | (apply Prod.Lex.left; ceval_size)))

mutual

/-- Evaluate an annotated constant expression at its final type. -/
def evalA (h : Hooks) (e : Expr Ann) : TC Val := do
  let a := e.ann
  if a.self.width > constWidthLimit || a.final.width > constWidthLimit then
    error s!"a constant expression of {max a.self.width a.final.width} bits exceeds the implementation limit of {constWidthLimit} bits"
  match e with
  | .lit _ (.time t) =>
    -- in the time unit of the design element (5.8)
    let (u, p) := (← get).timeScale
    return toFinal (.real (timeLitValue t u p p)) a.self a.final
  | .lit _ l => return evalLit l a
  | .ident _ s n =>
    if s.isNone then
      if let some v := h.local? n then return toFinal v a.self a.final
    -- a class scope `C::` (also the default specialization `C#()::`) was
    -- checked when the expression was typed (8.25.1)
    let env ← get
    let sym ← if s.any (env.classes.contains ·) then adorned (lookup s n) else lookup s n
    if let some (.subr false ..) := sym then
      -- a function called without parentheses (13.5.5)
      return toFinal (← h.call s n []) a.self a.final
    let (v, t) ← symValue h n sym s.isNone
    let v := if decide (t = a.self) then v else convert v t a.self
    return toFinal v a.self a.final
  | .select _ b i =>
    if b.ann.self matches .scope _ then
      if h.inFun then error "a hierarchical reference in a constant function (13.4.3)"
      unsupported "a select of a scope"
    let bv ← evalA h b
    let r ← match b.ann.self with
      | .unpacked et d =>
        match d, bv with
        | _, .arr es =>
          match valInt? (← evalA h i) i.ann.final.signed with
          | some k =>
            let p := arrPos d k
            pure (if p ≥ 0 && p.toNat < es.size then es[p.toNat]! else defaultVal et)
          | none => pure (defaultVal et)
        | _, _ => unsupported "a select of an associative array"
      | .string =>
        match bv, valInt? (← evalA h i) i.ann.final.signed with
        | .str s, some k =>
          let cs := s.toList
          pure (.bv (BV.ofNat 8 (if k ≥ 0 && k.toNat < cs.length then (cs[k.toNat]!).toNat else 0)))
        | _, _ => pure (.bv (BV.zero 8))
      | bt =>
        let x := bv.toBV bt.width
        let w := a.self.width
        match valInt? (← evalA h i) i.ann.final.signed with
        | some k =>
          match selLayout bt k with
          | some (off, ew) => pure (.bv ((x.extract off ew).selIn a.self))
          | none => pure (.bv ((BV.allX w).selIn a.self))
        | none => pure (.bv ((BV.allX w).selIn a.self))
    return toFinal r a.self a.final
  | .range _ b m l =>
    let bv ← evalA h b
    let some mi := valInt? (← evalA h m) m.ann.final.signed |
      return toFinal (.bv ((BV.allX a.self.width).selIn a.self)) a.self a.final
    let some li := valInt? (← evalA h l) l.ann.final.signed |
      return toFinal (.bv ((BV.allX a.self.width).selIn a.self)) a.self a.final
    match b.ann.self, bv with
    | .unpacked et d, .arr es =>
      let p1 := arrPos d mi
      let p2 := arrPos d li
      let lo := min p1 p2
      let n := (p1 - p2).natAbs + 1
      return .arr ((List.range n).toArray.map fun (k : Nat) =>
        let p := lo + k
        if p ≥ 0 && p.toNat < es.size then es[p.toNat]! else defaultVal et)
    | bt, _ =>
      let (off, w) := rangeLayout bt mi li
      return toFinal (.bv (((bv.toBV bt.width).extract off w).selIn a.self)) a.self a.final
  | .indexed _ b st up wd =>
    let bv ← evalA h b
    let some w := valInt? (← evalA h wd) wd.ann.final.signed | unsupported "an x/z part-select width"
    let bt := b.ann.self
    match valInt? (← evalA h st) st.ann.final.signed with
    | none => return toFinal (.bv ((BV.allX a.self.width).selIn a.self)) a.self a.final
    | some s =>
      let (m, l) := if up then (s + w - 1, s) else (s, s - w + 1)
      match bt, bv with
      | .unpacked et d, .arr es =>
        let p1 := arrPos d m
        let p2 := arrPos d l
        let lo := min p1 p2
        return .arr ((List.range w.toNat).toArray.map fun (k : Nat) =>
          let p := lo + k
          if p ≥ 0 && p.toNat < es.size then es[p.toNat]! else defaultVal et)
      | _, _ =>
        let (r, _) := leadDim bt
        let (m, l) := if r.msb ≥ r.lsb then (m, l) else (l, m)
        let (off, ww) := rangeLayout bt m l
        return toFinal (.bv (((bv.toBV bt.width).extract off ww).selIn a.self)) a.self a.final
  | .member _ b f =>
    match b.ann.self with
    | .scope id =>
      -- a parameter of another scope (23.6)
      if h.inFun then error "a hierarchical reference in a constant function (13.4.3)"
      let (v, t) ← symValue h f ((scopeMembersOf (← get) id).bind (·.get? f))
      return toFinal (if decide (t = a.self) then v else convert v t a.self) a.self a.final
    | .cls c =>
      let (v, t) ← symValue h f (classMember? (← get) c f)
      return toFinal (if decide (t = a.self) then v else convert v t a.self) a.self a.final
    | t@(.struct _ .taggedUnion packed _ _) =>
      let v ← evalA h b
      let some (i, mt) := memberIndex t f | unsupported s!"member '{f}'"
      if mt == .void || currentMember? v t != some i then
        error s!"tagged union member '{f}' accessed while it is not the current member (11.9)"
      match packed, v with
      | false, .strct fs => return toFinal fs[1]! a.self a.final
      | _, v => return toFinal (.bv ((v.toBV t.width).extract 0 mt.width)) a.self a.final
    | t@(.struct _ _ true _ _) =>
      let bv ← evalA h b
      match memberLayout t f with
      | some (off, w, _) => return toFinal (.bv ((bv.toBV t.width).extract off w)) a.self a.final
      | none => unsupported s!"member '{f}'"
    | t@(.struct _ _ false _ _) =>
      let bv ← evalA h b
      match memberIndex t f, bv with
      | some (i, _), .strct fs => return toFinal fs[i]! a.self a.final
      | _, _ => unsupported s!"member '{f}'"
    | _ => unsupported
  | .unary _ op x =>
    let f := a.final
    let v ← evalA h x
    if op.isArith then
      if f.isReal then
        let r := v.toReal x.ann.final.signed
        return .real (if op == .minus then -r else r)
      let bv := (v.toBV f.width).resize f.width f.signed
      return .bv (match op with
        | .minus => bv.neg
        | .bnot => bv.bnot
        -- unary plus is an arithmetic operator: x if any bit is x or z (11.4.3)
        | _ => if bv.b != 0 then BV.allX bv.w else bv)
    else
      let r : B3 := match op, v with
        | .lnot, v => (truthOf v).not
        | .redAnd, .bv b => b.redAnd
        | .redNand, .bv b => b.redAnd.not
        | .redOr, .bv b => b.redOr
        | .redNor, .bv b => b.redOr.not
        | .redXor, .bv b => b.redXor
        | .redXnor, .bv b => b.redXor.not
        | _, _ => .x
      return toFinal (.bv (BV.ofB3 r)) a.self f
  | .binary _ op l r => evalBinary h op l r a
  | .cond _ c t f =>
    match truthOf (← evalA h c) with
    | .t => return condBranch (← evalA h t) t.ann.final a.final
    | .f => return condBranch (← evalA h f) f.ann.final a.final
    | .x =>
      return condMerge a.final (condBranch (← evalA h t) t.ann.final a.final)
        (condBranch (← evalA h f) f.ann.final a.final)
  | .inside _ x set =>
    let v ← evalA h x
    let mut res : B3 := .f
    for it in set do
      let r ← match _hm : it with
        | .rangeItem _ lo hi =>
          match v with
          | .bv xv =>
            let lv ← if lo matches .dollar _ then pure none else some <$> evalA h lo
            let hv ← if hi matches .dollar _ then pure none else some <$> evalA h hi
            let sg := x.ann.final.signed
            let w := xv.w
            let ge := match lv with
              | some lv => (BV.lt xv (lv.toBV w) sg).not
              | none => B3.t
            let le := match hv with
              | some hv => BV.lt (hv.toBV w) xv sg |>.not
              | none => B3.t
            pure (ge.and le)
          | v =>
            let lv ← evalA h lo
            let hv ← evalA h hi
            let rv := v.toReal false
            pure (.ofBool (lv.toReal false ≤ rv && rv ≤ hv.toReal false))
        | it =>
          match v, ← evalA h it with
          | .bv xv, .bv iv => pure (BV.wildEq xv (iv.resize xv.w false))
          | v, iv => pure (.ofBool (v == iv))
      res := res.or r
    return toFinal (.bv (BV.ofB3 res)) a.self a.final
  | .concat _ es =>
    let vs ← es.mapM (evalA h)
    if a.self matches .string then
      return toFinal (.str (String.join (vs.map fun v => match v with
        | .str s => s
        | v => (v.toBV 8).toStr))) a.self a.final
    let r := vs.foldl (fun acc v => acc.concat (v.toBV 0)) (BV.zero 0)
    return toFinal (.bv r) a.self a.final
  | .repl _ n es =>
    let some k := valInt? (← evalA h n) n.ann.final.signed | unsupported "an x/z replication count"
    let vs ← es.mapM (evalA h)
    if a.self matches .string then
      let s := String.join ((vs.zip es).map fun (v, x) => match v with
        | .str s => s
        | v => (v.toBV (max 8 x.ann.final.width)).toStr)
      return toFinal (.str (String.join (List.replicate k.toNat s))) a.self a.final
    let one := vs.foldl (fun acc v => acc.concat (v.toBV 0)) (BV.zero 0)
    let r := (List.range k.toNat).foldl (fun acc _ => acc.concat one) (BV.zero 0)
    return toFinal (.bv r) a.self a.final
  | .call _ s n args =>
    h.precheck s n
    let vs ← args.mapM fun x => do
      if x matches .empty _ then return none
      return some (← evalA h x, x.ann.final)
    return toFinal (← h.call s n vs) a.self a.final
  | .sysCall _ n args => return toFinal (← sysFun h n args a) a.self a.final
  | .castSimple _ _ x | .castPrimary _ _ x =>
    let v ← evalA h x
    return toFinal (convert v x.ann.final a.self) a.self a.final
  | .castSign _ _ x =>
    let v ← evalA h x
    return toFinal (.bv ((v.toBV a.self.width).resize a.self.width x.ann.final.signed)) a.self a.final
  | .castConst _ x => return toFinal (← evalA h x) x.ann.final a.final
  | .pattern _ items => return toFinal (← evalPattern h a.self items) a.self a.final
  | .tagged _ m x =>
    let some (i, mt) := memberIndex a.self m | unsupported s!"member '{m}'"
    let v ← if mt == .void then pure Val.null else evalItem h x mt
    return toFinal (taggedVal a.self i v) a.self a.final
  | .uconcat _ items =>
    let et := match a.self with
      | .unpacked et _ => et
      | _ => Ty.void
    let mut es := #[]
    for x in items do
      let v ← evalA h x
      match x.ann.self with
      | xt@(.unpacked xe _) =>
        if Ty.equiv et xt then es := es.push (convert v x.ann.final et)
        else
          match v with
          | .arr vs => for y in vs do es := es.push (convert y xe et)
          | _ => pure ()
      | _ => es := es.push (convert v x.ann.final et)
    return .arr es
  | .methodCall _ o n as =>
    if o.ann.self matches .cls _ then
      error s!"a call of the method '{n}' through a class handle is not a constant function call (13.4.3)"
    unless as.isEmpty do unsupported
    -- built-in methods of arrays, strings and enums (7.5–7.12, 6.16, 6.19.5)
    match o.ann.self, n with
    | .unpacked _ (.range r), "size" => return toFinal (.bv (BV.ofNat 32 r.width)) a.self a.final
    | .unpacked .., "size" =>
      match ← evalA h o with
      | .arr es => return toFinal (.bv (BV.ofNat 32 es.size)) a.self a.final
      | _ => unsupported s!"method '{n}'"
    | .string, "len" =>
      match ← evalA h o with
      | .str s => return toFinal (.bv (BV.ofNat 32 s.length)) a.self a.final
      | _ => unsupported s!"method '{n}'"
    | t@(.enum _ _ items), _ =>
      match n, items.head?, items.getLast? with
      | "num", _, _ => return toFinal (.bv (BV.ofNat 32 items.length)) a.self a.final
      | "first", some (_, v), _ | "last", _, some (_, v) =>
        return toFinal (.bv (BV.ofInt t.width v)) a.self a.final
      | _, _, _ => unsupported s!"method '{n}'"
    | _, _ => unsupported s!"method '{n}'"
  | .dollar _ => unsupported "'$'"
  | _ => unsupported
termination_by (sizeOf e, 0)
decreasing_by all_goals ceval_dec

def evalBinary (h : Hooks) (op : BinOp) (l r : Expr Ann) (a : Ann) : TC Val := do
  let f := a.final
  if op.isArith then
    let lv ← evalA h l
    let rv ← evalA h r
    if f.isReal then
      let x := lv.toReal l.ann.final.signed
      let y := rv.toReal r.ann.final.signed
      if op == .mod then unsupported "'%' of real operands"
      return .real (match op with
        | .add => x + y | .sub => x - y | .mul => x * y | .div => x / y
        | _ => 0)
    let w := f.width
    let x := (lv.toBV w).resize w f.signed
    let y := (rv.toBV w).resize w f.signed
    -- division by zero yields x (11.4.2)
    return .bv (match op with
      | .add => x.add y | .sub => x.sub y | .mul => x.mul y
      | .div => x.div y f.signed | .mod => x.mod y f.signed
      | .band => x.band y | .bor => x.bor y | .bxor => x.bxor y | .bxnor => x.bxnor y
      | _ => BV.allX w)
  else if op.isCompare then
    let lv ← evalA h l
    let rv ← evalA h r
    let lt := l.ann.final
    let rt := r.ann.final
    let res : B3 ←
      if lt.isReal || rt.isReal then
        let x := lv.toReal lt.signed
        let y := rv.toReal rt.signed
        pure (.ofBool (match op with
          | .eq | .caseEq | .wildEq => x == y | .neq | .caseNeq | .wildNeq => x != y
          | .lt => x < y | .le => x ≤ y | .gt => x > y | _ => x ≥ y))
      else match lv, rv with
        | .bv x, .bv y =>
          let w := max x.w y.w
          let sg := lt.signed && rt.signed
          let x := x.resize w sg
          let y := y.resize w sg
          pure (match op with
            | .eq => x.eq y | .neq => (x.eq y).not
            | .caseEq => .ofBool (x.caseEq y) | .caseNeq => .ofBool !(x.caseEq y)
            | .wildEq => x.wildEq y | .wildNeq => (x.wildEq y).not
            | .lt => x.lt y sg | .le => (y.lt x sg).not
            | .gt => y.lt x sg | _ => (x.lt y sg).not)
        | .str x, .str y =>
          pure (.ofBool (match op with
            | .eq | .caseEq => x == y | .neq | .caseNeq => x != y
            | .lt => decide (x < y) | .le => decide (x ≤ y)
            | .gt => decide (y < x) | _ => decide (y ≤ x)))
        | .str x, .bv y | .bv y, .str x =>
          let eq := x == y.toStr
          pure (.ofBool (if op == .neq || op == .caseNeq then !eq else eq))
        | x, y =>
          let eq := x == y
          pure (.ofBool (if op == .neq || op == .caseNeq then !eq else eq))
    return toFinal (.bv (BV.ofB3 res)) a.self f
  else if op.isLogical then
    let lx := truthOf (← evalA h l)
    let res ← match op with
      | .land => if lx == .f then pure B3.f else pure (lx.and (truthOf (← evalA h r)))
      | .lor => if lx == .t then pure B3.t else pure (lx.or (truthOf (← evalA h r)))
      | .implies => if lx == .f then pure B3.t else pure (lx.not.or (truthOf (← evalA h r)))
      | _ =>
        let ry := truthOf (← evalA h r)
        pure (match lx, ry with
          | .x, _ | _, .x => B3.x
          | a, b => .ofBool (a == b))
    return toFinal (.bv (BV.ofB3 res)) a.self f
  else
    let lv ← evalA h l
    let rv ← evalA h r
    if op == .pow && f.isReal then
      return .real (Float.pow (lv.toReal l.ann.final.signed) (rv.toReal r.ann.final.signed))
    let w := f.width
    let x := (lv.toBV w).resize w f.signed
    let n := rv.toBV r.ann.final.width
    return .bv (match op with
      | .pow => x.pow n f.signed r.ann.final.signed
      | .shl | .ashl => x.shl n
      | .shr => x.shr n false
      | _ => x.shr n f.signed)

termination_by (sizeOf l + sizeOf r, 1)
decreasing_by all_goals (have := Expr.sizeOf_pos l; have := Expr.sizeOf_pos r; ceval_dec)

/-- An item of an assignment pattern, as a value of the element type `et`. -/
def evalItem (h : Hooks) (x : Expr Ann) (et : Ty) : TC Val := do
  let v ← evalA h x
  return convert v x.ann.final et
termination_by (sizeOf x, 1)
decreasing_by all_goals ceval_dec

/-- Assignment patterns (10.9) for a target type. -/
def evalPattern (h : Hooks) (t : Ty) (items : List (Expr Ann)) : TC Val := do
  match t with
  | .unpacked et (.range r) =>
    let mut es := Array.replicate r.width (defaultVal et)
    let mut i := 0
    for it in items do
      match _hm : it with
      | .keyDefault _ x =>
        let v ← evalItem h x et
        es := Array.replicate r.width v
      | _ => pure ()
    for it in items do
      match _hm : it with
      | .keyIndex _ (.typeArg kt _) x | .keyIndex _ (.sysCall kt "$type" []) x =>
        if decide (kt.self = et) then es := Array.replicate r.width (← evalItem h x et)
      | _ => pure ()
    for it in items do
      match _hm : it with
      | .keyDefault .. | .keyIndex _ (.typeArg ..) _ | .keyIndex _ (.sysCall _ "$type" []) _ => pure ()
      | .keyIndex _ k x =>
        let some ki := valInt? (← evalA h k) k.ann.final.signed | pure ()
        let p := arrPos (.range r) ki
        if p ≥ 0 && p.toNat < es.size then es := es.set! p.toNat (← evalItem h x et)
      | .repl _ n xs =>
        let some k := valInt? (← evalA h n) n.ann.final.signed | pure ()
        for _ in [0:k.toNat] do
          for x in xs do
            if i < es.size then es := es.set! i (← evalItem h x et)
            i := i + 1
      | x =>
        if i < es.size then es := es.set! i (← evalItem h x et)
        i := i + 1
    return .arr es
  | .unpacked et _ =>
    let mut es := #[]
    for it in items do
      match _hm : it with
      | .repl _ n xs =>
        let some k := valInt? (← evalA h n) n.ann.final.signed | pure ()
        for _ in [0:k.toNat] do
          for x in xs do es := es.push (← evalItem h x et)
      | x => es := es.push (← evalItem h x et)
    return .arr es
  | .struct _ _ _ _ ms =>
    let l := ms.toList
    let mut vals : Array Val := l.toArray.map fun (_, mt) => defaultVal mt
    -- the members in the order in which they are set
    let mut ord : Array Nat := #[]
    for it in items do
      match _hm : it with
      | .keyDefault _ x =>
        let mut j := 0
        for (_, mt) in l do
          vals := vals.set! j (← evalItem h x mt)
          ord := ord.push j
          j := j + 1
      | _ => pure ()
    for it in items do
      match _hm : it with
      | .keyIndex _ (.typeArg kt _) x | .keyIndex _ (.sysCall kt "$type" []) x =>
        let mut j := 0
        for (_, mt) in l do
          if decide (mt = kt.self) then
            vals := vals.set! j (← evalItem h x mt)
            ord := ord.push j
          j := j + 1
      | _ => pure ()
    let mut i := 0
    for it in items do
      match _hm : it with
      | .keyDefault .. | .keyIndex _ (.typeArg ..) _ | .keyIndex _ (.sysCall _ "$type" []) _ => pure ()
      | .keyMember _ n x =>
        match l.findIdx? (·.1 == n) with
        | some j =>
          vals := vals.set! j (← evalItem h x (l[j]!).2)
          ord := ord.push j
        | none => pure ()
      | .repl _ n xs =>
        let some k := valInt? (← evalA h n) n.ann.final.signed | pure ()
        for _ in [0:k.toNat] do
          for x in xs do
            if hi : i < l.length then
              vals := vals.set! i (← evalItem h x (l[i]).2)
              ord := ord.push i
            i := i + 1
      | x =>
        if hi : i < l.length then
          vals := vals.set! i (← evalItem h x (l[i]).2)
          ord := ord.push i
        i := i + 1
    return structPatternVal t vals ord.toList
  | t =>
    -- a packed array or vector: items from the left
    let (r, ew) := leadDim t
    let n := r.width
    let et := match t with
      | .packedArr e [_] => e
      | _ => Ty.bv ew false t.fs
    let mut es : Array BV := Array.replicate n (BV.zero ew)
    for it in items do
      match _hm : it with
      | .keyDefault _ x =>
        es := Array.replicate n ((← evalItem h x et).toBV ew)
      | _ => pure ()
    for it in items do
      match _hm : it with
      | .keyIndex _ (.typeArg kt _) x | .keyIndex _ (.sysCall kt "$type" []) x =>
        if decide (kt.self = et) then es := Array.replicate n ((← evalItem h x et).toBV ew)
      | _ => pure ()
    let mut i := 0
    for it in items do
      match _hm : it with
      | .keyDefault .. | .keyIndex _ (.typeArg ..) _ | .keyIndex _ (.sysCall _ "$type" []) _ => pure ()
      | .keyIndex _ k x =>
        let some ki := valInt? (← evalA h k) k.ann.final.signed | pure ()
        let p := if r.msb ≥ r.lsb then r.msb - ki else ki - r.msb
        if p ≥ 0 && p.toNat < n then es := es.set! p.toNat ((← evalItem h x et).toBV ew)
      | .repl _ k xs =>
        let some c := valInt? (← evalA h k) k.ann.final.signed | pure ()
        for _ in [0:c.toNat] do
          for x in xs do
            if i < n then es := es.set! i ((← evalItem h x et).toBV ew)
            i := i + 1
      | x =>
        if i < n then es := es.set! i ((← evalItem h x et).toBV ew)
        i := i + 1
    return .bv (es.foldl (fun acc v => acc.concat v) (BV.zero 0))
termination_by (sizeOf items, 1)
decreasing_by all_goals ceval_dec

/-- The system functions of constant expressions (11.2.1, 20). -/
def sysFun (h : Hooks) (n : String) (args : List (Expr Ann)) (a : Ann) : TC Val := do
  let argV (k : Nat) : TC Val := do
    match getArg? args k with
    | some ⟨x, _⟩ => evalA h x
    | none => unsupported s!"'{n}' without an argument"
  let argR (k : Nat) : TC Float := do
    match getArg? args k with
    | some ⟨x, _⟩ => return (← evalA h x).toReal x.ann.final.signed
    | none => unsupported s!"'{n}' without an argument"
  match n with
  | "$signed" | "$unsigned" =>
    let v ← argV 0
    return .bv (v.toBV a.self.width)
  | "$bits" =>
    match getArg? args 0 with
    | some ⟨x, _⟩ =>
      let w ← match x.ann.self with
        | .string => do
          match ← evalA h x with
          | .str s => pure (8 * s.length)
          | _ => pure 0
        | .unpacked _ (.range _) | .struct .. => pure (bitsOf x.ann.self)
        | t@(.unpacked ..) => do
          -- a dynamically sized array: its current size (20.6.2)
          match ← evalA h x with
          | .arr es => pure (es.size * bitsOf (match t with | .unpacked e _ => e | t => t))
          | _ => pure 0
        | t => pure (bitsOf t)
      return .bv (BV.ofNat 32 w)
    | none => return .bv (BV.zero 32)
  | "$clog2" =>
    let some ⟨x, _⟩ := getArg? args 0 | unsupported "'$clog2' without an argument"
    let v ← evalA h x
    let some k := valInt? v false | error "the argument of $clog2 has x or z bits (20.8.1)"
    return .bv (BV.ofNat 32 (clog2 k.toNat))
  | "$countones" | "$onehot" | "$onehot0" | "$isunknown" | "$countbits" =>
    let v ← argV 0
    let x := v.toBV 0
    let ones := BV.popCount x.ones
    match n with
    | "$countones" => return .bv (BV.ofNat 32 ones)
    | "$onehot" => return .bv (BV.ofBool (ones == 1 && x.b == 0))
    | "$onehot0" => return .bv (BV.ofBool (ones ≤ 1 && x.b == 0))
    | "$isunknown" => return .bv (BV.ofBool (x.b != 0))
    | _ =>
      let mut cnt := 0
      let cs ← (args.attach.drop 1).mapM fun ⟨c, _⟩ => do return lsbOf (← evalA h c)
      for k in [0:x.w] do
        let bit := lsbOf (.bv (x.extract k 1))
        if cs.any (· == bit) then cnt := cnt + 1
      return .bv (BV.ofNat 32 cnt)
  | "$size" | "$left" | "$right" | "$low" | "$high" | "$increment" | "$dimensions"
  | "$unpacked_dimensions" =>
    let some ⟨x, _⟩ := getArg? args 0 | unsupported s!"'{n}' without an argument"
    let t := x.ann.self
    -- the dimension (20.7): 1 by default
    let dim ← match getArg? args 1 with
      | some ⟨d, _⟩ => do
        let some k := valInt? (← evalA h d) d.ann.final.signed | unsupported s!"'{n}' with an x/z dimension"
        pure k
      | none => pure 1
    let ds := queryDims t
    if n == "$dimensions" then return .bv (BV.ofNat 32 ds.length)
    if n == "$unpacked_dimensions" then
      return .bv (BV.ofNat 32 (unpackedDimCount t))
    let r? ← match ds[(dim - 1).toNat]? with
      | some (some r) => pure (some r)
      | some none =>
        if dim == 1 then
          match ← evalA h x with
          | .arr es => pure (some ⟨0, (es.size : Int) - 1⟩)
          | _ => pure none
        else unsupported s!"'{n}' of a dynamically sized dimension"
      | none =>
        if dim == 1 && t matches .string then
          match ← evalA h x with
          | .str s => pure (some ⟨0, (s.length : Int) - 1⟩)
          | _ => pure none
        else pure none
    -- a dimension that does not exist: 'x (20.7)
    let some r := r? | return .bv (BV.allX 32)
    let res : Int :=
      if n == "$size" then (if r.msb == 0 && r.lsb == -1 then 0 else (r.width : Int))
      else if n == "$left" then r.msb else if n == "$right" then r.lsb
      else if n == "$low" then min r.msb r.lsb else if n == "$high" then max r.msb r.lsb
      else if r.msb ≥ r.lsb then 1 else -1
    return .bv (BV.ofInt 32 res)
  | "$itor" => return .real (← argR 0)
  | "$rtoi" =>
    -- truncation toward zero (20.5)
    let f ← argR 0
    let t := if f < 0 then -((-f).floor) else f.floor
    return .bv (BV.ofInt 32 (floatToInt t))
  | "$realtobits" => return .bv (BV.ofNat 64 (← argR 0).toBits.toNat)
  | "$bitstoreal" => return .real (Float.ofBits ((← argV 0).toBV 64).a.toUInt64)
  | "$shortrealtobits" => return .bv (BV.ofNat 32 (← argR 0).toFloat32.toBits.toNat)
  | "$bitstoshortreal" => return .real (Float32.ofBits ((← argV 0).toBV 32).a.toUInt32).toFloat
  | "$sqrt" | "$ln" | "$log10" | "$exp" | "$floor" | "$ceil" | "$sin" | "$cos" | "$tan"
  | "$asin" | "$acos" | "$atan" | "$sinh" | "$cosh" | "$tanh" | "$asinh" | "$acosh" | "$atanh" =>
    let f ← argR 0
    return .real (match n with
      | "$sqrt" => f.sqrt | "$ln" => f.log | "$log10" => f.log10 | "$exp" => f.exp
      | "$floor" => f.floor | "$ceil" => f.ceil | "$sin" => f.sin | "$cos" => f.cos
      | "$tan" => f.tan | "$asin" => f.asin | "$acos" => f.acos | "$atan" => f.atan
      | "$sinh" => f.sinh | "$cosh" => f.cosh | "$tanh" => f.tanh | "$asinh" => f.asinh
      | "$acosh" => f.acosh | _ => f.atanh)
  | "$pow" | "$atan2" | "$hypot" =>
    let fx ← argR 0
    let fy ← argR 1
    return .real (match n with
      | "$pow" => Float.pow fx fy | "$atan2" => Float.atan2 fx fy
      | _ => Float.sqrt (fx * fx + fy * fy))
  | "$isunbounded" => return .bv (BV.ofBool false)
  | "$typename" =>
    match getArg? args 0 with
    | some ⟨x, _⟩ => return .str (toString x.ann.self)
    | none => return .str ""
  | _ => error s!"the system function '{n}' is not allowed in a constant expression (11.2.1)"
termination_by (sizeOf args, 1)
decreasing_by all_goals ceval_dec

end

/-- The bit path of an lvalue (10.4) into the local variable it writes,
for the interpreter of constant functions (13.4.3): the variable, the
path, and the type of the part.  `none` for an index that is x/z or out
of range (the write has no effect). -/
def lpath (h : Hooks) (e : Expr Ann) : TC (Option (String × List Sel × Ty)) := do
  match e with
  | .ident a none n =>
    if (h.local? n).isNone then
      error s!"assignment to '{n}', which is not a local variable of the constant function (13.4.3)"
    return some (n, [], a.self)
  | .ident _ _ n =>
    error s!"assignment to '{n}', which is not a local variable of the constant function (13.4.3)"
  | .member a b f =>
    let some (n, p, t) ← lpath h b | return none
    match t with
    | .struct _ .taggedUnion _ _ _ =>
      unsupported "an assignment to a member of a tagged union in a constant function"
    | .struct _ _ true _ _ =>
      match memberLayout t f with
      | some (off, w, mt) => return some (n, addBits p off w, mt)
      | none => unsupported s!"member '{f}'"
    | .struct _ _ false _ _ =>
      match memberIndex t f with
      | some (i, mt) => return some (n, p ++ [.field i], mt)
      | none => unsupported s!"member '{f}'"
    | _ => return some (n, p, a.self)
  | .select a b i =>
    let some (n, p, t) ← lpath h b | return none
    match t with
    | .unpacked et d =>
      match valInt? (← evalA h i) i.ann.final.signed with
      | some k => return some (n, p ++ [.elem (arrPos d k)], et)
      | none => return none
    | bt =>
      match valInt? (← evalA h i) i.ann.final.signed with
      | some k =>
        match selLayout bt k with
        | some (off, w) => return some (n, addBits p off w, a.self)
        | none => return none
      | none => return none
  | .range a b m l =>
    let some (n, p, t) ← lpath h b | return none
    let some mi := valInt? (← evalA h m) m.ann.final.signed | return none
    let some li := valInt? (← evalA h l) l.ann.final.signed | return none
    let (off, w) := rangeLayout t mi li
    return some (n, addBits p off w, a.self)
  | .indexed a b st up wd =>
    let some (n, p, t) ← lpath h b | return none
    let some w := valInt? (← evalA h wd) wd.ann.final.signed | return none
    let some s := valInt? (← evalA h st) st.ann.final.signed | return none
    let (m, l) := if up then (s + w - 1, s) else (s, s - w + 1)
    let (rg, _) := leadDim t
    let (m, l) := if rg.msb ≥ rg.lsb then (m, l) else (l, m)
    let (off, ww) := rangeLayout t m l
    return some (n, addBits p off ww, a.self)
  | _ => unsupported "this left-hand side in a constant function"
where
  addBits (p : List Sel) (off : Int) (w : Nat) : List Sel :=
    match p.getLast? with
    | some (.bits o _) => p.dropLast ++ [.bits (o + off) w]
    | _ => p ++ [.bits off w]

/-! ## Constant functions (13.4.3) -/

/-- The bounds of the evaluation of a constant function call: loop
iterations and calls, and the depth of nested calls. -/
def constStepLimit : Nat := 1000000
def constDepthLimit : Nat := 1000

/-- The local variables of a constant function being interpreted, the
innermost block first. -/
abbrev Frame := List (Std.HashMap String Val)

def Frame.get? (fr : Frame) (n : String) : Option Val := fr.findSome? (·.get? n)

/-- Declare a local variable in the innermost block. -/
def Frame.decl (fr : Frame) (n : String) (v : Val) : Frame :=
  match fr with
  | m :: r => m.insert n v :: r
  | [] => [({} : Std.HashMap String Val).insert n v]

/-- Set the local variable `n` (innermost first). -/
def Frame.set (fr : Frame) (n : String) (v : Val) : Frame :=
  match fr with
  | m :: r => if m.contains n then m.insert n v :: r else m :: Frame.set r n v
  | [] => []

/-- A local variable of a block: its type and initializer, or the value
of a local parameter. -/
structure LocalDecl where
  name : String
  ty   : Ty
  init : Option (Expr Ann)
  val  : Option Val := none
  deriving Inhabited

/-- The statements of a constant function, typed (once per call). -/
inductive CStmt where
  | skip
  /-- the position of the statement, for errors -/
  | at (p : Pos) (s : CStmt)
  /-- `l op= r` (10.4, 11.4.1) -/
  | assign (lhs : Expr Ann) (op : AssignOp) (rhs : Expr Ann)
  | incDec (op : IncDec) (x : Expr Ann)
  /-- an expression evaluated for its side effects (a function call) -/
  | eval (e : Expr Ann)
  /-- a statement that is an error when it is executed -/
  | fail (msg : String)
  | ifs (c : Expr Ann) (t : CStmt) (e : CStmt)
  /-- the expression and the labels at their common type (12.5);
  `dflt` is the default item -/
  | case (k : CaseKind) (inside : Bool) (e : Expr Ann) (items : List (List (Expr Ann) × CStmt))
      (dflt : CStmt)
  | block (decls : List LocalDecl) (body : List CStmt)
  | forLoop (decls : List LocalDecl) (init : List CStmt) (c : Option (Expr Ann))
      (step : List CStmt) (body : CStmt)
  | whileLoop (c : Expr Ann) (body : CStmt)
  | doWhile (body : CStmt) (c : Expr Ann)
  | repeatLoop (n : Expr Ann) (body : CStmt)
  | forever (body : CStmt)
  | foreach (arr : Expr Ann) (vars : List (Option String)) (body : CStmt)
  | ret (e : Option (Expr Ann))
  | brk
  | cont
  deriving Inhabited

/-- How a statement completes. -/
inductive Flow where
  | normal | brk | cont
  | ret (v : Option Val)
  deriving Inhabited

/-- The error of a constant function call that exceeds `constStepLimit`. -/
def stepLimitError : TC α :=
  error s!"the evaluation of a constant function call takes more than {constStepLimit} loop iterations and calls (13.4.3)"

/-- Count a loop iteration or a call against `constStepLimit`.  Every
iteration of a loop of a constant function calls `tick` first, so that a
loop ends, with this error, after at most `constStepLimit + 1` iterations;
the loops are bounded by that. -/
def tick : TC Unit := do
  let n := (← get).constSteps + 1
  if n > constStepLimit then stepLimitError
  modify fun e => { e with constSteps := n }

/-- The constant function being interpreted: the hooks for its local
variables, and its return type. -/
structure Ctx where
  hooks : Frame → Hooks
  ret   : Ty

instance : Inhabited Ctx := ⟨{ hooks := fun _ => default, ret := .void }⟩

mutual

def execList (c : Ctx) (fr : Frame) (ss : List CStmt) : TC (Flow × Frame) := do
  let mut fr := fr
  for s in ss do
    let (fl, fr') ← exec c fr s
    fr := fr'
    unless fl matches .normal do return (fl, fr)
  return (.normal, fr)
termination_by (sizeOf ss, 0)
decreasing_by all_goals ceval_dec

/-- The local variables of a block, initialized in order (6.8). -/
def declLocals (c : Ctx) (fr : Frame) (ds : List LocalDecl) : TC Frame := do
  let mut fr := fr
  for d in ds do
    let v ← match d.val, d.init with
      | some v, _ => pure v
      | none, some i => do pure (convert (← evalA (c.hooks fr) i) i.ann.final d.ty)
      | none, none => pure (defaultVal d.ty)
    fr := fr.decl d.name v
  return fr

/-- Assign the value `v` of type `vty` to the lvalue `lhs` (10.4). -/
def assignTo (c : Ctx) (fr : Frame) (lhs : Expr Ann) (v : Val) (vty : Ty) : TC Frame := do
  match lhs with
  | .concat _ es =>
    let total := es.foldl (fun s x => s + x.ann.self.width) 0
    let bv := (v.toBV total).resize total vty.signed
    let mut off := total
    let mut fr := fr
    for x in es do
      let w := x.ann.self.width
      off := off - w
      fr ← assignTo c fr x (.bv (bv.extract off w)) (Ty.bv w false true)
    return fr
  | _ =>
    let some (n, path, t) ← lpath (c.hooks fr) lhs | return fr
    let cur := (fr.get? n).getD .null
    return fr.set n (updatePath cur path (convert v vty t))
termination_by sizeOf lhs

/-- The current value of the lvalue `lhs`. -/
def readL (c : Ctx) (fr : Frame) (lhs : Expr Ann) : TC Val := do
  let some (n, path, t) ← lpath (c.hooks fr) lhs | return defaultVal lhs.ann.self
  return readPath ((fr.get? n).getD .null) path t

/-- `l op= r` (11.4.1): `l = l op r` with `l` at its own type. -/
def opAssign (c : Ctx) (fr : Frame) (la : Expr Ann) (op : AssignOp) (ra : Expr Ann) :
    TC Frame := do
  let rv ← evalA (c.hooks fr) ra
  match op.toBinOp? with
  | none => assignTo c fr la rv ra.ann.final
  | some b =>
    let lty := la.ann.self
    let lv ← readL c fr la
    let f := ra.ann.final
    let new : Val :=
      if b.isShiftPow then
        let x := lv.toBV lty.width
        let n := rv.toBV f.width
        .bv (match b with
          | .shl | .ashl => x.shl n
          | .shr => x.shr n false
          | .ashr => x.shr n lty.signed
          | _ => x.pow n lty.signed f.signed)
      else if f.isReal || lty.isReal then
        let x := lv.toReal lty.signed
        let y := rv.toReal f.signed
        .real (match b with
          | .add => x + y | .sub => x - y | .mul => x * y | .div => x / y | _ => 0)
      else
        let w := max lty.width f.width
        let sg := f.signed
        let x := (lv.toBV lty.width).resize w lty.signed
        let y := (rv.toBV f.width).resize w sg
        .bv (match b with
          | .add => x.add y | .sub => x.sub y | .mul => x.mul y
          | .div => x.div y sg | .mod => x.mod y sg
          | .band => x.band y | .bor => x.bor y | .bxor => x.bxor y | _ => x.bxnor y)
    let nty := if new matches .real _ then Ty.real .real else
      Ty.bv (match new with | .bv x => x.w | _ => 0) lty.signed true
    assignTo c fr la new nty

/-- Run a loop body: `some` result ends the loop. -/
def loopBody (c : Ctx) (fr : Frame) (body : CStmt) : TC (Option Flow × Frame) := do
  let (fl, fr) ← exec c fr body
  match fl with
  | .brk => return (some .normal, fr)
  | .ret _ => return (some fl, fr)
  | _ => return (none, fr)
termination_by (sizeOf body, 1)
decreasing_by all_goals ceval_dec

def isTrue (c : Ctx) (fr : Frame) (e : Expr Ann) : TC Bool := do
  return truthOf (← evalA (c.hooks fr) e) == .t

/-- A statement of a constant function. -/
def exec (c : Ctx) (fr : Frame) (s : CStmt) : TC (Flow × Frame) := do
  match s with
  | .skip => return (.normal, fr)
  | .at p s => withPos p (exec c fr s)
  | .assign l op r => return (.normal, ← opAssign c fr l op r)
  | .incDec op x =>
    let t := x.ann.self
    let old ← readL c fr x
    let new : Val := if t.isReal then
        let f := old.toReal false
        .real (if op == .preInc || op == .postInc then f + 1 else f - 1)
      else
        let bv := old.toBV t.width
        let one := BV.ofNat t.width 1
        .bv (if op == .preInc || op == .postInc then bv.add one else bv.sub one)
    return (.normal, ← assignTo c fr x new t)
  | .eval e =>
    let _ ← evalA (c.hooks fr) e
    return (.normal, fr)
  | .fail msg => error msg
  | .ifs cnd t e => if ← isTrue c fr cnd then exec c fr t else exec c fr e
  | .case k ins e items dflt =>
    let h := c.hooks fr
    let v ← evalA h e
    for ⟨(ls, body), _⟩ in items.attach do
      for l in ls do
        let hit ← match ins, l, v with
          | true, .rangeItem _ lo hi, .bv x => do
            let lv := (← evalA h lo).toBV x.w
            let hv := (← evalA h hi).toBV x.w
            let sg := lo.ann.final.signed
            pure ((BV.lt x lv sg).not == .t && (BV.lt hv x sg).not == .t)
          | true, l, .bv x => do pure (BV.wildEq x ((← evalA h l).toBV x.w) == .t)
          | _, l, _ => do pure (caseMatchV k v (← evalA h l))
        if hit then return ← exec c fr body
    exec c fr dflt
  | .block ds body =>
    let fr' ← declLocals c ({} :: fr) ds
    let (fl, fr') ← execList c fr' body
    return (fl, fr'.drop 1)
  | .forLoop ds init cnd step body =>
    let mut fr ← declLocals c ({} :: fr) ds
    let (_, fr1) ← execList c fr init
    fr := fr1
    for _ in [0:constStepLimit + 1] do
      tick
      if let some cnd := cnd then
        unless ← isTrue c fr cnd do return (.normal, fr.drop 1)
      let (r, fr') ← loopBody c fr body
      fr := fr'
      if let some fl := r then return (fl, fr.drop 1)
      let (_, fr2) ← execList c fr step
      fr := fr2
    stepLimitError
  | .whileLoop cnd body =>
    let mut fr := fr
    for _ in [0:constStepLimit + 1] do
      tick
      unless ← isTrue c fr cnd do return (.normal, fr)
      let (r, fr') ← loopBody c fr body
      fr := fr'
      if let some fl := r then return (fl, fr)
    stepLimitError
  | .doWhile body cnd =>
    let mut fr := fr
    for _ in [0:constStepLimit + 1] do
      tick
      let (r, fr') ← loopBody c fr body
      fr := fr'
      if let some fl := r then return (fl, fr)
      unless ← isTrue c fr cnd do return (.normal, fr)
    stepLimitError
  | .repeatLoop n body =>
    let nv ← evalA (c.hooks fr) n
    let k := (valInt? nv n.ann.final.signed).getD 0
    let mut fr := fr
    for _ in [0:k.toNat] do
      tick
      let (r, fr') ← loopBody c fr body
      fr := fr'
      if let some fl := r then return (fl, fr)
    return (.normal, fr)
  | .forever body =>
    let mut fr := fr
    for _ in [0:constStepLimit + 1] do
      tick
      let (r, fr') ← loopBody c fr body
      fr := fr'
      if let some fl := r then return (fl, fr)
    stepLimitError
  | .foreach arr vars body =>
    let av ← evalA (c.hooks fr) arr
    -- the bounds of each loop dimension: fixed-size, or the current size
    -- of a dynamic array (12.7.3)
    let rngs : List Rng := ((queryDims arr.ann.self).take vars.length).map fun
      | some r => r
      | none => match av with
        | .arr es => ⟨0, (es.size : Int) - 1⟩
        | _ => ⟨0, -1⟩
    let (fl, fr') ← foreachLoop c ({} :: fr) (vars.zip rngs) body
    return (if fl matches .brk then .normal else fl, fr'.drop 1)
  | .ret none => return (.ret none, fr)
  | .ret (some e) =>
    let v ← evalA (c.hooks fr) e
    return (.ret (some (convert v e.ann.final c.ret)), fr)
  | .brk => return (.brk, fr)
  | .cont => return (.cont, fr)
termination_by (sizeOf s, 0)
decreasing_by all_goals ceval_dec

/-- The nested loops of a `foreach` statement, from the left bound to the
right bound of each dimension. -/
def foreachLoop (c : Ctx) (fr : Frame) (loops : List (Option String × Rng))
    (body : CStmt) : TC (Flow × Frame) := do
  match loops with
  | [] =>
    let (fl, fr) ← exec c fr body
    return (if fl matches .cont then .normal else fl, fr)
  | (v, r) :: rest =>
    if r.msb == 0 && r.lsb == -1 then return (.normal, fr)
    let step : Int := if r.msb ≤ r.lsb then 1 else -1
    let mut fr := fr
    let mut i := r.msb
    for _ in [0:r.width] do
      tick
      if let some n := v then fr := fr.decl n (.bv (BV.ofInt 32 i))
      let (fl, fr') ← foreachLoop c fr rest body
      fr := fr'
      unless fl matches .normal do return (fl, fr)
      i := i + step
    return (.normal, fr)
termination_by (sizeOf body, 1 + loops.length)
decreasing_by all_goals ceval_dec

end

end SV.CEval
