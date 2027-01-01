/-
  Constrained random values (Clause 18 of IEEE 1800-2023) in the simulator:
  the translation of the constraints of a `randomize` call to a `Problem`
  of `Solve.lean`.

  The expressions of the constraints are evaluated by the interpreter of
  `Exec.lean`, which passes its functions here (`Hooks`), when they do not
  depend on random variables.  The others become vectors of literals of a
  circuit, whose inputs are the bits of the random variables; the widths
  and signs are those of the annotated expressions, as in the interpreter.

  * The random variables are signals: properties of objects or variables.
    Each integral element of an array is a variable of the problem
    (`Var`), found by the signal and the path in its value.
  * The sizes of dynamic arrays and queues that the constraints refer to
    are solved before the elements (18.4, 18.5.7.1): `Mode.sizes` is the
    translation in which the sizes are variables and the constraints on
    elements are left out.
  * `check` evaluates the constraints without random variables:
    `randomize(null)` (18.11.1), and the solution that was found.
-/
import simulation.State
import simulation.Solve

namespace SV.Sim.Rand

open SV

/-- The functions of the interpreter used here. -/
structure Hooks where
  eval   : Expr Ann → SimM Val
  /-- the signal and the path that a variable, a select or a member denotes -/
  lref   : Expr Ann → SimM LRef
  /-- the signals that an expression reads -/
  sigs   : Expr Ann → SimM (List Nat)
  read   : Nat → SimM Val
  write  : Nat → Val → SimM Unit
  alloc  : String → Ty → Val → SimM Nat
  free   : Nat → SimM Unit
  /-- update a part of a value -/
  update : Val → List Sel → Val → Val

/-- A set of constraints with the scope and the local variables in which
the names of its expressions are resolved. -/
structure Block where
  scope  : Nat
  locals : List (Std.HashMap String Nat)
  items  : List (ConstraintItem Ann)
  /-- for an inline constraint: the class of the object (its scope), and
  the scope and the local variables of the call (18.7) -/
  inline : Option (Option Nat × Nat × List (Std.HashMap String Nat)) := none
  deriving Inhabited

/-- A random signal, and whether it is `randc`. -/
structure RSig where
  id  : Nat
  cyc : Bool := false
  deriving Inhabited, BEq

/-! ## The translation -/

/-- A random variable of the problem: an integral part of a signal. -/
structure Var where
  sig  : Nat
  path : List Sel
  ty   : Ty
  /-- the size of the array, not a value -/
  size : Bool := false
  deriving Inhabited

/-- A key of a path in a value. -/
def pathKey (p : List Sel) : String :=
  String.join (p.map fun
    | .elem i => s!"e{i}"
    | .field i => s!"f{i}"
    | .key (.bv b) => s!"k{b.a}"
    | .key (.str s) => s!"s{s.length}:{s}"
    | .key _ => "k"
    | .bits o w => s!"b{o}:{w}"
    | .char i => s!"c{i}")

structure CSt where
  g     : Aig := {}
  sigs  : Std.HashSet Nat := {}
  info  : Array Var := #[]
  vars  : Array RVar := #[]
  /-- the variables by signal and path -/
  index : Std.HashMap (Nat × String) Nat := {}
  /-- solving the sizes: the arrays whose size is a variable -/
  sizes : Bool := false
  sizeVars : Std.HashMap Nat Nat := {}
  usedSizes : Std.HashSet Nat := {}
  hard  : Array Lit := #[]
  /-- domains that follow from the constraints that always hold -/
  doms  : Array (Nat × Dom) := #[]
  /-- the lowest priority first -/
  soft  : Array Choice := #[]
  dists : Array (Array (Nat × Choice)) := #[]
  order : Array (Nat × Nat) := #[]
  /-- checking values: a value with x or z bits is undefined, not an error -/
  xBad  : Bool := false
  deriving Inhabited

abbrev CM := StateT CSt SimM

def gm (m : GM α) : CM α := modifyGet fun s =>
  let g := s.g
  let s := { s with g := {} }
  let (a, g) := m.run g
  (a, { s with g })

/-- An integral value: its bits, and whether it is not defined (a division
by zero, an index out of range); a constraint with such a value fails. -/
structure Sym where
  bits : Bits
  bad  : Lit := lfalse
  deriving Inhabited

def cerr (msg : String) : CM α := simError msg
def cunsup (what : String) : CM α := unsupported s!"{what} in a constraint on random variables (18.5)"

/-- Raised for a constraint that depends on the elements of an array whose
size is being solved: it is left for the second step. -/
def later : String := "constraint on the elements of an array"

/-- An expression that names a variable, or a part of one. -/
def isVarExpr : Expr Ann → Bool
  | .ident .. => true
  | .select _ b _ | .range _ b _ _ | .indexed _ b _ _ _ => isVarExpr b
  | .member .. => true
  | _ => false

def hasRand (h : Hooks) (e : Expr Ann) : CM Bool := do
  let s ← get
  if s.sigs.isEmpty then return false
  return (← h.sigs e).any s.sigs.contains

def constBits (what : String) (v : Val) (w : Nat) (signed : Bool) : CM Bits := do
  match v with
  | .bv b =>
    if b.b != 0 then cerr s!"{what} with x or z bits in a constraint (18.3)"
    return Bits.ofNat w (b.resize w signed).a
  | v => return Bits.ofNat w (v.toBV w).a

/-- The indices of the elements of the value `v` of type `t`, with the
elements. -/
def elemsOf (d : UDim) (v : Val) : Array (Val × Val) :=
  match v with
  | .arr es => es.mapIdx fun p x =>
    let i : Int := match d with
      | .range r => if r.msb ≤ r.lsb then r.msb + p else r.msb - p
      | _ => p
    (.bv (BV.ofInt 32 i), x)
  | .assoc kvs =>
    let k := match d with | .assoc k => k | _ => Ty.int
    kvs.qsort fun p q => keyLt k p.1 q.1
  | _ => #[]

/-- The indices of a packed type. -/
def packedIndices (t : Ty) : List Int :=
  let r : Rng := match t with
    | .logic _ _ (r :: _) | .packedArr _ (r :: _) => r
    | t => ⟨(t.width : Int) - 1, 0⟩
  let lo := min r.msb r.lsb
  (List.range r.width).map fun (i : Nat) => lo + i

def Sym.resize (x : Sym) (w : Nat) (signed : Bool) : Sym := { x with bits := x.bits.resize w signed }

/-- An expression for the value `k` of type `t`: a new signal, which the
caller frees. -/
def valExpr (h : Hooks) (t : Ty) (k : Val) : CM (Expr Ann × Nat) := do
  let id ← h.alloc " index" t k
  return (.ident (Ann.same t) (some "$signal") (toString id), id)

/-- Bits `[off, off+w)` of `x`; bits out of range are 0, and undefined if
`bad` (11.5.1). -/
def slice (x : Sym) (off : Int) (w : Nat) (bad : Lit) : Sym :=
  let bits := (Array.range w).map fun (i : Nat) =>
    let k := off + i
    if k < 0 then 0 else x.bits[k.toNat]?.getD 0
  { bits, bad := if off < 0 || off.toNat + w > x.bits.size then bad else x.bad }

/-- The value of a select with an index that is out of range: undefined
for an element of an array (18.5.12) and a 4-state vector, 0 for a
2-state vector (11.5.1). -/
def outOfRange (e : Expr Ann) : Lit := ofBool (e.ann.self.fs || element e)
where
  element : Expr Ann → Bool
    | .select _ b _ | .range _ b _ _ | .indexed _ b _ _ _ =>
      b.ann.self matches .unpacked .. || element b
    | .member _ b _ => element b
    | _ => false

/-- The largest number of values of a random index. -/
def maxIndex : Nat := 65536

/-- The truth of `x`: true, and undefined. -/
def Sym.truth (x : Sym) : CM (Lit × Lit) := return (← gm (orAll x.bits), x.bad)

/-- `c ? x : y`; undefined if `c` or the value that it selects is. -/
def muxSym (c bad : Lit) (x y : Sym) : CM Sym := do
  return { bits := ← gm (Bits.ite c x.bits y.bits), bad := ← gm (do mkOr bad (← mkIte c x.bad y.bad)) }

/-- The first index in `e` that depends on random variables: the index,
the expression with another index in its place, and its legal values. -/
def randIndex (h : Hooks) (e : Expr Ann) :
    CM (Option (Expr Ann × (Expr Ann → Expr Ann) × List Int)) := do
  let indices (b : Expr Ann) : CM (List Int) := do
    match b.ann.self with
    | .unpacked _ (.assoc _) => cunsup "a random key of an associative array"
    | .unpacked _ d =>
      if (← get).sizes && (← hasRand h b) then cerr later
      return (elemsOf d (← h.eval b)).toList.map fun (k, _) => match k with
        | .bv x => x.toInt
        | _ => 0
    | t => return packedIndices t
  match e with
  | .select a b i =>
    if let some (j, f, ks) ← randIndex h b then return some (j, fun k => .select a (f k) i, ks)
    if ← hasRand h i then return some (i, fun k => .select a b k, ← indices b)
    return none
  | .range a b m l =>
    return (← randIndex h b).map fun (j, f, ks) => (j, fun k => .range a (f k) m l, ks)
  | .indexed a b s up w =>
    if let some (j, f, ks) ← randIndex h b then return some (j, fun k => .indexed a (f k) s up w, ks)
    if ← hasRand h s then return some (s, fun k => .indexed a b k up w, ← indices b)
    return none
  | .member a b n =>
    if b.ann.self matches .cls _ then return none
    return (← randIndex h b).map fun (j, f, ks) => (j, fun k => .member a (f k) n, ks)
  | _ => return none

mutual
/-- The integral expression `e` at its final type. -/
def sym (h : Hooks) (fuel : Nat) (e : Expr Ann) : CM Sym := do
  let fuel + 1 := fuel | cerr "constraint nested too deeply"
  let a := e.ann
  let w := a.final.width
  let fsg := a.final.signed
  if !(← hasRand h e) then
    if (← get).xBad then
      if let .bv b ← h.eval e then
        if b.b != 0 then return { bits := Bits.ofNat w 0, bad := ltrue }
    return { bits := ← constBits (match e with | .ident _ _ n => s!"the variable '{n}'" | _ => "a value") (← h.eval e) w fsg }
  if !a.final.isIntegral then cunsup s!"an expression of type '{a.final}'"
  -- a value of the self-determined type
  let fin (x : Sym) : Sym := (x.resize a.self.width a.self.signed).resize w fsg
  let bit (l bad : Lit) : Sym := fin { bits := #[l], bad }
  match e with
  | .ident .. | .select .. | .range .. | .indexed .. | .member .. => return fin (← varSym h fuel e)
  | .unary _ op x =>
    match op with
    | .plus => return ← sym h fuel x
    | .minus => do let x ← sym h fuel x; return { x with bits := ← gm (Bits.neg x.bits) }
    | .bnot => do let x ← sym h fuel x; return { x with bits := Bits.not x.bits }
    | .lnot => do let (t, b) ← truth h fuel x; return bit (lnot t) b
    | op =>
      let x ← sym h fuel x
      let l ← gm (match op with
        | .redAnd => andAll x.bits
        | .redNand => do return lnot (← andAll x.bits)
        | .redOr => orAll x.bits
        | .redNor => do return lnot (← orAll x.bits)
        | .redXor => x.bits.foldlM mkXor 0
        | _ => do return lnot (← x.bits.foldlM mkXor 0))
      return bit l x.bad
  | .binary _ op l r =>
    match op with
    | .land | .lor | .implies | .equiv => do let (t, b) ← truth h fuel e; return bit t b
    | .add | .sub | .mul | .band | .bor | .bxor | .bxnor | .div | .mod =>
      let x ← sym h fuel l
      let y ← sym h fuel r
      let bad ← gm (mkOr x.bad y.bad)
      let (x, y) := (x.bits.resize w fsg, y.bits.resize w fsg)
      match op with
      | .add => return { bits := ← gm (Bits.add x y), bad }
      | .sub => return { bits := ← gm (Bits.sub x y), bad }
      | .mul => return { bits := ← gm (if x.const?.isSome then Bits.mul y x else Bits.mul x y), bad }
      | .band => return { bits := ← gm (Bits.zipM mkAnd x y), bad }
      | .bor => return { bits := ← gm (Bits.zipM mkOr x y), bad }
      | .bxor => return { bits := ← gm (Bits.zipM mkXor x y), bad }
      | .bxnor => return { bits := Bits.not (← gm (Bits.zipM mkXor x y)), bad }
      | _ =>
        let (q, r) ← gm (Bits.divmod x y fsg)
        let byZero ← gm (do return lnot (← orAll y))
        return { bits := if op matches .div then q else r, bad := ← gm (mkOr bad byZero) }
    | .shl | .shr | .ashl | .ashr | .pow =>
      let x ← sym h fuel l
      let n ← sym h fuel r
      let bad ← gm (mkOr x.bad n.bad)
      let xb := x.bits.resize w fsg
      if op matches .pow then
        -- a constant exponent, or a power of two
        match n.bits.const?, xb.const? with
        | some k, _ =>
          if k > 64 || (r.ann.final.signed && n.bits.back?.getD 0 == 1) then cunsup "a power with this exponent"
          let mut p := Bits.ofNat w 1
          for _ in [0:k] do p ← gm (Bits.mul p xb)
          return { bits := p, bad }
        | none, some 2 =>
          if r.ann.final.signed then
            let neg := n.bits.back?.getD 0
            let p ← gm (Bits.shift (Bits.ofNat w 1) n.bits true 0)
            -- 2 to a negative power is 0
            return { bits := ← gm (p.mapM (mkAnd (lnot neg))), bad }
          return { bits := ← gm (Bits.shift (Bits.ofNat w 1) n.bits true 0), bad }
        | _, _ => cunsup "a power of random variables"
      let fill := if op matches .ashr && fsg then xb.back?.getD 0 else 0
      return { bits := ← gm (Bits.shift xb n.bits (op matches .shl | .ashl) fill), bad }
    | .caseEq | .caseNeq => cerr "the operators === and !== are illegal in constraints (18.3)"
    | _ =>
      let x ← sym h fuel l
      let y ← sym h fuel r
      let w := max x.bits.size y.bits.size
      let sg := l.ann.final.signed && r.ann.final.signed
      let bad ← gm (mkOr x.bad y.bad)
      let (x, y) := (x.bits.resize w sg, y.bits.resize w sg)
      let t ← gm (match op with
        | .eq | .wildEq => Bits.eq x y
        | .neq | .wildNeq => do return lnot (← Bits.eq x y)
        | .lt => Bits.lt x y sg
        | .le => do return lnot (← Bits.lt y x sg)
        | .gt => Bits.lt y x sg
        | _ => do return lnot (← Bits.lt x y sg))
      return bit t bad
  | .cond _ c t f =>
    let (cl, cb) ← truth h fuel c
    if cl ≤ 1 && cb == 0 then return (← sym h fuel (if cl == 1 then t else f)).resize w fsg
    muxSym cl cb ((← sym h fuel t).resize w fsg) ((← sym h fuel f).resize w fsg)
  | .inside _ x set =>
    let xs ← sym h fuel x
    let (t, b) ← insideSym h fuel xs x.ann.final set
    return bit t b
  | .concat _ es =>
    let mut bits := #[]
    let mut bad := lfalse
    for x in es do
      let s ← sym h fuel x
      bits := s.bits ++ bits
      bad ← gm (mkOr bad s.bad)
    return fin { bits, bad }
  | .repl _ n es =>
    let (.bv k) ← h.eval n | cunsup "this replication"
    let one ← sym h fuel (.concat ⟨.logic false false [], .logic false false []⟩ es) |> fun _ => do
      let mut bits := #[]
      let mut bad := lfalse
      for x in es do
        let s ← sym h fuel x
        bits := s.bits ++ bits
        bad ← gm (mkOr bad s.bad)
      pure ({ bits, bad } : Sym)
    return fin { one with bits := (List.replicate k.a one.bits).foldl (· ++ ·) #[] }
  | .castSimple _ _ x | .castPrimary _ _ x =>
    return fin ((← sym h fuel x).resize a.self.width x.ann.final.signed)
  | .castSign _ _ x => return fin ((← sym h fuel x).resize a.self.width x.ann.final.signed)
  | .castConst _ x => return (← sym h fuel x).resize w fsg
  | .sysCall _ n [x] =>
    match n with
    | "$signed" | "$unsigned" => return fin (← sym h fuel x)
    | "$countones" => do
      let s ← sym h fuel x
      return fin { s with bits := ← gm (Bits.count s.bits a.self.width) }
    | "$onehot" | "$onehot0" => do
      let s ← sym h fuel x
      let c ← gm (Bits.count s.bits 32)
      return bit (← gm (Bits.lt c (Bits.ofNat 32 2) false >>= fun lt2 => do
        if n == "$onehot" then mkAnd lt2 (← orAll s.bits) else return lt2)) s.bad
    | "$bits" => return { bits := ← constBits n (← h.eval e) w fsg }
    | _ => cunsup s!"the system function {n}"
  | .methodCall _ o "size" [] | .methodCall _ o "num" [] => do
    let r ← h.lref o
    if (← get).sizes && r.path.isEmpty then
      if let some v := (← get).sizeVars.get? r.sig then
        modify fun s => { s with usedSizes := s.usedSizes.insert v }
        return fin { bits := (← get).vars[v]!.bits }
    return { bits := ← constBits "a size" (← h.eval e) w fsg }
  | .methodCall _ o n [] => reduce h fuel o n none a.self fin
  | .withCall _ o n it b => if it == "{}" then cunsup "this call" else reduce h fuel o n (some (it, b)) a.self fin
  | .call _ _ n _ => cunsup s!"the function '{n}' with random arguments"
  | _ => cunsup "this expression"
termination_by (fuel, 0)

/-- The truth of an expression: true, and undefined.  The operands of the
logical operators are evaluated from left to right, as far as needed, so
that they can guard each other (18.5.12). -/
def truth (h : Hooks) (fuel : Nat) (e : Expr Ann) : CM (Lit × Lit) := do
  let fuel + 1 := fuel | cerr "constraint nested too deeply"
  match e with
  | .unary _ .lnot x => do let (t, b) ← truth h fuel x; return (lnot t, b)
  | .binary _ op l r =>
    match op with
    | .land | .lor | .implies =>
      let (tl, bl) ← truth h fuel l
      -- the value of `l` that decides the result, as `!(p && q)`
      let p := if op matches .lor then lnot tl else tl
      if p == 0 && bl == 0 then return (if op matches .land then 0 else 1, 0)
      let (tr, br) ← truth h fuel r
      let q := if op matches .land then tr else lnot tr
      let both ← gm (mkAnd p q)
      -- undefined, unless a defined operand decides
      let dec ← gm (do mkOr (← mkAnd (lnot bl) (lnot p)) (← mkAnd (lnot br) (lnot q)))
      let bad ← gm (do mkAnd (← mkOr bl br) (lnot dec))
      return (if op matches .land then both else lnot both, bad)
    | .equiv =>
      let (tl, bl) ← truth h fuel l
      let (tr, br) ← truth h fuel r
      return (lnot (← gm (mkXor tl tr)), ← gm (mkOr bl br))
    | _ => valTruth h fuel e
  | _ => valTruth h fuel e
termination_by (fuel, 1)

/-- The truth of the value of `e`. -/
def valTruth (h : Hooks) (fuel : Nat) (e : Expr Ann) : CM (Lit × Lit) := do
  if !(← hasRand h e) then
    match ← h.eval e with
    | .bv b =>
      let ones := b.a &&& (mask b.w ^^^ b.b)
      if b.b != 0 && ones == 0 then
        if (← get).xBad then return (0, 1)
        cerr "a value with x or z bits in a constraint (18.3)"
      return (ofBool (ones != 0), 0)
    | .real r => return (ofBool (r != 0), 0)
    | .null => return (0, 0)
    | .str s => return (ofBool !s.isEmpty, 0)
    | _ => return (1, 0)
  (← sym h fuel e).truth
termination_by (fuel, 1)

/-- Is the value `x` of type `t` in one of the ranges (11.4.13)? -/
def insideSym (h : Hooks) (fuel : Nat) (x : Sym) (t : Ty) (set : List (Expr Ann)) : CM (Lit × Lit) := do
  let fuel + 1 := fuel | cerr "constraint nested too deeply"
  let mut res := lfalse
  let mut bad := x.bad
  let w := x.bits.size
  for it in set do
    match it with
    | .rangeItem _ lo hi =>
      let mut c := ltrue
      if !(lo matches .dollar _) then
        let l ← sym h fuel lo
        bad ← gm (mkOr bad l.bad)
        c := lnot (← gm (Bits.lt x.bits (l.bits.resize w t.signed) t.signed))
      if !(hi matches .dollar _) then
        let u ← sym h fuel hi
        bad ← gm (mkOr bad u.bad)
        c ← gm (do mkAnd c (lnot (← Bits.lt (u.bits.resize w t.signed) x.bits t.signed)))
      res ← gm (mkOr res c)
    | it =>
      for y in ← leafSyms h fuel it do
        bad ← gm (mkOr bad y.bad)
        res ← gm (do mkOr res (← Bits.eq x.bits (y.bits.resize w it.ann.final.signed)))
  return (res, bad)
termination_by (fuel, 1)

/-- The integral elements of `e`, or its value. -/
def leafSyms (h : Hooks) (fuel : Nat) (e : Expr Ann) : CM (Array Sym) := do
  let fuel + 1 := fuel | cerr "constraint nested too deeply"
  match e.ann.self with
  | .unpacked et d =>
    if (← get).sizes && (← hasRand h e) then cerr later
    let mut out := #[]
    let v ← h.eval e
    for (k, _) in elemsOf d v do
      let (i, id) ← valExpr h (match d with | .assoc k => k | _ => Ty.int) k
      out := out ++ (← leafSyms h fuel (.select (Ann.same et) e i))
      h.free id
    return out
  | _ => return #[← sym h fuel e]
termination_by (fuel, 1)

/-- The array reduction methods (7.12.3) of `o`, with the iterator and the
expression of a `with` clause. -/
def reduce (h : Hooks) (fuel : Nat) (o : Expr Ann) (n : String) (w? : Option (String × Expr Ann))
    (rt : Ty) (fin : Sym → Sym) : CM Sym := do
  let fuel + 1 := fuel | cerr "constraint nested too deeply"
  let w := rt.width
  let f? : Option (Nat × (Bits → Bits → GM Bits)) := match n with
    | "sum" => some (0, Bits.add) | "product" => some (1, Bits.mul)
    | "and" => some (2 ^ w - 1, Bits.zipM mkAnd) | "or" => some (0, Bits.zipM mkOr)
    | "xor" => some (0, Bits.zipM mkXor)
    | _ => none
  let some (z, f) := f? | cunsup s!"the method '{n}'"
  let .unpacked et d := o.ann.self | cunsup s!"the method '{n}'"
  if (← get).sizes then cerr later
  let mut acc : Sym := { bits := Bits.ofNat w z }
  for (k, _) in elemsOf d (← h.eval o) do
    let it := match d with | .assoc k => k | _ => Ty.int
    let (i, id) ← valExpr h it k
    let el : Expr Ann := .select (Ann.same et) o i
    let x ← match w? with
      | none => do pure ((← sym h fuel el).resize w et.signed)
      | some (iter, b) => do
        -- the iterator is an alias of the element (7.12)
        let vid ← h.alloc iter et (← h.eval el)
        let r ← h.lref el
        let saved := (← getThe State).locals
        let fr := ((({} : Std.HashMap String Nat).insert iter vid).insert (iter ++ ".index") id)
        modifyThe State fun s => { s with refs := s.refs.insert vid r, locals := fr :: s.locals }
        let x ← sym h fuel b
        modifyThe State fun s => { s with locals := saved }
        h.free vid
        pure (x.resize w b.ann.final.signed)
    h.free id
    acc := { bits := ← gm (f acc.bits x.bits), bad := ← gm (mkOr acc.bad x.bad) }
  return fin acc
termination_by (fuel, 1)

/-- A variable or a part of one, at its self-determined type. -/
def varSym (h : Hooks) (fuel : Nat) (e : Expr Ann) : CM Sym := do
  let fuel + 1 := fuel | cerr "constraint nested too deeply"
  -- a random index: the element for each value of the index
  match ← randIndex h e with
  | some (i, rebuild, idx) =>
    let is ← sym h fuel i
    if idx.length > maxIndex then cunsup s!"a random index with more than {maxIndex} values"
    let iw := max is.bits.size 33
    let isx := is.bits.resize iw i.ann.final.signed
    let w := e.ann.self.width
    let mut acc : Sym := { bits := Bits.ofNat w 0, bad := outOfRange e }
    for k in idx do
      let (k', id) ← valExpr h Ty.int (.bv (BV.ofInt 32 k))
      let x ← varSym h fuel (rebuild k')
      h.free id
      let c ← gm (Bits.eq isx (Bits.ofNat iw (pattern iw k)))
      acc ← muxSym c is.bad (x.resize w false) acc
    return acc
  | none =>
    let r ← h.lref e
    let w := e.ann.self.width
    if r.void then return { bits := Bits.ofNat w 0, bad := outOfRange e }
    -- the variable, and the bits of it
    let (p, bits) := match r.path.getLast? with
      | some (.bits o n) => (r.path.dropLast, some (o, n))
      | _ => (r.path, none)
    let s ← get
    if s.sizeVars.contains r.sig then cerr later
    match s.index.get? (r.sig, pathKey p) with
    | some i =>
      let x : Sym := { bits := s.vars[i]!.bits }
      match bits with
      | some (o, n) => return slice x o n (ofBool e.ann.self.fs)
      | none => return x
    | none =>
      if s.sigs.contains r.sig then
        -- no such element
        return { bits := Bits.ofNat w 0, bad := ltrue }
      return { bits := ← constBits "a variable" (← h.eval e) w false }
termination_by (fuel, 1)

end

/-- The nesting depth of the expressions of a constraint. -/
def symFuel : Nat := 100000

/-! ### Domains -/

/-- The type range of a variable. -/
def fullDom (w : Nat) (signed : Bool) : Dom :=
  if signed && w > 0 then #[(-(2 ^ (w - 1) : Int), 2 ^ (w - 1) - 1)] else #[(0, 2 ^ w - 1)]

/-- The variable that `e` is, if the values of `e` at its final type are
those of the variable. -/
def plainVar? (h : Hooks) (e : Expr Ann) : CM (Option Nat) := do
  let (st, ft) := (e.ann.self, e.ann.final)
  unless st.isIntegral && ft.isIntegral && ft.width ≥ st.width &&
      (st.signed == ft.signed || (!st.signed && ft.width > st.width)) do return none
  if let .methodCall _ o "size" [] := e then
    let r ← h.lref o
    let sizes := (← get).sizeVars
    return if r.path.isEmpty then sizes.get? r.sig else none
  unless isVarExpr e && (← hasRand h e) do return none
  if (← randIndex h e).isSome then return none
  let r ← h.lref e
  if r.void then return none
  return (← get).index.get? (r.sig, pathKey r.path)

/-- The integer value of an expression without random variables. -/
def constInt? (h : Hooks) (e : Expr Ann) : CM (Option Int) := do
  if !e.ann.final.isIntegral || (← hasRand h e) then return none
  match ← h.eval e with
  | .bv b => return if b.b != 0 then none else some (b.toIntS e.ann.final.signed)
  | _ => return none

def ranges? (h : Hooks) (full : Int × Int) (set : List (Expr Ann)) : CM (Option Dom) := do
  let mut rs := #[]
  for it in set do
    match it with
    | .rangeItem _ lo hi =>
      let l ← if lo matches .dollar _ then pure (some full.1) else constInt? h lo
      let u ← if hi matches .dollar _ then pure (some full.2) else constInt? h hi
      let (some l, some u) := (l, u) | return none
      rs := rs.push (l, u)
    | it =>
      let some x ← constInt? h it | return none
      rs := rs.push (x, x)
  return some (Dom.ofRanges rs)

/-- A variable and a set that contains its values if `e` has the truth
value `pos`; a conjunction gives several. -/
def domsOf (h : Hooks) (fuel : Nat) (e : Expr Ann) (pos : Bool) : CM (Array (Nat × Dom)) := do
  let fuel + 1 := fuel | return #[]
  let bound (v : Nat) : CM (Int × Int) := do
    let x := (← get).vars[v]!
    return (fullDom x.bits.size x.signed)[0]!
  match e with
  | .unary _ .lnot x => domsOf h fuel x !pos
  | .binary _ op l r =>
    match op, pos with
    | .land, true | .lor, false => return (← domsOf h fuel l pos) ++ (← domsOf h fuel r pos)
    | .lor, true | .land, false =>
      -- only for one variable
      let xs ← domsOf h fuel l pos
      let ys ← domsOf h fuel r pos
      if xs.size != 1 || ys.size != 1 || xs[0]!.1 != ys[0]!.1 then return #[]
      return #[(xs[0]!.1, xs[0]!.2.union ys[0]!.2)]
    | .eq, _ | .neq, _ | .lt, _ | .le, _ | .gt, _ | .ge, _ =>
      -- `v op c`, or `c op v`
      let side (x c : Expr Ann) (flip : Bool) : CM (Array (Nat × Dom)) := do
        let some v ← plainVar? h x | return #[]
        let some c ← constInt? h c | return #[]
        let (lo, hi) ← bound v
        let op := if !flip then op else match op with
          | .lt => .gt | .le => .ge | .gt => .lt | .ge => .le | o => o
        let d : Dom := match op with
          | .eq => #[(c, c)]
          | .neq => Dom.compl #[(c, c)] lo hi
          | .lt => #[(lo, c - 1)] | .le => #[(lo, c)]
          | .gt => #[(c + 1, hi)] | _ => #[(c, hi)]
        let d := Dom.ofRanges d
        let d := if pos then d else d.compl lo hi
        return #[(v, d.inter #[(lo, hi)])]
      if l.ann.final.signed != r.ann.final.signed then return #[]
      let x ← side l r false
      if x.isEmpty then side r l true else return x
    | _, _ => return #[]
  | .inside _ x set =>
    let some v ← plainVar? h x | return #[]
    -- wildcards and arrays are left to the solver
    let (lo, hi) ← bound v
    let some d ← ranges? h (lo, hi) set | return #[]
    return #[(v, (if pos then d else d.compl lo hi).inter #[(lo, hi)])]
  | _ => return #[]
termination_by fuel

/-! ### Constraints -/

/-- Run `m` with the local variables `fr` in addition. -/
def withFrame (fr : Std.HashMap String Nat) (m : CM α) : CM α := do
  let saved := (← getThe State).locals
  modifyThe State fun s => { s with locals := fr :: s.locals }
  let r ← m
  modifyThe State fun s => { s with locals := saved }
  return r

/-- The index tuples of a `foreach` constraint (18.5.7.1): the values of
the loop variables. -/
def foreachTuples : List (Option String) → Ty → Val → List (List (String × Ty × Val))
  | [], _, _ => [[]]
  | x :: xs, .unpacked e d, v =>
    let es := (elemsOf d v).toList
    let es := if x.isSome then es else es.take 1
    let t := match d with | .assoc k => k | _ => Ty.int
    es.flatMap fun (k, w) => (foreachTuples xs e w).map fun r => match x with
      | some n => (n, t, k) :: r
      | none => r
  | xs, .logic _ _ ds, _ | xs, .packedArr _ ds, _ =>
    (ds.zip xs).foldr (fun (r, x) acc => match x with
      | none => acc
      | some n => (List.range r.width).flatMap fun (p : Nat) =>
          let i : Int := if r.msb ≤ r.lsb then r.msb + p else r.msb - p
          acc.map ((n, Ty.int, .bv (BV.ofInt 32 i)) :: ·)) [[]]
  | _, _, _ => []

/-- The variables in a part of a variable, an array or its size. -/
def varsIn (h : Hooks) (e : Expr Ann) : CM (Array Nat) := do
  if !(← hasRand h e) then return #[]
  if let .methodCall _ o "size" [] := e then
    let r ← h.lref o
    return ((← get).sizeVars.get? r.sig).toArray
  if (← get).sizes then
    if (← h.sigs e).any (← get).sizeVars.contains then cerr later
  let owner := ownerOf (← get).vars
  let mut out := #[]
  for x in ← leafSyms h symFuel e do
    for b in x.bits do
      for v in support (← get).g owner b do
        if !out.contains v then out := out.push v
  return out

/-- Require the condition `t` (undefined: `bad`) if `guard` holds. -/
def required (guard t bad : Lit) : CM Lit := gm (do mkImp guard (← mkAnd t (lnot bad)))

mutual
/-- A constraint that holds if `guard` does. -/
def item (h : Hooks) (fuel : Nat) (guard : Lit) (c : ConstraintItem Ann) : CM Unit := do
  let fuel + 1 := fuel | cerr "constraint nested too deeply"
  let addHard (l : Lit) : CM Unit := modify fun s => { s with hard := s.hard.push l }
  match c with
  | .expr soft e none =>
    let (t, b) ← truth h symFuel e
    let doms ← if guard == 1 then domsOf h 1000 e true else pure #[]
    let l ← required guard t b
    if soft then modify fun s => { s with soft := s.soft.push { lit := l, doms } }
    else
      addHard l
      modify fun s => { s with doms := s.doms ++ doms }
  | .expr soft e (some ds) =>
    -- a distribution (18.5.3): one of the items with a weight that is not
    -- 0, which is drawn by the weights
    let x ← sym h symFuel e
    let mut items : Array (Nat × Choice) := #[]
    let mut union := lfalse
    let mut listed := lfalse
    let v? ← plainVar? h e
    let mut udom? : Option Dom := v?.map fun _ => #[]
    let mut ldom? : Option Dom := v?.map fun _ => #[]
    let full : Int × Int ← match v? with
      | some v => do let y := (← get).vars[v]!; pure (fullDom y.bits.size y.signed)[0]!
      | none => pure (0, 0)
    -- `default` stands for the values that are not in another item
    for d in ds.filter (·.range.isSome) ++ ds.filter (·.range.isNone) do
      let wt ← match d.weight with
        | none => pure 1
        | some (_, w) =>
          let some n ← constInt? h w | cunsup "a weight that depends on random variables or is x"
          if n < 0 then cerr s!"the negative weight {n} in a distribution (18.5.3)"
          pure n.toNat
      let (t, b) ← match d.range with
        | some r => insideSym h symFuel x e.ann.final [r]
        | none => pure (lnot listed, x.bad)
      let dom? : Option Dom ← match d.range, v? with
        | some r, some _ => ranges? h full [r]
        | none, some _ => pure (ldom?.map fun l => l.compl full.1 full.2)
        | _, none => pure none
      listed ← gm (mkOr listed t)
      ldom? := do pure ((← ldom?).union (← dom?))
      -- `:=` gives the weight to each value of a range
      let n ← match d.range, d.weight with
        | some (.rangeItem _ lo hi), some (true, _) | some (.rangeItem _ lo hi), none => do
          match ← constInt? h lo, ← constInt? h hi with
          | some a, some b => pure (b - a + 1).toNat
          | _, _ =>
            if lo matches .dollar _ || hi matches .dollar _ then cunsup "a range with $ and the weight := in a distribution"
            cunsup "a range with random bounds in a distribution"
        | _, _ => pure 1
      if wt * n == 0 then continue
      union ← gm (mkOr union t)
      udom? := do pure ((← udom?).union (← dom?))
      let doms := match v?, dom? with
        | some v, some d => if guard == 1 then #[(v, d.inter #[full])] else #[]
        | _, _ => #[]
      items := items.push (wt * n, { lit := ← required guard t b, doms })
    let l ← required guard union x.bad
    let doms := match v?, udom? with
      | some v, some d => if guard == 1 then #[(v, d.inter #[full])] else #[]
      | _, _ => #[]
    if soft then modify fun s => { s with soft := s.soft.push { lit := l, doms } }
    else
      addHard l
      modify fun s => { s with doms := s.doms ++ doms }
    modify fun s => { s with dists := s.dists.push items }
  | .unique es =>
    let mut xs : Array Sym := #[]
    let mut w := 0
    for e in es do
      for x in ← leafSyms h symFuel e do
        let x := { x with bits := x.bits }
        w := max w x.bits.size
        xs := xs.push x
    for i in [0:xs.size] do
      for j in [i + 1:xs.size] do
        let (x, y) := (xs[i]!, xs[j]!)
        let eq ← gm (Bits.eq (x.bits.resize w false) (y.bits.resize w false))
        addHard (← required guard (lnot eq) (← gm (mkOr x.bad y.bad)))
  | .implies c body =>
    let (t, b) ← truth h symFuel c
    if b != 0 then addHard (← required guard ltrue b)
    if t == 0 then return
    let g ← gm (mkAnd guard t)
    body.forM (part h fuel g)
  | .ifElse c t e =>
    let (l, b) ← truth h symFuel c
    if b != 0 then addHard (← required guard ltrue b)
    if l != 0 then t.forM (part h fuel (← gm (mkAnd guard l)))
    if l != 1 then
      if let some e := e then e.forM (part h fuel (← gm (mkAnd guard (lnot l))))
  | .foreach arr vars body =>
    if (← get).sizes then
      if (← h.sigs arr).any (← get).sizeVars.contains then cerr later
    for tup in foreachTuples vars arr.ann.self (← h.eval arr) do
      let mut fr : Std.HashMap String Nat := {}
      for (n, t, v) in tup do fr := fr.insert n (← h.alloc n t v)
      withFrame fr (body.forM (part h fuel guard))
      for (_, id) in fr.toList do h.free id
  | .disableSoft e =>
    -- discards the soft constraints of lower priority on the variable
    -- (18.5.13.2)
    if guard != 1 then cunsup "a conditional 'disable soft'"
    let vs ← varsIn h e
    let s ← get
    let owner := ownerOf s.vars
    set { s with soft := s.soft.filter fun c => !(support s.g owner c.lit).any vs.contains }
  | .solve before after =>
    let mut edges := #[]
    for x in before do
      for u in ← varsIn h x do
        for y in after do
          for v in ← varsIn h y do edges := edges.push (u, v)
    modify fun s => { s with order := s.order ++ edges }
termination_by (fuel, 0)

/-- `item`; a constraint that needs the elements of an array whose size is
being solved is left out. -/
def part (h : Hooks) (fuel : Nat) (guard : Lit) (c : ConstraintItem Ann) : CM Unit := do
  if (← get).sizes then
    let locals := (← getThe State).locals
    let saved ← get
    try item h fuel guard c
    catch e =>
      if toString e == later then
        -- the sizes used in the part that is left out are not solved for it
        set saved
        modifyThe State fun s => { s with locals }
      else throw e
  else item h fuel guard c
termination_by (fuel, 1)
end

/-- The constraints of a block. -/
def block (h : Hooks) (b : Block) : CM Unit := do
  let s ← getThe State
  let (scope, locals, inl) := (s.scope, s.locals, s.inlineCtx)
  modifyThe State fun s => { s with scope := b.scope, locals := b.locals, inlineCtx := b.inline }
  try b.items.forM (part h symFuel ltrue)
  finally modifyThe State fun s => { s with scope, locals, inlineCtx := inl }

/-! ## Randomization -/

/-- The largest size of an array that is chosen by the solver. -/
def maxSize : Nat := 1048576

/-- The variables of the value `v` of the random signal `sig`. -/
def addVars (fuel : Nat) (r : RSig) (t : Ty) (v : Val) (path : List Sel) : CM Unit := do
  let fuel + 1 := fuel | cerr "a random variable nested too deeply"
  match t with
  | .unpacked e d =>
    match v with
    | .arr es =>
      for i in [0:es.size] do addVars fuel r e es[i]! (path ++ [.elem i])
    | .assoc kvs => for (k, x) in kvs do addVars fuel r e x (path ++ [.key k])
    | _ => let _ := d; pure ()
  | .cls _ => pure ()
  | t =>
    if !t.isIntegral then unsupported s!"a random variable of type '{t}' (18.4)"
    let w := t.width
    let bits ← gm ((Array.range w).mapM fun _ => input)
    let used ← if r.cyc then
        pure (some ((← getThe State).rnd.cycles.getD (r.id, pathKey path) {}))
      else pure none
    let i := (← get).vars.size
    let mut dom := fullDom w t.signed
    -- a variable of an enumeration type has one of its named values (18.3)
    if let .enum _ _ items := t then
      let vals := items.map (·.2)
      dom := (Dom.ofRanges (vals.toArray.map fun x => (x, x))).inter dom
      let any ← gm (do orAll (← vals.toArray.mapM fun x => Bits.eq bits (Bits.ofNat w (pattern w x))))
      modify fun s => { s with hard := s.hard.push any }
    modify fun s => { s with
      vars := s.vars.push { bits, signed := t.signed, dom, used },
      info := s.info.push { sig := r.id, path, ty := t },
      index := s.index.insert (r.id, pathKey path) i }
termination_by fuel

/-- The variables in `order` in an order in which they can be solved, up
to those that are not before others (18.5.9). -/
def orderOf (edges : Array (Nat × Nat)) : Array Nat := Id.run do
  let mut edges := edges
  let mut out := #[]
  for _ in [0:edges.size] do
    let some (u, _) := edges.find? fun (u, _) => !edges.any (·.2 == u) | break
    out := out.push u
    edges := edges.filter (·.1 != u)
  return out

def problemOf (s : CSt) : Problem :=
  { aig := s.g, hard := s.hard, soft := s.soft.reverse, dists := s.dists, first := orderOf s.order,
    vars := s.doms.foldl (fun vs (i, d) => vs.modify i fun v => { v with dom := v.dom.inter d }) s.vars }

/-- Solve a problem with the generator `rng`. -/
def runSolve (s : CSt) (rng : UInt64) : SimM (Outcome × UInt64) := do
  let (o, rng) := (solve (problemOf s)).run rng
  if o matches .unknown then
    unsupported "constraints that the solver could not decide within its limits (18.6.3)"
  return (o, rng)

/-- Do the constraints hold for the current values (18.11.1)?  An operand
that is x, as of a division by a variable that is zero, does not matter if
another operand decides (18.5.12).  It is an error if the constraints do
not hold because of it. -/
def check (h : Hooks) (blocks : List Block) : SimM Bool := do
  let ((), s) ← (blocks.forM (block h)).run { xBad := true }
  if s.hard.all (· == 1) then return true
  let ((), s) ← (blocks.forM (block h)).run {}
  return s.hard.all (· == 1)

/-- The sizes of the random arrays that the constraints determine. -/
def solveSizes (h : Hooks) (sigs : List RSig) (blocks : List Block) (rng : UInt64) :
    SimM (Option (List (Nat × Val)) × UInt64) := do
  let mut st : CSt := { sizes := true, sigs := sigs.foldl (·.insert ·.id) {} }
  for r in sigs do
    let t := (← get).sigs[r.id]!.ty
    match t with
    | .unpacked _ .dynamic | .unpacked _ .queue =>
      let ((), s) ← (do
        let bits ← gm ((Array.range 32).mapM fun _ => input)
        let i := (← get).vars.size
        modify fun s => { s with
          vars := s.vars.push { bits, signed := true, dom := #[(0, maxSize)] },
          info := s.info.push { sig := r.id, path := [], ty := Ty.int, size := true },
          sizeVars := s.sizeVars.insert r.id i }
        let big ← gm (Bits.lt (Bits.ofNat 32 maxSize) bits false)
        modify fun s => { s with hard := s.hard.push (lnot big) } : CM Unit).run st
      st := s
    | _ => pure ()
  if st.sizeVars.isEmpty then return (some [], rng)
  for r in sigs do
    if st.sizeVars.contains r.id then continue
    let ((), s) ← (addVars 1000 r (← get).sigs[r.id]!.ty (← h.read r.id) []).run st
    st := s
  let ((), s) ← (blocks.forM (block h)).run st
  if s.usedSizes.isEmpty then return (some [], rng)
  -- without an upper bound, moderate sizes are preferred
  let mut s := s
  let doms := (problemOf s).vars
  for v in s.usedSizes.toList do
    if (doms[v]!.dom.back?.map (·.2)).getD 0 ≥ 65536 then
      let cap := 64
      let (l, g) := (Bits.lt s.vars[v]!.bits (Bits.ofNat 32 cap) false).run s.g
      s := { s with g, soft := #[{ lit := l, doms := #[(v, #[(0, cap - 1)])] }] ++ s.soft }
  let (o, rng) ← runSolve s rng
  let .sat vals _ := o | return (none, rng)
  let mut out := []
  for v in s.usedSizes.toList do
    let id := s.info[v]!.sig
    let n := vals[v]!.toNat
    let .unpacked et _ := (← get).sigs[id]!.ty | continue
    let es := match ← h.read id with
      | .arr es => es
      | _ => #[]
    if es.size != n then
      out := (id, .arr (es.extract 0 n ++ Array.replicate (n - es.size) (defaultVal et))) :: out
  return (some out, rng)

/-- Random values for the signals `sigs` that satisfy the constraints
(18.6): whether there are such values, and the state of the generator.
The signals keep their values if there are none. -/
def randomize (h : Hooks) (sigs : List RSig) (blocks : List Block) (rng : UInt64) :
    SimM (Bool × UInt64) := do
  let before ← sigs.mapM fun r => do pure (r.id, ← h.read r.id)
  let (sizes?, rng) ← solveSizes h sigs blocks rng
  let some sizes := sizes? | return (false, rng)
  for (id, v) in sizes do h.write id v
  let mut st : CSt := { sigs := sigs.foldl (·.insert ·.id) {} }
  for r in sigs do
    let ((), s) ← (addVars 1000 r (← get).sigs[r.id]!.ty (← h.read r.id) []).run st
    st := s
  let ((), s) ← (blocks.forM (block h)).run st
  let (o, rng) ← runSolve s rng
  match o with
  | .sat vals cycles =>
    let mut new : Std.HashMap Nat Val := {}
    for i in [0:vals.size] do
      let v := s.info[i]!
      let old ← match new.get? v.sig with
        | some x => pure x
        | none => h.read v.sig
      new := new.insert v.sig (h.update old v.path (.bv (BV.ofInt v.ty.width vals[i]!)))
      -- the cycle of a `randc` variable (18.4.2)
      if let some used := s.vars[i]!.used then
        let used := if cycles.contains i then {} else used
        modify fun st => { st with rnd := { st.rnd with
          cycles := st.rnd.cycles.insert (v.sig, pathKey v.path) (used.insert vals[i]!) } }
    for r in sigs do
      if let some x := new.get? r.id then h.write r.id x
    -- the interpreter evaluates the constraints for the values found
    if !(← check h blocks) then
      simError "internal error: the values found by the constraint solver do not satisfy the constraints"
    return (true, rng)
  | _ =>
    for (id, v) in before do
      if sizes.any (·.1 == id) then h.write id v
    return (false, rng)

end SV.Sim.Rand
