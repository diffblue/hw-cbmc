/-
  The interpreter: name resolution, expression evaluation (Clause 11),
  lvalues and updates, subroutine calls (Clause 13), system tasks and
  functions (Clause 20, 21), and the statement machine of processes
  (Clauses 9, 10, 12).

  Expressions are evaluated at their `final` type (11.8.2), which the
  elaborator has computed for every node: context-determined operators are
  computed at the width of their result; self-determined nodes are
  computed at their own type and then converted to the final type,
  extending according to the signedness of the final type (11.8.2 (d)).

  A process is a stack of continuations (`K`); statements that suspend
  (delays, event controls, `wait`, `join`) register the process with the
  scheduler and stop the machine.  Functions run to completion on the same
  stack, delimited by a `funRet` frame.
-/
import simulation.Assert
import simulation.Net
import simulation.CoverRun
import elaboration.Expr
import Std.Async.Process

namespace SV.Sim

open SV

/-! ## Pure helpers -/

/-- Convert a value of a node's self-determined type to its final type.
Propagation never turns a 4-state type into a 2-state one, so this is a
resize; an x in a value of 2-state type (division by zero, 11.3.4) is
kept.  Values are coerced to 2-state only when they are stored
(`convert`) or cast. -/
def toFinal (v : Val) (self final : Ty) : Val :=
  match v, final.intInfo? with
  | .bv x, some fi =>
    let r := if x.w == fi.width then x else x.resize fi.width final.signed
    .bv (if fi.fs || x.b == 0 || !self.fs then r else r.to2)
  | _, _ => if decide (self = final) then v else convert v self final

/-- Bit offset of index `i` within the packed dimension `r`. -/
def offIn (r : Rng) (i : Int) : Int := if r.msb ≥ r.lsb then i - r.lsb else r.lsb - i

def inRng (r : Rng) (i : Int) : Bool := min r.msb r.lsb ≤ i && i ≤ max r.msb r.lsb

/-- Leading packed dimension of an integral type and the width of its
elements. -/
def leadDim (t : Ty) : Rng × Nat :=
  match t with
  | .logic _ _ (r :: rest) => (r, dimsWidth rest)
  | .packedArr e (r :: rest) => (r, e.width * dimsWidth rest)
  | t => (⟨(t.width : Int) - 1, 0⟩, 1)

/-- Offset and width of the element `t[i]`, if `i` is in range. -/
def selLayout (t : Ty) (i : Int) : Option (Int × Nat) :=
  let (r, ew) := leadDim t
  if inRng r i then some (offIn r i * ew, ew) else none

/-- Offset and width of the part-select `t[m:l]`. -/
def rangeLayout (t : Ty) (m l : Int) : Int × Nat :=
  let (r, ew) := leadDim t
  (min (offIn r m) (offIn r l) * ew, ((m - l).natAbs + 1) * ew)

/-- Position of index `i` in an unpacked dimension (0 is the left bound). -/
def arrPos (d : UDim) (i : Int) : Int :=
  match d with
  | .range r => if r.msb ≤ r.lsb then i - r.msb else r.msb - i
  | _ => i

/-- Do `x` and `y` match as case labels of kind `kind` (12.5, 12.5.1)? -/
def caseEqBV (kind : CaseKind) (x y : BV) : Bool :=
  let w := max x.w y.w
  let x := x.resize w false
  let y := y.resize w false
  match kind with
  | .case => x.caseEq y
  | .casez =>
    -- z bits (a = 0, b = 1) in either operand are don't-care
    let zx := x.b &&& (mask w ^^^ x.a)
    let zy := y.b &&& (mask w ^^^ y.a)
    let care := mask w ^^^ (zx ||| zy)
    (x.a &&& care) == (y.a &&& care) && (x.b &&& care) == (y.b &&& care)
  | .casex =>
    let care := mask w ^^^ (x.b ||| y.b)
    (x.a &&& care) == (y.a &&& care)

/-- Offset, width and type of a member of a packed structure or union;
index and type of a member of an unpacked structure. -/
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

/-- LSB of a value as 0, 1, 2 (x) or 3 (z). -/
def lsbOf (v : Val) : Nat :=
  match v with
  | .bv x => if x.w == 0 then 2 else
    match x.bitA 0, x.bitB 0 with
    | false, false => 0 | true, false => 1 | true, true => 2 | false, true => 3
  | .real r => if r != 0 then 1 else 0
  | _ => 2

/-- Edge detection (9.4.2, Table 9-2). -/
def edgeFired (e : Option Edge) (o n : Val) : Bool :=
  let pos (a b : Nat) := (a == 0 && b != 0) || ((a == 2 || a == 3) && b == 1)
  let neg (a b : Nat) := (a == 1 && b != 1) || ((a == 2 || a == 3) && b == 0)
  match e with
  | none => !(o == n)
  | some .posedge => pos (lsbOf o) (lsbOf n)
  | some .negedge => neg (lsbOf o) (lsbOf n)
  | some .edge => pos (lsbOf o) (lsbOf n) || neg (lsbOf o) (lsbOf n)

def truthOf (v : Val) : B3 :=
  match v with
  | .bv x => x.truth
  | .real r => .ofBool (r != 0)
  | .str s => .ofBool (!s.isEmpty)
  | .null => .f
  | _ => .t

def isTrue (v : Val) : Bool := truthOf v == .t

def valInt? (v : Val) (signed : Bool) : Option Int :=
  match v with
  | .bv x => if x.b != 0 then none else some (x.toIntS signed)
  | .real r => some (floatToInt r)
  | _ => none

/-- Update the part of a stored value selected by `path`. -/
def updatePath (old : Val) (path : List Sel) (v : Val) : Val :=
  match path, old with
  | [], _ => v
  | .bits off _ :: _, .bv x => .bv (x.insert off (v.toBV 0))
  | .elem i :: rest, .arr es =>
    if i ≥ 0 && i.toNat < es.size then .arr (es.set! i.toNat (updatePath es[i.toNat]! rest v))
    else old
  | .field i :: rest, .strct fs =>
    if i < fs.size then .strct (fs.set! i (updatePath fs[i]! rest v)) else old
  | .char i :: _, .str s =>
    let cs := s.toList
    if i ≥ 0 && i.toNat < cs.length then
      let c := Char.ofNat ((v.toBV 8).a % 256)
      if c.toNat == 0 then old else .str (String.ofList (cs.set i.toNat c))
    else old
  | .key k :: rest, .assoc kvs =>
    match kvs.findIdx? (fun (k', _) => k' == k) with
    | some j => .assoc (kvs.set! j (k, updatePath kvs[j]!.2 rest v))
    | none => .assoc (kvs.push (k, updatePath .null rest v))
  | _, _ => old

/-- Read the part of a stored value selected by `path`. -/
def readPath (v : Val) (path : List Sel) (ty : Ty) : Val :=
  match path, v with
  | [], _ => v
  | .bits off w :: _, .bv x => .bv (x.extract off w)
  | .elem i :: rest, .arr es =>
    if i ≥ 0 && i.toNat < es.size then readPath es[i.toNat]! rest ty else defaultVal ty
  | .field i :: rest, .strct fs => if i < fs.size then readPath fs[i]! rest ty else defaultVal ty
  | .char i :: _, .str s =>
    let cs := s.toList
    .bv (BV.ofNat 8 (if i ≥ 0 && i.toNat < cs.length then (cs[i.toNat]!).toNat else 0))
  | .key k :: rest, .assoc kvs =>
    match kvs.find? (fun (k', _) => k' == k) with
    | some (_, x) => readPath x rest ty
    | none => defaultVal ty
  | _, _ => defaultVal ty

/-- Fixed-point notation with `p` decimals (`%.pf`). -/
def fmtFixed (f : Float) (p : Nat) : String :=
  let neg := f < 0
  let a := if neg then -f else f
  let scaled := (floatToInt (a * Float.ofNat (10 ^ p))).toNat
  let ip := scaled / 10 ^ p
  let fp := scaled % 10 ^ p
  let fs := toString fp
  let fs := "".pushn '0' (p - fs.length) ++ fs
  (if neg && scaled != 0 then "-" else "") ++ toString ip ++ (if p == 0 then "" else "." ++ fs)

/-- Infinite and NaN values as C's `printf` prints them. -/
def fmtSpecial? (f : Float) : Option String :=
  if f.isNaN then some "nan"
  else if f.isInf then some (if f < 0 then "-inf" else "inf")
  else none

/-- The decimal digits of `a > 0` rounded to `p + 1` significant digits,
and the decimal exponent of the first digit (as `%.pe`). -/
def sigDigits (a : Float) (p : Nat) : Nat × Int := Id.run do
  let mut e : Int := 0
  let mut m := a
  -- the decimal exponent of a finite double is within ±324
  for _ in [0:400] do
    if !(m ≥ 10) then break
    m := m / 10; e := e + 1
  for _ in [0:400] do
    if !(m < 1) then break
    m := m * 10; e := e - 1
  let n := (floatToInt (m * Float.ofNat (10 ^ p))).toNat
  if n ≥ 10 ^ (p + 1) then return (n / 10, e + 1)
  return (n, e)

/-- `%.pe` (21.2.1.1, as in C). -/
def fmtExpP (f : Float) (p : Nat) : String := Id.run do
  if let some s := fmtSpecial? f then return s
  let neg := f < 0 || (f == 0 && (1 / f) < 0)
  let a := if f < 0 then -f else f
  let (n, e) := if a == 0 then (0, (0 : Int)) else sigDigits a p
  let ds := toString n
  let ds := "".pushn '0' (p + 1 - ds.length) ++ ds
  let mant := if p == 0 then ds else (ds.take 1).toString ++ "." ++ (ds.drop 1).toString
  let es := toString e.natAbs
  let es := if es.length < 2 then "0" ++ es else es
  return (if neg then "-" else "") ++ mant ++ "e" ++ (if e < 0 then "-" else "+") ++ es

/-- Drop the trailing zeros of the fraction of a decimal number (and
its point), as `%g` does. -/
def stripFrac (s : String) : String :=
  if !s.contains '.' then s else
  let cs := s.toList.reverse.dropWhile (· == '0')
  let cs := if cs.headD ' ' == '.' then cs.drop 1 else cs
  String.ofList cs.reverse

/-- `%.pf` (21.2.1.1, as in C). -/
def fmtFixedP (f : Float) (p : Nat) : String :=
  match fmtSpecial? f with
  | some s => s
  | none => if f == 0 && (1 / f) < 0 then "-" ++ fmtFixed 0 p else fmtFixed f p

/-- `%.pg` (21.2.1.1, as in C): `%e` or `%f` with `p` significant
digits, whichever is shorter for the exponent, without trailing zeros. -/
def fmtGenP (f : Float) (p : Nat) : String :=
  match fmtSpecial? f with
  | some s => s
  | none =>
    let P := if p == 0 then 1 else p
    let a := if f < 0 then -f else f
    let x : Int := if a == 0 then 0 else (sigDigits a (P - 1)).2
    if x < P && x ≥ -4 then stripFrac (fmtFixedP f (P - 1 - x).toNat)
    else
      let s := fmtExpP f (P - 1)
      match s.splitOn "e" with
      | [m, ex] => stripFrac m ++ "e" ++ ex
      | _ => s

/-- The delay of a continuous assignment or gate for the new value `v`
(10.3.3, 28.16).  With two or three delays (rise, fall, turn-off; the
turn-off delay is by default the smaller of rise and fall): for a scalar
target (Table 28-9) the fall delay for 0, the turn-off delay for z, the
smallest delay for x, and the rise delay for 1; for a vector (10.3.3) the
fall delay for 0, the turn-off delay for z, and the rise delay otherwise.
Only the new value is considered (the delay matters only if it differs
from the current one). -/
def pickDelay (ds : List Nat) (v : Val) (scalar : Bool) : Nat :=
  match ds with
  | [] => 0
  | [d] => d
  | r :: f :: rest =>
    let off := rest.head?.getD (min r f)
    match v with
    | .bv x =>
      if x.known && x.a == 0 then f
      else if x.a == 0 && x.b == mask x.w then off
      else if scalar && !x.known then min (min r f) off
      else r
    | _ => r

/-! ## Time units and precisions (3.14, 5.8, 20.3, 20.4) -/

/-- The simulation time `t` (in steps of the global precision `pg`) in
the time unit `u`, rounded to an integer (`$time`, 20.3.1). -/
def timeInUnit (t : Nat) (u pg : Int) : Nat :=
  let h := 10 ^ (u - pg).toNat
  if h == 1 then t else (2 * t + h) / (2 * h)

/-- A time unit or precision as in `$printtimescale` (20.4.2): `100ps`. -/
def fmtTimeUnit (e : Int) : String :=
  let k := (e + 15).toNat
  let units := #["fs", "ps", "ns", "us", "ms", "s"]
  s!"{10 ^ (k % 3)}{units[k / 3]?.getD "s"}"

/-- `%t` (20.4.3, 21.2.1): the time value `v` (in the time unit `u` of the
caller) in the unit of `$timeformat`, with its number of decimals and its
suffix; `none` for an unknown value. -/
def fmtTime (v : Val) (signed : Bool) (u pg : Int) (tf : TimeFormat) : Option String :=
  let k : Int := u - tf.unit.getD pg + tf.prec
  let n? : Option Int := match v with
    | .real r => some (floatToInt (r * pow10F k))
    | v => (valInt? v signed).map fun i =>
        if k ≥ 0 then i * ((10 ^ k.toNat : Nat) : Int)
        else
          -- rounded, away from zero on ties
          let d : Nat := 10 ^ k.natAbs
          let q : Nat := (i.natAbs * 2 + d) / (2 * d)
          if i < 0 then -(q : Int) else q
  n?.map fun n =>
    let ds := toString n.natAbs
    let body := if tf.prec == 0 then ds else
      let ds := "".pushn '0' (tf.prec + 1 - ds.length) ++ ds
      let l := ds.length - tf.prec
      String.ofList (ds.toList.take l) ++ "." ++ String.ofList (ds.toList.drop l)
    (if n < 0 then "-" else "") ++ body ++ tf.suffix

/-- The scope of the expressions of a side of a continuous assignment. -/
def ASide.scope? : ASide → Option Nat
  | .expr _ sid | .gate _ _ sid | .bitOf _ _ sid | .drv _ sid | .sw _ _ _ sid
  | .udp _ _ sid | .tranCtl _ _ sid | .pca _ _ sid => some sid
  | _ => Option.none

/-! ## Monadic helpers -/

def pushActive (e : Ev) : SimM Unit := modify fun s => { s with active := s.active.push e }
def pushInactive (e : Ev) : SimM Unit := modify fun s => { s with inactive := s.inactive.push e }
def pushNBA (e : Ev) : SimM Unit := modify fun s => { s with nba := s.nba.push e }
def schedAt (t : Nat) (e : Ev) : SimM Unit := modify fun s =>
  -- `alter` updates the array of the time in place
  { s with wheel := s.wheel.alter t fun o => some ((o.getD #[]).push e) }

/-- The time unit and precision of the current scope, and the global
time precision (3.14). -/
def curTimeScale : SimM (Int × Int × Int) := do
  let s ← get
  match s.scopes[s.scope]? with
  | some sc => return (sc.tu, sc.tp, s.prec)
  | none => return (s.prec, s.prec, s.prec)

def emit (line : String) : SimM Unit := do
  IO.print line
  (← IO.getStdout).flush

/-! ### Files (21.3) -/

/-- Run `m` on the open file `fd`; `none` if there is none. -/
def withFile (fd : Nat) (m : FileM α) : SimM (Option α) := do
  let k := fd % fdBit
  if fd ≥ fdBit && k == 0 then
    -- standard input, which is read without its handle
    if (← get).files.fds[0]!.isNone then
      let f : File := { stdin := true, readable := true }
      modify fun s => { s with files := { s.files with fds := s.files.fds.set! 0 (some f) } }
  let s ← get
  let some f := (if fd ≥ fdBit then s.files.fds[k]?.join else none) |
    set { s with files := { s.files with err := some badFd } }
    return none
  -- take the file out of the state, so that its buffer is updated in place
  set { s with files := { s.files with fds := s.files.fds.set! k none } }
  let (r, f) ← m.run f
  modify fun s => { s with files := { s.files with fds := s.files.fds.set! k (some f), err := f.err } }
  return some r

/-- Write to the files of the descriptor `d` (21.3.1): one file, or the
files of a multichannel descriptor. -/
def emitTo (d : Nat) (txt : String) : SimM Unit := do
  if d == 1 || d == fdBit + 1 then emit txt
  else if d == fdBit + 2 then IO.eprint txt
  else if d ≥ fdBit then
    let bs := strBytes txt
    discard (withFile d (File.guarded () (File.write bs)))
  else
    if d.testBit 0 then emit txt
    let bs := strBytes txt
    for k in [1:(← get).files.mcds.size] do
      if d.testBit k then
        if let some f := (← get).files.mcds[k]! then
          let ((), f) ← (File.guarded () (File.write bs)).run f
          modify fun s => { s with files := { s.files with mcds := s.files.mcds.set! k (some f), err := f.err } }

/-- `$fopen` (21.3.1): without a type, a multichannel descriptor. -/
def openFile (path : String) (type : Option String) : SimM Nat := do
  let r ← File.openFile path (match type with
    | none => "w"
    | some t => (t.replace "b" ""))
  match r with
  | .error e =>
    modify fun s => { s with files := { s.files with err := some e } }
    return 0
  | .ok f =>
    let fs := (← get).files
    let place (a : Array (Option File)) (lo : Nat) : Nat × Array (Option File) :=
      match (List.range a.size).find? fun i => i ≥ lo && a[i]!.isNone with
      | some i => (i, a.set! i (some f))
      | none => (a.size, a.push (some f))
    if type.isNone then
      let (i, a) := place fs.mcds 1
      if i > 30 then
        modify fun s => { s with files := { s.files with err := some (24, "Too many open files") } }
        return 0
      modify fun s => { s with files := { fs with mcds := a, err := none } }
      return 2 ^ i
    else
      let (i, a) := place fs.fds 3
      modify fun s => { s with files := { fs with fds := a, err := none } }
      return fdBit + i

/-- `$fflush` (21.3.6) of the files of the descriptor `d`, or of all. -/
def flushFiles (d : Option Nat) : SimM Unit := do
  let fs := (← get).files
  for k in [3:fs.fds.size] do
    if d.all (· == fdBit + k) then
      if let some f := fs.fds[k]! then discard ((File.guarded () File.flush).run f)
  for k in [1:fs.mcds.size] do
    if d.all (fun d => d < fdBit && d.testBit k) then
      if let some f := fs.mcds[k]! then discard ((File.guarded () File.flush).run f)

/-- `$fclose` (21.3.1): also cancels the active `$fmonitor` and `$fstrobe`
tasks of the descriptor. -/
def closeFiles (d : Nat) : SimM Unit := do
  flushFiles (some d)
  let fs := (← get).files
  if d ≥ fdBit then
    let k := d - fdBit
    if k < 3 || (fs.fds[k]?.join).isNone then
      modify fun s => { s with files := { fs with err := if k < 3 then none else some badFd } }
      return
    modify fun s => { s with files := { fs with fds := fs.fds.set! k none, err := none } }
  else
    let mcds := fs.mcds.mapIdx fun k f => if k > 0 && d.testBit k then none else f
    modify fun s => { s with files := { fs with mcds, err := none } }
  let cancel (ms : Array Monitor) : Array Monitor := ms.filterMap fun m =>
    if !m.file then some m
    else if d ≥ fdBit then (if m.dest == d then none else some m)
    else if m.dest ≥ fdBit then some m
    else
      let rest := m.dest - (m.dest &&& d)
      if rest == 0 then none else some { m with dest := rest }
  modify fun s => { s with monitors := cancel s.monitors, strobes := cancel s.strobes }

/-- The default radix of a display task: the suffix of its name. -/
def radixOf (n : String) : Char :=
  if n.endsWith "b" then 'b' else if n.endsWith "h" then 'h' else if n.endsWith "o" then 'o' else 'd'

/-- The descriptor that is the value of an argument. -/
def descriptor (v : Val) : Nat :=
  let b := v.toBV 32
  if b.b != 0 then 0 else b.a

/-- The text of a value that names a file or is a format (21.3.1): a
string, an integral value, or an array of bytes. -/
def textOf (v : Val) : String :=
  match v with
  | .arr es => String.join (es.toList.map fun x => (x.toBV 8).toStr)
  | .str s => s
  | v => (v.toBV 0).toStr

/-! ### Memories (21.3.4.4, 21.4, 21.5) -/

/-- The addresses of a memory of type `t` with the value `v`: the lowest
and highest one (`none`: an associative array, any). -/
def memRange (d : UDim) (v : Val) : Option (Int × Int) :=
  match d, v with
  | .range r, _ => some (min r.msb r.lsb, max r.msb r.lsb)
  | .assoc _, _ => none
  | _, .arr es => some (0, (es.size : Int) - 1)
  | _, _ => some (0, -1)

/-- The words at one address of a memory with elements of type `t`, in
row-major order with ascending indices (21.4.3), as paths into the element,
and their type; `none` if they are not integral. -/
def memWords (t : Ty) : Option (List (List Sel) × Ty) :=
  match t with
  | .unpacked e (.range r) => do
    let (ps, w) ← memWords e
    let lo := min r.msb r.lsb
    let idx := (List.range r.width).map fun (i : Nat) => Sel.elem (arrPos (.range r) (lo + i))
    pure (idx.flatMap fun s => ps.map (s :: ·), w)
  | t => if t.isIntegral then some ([[]], t) else none

/-- The selection of the address `a`. -/
def memSel (d : UDim) (a : Int) : Sel :=
  match d with
  | .assoc k => .key (.bv ((BV.ofInt (if k matches .void then 32 else k.width) a)))
  | d => .elem (arrPos d a)

def readSigBase (s : State) (id : Nat) : Val :=
  match s.readMode with
  | 0 => s.vals[id]!
  | 1 => (s.prevVal.get? id).getD s.vals[id]!
  | _ =>
    let si := s.sigs[id]!
    defaultVal si.ty si.isNet

/-- The value of a signal; for the formal of a `ref` argument, that of
the actual (13.5.2). -/
def readSig (id : Nat) : SimM Val := do
  let s ← get
  if !s.refs.isEmpty then
    if let some r := s.refs.get? id then
      return readPath (readSigBase s r.sig) r.path r.ty
  return readSigBase s id

/-- The signal that holds the value of signal `id`: the actual of a `ref`
formal (13.5.2), `id` otherwise. -/
def baseSig (id : Nat) : SimM Nat := do
  let s ← get
  if s.refs.isEmpty then return id
  return ((s.refs.get? id).map (·.sig)).getD id

def allocSig (name : String) (ty : Ty) (isNet : Bool) (v : Val) : SimM Nat := do
  let s ← get
  match s.freeSigs with
  | id :: rest =>
    set { s with freeSigs := rest, vals := s.vals.set! id v,
                 sigs := s.sigs.set! id { name, ty, isNet }, watchers := s.watchers.set! id [] }
    return id
  | [] =>
    let id := s.vals.size
    set { s with vals := s.vals.push v, sigs := s.sigs.push { name, ty, isNet },
                 watchers := s.watchers.push [] }
    return id

def freeSig (id : Nat) : SimM Unit := modify fun s =>
  if s.sigs[id]!.persistent then s else
  { s with freeSigs := id :: s.freeSigs, watchers := s.watchers.set! id [], vals := s.vals.set! id .null,
           refs := s.refs.erase id }

/-- Allocate the storage of a static variable of a subroutine or block
(6.21); it lives for the whole simulation. -/
def allocStatic (name : String) (ty : Ty) : SimM Nat := do
  let id ← allocSig name ty false (defaultVal ty)
  modify fun s => { s with sigs := s.sigs.modify id fun i => { i with persistent := true } }
  return id

/-- In a declaration rewritten by `Build.staticStmt`, the initializer
`$static::ID` of a declarator marks a static variable with the storage
`ID` (allocated and initialized once, before time 0). -/
def staticRef (id : Nat) (a : Ann) : Expr Ann := .ident a (some "$static") (toString id)

def staticId? : Option (Expr Ann) → Option Nat
  | some (.ident _ (some "$static") n) => n.toNat?
  | _ => none

/-- The scope with the static variables of the subroutine `n` declared in
scope `sid` (registered as `n()` by `Build.staticSubr`). -/
def staticScope? (sid : Nat) (n : String) : SimM (Option Nat) := do
  match ((← get).scopes[sid]!).names.get? (n ++ "()") with
  | some (.scope c) => return some c
  | _ => return none

def popLocalsM (free : Bool) : SimM Unit := do
  let s ← get
  match s.locals with
  | fr :: rest =>
    set { s with locals := rest }
    if free then for (_, id) in fr.toList do freeSig id
  | [] => pure ()

def pushLocals : SimM Unit := modify fun s => { s with locals := {} :: s.locals }

def addLocal (n : String) (id : Nat) : SimM Unit := modify fun s =>
  { s with locals := match s.locals with
    | fr :: rest => fr.insert n id :: rest
    | [] => [({} : Std.HashMap String Nat).insert n id] }

def scopeName : SimM String := do
  let s ← get
  return (s.scopes[s.scope]!).name

/-- The location (`Pos.loc`) of the text of a position, which the
elaboration passes to the system tasks as a string argument. -/
def locText (pos : String) : String :=
  ((Pos.parse? pos).map Pos.loc).getD pos

/-- The message of a severity task (20.10), and of the default action of
a failing assertion (16.3, an implicit `$error`): the position of the
call, the severity, the simulation time, the hierarchical name of the
scope of the call (the name of the scope `sid`, then the names `sub` of
the subroutine and the named blocks of the call, `Env.procPath`), and
the user-defined message, if any. -/
def severityLine (pos kind : String) (sid : Nat) (msg : String) (sub : String := "") :
    SimM String := do
  let s ← get
  let sc := (s.scopes[sid]?.map (·.name)).getD ""
  let sc := if sub.isEmpty then sc else if sc.isEmpty then sub else s!"{sc}.{sub}"
  let tail := if msg.isEmpty then "" else s!": {msg}"
  return s!"{pos}: {kind} at time {s.time} in {sc}{tail}\n"

/-- Look up a name in the lexical scope chain. -/
def lookupChain (sid : Nat) (n : String) : SimM (Option (Ent × Nat)) := do
  let sc := (← get).scopes[sid]!
  match sc.names.get? n with
  | some e => return some (e, sid)
  | none =>
    match sc.parent with
    | some p =>
      -- a parent scope is created before its children (`newScope`)
      if p < sid then lookupChain p n
      else simError "internal error: a scope is not created after its parent"
    | none => return none
termination_by sid

/-- The class of the simulator for the covergroup (or one of its
coverpoints or crosses, `K::item`) that the class `k` of the type
checker denotes in the current scope (Clause 19); `none` if `k` is not
a covergroup.  The class `K` of the type checker is qualified by the
scope of the declaration (`coverKeyHere`).  A covergroup is declared in
each scope of the design that declares it, under the name `covergroup
K` (`Build.declCovergroup`): it is looked up in the enclosing scopes,
the compilation unit and the packages.  Otherwise (an embedded
covergroup, or a hierarchical reference to a covergroup of another
instance) it is the only covergroup type of `K`; with several, it is
not known which. -/
def coverKey? (k : String) : SimM (Option String) := do
  let s ← get
  if s.cov.types.isEmpty then return none
  -- the covergroup `g` and the item
  let (g, rest) ← match s.cov.byTc.get? k with
    | some _ => pure (k, "")
    | none =>
      let parts := k.splitOn "::"
      let g := String.intercalate "::" parts.dropLast
      if parts.length < 2 || (s.cov.byTc.get? g).isNone then return none
      pure (g, "::" ++ parts.getLast!)
  let name := "covergroup " ++ g
  let keyOf (e : Ent) : Option String :=
    match e with
    | .scope sid => (s.scopes[sid]?.bind (·.cls)).map (· ++ rest)
    | _ => none
  if let some (e, _) ← lookupChain s.scope name then return keyOf e
  if let some e := (s.scopes[s.unitScope]!).names.get? name then return keyOf e
  for (_, sid) in s.packages.toList do
    if let some e := (s.scopes[sid]!).names.get? name then return keyOf e
  match s.cov.byTc.get? g with
  | some #[r] => return some (r ++ rest)
  | _ => unsupported s!"the covergroup '{g}' outside of the scopes that declare it: it has a type in each instance of its module ({String.intercalate ", " ((s.cov.byTc.getD g #[]).toList)}), and it is not known which (19.3)"

/-- Resolve an identifier (with an optional package scope). -/
def resolve (pkg : Option String) (n : String) : SimM (Option Ent) := do
  let s ← get
  match pkg with
  | some "$unit" => return (s.scopes[s.unitScope]!).names.get? n
  | some p =>
    match s.packages.get? p with
    | some sid => return (s.scopes[sid]!).names.get? n
    | none =>
      -- a member of a covergroup type `cg::n`, `cg::item::n` (19.7.1, 19.8)
      if let some ci := (← coverKey? p).bind (s.classes.get? ·) then
        return (s.scopes[ci.scope]!).names.get? n
      -- a static member of a class `C::n` (8.10, 8.9)
      if let some msg := s.brokenClasses.get? p then simError msg
      match s.classes.get? p with
      | some ci => return (s.scopes[ci.scope]!).names.get? n
      | none => return none
  | none =>
    if let some id := s.locals.findSome? (·.get? n) then return some (.sig id)
    if let some (e, _) ← lookupChain s.scope n then return some e
    -- names imported from packages (26.3)
    for (_, sid) in s.packages.toList do
      if let some e := (s.scopes[sid]!).names.get? n then return some e
    return none

/-- Resolve the callee of a subroutine call: subroutines are not
shadowed by the implicit result variable of a function (13.4.1). -/
def resolveSubr (pkg : Option String) (n : String) : SimM (Option Ent) := do
  let s ← get
  match pkg with
  | some _ => resolve pkg n
  | none =>
    if let some (e, _) ← lookupChain s.scope n then
      if e matches .subr .. then return some e
    resolve pkg n

/-- Run `m` with the given activation (scope and locals). -/
def withCtx (scope : Nat) (locals : List (Std.HashMap String Nat)) (m : SimM α) : SimM α := do
  let s ← get
  let (sc, lo) := (s.scope, s.locals)
  modify fun s => { s with scope, locals }
  try
    let r ← m
    modify fun s => { s with scope := sc, locals := lo }
    return r
  catch e =>
    modify fun s => { s with scope := sc, locals := lo }
    throw e

def withReadMode (mode : Nat) (m : SimM α) : SimM α := do
  let saved := (← get).readMode
  modify fun s => { s with readMode := mode }
  try
    let r ← m
    modify fun s => { s with readMode := saved }
    return r
  catch e =>
    modify fun s => { s with readMode := saved }
    throw e

/-- Result of resolving a hierarchical name (23.6). -/
inductive HRes where
  | ent (e : Ent)
  /-- `name` is an array of generate blocks in scope `sid` -/
  | arr (sid : Nat) (name : String)
  | none
  deriving Inhabited

def lastComponent (p : String) : String := (p.splitOn ".").getLast?.getD p

/-- An upward reference by unit or instance name (23.8). -/
def upward (sid : Nat) (n : String) : SimM (Option Nat) := do
  go (← get).scopes.size sid
where
  /-- `fuel`: a chain of parents visits each scope at most once -/
  go : Nat → Nat → SimM (Option Nat)
  | 0, _ => simError "internal error: cyclic scope chain"
  | fuel + 1, sid => do
    let s ← get
    let sc := s.scopes[sid]!
    if sc.unit.isSome && (sc.unit == some n || lastComponent sc.name == n) then return some sid
    if sc.unit.isSome then
      if let some (.scope c) := sc.names.get? n then return some c
    match sc.instParent <|> (if sc.unit.isNone then sc.parent else none) with
    | some p => go fuel p
    | none =>
      match (s.scopes[s.rootScope]!).names.get? n with
      | some (.scope c) => return some c
      | _ => return none

/-- `$random` and friends: a deterministic linear congruential generator. -/
def nextRandom : SimM Nat := do
  let s ← get
  let x := (s.seed * 1103515245 + 12345) % 2 ^ 31
  set { s with seed := x }
  return (x * 2 + ((x >>> 16) % 2)) % 2 ^ 32

/-- The order of values of type `t` used by the ordering and locator
methods and by associative array traversal (7.9.4, 7.12). -/
def valLt (t : Ty) (x y : Val) : Bool :=
  match x, y with
  | .bv _, .bv _ => ((valInt? x t.signed).getD 0) < ((valInt? y t.signed).getD 0)
  | .real a, .real b => a < b
  | .str a, .str b => a < b
  | _, _ => false

/-- The index type of an unpacked dimension: `int`, or the index type
of an associative array (7.8). -/
def _root_.SV.UDim.indexTy : UDim → Ty
  | .assoc k => if k matches .void then Ty.int else k
  | _ => Ty.int

/-- The index of the element at position `p` of an unpacked dimension. -/
def _root_.SV.UDim.indexAt (d : UDim) (p : Nat) : Int :=
  match d with
  | .range r => if r.msb ≤ r.lsb then r.msb + p else r.msb - p
  | _ => p

/-- The elements of an array value with their indices, in index order;
the indices of an associative array are its keys (7.9.4, 7.12). -/
def arrElems (d : UDim) (v : Val) : Array (Val × Val) :=
  match v with
  | .arr es => es.mapIdx fun p x => (.bv (BV.ofInt 32 (d.indexAt p)), x)
  | .assoc kvs => kvs.qsort (fun p q => valLt d.indexTy p.1 q.1)
  | _ => #[]

def flatMapM (f : α → SimM (List β)) (xs : List α) : SimM (List β) := do
  let mut out := []
  for x in xs do out := out ++ (← f x)
  return out

/-! ## The interpreter -/


def isScopeTy (t : Ty) : Bool :=
  match t with
  | .scope _ | .intf .. => true
  | _ => false

/-- Literals (5.7): integer literals at their own width; unbased
unsized literals fill the final width (5.7.1). -/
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

def hierName (e : Expr Ann) : String :=
  match e with
  | .ident _ _ n => n
  | .member _ b f => hierName b ++ "." ++ f
  | .select _ b _ => hierName b ++ "[...]"
  | _ => "..."

/-- Re-order a stream in blocks of `k` bits, starting with the right-most
bit (11.4.14.2). -/
def streamReorder (k : Nat) (b : BV) : BV := Id.run do
  let k := max k 1
  let mut out := BV.zero 0
  let mut pos := 0
  -- each block has at least one bit
  for _ in [0:b.w] do
    if pos ≥ b.w then break
    let bw := min k (b.w - pos)
    out := out.concat (b.extract pos bw)
    pos := pos + bw
  return out

/-- Narrow an lvalue to bits `[off, off+w)` of its current part. -/
def addBits (r : LRef) (off : Int) (w : Nat) (ty : Ty) : LRef :=
  match r.path.getLast? with
  | some (.bits o _) => { r with path := r.path.dropLast ++ [.bits (o + off) w], ty }
  | _ => { r with path := r.path ++ [.bits off w], ty }

def readRef (r : LRef) : SimM Val := do
  let v ← readSig r.sig
  return readPath v r.path r.ty

/-- `$fread` (21.3.4.4) into a variable or memory of type `ty` with the
value `old`, from the address `start?`, for at most `count?` addresses:
the new value and the number of bytes read. -/
def readMem (fd : Nat) (old : Val) (ty : Ty) (start? : Option Int) (count? : Option Nat) :
    SimM (Val × Nat) := do
  let read (n : Nat) : SimM ByteArray := do
    return (← withFile fd (File.guarded .empty (File.readBytes false n))).getD .empty
  -- the bytes fill the word from its most significant one; those that
  -- the file does not have are unchanged
  let word (bs : ByteArray) (need : Nat) (old : Val) (t : Ty) : Val :=
    let v := bs.foldl (init := 0) fun v b => v * 256 + b.toNat
    let r := ((old.toBV t.width).resize (8 * need) false).insert (8 * (need - bs.size) : Nat)
      (BV.ofNat (8 * bs.size) v)
    convert (.bv r) (.bv (8 * need) false true) t
  match ty with
  | .unpacked e d =>
    let some (ps, wt) := memWords e | unsupported s!"$fread of an array of '{e}'"
    let some (lo, hi) := memRange d old | unsupported "$fread of an associative array"
    let start := start?.getD lo
    if start < lo || start > hi then return (old, 0)
    let count := match count? with
      | some c => min c (hi - start + 1).toNat
      | none => (hi - start + 1).toNat
    let need := (wt.width + 7) / 8
    let mut v := old
    let mut got := 0
    for i in [0:count] do
      for p in ps do
        let bs ← read need
        if bs.isEmpty then break
        got := got + bs.size
        let p := memSel d (start + i) :: p
        v := updatePath v p (word bs need (readPath v p wt) wt)
      if got < (i + 1) * ps.length * need then break
    return (v, got)
  | t =>
    unless t.isIntegral do unsupported s!"$fread of a variable of type '{t}'"
    let need := (t.width + 7) / 8
    let bs ← read need
    return (if bs.isEmpty then old else word bs need old t, bs.size)

/-- A message about the memory file `path`. -/
def memWarn (n path msg : String) : SimM Unit := IO.eprintln s!"warning: {n}: {path}: {msg}"

/-- `$readmemb` and `$readmemh` (21.4): the value of the memory, which has
the value `old` and the dimension `d`, with the words of the file; `ps`
and `wt` are the `memWords` of its elements. -/
def loadMem (n path : String) (old : Val) (d : UDim) (ps : List (List Sel)) (wt : Ty)
    (first last : Option Int) : SimM (Option Val) := do
  let k := if n.endsWith "b" then 1 else 4
  let warn := memWarn n path
  let range := memRange d old
  let bytes ← try IO.FS.readBinFile path catch e =>
    warn s!"cannot read the file: {(ioErr e).2}"
    return none
  let (items, err) := memItems k bytes
  if let some m := err then warn m
  let start := first.getD (range.map (·.1) |>.getD 0)
  let stop? := last <|> range.map (·.2)
  let down := last.isSome && stop?.any (· < start)
  let inside (a : Int) : Bool := match stop? with
    | some b => min start b ≤ a && a ≤ max start b
    | none => a ≥ start || first.isNone
  let mut v := old
  let mut a := start
  let mut todo := ps
  let mut words := 0
  let mut hasAddr := false
  for it in items do
    match it with
    | .addr b =>
      hasAddr := true
      a := b
      todo := ps
      if !inside a then
        warn s!"the address {b} is outside of the range of addresses"
        break
    | .word w =>
      if !inside a then
        warn "there are more words than addresses"
        break
      if let p :: more := todo then
        v := updatePath v (memSel d a :: p) (convert (.bv w) (.bv w.w false true) wt)
        words := words + 1
        todo := more
        if more.isEmpty then
          todo := ps
          a := if down then a - 1 else a + 1
  if let some b := stop? then
    let want := (max start b - min start b + 1).toNat * ps.length
    if err.isNone && words < want && (!hasAddr || last.isSome) then
      warn s!"{words} words for {want} words of the memory"
  return some v

/-- `$writememb` and `$writememh` (21.5), as `loadMem`; `e` is the type of
the elements. -/
def storeMem (n path : String) (old : Val) (d : UDim) (e : Ty) (ps : List (List Sel)) (wt : Ty)
    (first last : Option Int) : SimM Unit := do
  let k := if n.endsWith "b" then 1 else 4
  let warn := memWarn n path
  let range := memRange d old
  let as : List (Int × Val) := match old, range with
    | .assoc kvs, _ =>
      let kt := match d with | .assoc k => k | _ => .void
      let kvs := kvs.qsort fun x y => keyLt kt x.1 y.1
      let kvs := kvs.toList.filterMap fun (k, v) => (valInt? k kt.signed).map (·, v)
      kvs.filter fun (a, _) => first.all (· ≤ a) && last.all (a ≤ ·)
    | v, some (lo, hi) =>
      let start := first.getD lo
      let stop := last.getD hi
      let n := (max start stop - min start stop + 1).toNat
      (List.range n).map fun (i : Nat) =>
        let a := if stop < start then start - i else start + i
        (a, readPath v [memSel d a] e)
    | _, none => []
  let txt := as.map fun (a, v) =>
    let ws := ps.map fun p => fmtRadix ((readPath v p wt).toBV wt.width) k true
    -- an associative array may have gaps (21.5.2)
    let adr := if range.isNone then "@" ++ String.ofList (Nat.toDigits 16 a.toNat) ++ " " else ""
    adr ++ String.intercalate " " ws ++ "\n"
  try IO.FS.writeFile path (String.join txt)
  catch e => warn s!"cannot write the file: {(ioErr e).2}"

/-- A change of input `idx` of UDP instance `uid`: recorded for the order
of the changes (29.6), and its continuous assignment `aid` is scheduled. -/
def udpInput (aid uid idx : Nat) : SimM Unit := do
  modifyNs fun s => { s with udps := s.udps.modify uid fun (u : UdpInst) =>
    (if u.order.contains idx then u else { u with order := u.order.push idx }) }
  let ca := (← get).assigns[aid]!
  if !ca.pending then
    modify fun s => { s with assigns := s.assigns.modify aid fun c => { c with pending := true } }
    pushActive (.assign aid)

/-- Wake up a waiting process; `flush`: it resumes after an event control
or `wait`, a deferred assertion flush point (16.4.2). -/
def wake (pid : Nat) (flush : Bool := false) : SimM Unit := do
  let p := (← get).procs[pid]!
  modify fun s => { s with procs := s.procs.modify pid fun p =>
    { p with status := .ready, waitEvs := #[], flush := flush } }
  pushActive (.run pid p.token)

/-- Clear the deferred assertion report queue of process `pid` (16.4.2):
its pending reports are not executed. -/
def flushDeferred (pid : Nat) : SimM Unit := do
  let s ← get
  if s.deferred.isEmpty then return
  let (drop, keep) := s.deferred.partition (·.pid == pid)
  if drop.isEmpty then return
  set { s with deferred := keep }
  for r in drop do
    for (_, id) in r.frame.toList do freeSig id

mutual
def fmtDefault (v : Val) (t : Ty) (radix : Char) : String :=
  match v with
  | .bv x =>
    match radix with
    | 'b' => fmtRadix x 1 true
    | 'o' => fmtRadix x 3 true
    | 'h' => fmtRadix x 4 true
    | _ => fmtDec x t.signed true
  | .real r => fmtRealG r
  | .str s => s
  | .arr es =>
    let et := match t with
      | .unpacked e _ => e
      | _ => .void
    "'{" ++ String.intercalate ", " (es.toList.attach.map fun ⟨e, _⟩ => fmtElem e et radix) ++ "}"
  | .strct es =>
    let ts := match t with
      | .struct _ _ _ _ ms => ms.toList.map (·.2)
      | _ => []
    "'{" ++ String.intercalate ", " ((es.toList.attach.zip (ts ++ List.replicate es.size .void)).map
      fun (⟨e, _⟩, et) => fmtElem e et radix) ++ "}"
  | .assoc _ => "'{...}"
  | .null => "null"
  -- the format of a handle is implementation-specific
  | .obj i => s!"@{i + 1}"
termination_by 2 * sizeOf v
decreasing_by
  all_goals first
    | (have := Val.sizeOf_lt_arr ‹_›; omega)
    | (have := Val.sizeOf_lt_strct ‹_›; omega)

/-- An element of an aggregate, as with `%p` (21.2.1.7). -/
def fmtElem (v : Val) (t : Ty) (radix : Char) : String :=
  match _h : v with
  | .bv x => if radix == 'd' then fmtDec x t.signed false else fmtDefault v t radix
  | .str s => "\"" ++ s ++ "\""
  | _ => fmtDefault v t radix
termination_by 2 * sizeOf v + 1
decreasing_by all_goals (subst_vars; omega)
end

mutual
/-- Bits of a type (20.6.2). -/
def bitsOf (t : Ty) : Nat :=
  match t with
  | .unpacked e (.range r) => r.width * bitsOf e
  | .struct _ k false _ ms =>
    let ws := bitsOfMembers ms
    if k == .struct then ws.foldl (· + ·) 0 else ws.foldl max 0
  | .real .shortreal => 32
  | .real _ => 64
  | t => t.width

/-- `bitsOf` of the members, in order. -/
def bitsOfMembers : Members → List Nat
  | .nil => []
  | .cons _ t r => bitsOf t :: bitsOfMembers r
end

/-- Sampled value functions (16.9.3) on the history of a concurrent
assertion: the call `$rose(e)` was renamed `$rose#k` by the assertion
compiler, where `k` indexes the arguments sampled at every tick. -/
def sampledFun (n : String) (_args : List (Expr Ann)) (_a : Ann) : SimM Val := do
  let st ← get
  let some (aid, t) := st.svaCtx | simError s!"{n} outside of a concurrent assertion"
  let ca := st.asserts[aid]!
  let parts := n.splitOn "#"
  let name := parts.headD ""
  let k := (parts[1]?.bind String.toNat?).getD 0
  let at_ (j : Int) : Val :=
    if j < 0 then ca.argInit[k]!
    else (ca.argHist[j.toNat]!)[k]!
  let cur := at_ t
  match name with
  -- a part of an expression with local variables (16.10)
  | "$sv" => return cur
  | "$past" =>
    let d := (parts[2]?.bind String.toNat?).getD 1
    return at_ ((t : Int) - d)
  | "$rose" => return .bv (BV.ofBool (lsbOf (at_ ((t : Int) - 1)) != 1 && lsbOf cur == 1))
  | "$fell" => return .bv (BV.ofBool (lsbOf (at_ ((t : Int) - 1)) != 0 && lsbOf cur == 0))
  | "$stable" => return .bv (BV.ofBool (at_ ((t : Int) - 1) == cur))
  | "$changed" => return .bv (BV.ofBool !(at_ ((t : Int) - 1) == cur))
  | _ => unsupported s!"sampled value function {name}"

def pushK (ks : List K) : SimM Unit := modify fun s => { s with stack := ks ++ s.stack }

/-- Start a new process with the continuation `ks` in the scope and the
local variables of the running process. -/
def spawnK (ks : List K) : SimM Unit := do
  let st ← get
  let pid := st.procs.size
  modify fun s => { s with procs := s.procs.push { stack := ks, scope := st.scope, locals := st.locals } }
  pushActive (.run pid 0)

/-- Suspend the running process for `d` time units (9.4.1). -/
def suspendDelay (d : Nat) : SimM Unit := do
  let s ← get
  let pid := s.cur
  let tok := s.procs[pid]!.token + 1
  set { s with procs := s.procs.modify pid fun p => { p with token := tok, status := .waiting },
               suspended := true }
  if d == 0 then pushInactive (.run pid tok) else schedAt (s.time + d) (.run pid tok)

/-- Suspend until one of the signals `sens` changes (or, with `evs`, one
of the event expressions fires). -/
def suspendOn (sens : List Nat) (evs : Array (EventExpr Ann × Val)) : SimM Unit := do
  let s ← get
  let pid := s.cur
  let tok := s.procs[pid]!.token + 1
  set { s with procs := s.procs.modify pid fun p => { p with token := tok, status := .waiting, waitEvs := evs },
               suspended := true }
  for id in sens.eraseDups do
    modify fun s => { s with watchers := s.watchers.modify id fun l => .proc pid tok :: l }

/-- Unwind the stack to the first frame satisfying `stop`.  Returns the
ends of the named blocks and tasks left (`K.coverEnd`), innermost first,
for the block events of covergroups (19.3). -/
def unwind (stop : K → Bool) (drop : Bool) (what : String) :
    SimM (List (Nat × String × Option Nat)) := do
  let mut ends := []
  -- each round pops a frame
  for _ in [0:(← get).stack.length + 1] do
    let s ← get
    match s.stack with
    | [] => simError s!"{what} outside of its context"
    | k :: rest =>
      if stop k then
        if drop then set { s with stack := rest }
        return ends.reverse
      set { s with stack := rest }
      match k with
      | .coverEnd sid n obj => ends := (sid, n, obj) :: ends
      | .popLocals free => popLocalsM free
      | .funRet => simError s!"{what} outside of its context"
      | .taskRet _ scope locals frame =>
        -- `disable` of a block or task enclosing a task call leaves the
        -- task (9.6.2)
        if what != "disable" then simError s!"{what} outside of its context"
        modify fun s => { s with scope, locals }
        for (_, id) in frame.toList do freeSig id
      | _ => pure ()
  simError s!"{what} outside of its context"

def isLoopK : K → Bool
  | .whileK .. | .forK .. | .repeatK .. | .foreverK .. | .doWhileK .. | .foreachK .. => true
  | _ => false

/-- The name of the outermost block of a procedure (`always @e begin : n`)
or `none`. -/
def outerBlockS : Stmt Ann → Option String
  | .block (some n) .. => some n
  | .timed _ b => outerBlockS b
  | _ => none

/-- The name of the outermost block of the procedure of a process, from
the bottom of its stack. -/
def outerBlock (ks : List K) : Option String :=
  match ks.getLast? with
  | some (.foreverK b) | some (.combK _ b) | some (.stmt b) => outerBlockS b
  | some (.blockEnd m) => some m
  | _ => none

/-- `disable` of a named block (9.6.2), in the running process or in
others. -/
def disableBlock (n : String) : SimM Unit := do
  let st ← get
  let isEnd : K → Bool := fun | .blockEnd m => m == n | _ => false
  -- disabling the outermost scope of a procedure flushes its deferred
  -- assertion report queue (16.4.4), also when the process is not in it
  for r in st.deferred do
    let ks := if r.pid == st.cur then st.stack else (st.procs[r.pid]!).stack
    if outerBlock ks == some n then flushDeferred r.pid
  if st.stack.any isEnd then
    -- the end of a disabled block or task is not an event (19.3)
    discard (unwind isEnd true "disable")
    return
  for pid in [0:st.procs.size] do
    if pid == st.cur then continue
    let p := (← get).procs[pid]!
    if p.status == .done then continue
    if p.stack.any isEnd then
      -- drop the frames of the block; leave its local scopes
      let mut stack := p.stack
      let mut locals := p.locals
      let mut scope := p.scope
      for _ in [0:p.stack.length] do
        match stack with
        | [] => break
        | k :: rest =>
          stack := rest
          if isEnd k then break
          match k with
          | .popLocals _ => locals := locals.drop 1
          | .taskRet _ sc ls _ => scope := sc; locals := ls
          | _ => pure ()
      let tok := p.token + 1
      modify fun s => { s with procs := s.procs.modify pid fun q =>
        { q with stack, locals, scope, token := tok, status := .ready, waitEvs := #[] } }
      pushActive (.run pid tok)


-- Resolved nets, gates, switches and UDPs (6.6, 28, 29)

/-- The driven values of the parts of a `drv` left-hand side. -/
def drvValues (ca : CAssign) (parts : Array DPart) (v : Val) (vty : Ty)
    (cs : Option (Array Nat)) : Array (DPart × BV × DV) :=
  let total := parts.foldl (fun n p => n + p.w) 0
  let bv := (v.toBV total).resize total vty.signed
  let st := ca.strength
  let s0 := lvlOf st.s0
  let s1 := lvlOf st.s1
  parts.map fun p =>
    let x := bv.extract p.off p.w
    let dv := match cs with
      | some arr =>
        .s ((List.range p.w).toArray.map fun i =>
          arr[p.off + i]?.getD (scDrive s0 s1 (bvBit x i)))
      | none => if st.isDefault then .v x else .s (codesWith s0 s1 x)
    (p, x, dv)


/-- The maximum number of continuations one function call runs. -/
def maxFunSteps : Nat := 100000000

/-- The maximum nesting depth of function calls (recursion). -/
def maxCallDepth : Nat := 1000000

/-- The nesting budget of the interpreter (namespace `Fuel`): `eval`,
`callFunction` and the functions that call themselves pass one less to
their callees; the other functions pass it unchanged and call only
functions of a lower rank (the second component of their
`termination_by`).  The budget only makes the recursion well-founded; it
is far beyond what the native stack allows (function calls are limited
to `maxCallDepth` nested calls).  It fits in 32 bits, so that it is a
literal of the compiled code. -/
def topFuel : Nat := 1000000000

def outOfFuel : SimM α := simError "internal limit: interpreter recursion nested too deeply"

/-- The index lists of the dimensions of a `foreach` array (12.7.3). -/
def foreachDims (t : Ty) (v : Option Val) : List (List Int) :=
  match t with
  | .unpacked e d =>
    let idx : List Int := match d, v with
      | .range r, _ =>
        if r.msb ≤ r.lsb then irange r.msb r.width
        else (irange r.lsb r.width).reverse
      | _, some (.arr es) => irange 0 es.size
      | _, _ => []
    idx :: foreachDims e none
  | .logic _ _ ds => ds.map fun r =>
      if r.msb ≤ r.lsb then irange r.msb r.width else (irange r.lsb r.width).reverse
  | .packedArr _ ds => ds.map fun r =>
      if r.msb ≤ r.lsb then irange r.msb r.width else (irange r.lsb r.width).reverse
  | .string => match v with
    | some (.str s) => [irange 0 s.length]
    | _ => []
  | _ => []



/-! ### Classes (Clause 8) -/

/-- The linked class `n`. -/
def classR (n : String) : SimM ClassR := do
  if let some msg := (← get).brokenClasses.get? n then simError msg
  match (← get).classes.get? n with
  | some c =>
    if c.linked then return c
    unsupported s!"class '{n}' (its base class is a specialization of a parameterized class)"
  | none =>
    unsupported s!"class '{n}' (a specialization of a parameterized class, or a class of the package std)"

/-- The index and object of a handle; a null handle is an error (8.4). -/
def objOf (v : Val) : SimM (Nat × ObjR) := do
  match v with
  | .obj id => return (id, (← get).objs[id]!)
  | .null => simError "null object handle dereferenced (8.4)"
  | _ => simError "internal error: a class handle is expected"

/-- Class `n` and its base classes, nearest first. -/
def classChain (cs : Std.HashMap String ClassR) (n : String) : List String :=
  go (cs.size + 1) n
where
  go : Nat → String → List String
    | 0, _ => []
    | f + 1, n => n :: match (cs.get? n).bind (·.base) with
      | some b => go f b
      | none => []

/-- Class `n`, its base classes and all the interface classes that they
implement or extend (8.26). -/
def classAncestors (cs : Std.HashMap String ClassR) (n : String) : List String := Id.run do
  let mut seen := [n]
  for _ in [0:cs.size + 1] do
    for c in seen do
      if let some ci := cs.get? c then
        for b in (ci.base.toList ++ ci.ifaces) do
          if !seen.contains b then seen := seen ++ [b]
  return seen

/-- The method `m` declared in class `start` or its nearest base class. -/
def findMethod (cs : Std.HashMap String ClassR) (start m : String) : Option (String × MethR) :=
  (classChain cs start).findSome? fun c => ((cs.get? c).bind (·.methods.get? m)).map (c, ·)

/-- Whether a call of `m` through a handle of class `k` is dispatched
by the class of the object (8.20): the method, or the method that it
overrides, is `virtual` (a `pure virtual` prototype is). -/
def isVirtualMeth (cs : Std.HashMap String ClassR) (k m : String) : Bool :=
  let ds := (classChain cs k).filterMap fun c => (cs.get? c).bind (·.methods.get? m)
  ds.isEmpty || ds.any fun d => d.quals.isVirtual || d.quals.isPure

/-- The variables that the methods of class `k` see for the properties of
object `o`, with `this` and `super` (8.11, 8.15). -/
def objFrame (cs : Std.HashMap String ClassR) (o : ObjR) (k : String) : Std.HashMap String Nat :=
  let base := (({} : Std.HashMap String Nat).insert "this" o.self).insert "super" o.self
  match cs.get? k with
  | some ci => ci.vis.fold (fun fr n i => fr.insert n o.fields[i]!) base
  | none => base

/-- The object `this` of the running method. -/
def thisObj : SimM Nat := do
  match (← get).locals.findSome? (·.get? "this") with
  | some sid =>
    match ← readSig sid with
    | .obj id => return id
    | _ => simError "internal error: 'this' is not an object"
  | none => simError "a non-static property or method is used outside of a method of an object (8.10)"

/-- Allocate an object of class `k` (8.7): its properties have the
default values of their types. -/
def allocObject (k : String) : SimM Nat := do
  let ci ← classR k
  let mut fields := #[]
  for p in ci.layout do
    fields := fields.push (← allocSig (k ++ "." ++ p.name) p.ty false (defaultVal p.ty))
  let id := (← get).objs.size
  let self ← allocSig "this" (.cls k) false (.obj id)
  modify fun s => { s with objs := s.objs.push { cls := k, fields, self } }
  return id

/-- The class of the simulator of a handle `v` of the class type `k`:
an object of a covergroup (or of a coverpoint or cross) is handled by
its own class, the covergroup of its scope (Clause 19). -/
def coverClass (k : String) (v : Val) : SimM String := do
  let s ← get
  if s.cov.types.isEmpty then return k
  match v with
  | .obj id =>
    match s.objs[id]? with
    | some o => return if (s.classes.get? o.cls).any (·.cover) then o.cls else k
    | none => return k
  | _ => return (← coverKey? k).getD k

/-- The signal of the property `f` of the object `v` of static class type
`k`, or of the static property `f` of `k` (8.5, 8.9). -/
def classFieldSig (k : String) (v : Val) (f : String) : SimM (Option Nat) := do
  let k ← coverClass k v
  let ci ← classR k
  match ci.vis.get? f with
  | some i =>
    let (_, o) ← objOf v
    return some o.fields[i]!
  | none =>
    match ((← get).scopes[ci.scope]!).names.get? f with
    | some (.sig id) => return some id
    | _ => return none

/-- Whether an object of class `r` is a handle value of class `k`: `r`
is `k`, derived from `k`, or implements `k` (8.16, 8.26.5). -/
def isDerivedFrom (r k : String) : SimM Bool := do
  return (classAncestors (← get).classes r).contains k

/-! ### Covergroups (Clause 19) -/

/-- The covergroup type with the class `key`. -/
def covType (key : String) : SimM Cov.TypeR := do
  match (← get).cov.types.get? key with
  | some ty => return ty
  | none => simError s!"internal error: covergroup '{key}'"

/-- The constructor of a covergroup: its formal arguments (19.3). -/
def covCtor (ty : Cov.TypeR) : Subroutine Ann :=
  { isTask := false, lifetime := some .automatic, ret := .void, name := "new",
    ports := ty.decl.ports.getD [], decls := [], body := [], ann := Ann.same .void }

/-- The properties of the object that constructs an instance of a
covergroup embedded in a class (19.4), which the covergroup samples:
those that the methods of the class see. -/
def covEnclosing (ty : Cov.TypeR) : SimM (List (Std.HashMap String Nat)) := do
  let some c := ty.owner | return []
  let st ← get
  if (st.locals.findSome? (·.get? "this")).isNone then
    simError s!"the embedded covergroup '{ty.name}' of class '{c}' is constructed outside of a method of the class (19.4)"
  let oid ← thisObj
  return [objFrame st.classes st.objs[oid]! c]

/-- Construct an instance of the covergroup with the class `key`
(19.3): the formal arguments are bound to the arguments of `new` (a
`ref` argument is an alias of its actual, 13.5.2); a covergroup embedded
in a class also sees the properties of the object that constructs it
(`covEnclosing`).  An instance with a clocking event is sampled when the
event occurs (`Cov.eventChanged`, 19.3). -/
def covNew (h : Cov.Hooks) (key : String) (args : List (Expr Ann)) : SimM Val := do
  let ty ← covType key
  let frame ← h.bind (covCtor ty) args
  let locals := frame :: (← covEnclosing ty)
  let oid ← allocObject key
  Cov.construct h key oid locals
  return .obj oid

/-- The built-in methods of covergroups, coverpoints and crosses (19.8)
and `$get_coverage` (19.9), called by the bodies of the methods that
`Build.declCovergroup` declares, as `$covergroup:method[:argument]`:
`msample` is the method `sample` with its arguments in the innermost
local variables, which samples at once, also with `type_option.strobe`
(19.3); `get_coverage:class` is the coverage of a type.  The other
methods apply to the object `this`.  The arguments of `get_coverage`
and `get_inst_coverage` get the numbers of covered bins and of bins. -/
def covCall (h : Cov.Hooks) (n : String) : SimM Val := do
  let rest := (n.drop 12).toString
  let op := (rest.takeWhile (· != ':')).toString
  let arg := (rest.drop (op.length + 1)).toString
  -- the arguments `covered_bins` and `total_bins`, passed by reference
  let coverage (r : Cov.Res) : SimM Val := do
    let st ← get
    for (name, v) in [("covered_bins", r.cnt.covered), ("total_bins", r.cnt.total)] do
      if let some id := st.locals.findSome? (·.get? name) then
        h.write id (.bv (BV.ofNat 32 v))
    return .real r.pct
  match op with
  | "msample" =>
    Cov.sampleNow h (← thisObj) ((← get).locals.take 1)
    return .null
  | "get_coverage" => coverage (← Cov.getCoverage h arg)
  | "get_inst_coverage" => coverage (← Cov.getInstCoverage h (← thisObj))
  | "start" => Cov.setEnabled (← thisObj) true; return .null
  | "stop" => Cov.setEnabled (← thisObj) false; return .null
  | "set_inst_name" =>
    let name ← match (← get).locals.findSome? (·.get? "name") with
      | some id => readSig id
      | none => pure (.str "")
    Cov.setInstName h (← thisObj) (match name with | .str s => s | v => (v.toBV 8).toStr)
    return .null
  | "overall" => return .real (← Cov.overall h)
  | _ => simError s!"internal error: {n}"

/-- The block events (19.3) of `begin` (`isBegin`) or `end` of the named
block with the runtime scope `sid` (`n = ""`), or of the subroutine `n`
declared in the scope `sid`, run by the object `obj` (a method): the
covergroup instances with a block event that names it are sampled now,
in the running process, as if it called `sample()` (19.3); each once,
in the order of their construction. -/
def blockTrigger (h : Cov.Hooks) (sid : Nat) (n : String) (obj : Option Nat) (isBegin : Bool) :
    SimM Unit := do
  let st ← get
  if st.cov.blockWatch.isEmpty && st.cov.methodWatch.isEmpty then return
  let mut oids : Array Nat := #[]
  if let some ws := st.cov.blockWatch.get? (sid, n) then
    for w in ws do
      if w.isBegin == isBegin && !oids.contains w.oid then oids := oids.push w.oid
  if let (some o, some ws) := (obj, if n.isEmpty then none else st.cov.methodWatch.get? n) then
    -- a method named through a handle: the method that a call through
    -- the handle executes (8.20), on the object that the handle refers to
    let owner := st.scopes[sid]?.bind (·.cls)
    for w in ws do
      if w.isBegin != isBegin || oids.contains w.oid then continue
      let some (e, c) := w.via | continue
      let inst ← Cov.instOf w.oid
      let v ← Cov.inCtx inst.scope inst.locals (h.eval e)
      unless v == .obj o do continue
      let st ← get
      let cs := st.classes
      let start := if isVirtualMeth cs c n then (st.objs[o]?.map (·.cls)).getD c else c
      if (findMethod cs start n).map (·.1) == owner then oids := oids.push w.oid
  for oid in oids.qsort (· < ·) do Cov.sampleNow h oid []

/-- The marker of a named block that `Build.staticStmt` puts first in
its body when the design has block events (19.3): the runtime scope of
the block, and the statements of the block. -/
def coverMark? (body : List (Stmt Ann)) : Option Nat × List (Stmt Ann) :=
  match body with
  | .expr (.sysCall _ n []) _ :: rest =>
    if n.startsWith "$coverblock:" then ((n.drop 12).toString.toNat?, rest) else (none, body)
  | _ => (none, body)

/-- The object `this` of the frame of a method (`objFrame`). -/
def frameObj (obj : Option (Std.HashMap String Nat)) : SimM (Option Nat) := do
  let some id := obj.bind (·.get? "this") | return none
  match ← readSig id with
  | .obj o => return some o
  | _ => return none

/-- `string.atoi` and friends (6.16.9): the digits of `base` and
underscores; scanning stops at any other character, including white
space.  As an extension, a leading sign is accepted: 6.16.9 does not
parse the sign, size, apostrophe or base of an integer literal. -/
def strToInt (s : String) (base : Nat) : Int := Id.run do
  let cs := s.toList
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | _ => (false, cs)
  let mut acc : Nat := 0
  for c in cs do
    if c == '_' then continue
    let d := if c.isDigit then c.toNat - '0'.toNat
      else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
      else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
      else base
    if d ≥ base then break
    acc := acc * base + d
  return if neg then -(acc : Int) else (acc : Int)

/-- `string.atoreal` (6.16.10): the longest leading real number. -/
def strToReal (s : String) : Float := Id.run do
  let cs := s.toList
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | _ => (false, cs)
  let isNum (c : Char) := c.isDigit || c == '_'
  let ip := cs.takeWhile isNum
  let r1 := cs.drop ip.length
  let (fp, r2) := match r1 with
    | '.' :: r => let f := r.takeWhile isNum; ('.' :: f, r.drop f.length)
    | _ => ([], r1)
  let ep := match r2 with
    | e :: r => if e == 'e' || e == 'E' then
        let (sg, r') := match r with
          | '-' :: q => (['-'], q)
          | '+' :: q => ([], q)
          | _ => ([], r)
        let ds := r'.takeWhile isNum
        if !ds.any Char.isDigit then [] else ['e'] ++ sg ++ ds
      else []
    | [] => []
  let t := String.ofList ((ip ++ fp ++ ep).filter (· != '_'))
  if ip.isEmpty && fp.length ≤ 1 then return 0.0
  let f := parseReal t
  return if neg then -f else f

/-- The value of the string method `n`, one of `atoi`, `atohex`,
`atooct`, `atobin` and `atoreal`, for the string `s`. -/
def strToNum (n s : String) : Val :=
  match n with
  | "atoreal" => .real (strToReal s)
  | "atohex" => .bv (BV.ofInt 32 (strToInt s 16))
  | "atooct" => .bv (BV.ofInt 32 (strToInt s 8))
  | "atobin" => .bv (BV.ofInt 32 (strToInt s 2))
  | _ => .bv (BV.ofInt 32 (strToInt s 10))

/-- The string that the method `n`, one of `itoa`, `hextoa`, `octtoa`,
`bintoa` and `realtoa`, stores for the argument `v` of type `t`.  The
formal argument is a `real` for `realtoa` (6.16.15) and an `integer` for
the others (6.16.11-6.16.14). -/
def numToStr (n : String) (v : Val) (t : Ty) : String :=
  -- 15 decimal digits are always preserved by a double
  if n == "realtoa" then fmtGenP (v.toReal t.signed) 15 else
  let i := (convert v t (.atom .integer true)).toBV 32
  match n with
  | "hextoa" => fmtRadix i 4 false
  | "octtoa" => fmtRadix i 3 false
  | "bintoa" => fmtRadix i 1 false
  | _ => toString ((valInt? (.bv i) true).getD 0)

-- the compiler needs more than the default for the interpreter block
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
-- the termination measures of the interpreter block are the nesting
-- budget (`fuel`), which needs no preprocessing of the definitions
-- (`wf_preprocess`, for measures on the elements of lists); its
-- simplifier has a step limit that the size of the block exceeds
set_option wf.preprocess false

namespace Fuel

/-- A type key `T: x` of an assignment pattern (10.9.1, 10.9.2): the
annotation of the type and `x` (see `typePattern`). -/
def typeKey? : Expr Ann → Option (Ann × Expr Ann)
  | .keyIndex _ (.typeArg kt _) x | .keyIndex _ (.sysCall kt "$type" []) x => some (kt, x)
  | _ => none

mutual

/-- Resolve a hierarchical name. -/
def resolveHier (fuel : Nat) (e : Expr Ann) : SimM HRes := do
  let fuel + 1 := fuel | outOfFuel
  match e with
  | .ident _ s n =>
    if n == "$root" then return .ent (.scope (← get).rootScope)
    if let some x ← resolve s n then return .ent x
    let st ← get
    if let some (.scope sid, _) ← lookupChain st.scope (n ++ "[]") then return .arr sid n
    match ← upward st.scope n with
    | some sid => return .ent (.scope sid)
    | none => return .none
  | .member _ b f =>
    let pre ← match ← (resolveHier fuel) b with
      | .ent (.subr fn sc) =>
        -- the static variables of a subroutine (23.6)
        match ← staticScope? sc fn.name with
        | some c => pure (HRes.ent (.scope c))
        | none => pure HRes.none
      | r => pure r
    match pre with
    | .ent (.scope sid) =>
      let sc := (← get).scopes[sid]!
      match sc.names.get? f with
      | some x => return .ent x
      | none =>
        if sc.names.contains (f ++ "[]") then return .arr sid f
        -- a modport of an interface instance (25.5)
        return .ent (.scope sid)
    | _ => return .none
  | .select _ b i =>
    match ← (resolveHier fuel) b with
    | .arr sid nm =>
      let some k := valInt? (← (eval fuel) i) i.ann.final.signed | return .none
      match (← get).scopes[sid]!.names.get? s!"{nm}[{k}]" with
      | some x => return .ent x
      | none => return .none
    | _ => return .none
  | _ => return .none
termination_by (fuel, 0)

/-- The value of an index into the array elements `es`; `$` is the last
element of a queue (7.10.1). -/
def indexIn (fuel : Nat) (es : Array Val) (i : Expr Ann) : SimM (Option Int) := do
  if i matches .dollar _ then return some ((es.size : Int) - 1)
  return valInt? (← (eval fuel) i) i.ann.final.signed
termination_by (fuel, 1)

/-- The value of an index of an associative array with dimension `d`,
converted to the index type (7.8). -/
def keyVal (fuel : Nat) (d : UDim) (i : Expr Ann) : SimM Val := do
  match d with
  | .assoc k => if k matches .void then (eval fuel) i else return convert (← (eval fuel) i) i.ann.final k
  | _ => (eval fuel) i
termination_by (fuel, 1)

/-- Evaluate an expression at its final type. -/
@[inline] def eval (fuel : Nat) (e : Expr Ann) : SimM Val :=
  match fuel with
  | 0 => outOfFuel
  | fuel + 1 => evalB fuel e
termination_by (fuel, 0)

/-- `eval` with the budget already taken: a separate function keeps the
check out of the large body (its stack frame stays small, which matters
for deep recursion). -/
def evalB (fuel : Nat) (e : Expr Ann) : SimM Val := do
  let a := e.ann
  match e with
  | .lit _ (.time t) =>
    let (u, p, pg) ← curTimeScale
    return toFinal (.real (timeLitValue t u p pg)) a.self a.final
  | .lit _ l => return evalLit l a
  | .ident _ s n =>
    match ← resolve s n with
    | some (.sig id) => return toFinal (← readSig id) a.self a.final
    | some (.const v _) => return toFinal v a.self a.final
    | some (.subr f sc) => return toFinal (← (callEnt fuel) f sc []) a.self a.final
    | some (.scope _) => simError s!"'{n}' is not a value"
    | none =>
      let items := match a.self with
        | .enum _ _ is => is
        | .packedArr (.enum _ _ is) _ => is
        | _ => []
      match items.lookup n with
      | some v =>
        if isEnumXZValue v then unsupported "enum names with x or z values (6.19)"
        return toFinal (.bv (BV.ofInt a.self.width v)) a.self a.final
      | none =>
        match ← (resolveHier fuel) e with
        | .ent (.sig id) => return toFinal (← readSig id) a.self a.final
        | _ => simError s!"cannot resolve identifier '{n}'"
  | .select _ b i =>
    if isScopeTy b.ann.self then
      return toFinal (← (hierValue fuel) e) a.self a.final
    let bv ← (eval fuel) b
    let r ← match b.ann.self with
      | .unpacked et d =>
        match d, bv with
        | .assoc _, .assoc kvs =>
          let k ← (keyVal fuel) d i
          pure ((kvs.find? (fun (k', _) => k' == k)).map (·.2) |>.getD (defaultVal et))
        | _, .arr es =>
          match ← (indexIn fuel) es i with
          | some k =>
            let p := arrPos d k
            pure (if p ≥ 0 && p.toNat < es.size then es[p.toNat]! else defaultVal et)
          | none => pure (defaultVal et)
        | _, _ => pure (defaultVal et)
      | .string =>
        match bv, valInt? (← (eval fuel) i) i.ann.final.signed with
        | .str s, some k =>
          let cs := s.toList
          pure (.bv (BV.ofNat 8 (if k ≥ 0 && k.toNat < cs.length then (cs[k.toNat]!).toNat else 0)))
        | _, _ => pure (.bv (BV.zero 8))
      | bt =>
        let x := bv.toBV bt.width
        let w := a.self.width
        match valInt? (← (eval fuel) i) i.ann.final.signed with
        | some k =>
          match selLayout bt k with
          | some (off, ew) => pure (.bv ((x.extract off ew).selIn a.self))
          | none => pure (.bv ((BV.allX w).selIn a.self))
        | none => pure (.bv ((BV.allX w).selIn a.self))
    return toFinal r a.self a.final
  | .range _ b m l =>
    let bv ← (eval fuel) b
    if let (.unpacked _ .queue, .arr es) := (b.ann.self, bv) then
      -- a queue slice (7.10.1): an empty queue unless `lo ≤ hi`; the bounds
      -- are clipped to the queue
      let (some lo, some hi) := (← (indexIn fuel) es m, ← (indexIn fuel) es l) | return .arr #[]
      let lo := max lo 0
      let hi := min hi ((es.size : Int) - 1)
      if lo > hi then return .arr #[]
      return .arr (es.extract lo.toNat (hi.toNat + 1))
    let some mi := valInt? (← (eval fuel) m) m.ann.final.signed | return toFinal (.bv ((BV.allX a.self.width).selIn a.self)) a.self a.final
    let some li := valInt? (← (eval fuel) l) l.ann.final.signed | return toFinal (.bv ((BV.allX a.self.width).selIn a.self)) a.self a.final
    match b.ann.self, bv with
    | .unpacked _ d, .arr es =>
      let p1 := arrPos d mi
      let p2 := arrPos d li
      let lo := min p1 p2
      let n := (p1 - p2).natAbs + 1
      return .arr ((List.range n).toArray.map fun (k : Nat) =>
        let p := lo + k
        if p ≥ 0 && p.toNat < es.size then es[p.toNat]! else .null)
    | bt, _ =>
      let (off, w) := rangeLayout bt mi li
      return toFinal (.bv (((bv.toBV bt.width).extract off w).selIn a.self)) a.self a.final
  | .indexed _ b st up wd =>
    let bv ← (eval fuel) b
    let some w := valInt? (← (eval fuel) wd) wd.ann.final.signed | simError "indexed part-select width"
    let bt := b.ann.self
    match valInt? (← (eval fuel) st) st.ann.final.signed with
    | none => return toFinal (.bv ((BV.allX a.self.width).selIn a.self)) a.self a.final
    | some s =>
      let (m, l) := if up then (s + w - 1, s) else (s, s - w + 1)
      match bt, bv with
      | .unpacked _ d, .arr es =>
        let p1 := arrPos d m
        let p2 := arrPos d l
        let lo := min p1 p2
        return .arr ((List.range w.toNat).toArray.map fun (k : Nat) =>
          let p := lo + k
          if p ≥ 0 && p.toNat < es.size then es[p.toNat]! else .null)
      | _, _ =>
        let (r, _) := leadDim bt
        -- the bounds in the order of the declared range
        let (m, l) := if r.msb ≥ r.lsb then (m, l) else (l, m)
        let (off, ww) := rangeLayout bt m l
        return toFinal (.bv (((bv.toBV bt.width).extract off ww).selIn a.self)) a.self a.final
  | .member _ b f =>
    if isScopeTy b.ann.self then
      return toFinal (← (hierValue fuel) e) a.self a.final
    let bv ← (eval fuel) b
    match b.ann.self with
    | .cls k =>
      match ← classFieldSig k bv f with
      | some id => return toFinal (← readSig id) a.self a.final
      | none =>
        match ((← get).scopes[(← classR (← coverClass k bv)).scope]!).names.get? f with
        | some (.const v _) => return toFinal v a.self a.final
        | some (.subr ..) =>
          -- a method called without parentheses (13.5.5)
          return toFinal (← (callClassMethod fuel b k f [])) a.self a.final
        | _ =>
          -- a constant of an enum type declared in the class (8.5)
          let items := match a.self with
            | .enum _ _ is => is
            | _ => []
          match items.lookup f with
          | some v => return toFinal (.bv (BV.ofInt a.self.width v)) a.self a.final
          | none => simError s!"no member '{f}' in class '{k}'"
    | t@(.struct _ _ true _ _) =>
      match memberLayout t f with
      | some (off, w, _) => return toFinal (.bv ((bv.toBV t.width).extract off w)) a.self a.final
      | none => simError s!"no member '{f}'"
    | t@(.struct _ _ false _ _) =>
      match memberIndex t f, bv with
      | some (i, _), .strct fs => return toFinal fs[i]! a.self a.final
      | _, _ => simError s!"no member '{f}'"
    | t => simError s!"member '{f}' of type '{t}'"
  | .unary _ op x =>
    let f := a.final
    if op.isArith then
      let v ← (eval fuel) x
      if f.isReal then
        let r := v.toReal x.ann.final.signed
        return .real (if op == .minus then -r else r)
      let bv := (v.toBV f.width).resize f.width f.signed
      let r := match op with
        | .minus => bv.neg
        | .bnot => bv.bnot
        -- unary plus is an arithmetic operator: x if any bit is x or z (11.4.3)
        | _ => if bv.b != 0 then BV.allX bv.w else bv
      return .bv r
    else
      let v ← (eval fuel) x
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
  | .binary _ op l r => (evalBinary fuel) op l r a
  | .cond _ c t f =>
    if c.hasMatch then
      -- the pattern identifiers of the predicate are visible in `t` (12.6.3)
      pushLocals
      -- but not in `f`
      let ok ← (matchPred fuel .case none c)
      let tv ← if ok == .f then pure none else some <$> (eval fuel) t
      popLocalsM true
      let tv := tv.map (condBranch · t.ann.final a.final)
      if let (.t, some tv) := (ok, tv) then return tv
      let fv := condBranch (← (eval fuel) f) f.ann.final a.final
      -- an unknown predicate combines the branches (11.4.11)
      return match tv with
        | some tv => condMerge a.final tv fv
        | none => fv
    match truthOf (← (eval fuel) c) with
    | .t => return condBranch (← (eval fuel) t) t.ann.final a.final
    | .f => return condBranch (← (eval fuel) f) f.ann.final a.final
    | .x =>
      return condMerge a.final (condBranch (← (eval fuel) t) t.ann.final a.final)
        (condBranch (← (eval fuel) f) f.ann.final a.final)
  | .inside _ x set =>
    let v ← (eval fuel) x
    let mut res : B3 := .f
    for it in set do
      let r ← match it with
        | .rangeItem _ lo hi =>
          match v with
          | .bv xv =>
            let lv ← if lo matches .dollar _ then pure none else some <$> (eval fuel) lo
            let hv ← if hi matches .dollar _ then pure none else some <$> (eval fuel) hi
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
            let lv ← (eval fuel) lo
            let hv ← (eval fuel) hi
            let rv := v.toReal false
            pure (.ofBool (lv.toReal false ≤ rv && rv ≤ hv.toReal false))
        | it =>
          match v, ← (eval fuel) it with
          | .bv xv, .bv iv => pure (BV.wildEq xv (iv.resize xv.w false))
          | v, iv => pure (.ofBool (v == iv))
      res := res.or r
    return toFinal (.bv (BV.ofB3 res)) a.self a.final
  | .concat _ es =>
    let vs ← es.mapM (eval fuel)
    if a.self matches .string then
      return toFinal (.str (String.join (vs.map fun v => match v with
        | .str s => s
        | v => (v.toBV 8).toStr))) a.self a.final
    let r := vs.foldl (fun acc v => acc.concat (v.toBV 0)) (BV.zero 0)
    return toFinal (.bv r) a.self a.final
  | .repl _ n es =>
    let some k := valInt? (← (eval fuel) n) n.ann.final.signed | simError "replication count is x"
    let vs ← es.mapM (eval fuel)
    if a.self matches .string then
      let s := String.join ((vs.zip es).map fun (v, x) => match v with
        | .str s => s
        | v => (v.toBV (max 8 x.ann.final.width)).toStr)
      return toFinal (.str (String.join (List.replicate k.toNat s))) a.self a.final
    let one := vs.foldl (fun acc v => acc.concat (v.toBV 0)) (BV.zero 0)
    let r := (List.range k.toNat).foldl (fun acc _ => acc.concat one) (BV.zero 0)
    return toFinal (.bv r) a.self a.final
  | .call _ s n args =>
    match ← resolveSubr s n with
    | some (.subr f sc) => return toFinal (← (callEnt fuel) f sc args) a.self a.final
    | _ =>
      if n == "randomize" then unsupported "scope randomization std::randomize (18.12)"
      simError s!"unknown function '{n}'"
  | .sysCall _ n args => return toFinal (← (sysFun fuel) n args a) a.self a.final
  | .castSimple _ _ x | .castPrimary _ _ x =>
    let v ← (eval fuel) x
    return toFinal (convert v x.ann.final a.self) a.self a.final
  | .castSign _ _ x =>
    let v ← (eval fuel) x
    return toFinal (.bv ((v.toBV a.self.width).resize a.self.width x.ann.final.signed)) a.self a.final
  | .castConst _ x => return toFinal (← (eval fuel) x) x.ann.final a.final
  | .pattern _ items => return toFinal (← (evalPattern fuel) a.self items) a.self a.final
  | .incDec _ op x =>
    let r ← (lref fuel) x
    let old ← readRef r
    let t := r.ty
    let new := if t.isReal then
        let f := old.toReal false
        Val.real (if op == .preInc || op == .postInc then f + 1 else f - 1)
      else
        let bv := old.toBV t.width
        let one := BV.ofNat t.width 1
        Val.bv (if op == .preInc || op == .postInc then bv.add one else bv.sub one)
    (writeRef fuel) r new
    let res := if op == .preInc || op == .preDec then new else old
    return toFinal res x.ann.self a.final
  | .assign _ op l r =>
    let v ← (opAssign fuel) l op r
    return toFinal v l.ann.self a.final
  | .methodCall _ o n args =>
    if isScopeTy o.ann.self then
      match ← (resolveHier fuel) o with
      | .ent (.scope sid) =>
        match (← get).scopes[sid]!.names.get? n with
        | some (.subr f sc) => return toFinal (← (callFunction fuel) f sc args) a.self a.final
        | _ => simError s!"no function '{n}' in '{(← get).scopes[sid]!.name}'"
      | _ => simError s!"cannot resolve the prefix of the call of '{n}'"
    if let .cls k := o.ann.self then
      return toFinal (← (callClassMethod fuel o k n args)) a.self a.final
    return toFinal (← (builtinMethod fuel) o n args a.self) a.self a.final
  | .withCall _ _ _ "{}" _ => unsupported "randomize with inline constraints (18.7)"
  | .matchPat .. | .guarded .. =>
    return .bv (BV.ofB3 (← (matchPred fuel .case none e)))
  | .patVar .. | .patWild _ => simError "pattern used as a value"
  | .newCopy _ x =>
    -- shallow copy (8.12): a new object of the class of the handle, with
    -- the values of the properties of the object (not run through a
    -- constructor)
    let .cls k := a.self | simError "shallow copy of a non-object"
    let (_, src) ← objOf (← (eval fuel) x)
    let oid ← allocObject k
    let dst := (← get).objs[oid]!
    for (d, sg) in dst.fields.zip src.fields do
      modify fun st => { st with vals := st.vals.set! d st.vals[sg]! }
    return .obj oid
  | .withCall _ o n it w =>
    let .unpacked et d := o.ann.self | simError s!"method '{n}' with a 'with' clause on a non-array"
    let elems := arrElems d (← (eval fuel) o)
    -- the iterator and its index are local variables of the clause (7.12)
    pushLocals
    let vid ← allocSig it et false (defaultVal et)
    addLocal it vid
    let iid ← allocSig (it ++ ".index") d.indexTy false (defaultVal d.indexTy)
    addLocal (it ++ ".index") iid
    let mut ws := #[]
    for (k, x) in elems do
      (writeSig fuel) vid x
      (writeSig fuel) iid k
      ws := ws.push (← (eval fuel) w)
    popLocalsM true
    return toFinal (← (arrayOp fuel) n o d et elems ws w.ann.final a.self) a.self a.final
  | .newArray _ n init =>
    let some k := valInt? (← (eval fuel) n) n.ann.final.signed | simError "new[] size is x"
    let et := match a.self with
      | .unpacked et _ => et
      | _ => Ty.void
    let base ← match init with
      | [x] => do
        match ← (eval fuel) x with
        | .arr es => pure es
        | _ => pure #[]
      | _ => pure #[]
    return .arr ((List.range k.toNat).toArray.map fun i => base[i]?.getD (defaultVal et))
  | .newObj _ _ args =>
    -- construction (8.7): allocate, then run the constructor
    let .cls k := a.self | simError "new of a non-class type"
    -- an instance of a covergroup (19.3)
    if let some ck ← coverKey? k then return ← covNew (covHooks fuel) ck args
    let oid ← allocObject k
    (runCtor fuel) k oid args
    return .obj oid
  | .dollar _ => simError "'$' outside of a range"
  | .typeArg .. => simError "type used as a value"
  | .empty _ => simError "omitted argument used as a value"
  | .rangeItem .. | .keyMember .. | .keyDefault .. | .keyIndex .. =>
    simError "pattern key or range outside of its context"
  | .uconcat _ items =>
    -- unpacked array concatenation (10.10): an item is an element, or an
    -- array whose elements are appended
    let et := match a.self with
      | .unpacked et _ => et
      | _ => Ty.void
    let mut es := #[]
    for x in items do
      let v ← (eval fuel) x
      match x.ann.self with
      | xt@(.unpacked xe xd) =>
        if Ty.equiv et xt then es := es.push (convert v x.ann.final et)
        else
          match v with
          | .arr vs => for y in vs do es := es.push (convert y xe et)
          | .assoc kvs =>
            for (_, y) in arrElems xd (.assoc kvs) do es := es.push (convert y xe et)
          | _ => pure ()
      | _ => es := es.push (convert v x.ann.final et)
    return .arr es
  | .stream _ l sl items =>
    let bits ← (streamPack fuel) l sl items
    let v := match a.self.intInfo? with
      | some i =>
        -- left-aligned in a wider target, filled with zeros on the right
        let x := if bits.w < i.width then bits.concat (BV.zero (i.width - bits.w))
          else streamTake bits 0 i.width
        Val.bv (if i.fs then x else x.to2)
      | none => (unpackBits a.self bits 0).1
    return toFinal v a.self a.final
  | .tagged .. => unsupported "tagged unions"
termination_by (fuel, 7)

/-- Value of a hierarchical reference (23.6). -/
def hierValue (fuel : Nat) (e : Expr Ann) : SimM Val := do
  match ← (resolveHier fuel) e with
  | .ent (.sig id) => readSig id
  | .ent (.const v _) => return v
  | _ => simError s!"cannot resolve hierarchical reference '{hierName e}'"
termination_by (fuel, 1)

def evalBinary (fuel : Nat) (op : BinOp) (l r : Expr Ann) (a : Ann) : SimM Val := do
  let f := a.final
  if op.isArith then
    let lv ← (eval fuel) l
    let rv ← (eval fuel) r
    if f.isReal then
      let x := lv.toReal l.ann.final.signed
      let y := rv.toReal r.ann.final.signed
      let z := match op with
        | .add => x + y | .sub => x - y | .mul => x * y | .div => x / y
        | _ => 0
      return .real z
    let w := f.width
    let x := (lv.toBV w).resize w f.signed
    let y := (rv.toBV w).resize w f.signed
    let z := match op with
      | .add => x.add y | .sub => x.sub y | .mul => x.mul y
      | .div => x.div y f.signed | .mod => x.mod y f.signed
      | .band => x.band y | .bor => x.bor y | .bxor => x.bxor y | .bxnor => x.bxnor y
      | _ => BV.allX w
    -- no 2-state coercion here, also if the operands are 2-state: division
    -- by zero yields x (11.3.4, 11.4.3); stores and casts coerce it
    return .bv z
  else if op.isCompare then
    let lv ← (eval fuel) l
    let rv ← (eval fuel) r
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
    let tl := truthOf (← (eval fuel) l)
    let res ← match op with
      | .land => if tl == .f then pure B3.f else pure (tl.and (truthOf (← (eval fuel) r)))
      | .lor => if tl == .t then pure B3.t else pure (tl.or (truthOf (← (eval fuel) r)))
      | .implies => if tl == .f then pure B3.t else pure (tl.not.or (truthOf (← (eval fuel) r)))
      | _ =>
        let tr := truthOf (← (eval fuel) r)
        pure (match tl, tr with
          | .x, _ | _, .x => B3.x
          | p, q => .ofBool (p == q))
    return toFinal (.bv (BV.ofB3 res)) a.self f
  else
    let lv ← (eval fuel) l
    let rv ← (eval fuel) r
    if op == .pow && f.isReal then
      return .real (Float.pow (lv.toReal l.ann.final.signed) (rv.toReal r.ann.final.signed))
    let w := f.width
    let x := (lv.toBV w).resize w f.signed
    let n := rv.toBV r.ann.final.width
    let z := match op with
      | .pow => x.pow n f.signed r.ann.final.signed
      | .shl | .ashl => x.shl n
      | .shr => x.shr n false
      | _ => x.shr n f.signed
    return .bv z
termination_by (fuel, 1)

/-- The slice size of a streaming concatenation (11.4.14.2): 1 if
absent, the width of a type, or a positive constant. -/
def sliceSize (fuel : Nat) (sl : Expr Ann) : SimM Nat := do
  match sl with
  | .empty _ => return 1
  | .typeArg a _ => return a.self.width
  | .ident a s n =>
    match ← resolve s n with
    | some (.const v _) => return (valInt? v false).getD 1 |>.toNat
    | some (.sig _) => return ((valInt? (← (eval fuel) sl) sl.ann.final.signed).getD 1).toNat
    | _ => return a.self.width
  | x =>
    let some k := valInt? (← (eval fuel) x) x.ann.final.signed | simError "the slice size is x"
    return k.toNat
termination_by (fuel, 1)

/-- The generic stream of a streaming concatenation (11.4.14.1), re-ordered
by its operator and slice size (11.4.14.2). -/
def streamPack (fuel : Nat) (l : Bool) (sl : Expr Ann) (items : List (Expr Ann)) : SimM BV := do
  let mut acc := BV.zero 0
  for x in items do
    let v ← (eval fuel) x
    match x.ann.self, v with
    | .cls _, .null => pure ()  -- a null handle is skipped (11.4.14.1)
    | t, v =>
      match packBits v t with
      | some b => acc := acc.concat b
      | none => unsupported s!"streaming of a value of type '{t}'"
  if !l then return acc
  return streamReorder (← (sliceSize fuel) sl) acc
termination_by (fuel, 2)

/-- Assignment patterns (10.9) for a target type. -/
def evalPattern (fuel : Nat) (t : Ty) (items : List (Expr Ann)) : SimM Val := do
  let itemVal (x : Expr Ann) (et : Ty) : SimM Val := do
    let v ← (eval fuel) x
    return convert v x.ann.final et
  match t with
  | .unpacked et (.range r) =>
    let mut es := Array.replicate r.width (defaultVal et)
    let mut i := 0
    for it in items do
      match it with
      | .keyDefault _ x =>
        let v ← itemVal x et
        es := Array.replicate r.width v
      | _ => pure ()
    -- type keys (10.9.1): after `default`, before index keys
    for it in items do
      if let some (kt, x) := typeKey? it then
        if decide (kt.self = et) then es := Array.replicate r.width (← itemVal x et)
    for it in items do
      match it with
      | .keyDefault .. | .keyIndex _ (.typeArg ..) _ | .keyIndex _ (.sysCall _ "$type" []) _ => pure ()
      | .keyIndex _ k x =>
        let some ki := valInt? (← (eval fuel) k) k.ann.final.signed | pure ()
        let p := arrPos (.range r) ki
        if p ≥ 0 && p.toNat < es.size then es := es.set! p.toNat (← itemVal x et)
      | .repl _ n xs =>
        let some k := valInt? (← (eval fuel) n) n.ann.final.signed | pure ()
        for _ in [0:k.toNat] do
          for x in xs do
            if i < es.size then es := es.set! i (← itemVal x et)
            i := i + 1
      | x =>
        if i < es.size then es := es.set! i (← itemVal x et)
        i := i + 1
    return .arr es
  | .unpacked et _ =>
    let mut es := #[]
    for it in items do
      match it with
      | .repl _ n xs =>
        let some k := valInt? (← (eval fuel) n) n.ann.final.signed | pure ()
        for _ in [0:k.toNat] do
          for x in xs do es := es.push (← itemVal x et)
      | x => es := es.push (← itemVal x et)
    return .arr es
  | .struct _ _ packed _ ms =>
    let l := ms.toList
    let mut vals : Array Val := l.toArray.map fun (_, mt) => defaultVal mt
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
      if let some (kt, x) := typeKey? it then
        let mut j := 0
        for (_, mt) in l do
          if decide (mt = kt.self) then
            vals := vals.set! j (← itemVal x mt)
            ord := ord.push j
          j := j + 1
    let mut i := 0
    for it in items do
      match it with
      | .keyDefault .. | .keyIndex _ (.typeArg ..) _ | .keyIndex _ (.sysCall _ "$type" []) _ => pure ()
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
    if packed then return packedStructVal t vals ord.toList
    return .strct vals
  | t =>
    -- a packed array or vector: items from the left
    let (r, ew) := leadDim t
    let n := r.width
    let et := Ty.bv ew false t.fs
    let mut es : Array BV := Array.replicate n (BV.zero ew)
    for it in items do
      if let .keyDefault _ x := it then
        es := Array.replicate n ((← itemVal x et).toBV ew)
    for it in items do
      if let some (kt, x) := typeKey? it then
        if decide (kt.self = et) then es := Array.replicate n ((← itemVal x et).toBV ew)
    let mut i := 0
    for it in items do
      match it with
      | .keyDefault .. | .keyIndex _ (.typeArg ..) _ | .keyIndex _ (.sysCall _ "$type" []) _ => pure ()
      | .keyIndex _ k x =>
        let some ki := valInt? (← (eval fuel) k) k.ann.final.signed | pure ()
        let p := if r.msb ≥ r.lsb then r.msb - ki else ki - r.msb
        if p ≥ 0 && p.toNat < n then es := es.set! p.toNat ((← itemVal x et).toBV ew)
      | x =>
        if i < n then es := es.set! i ((← itemVal x et).toBV ew)
        i := i + 1
    return .bv (es.foldl (fun acc v => acc.concat v) (BV.zero 0))
termination_by (fuel, 1)

/-- The type of an lvalue that names signal `id` of type `t` as an
identifier of type `self`: a port collapsed with a connected signal of
another integral type of the same width (23.3.3) is written with the type
of the port, so that its members and ranges are laid out by it. -/
def identTy (t self : Ty) : Ty :=
  if t != self && t.isIntegral && self.isIntegral && t.width == self.width then self else t

/-- Resolve an lvalue. -/
def lref (fuel : Nat) (e : Expr Ann) : SimM LRef := do
  let fuel + 1 := fuel | outOfFuel
  match e with
  | .ident a s n =>
    match ← resolve s n with
    | some (.sig id) =>
      let st ← get
      -- the formal of a `ref` argument: the actual (13.5.2)
      if let some r := st.refs.get? id then return r
      return { sig := id, path := [], ty := identTy st.sigs[id]!.ty a.self }
    | some _ => simError s!"cannot assign to '{n}'"
    | none =>
      match ← (resolveHier fuel) e with
      | .ent (.sig id) => return { sig := id, path := [], ty := identTy (← get).sigs[id]!.ty a.self }
      | _ =>
        -- an implicit net (6.10)
        let id ← allocSig n a.self true (defaultVal a.self true)
        let st ← get
        set { st with scopes := st.scopes.modify st.scope fun sc => { sc with names := sc.names.insert n (.sig id) } }
        return { sig := id, path := [], ty := a.self }
  | .member a b f =>
    if isScopeTy b.ann.self then
      match ← (resolveHier fuel) e with
      | .ent (.sig id) => return { sig := id, path := [], ty := identTy (← get).sigs[id]!.ty a.self }
      | _ => simError s!"cannot resolve hierarchical lvalue '.{f}'"
    if let .cls k := b.ann.self then
      match ← classFieldSig k (← (eval fuel) b) f with
      | some id => return { sig := id, path := [], ty := (← get).sigs[id]!.ty }
      | none => simError s!"cannot assign to '{f}' of class '{k}'"
    let r ← (lref fuel) b
    match r.ty with
    | t@(.struct _ _ true _ _) =>
      match memberLayout t f with
      | some (off, w, mt) => return addBits r off w mt
      | none => simError s!"no member '{f}'"
    | t@(.struct _ _ false _ _) =>
      match memberIndex t f with
      | some (i, mt) => return { r with path := r.path ++ [.field i], ty := mt }
      | none => simError s!"no member '{f}'"
    | _ => return { r with ty := a.self }
  | .select a b i =>
    if isScopeTy b.ann.self then
      match ← (resolveHier fuel) e with
      | .ent (.sig id) => return { sig := id, path := [], ty := (← get).sigs[id]!.ty }
      | _ => simError "cannot resolve hierarchical lvalue"
    let r ← (lref fuel) b
    match r.ty with
    | .unpacked et d =>
      match d with
      | .assoc _ => return { r with path := r.path ++ [.key (← (keyVal fuel) d i)], ty := et }
      | d =>
        let size := match readPath ((← get).vals[r.sig]!) r.path r.ty with
          | .arr es => es.size
          | _ => 0
        let k? ← if i matches .dollar _ then pure (some ((size : Int) - 1))
          else pure (valInt? (← (eval fuel) i) i.ann.final.signed)
        match k? with
        | some k => return { r with path := r.path ++ [.elem (arrPos d k)], ty := et }
        | none => return { r with void := true, ty := et }
    | .string =>
      match valInt? (← (eval fuel) i) i.ann.final.signed with
      | some k => return { r with path := r.path ++ [.char k], ty := .atom .byte true }
      | none => return { r with void := true, ty := .atom .byte true }
    | bt =>
      match valInt? (← (eval fuel) i) i.ann.final.signed with
      | some k =>
        match selLayout bt k with
        | some (off, w) => return addBits r off w a.self
        | none => return { r with void := true, ty := a.self }
      | none => return { r with void := true, ty := a.self }
  | .range a b m l =>
    let r ← (lref fuel) b
    let some mi := valInt? (← (eval fuel) m) m.ann.final.signed | return { r with void := true, ty := a.self }
    let some li := valInt? (← (eval fuel) l) l.ann.final.signed | return { r with void := true, ty := a.self }
    let (off, w) := rangeLayout r.ty mi li
    return addBits r off w a.self
  | .indexed a b st up wd =>
    let r ← (lref fuel) b
    let some w := valInt? (← (eval fuel) wd) wd.ann.final.signed | return { r with void := true, ty := a.self }
    match valInt? (← (eval fuel) st) st.ann.final.signed with
    | none => return { r with void := true, ty := a.self }
    | some s =>
      let (m, l) := if up then (s + w - 1, s) else (s, s - w + 1)
      let (rg, _) := leadDim r.ty
      let (m, l) := if rg.msb ≥ rg.lsb then (m, l) else (l, m)
      let (off, ww) := rangeLayout r.ty m l
      return addBits r off ww a.self
  | _ => simError "unsupported lvalue"
termination_by (fuel, 0)

def writeRef (fuel : Nat) (r : LRef) (v : Val) : SimM Unit := do
  if r.void then return
  if r.path.isEmpty then (writeSig fuel) r.sig v
  else
    let s ← get
    let whole := s.vals[r.sig]!
    if (!s.ns.forced.isEmpty || !s.ns.assigned.isEmpty) &&
        (s.ns.forced.contains r.sig || s.ns.assigned.contains r.sig) then
      (writeSig fuel) r.sig (updatePath whole r.path v)
      return
    if readPath whole r.path r.ty == v then return
    let pv := if s.prevVal.contains r.sig then s.prevVal else s.prevVal.insert r.sig whole
    -- take the value out of the store, so that the update is done in place
    set { s with vals := s.vals.set! r.sig .null, prevVal := pv }
    let new := updatePath whole r.path v
    modify fun s => { s with vals := s.vals.set! r.sig new }
    (notify fuel) r.sig
termination_by (fuel, 4)

/-- Assign value `v` of type `vty` to the lvalue `lhs` (10.4, 10.7). -/
def assignTo (fuel : Nat) (lhs : Expr Ann) (v : Val) (vty : Ty) : SimM Unit := do
  let fuel + 1 := fuel | outOfFuel
  match lhs with
  | .concat _ es =>
    let total := es.foldl (fun s x => s + x.ann.self.width) 0
    let bv := (v.toBV total).resize total vty.signed
    let mut off := total
    for x in es do
      let w := x.ann.self.width
      off := off - w
      let part := bv.extract off w
      (assignTo fuel) x (.bv part) (Ty.bv w false true)
  | .pattern _ es =>
    match v with
    | .arr vs | .strct vs =>
      for (x, i) in es.zipIdx do
        if h : i < vs.size then (assignTo fuel) x vs[i] x.ann.self
    | _ => simError "unsupported assignment pattern as an lvalue"
  | .stream _ l sl es =>
    -- unpack (11.4.14.3): the bits needed are taken from the left of the
    -- source, re-ordered, and distributed over the items; a dynamically
    -- sized item takes the bits not needed by the fixed-size items after it
    let some src := packBits v vty | unsupported s!"streaming of a value of type '{vty}'"
    let widths := es.map fun x => x.ann.self.streamBits?
    let need := if widths.all Option.isSome then widths.foldl (fun s w => s + w.getD 0) 0 else src.w
    if src.w < need then
      simError s!"streaming unpack: the source has {src.w} bits, {need} are needed (11.4.14.3)"
    let taken := streamTake src 0 need
    let k ← (sliceSize fuel) sl
    let bits := if l then streamReorder k taken else taken
    let mut pos := 0
    for (x, i) in es.zipIdx do
      match x with
      | .range _ b .. | .indexed _ b .. | .select _ b _ =>
        if b.ann.self matches .unpacked .. then
          if !(x.ann.self.streamBits?).isSome then
            unsupported "'with' in the target of a streaming concatenation"
      | _ => pure ()
      match x.ann.self.streamBits? with
      | some w =>
        let part := streamTake bits pos w
        if x matches .stream .. then (assignTo fuel) x (.bv part) (Ty.bv w false true)
        else (assignTo fuel) x (unpackBits x.ann.self part 0).1 x.ann.self
        pos := pos + w
      | none =>
        let later := (widths.drop (i + 1)).foldl (fun s w => s + w.getD 0) 0
        let avail := bits.w - min (pos + later) bits.w
        let part := streamTake bits pos avail
        (assignTo fuel) x (unpackBits x.ann.self part 0).1 x.ann.self
        pos := pos + avail
  | _ =>
    let r ← (lref fuel) lhs
    (writeRef fuel) r (convert v vty r.ty)
termination_by (fuel, 0)

/-- `l op= r` (11.4.1); returns the new value of `l`. -/
def opAssign (fuel : Nat) (l : Expr Ann) (op : AssignOp) (r : Expr Ann) : SimM Val := do
  let rv ← (eval fuel) r
  match op.toBinOp? with
  | none =>
    (assignTo fuel) l rv r.ann.final
    readRef (← (lref fuel) l)
  | some b =>
    let ref ← (lref fuel) l
    let lv ← readRef ref
    let lt := ref.ty
    let new : Val ←
      if b.isShiftPow then
        let x := lv.toBV lt.width
        let n := rv.toBV r.ann.final.width
        pure (Val.bv (match b with
          | .shl | .ashl => x.shl n
          | .shr => x.shr n false
          | .ashr => x.shr n lt.signed
          | _ => x.pow n lt.signed r.ann.final.signed))
      else
        let ft := r.ann.final
        if ft.isReal || lt.isReal then
          let x := lv.toReal lt.signed
          let y := rv.toReal ft.signed
          pure (Val.real (match b with
            | .add => x + y | .sub => x - y | .mul => x * y | .div => x / y | _ => 0))
        else
          let w := max lt.width ft.width
          let sg := ft.signed
          let x := (lv.toBV lt.width).resize w lt.signed
          let y := (rv.toBV ft.width).resize w sg
          pure (Val.bv (match b with
            | .add => x.add y | .sub => x.sub y | .mul => x.mul y
            | .div => x.div y sg | .mod => x.mod y sg
            | .band => x.band y | .bor => x.bor y | .bxor => x.bxor y | _ => x.bxnor y))
    let new := convert new (if new matches .real _ then .real .real else .bv (match new with
      | .bv x => x.w | _ => 0) lt.signed true) lt
    (writeRef fuel) ref new
    return new
termination_by (fuel, 5)

/-- Write a signal and wake up what depends on it.  A signal with an
active `force` keeps its forced bits, and a variable with an active
procedural `assign` keeps its value (10.6). -/
def writeSig (fuel : Nat) (id : Nat) (v : Val) : SimM Unit := do
  let s ← get
  if !s.refs.isEmpty then
    if let some r := s.refs.get? id then
      -- the formal of a `ref` argument: write the actual (13.5.2)
      match fuel with
      | 0 => outOfFuel
      | fuel + 1 => (writeRef fuel) r v
      return
  if !s.ns.forced.isEmpty || !s.ns.assigned.isEmpty then
    match s.ns.forced.get? id with
    | some (_, none) => return
    | some (_, some m) =>
      match v, s.vals[id]! with
      | .bv x, .bv c =>
        let keep := mask x.w ^^^ m
        (writeSigRaw fuel) id (.bv ⟨x.w, (x.a &&& keep) ||| (c.a &&& m), (x.b &&& keep) ||| (c.b &&& m)⟩)
      | _, _ => pure ()
      return
    | none => if s.ns.assigned.contains id then return
  (writeSigRaw fuel) id v
termination_by (fuel, 3)

/-- Write a signal (also a forced one) and wake up what depends on it. -/
def writeSigRaw (fuel : Nat) (id : Nat) (v : Val) : SimM Unit := do
  let s ← get
  let old := s.vals[id]!
  if old == v then return
  let pv := if s.prevVal.contains id then s.prevVal else s.prevVal.insert id old
  set { s with vals := s.vals.set! id v, prevVal := pv }
  (notify fuel) id
termination_by (fuel, 2)

/-- React to the change of signal `id` (4.3, 9.4.2). -/
def notify (fuel : Nat) (id : Nat) : SimM Unit := do
  let ws := (← get).watchers[id]!
  if ws.isEmpty then return
  modify fun s => { s with watchers := s.watchers.set! id [] }
  let mut keep : List Watch := []
  -- in the order of registration
  for w in ws.reverse do
    match w with
    | .proc pid tok =>
      let p := (← get).procs[pid]!
      if p.token != tok || p.status != .waiting then continue
      if p.waitEvs.isEmpty then
        wake pid true
      else
        let mut fired := false
        let mut evs := p.waitEvs
        for k in [0:evs.size] do
          let (ev, oldv) := evs[k]!
          let nv ← withCtx p.scope p.locals ((eval fuel) ev.e)
          if edgeFired ev.edge oldv nv then
            let ok ← match ev.iff with
              | some c => do pure (isTrue (← withCtx p.scope p.locals ((eval fuel) c)))
              | none => pure true
            if ok then fired := true
          evs := evs.set! k (ev, nv)
        if fired then wake pid true
        else
          modify fun s => { s with procs := s.procs.modify pid fun p => { p with waitEvs := evs } }
          keep := w :: keep
    | .udpIn aid uid idx =>
      keep := w :: keep
      udpInput aid uid idx
    | .assign aid =>
      keep := w :: keep
      let ca := (← get).assigns[aid]!
      if !ca.pending then
        modify fun s => { s with assigns := s.assigns.modify aid fun c => { c with pending := true } }
        pushActive (.assign aid)
    | .aclock aid =>
      keep := w :: keep
      let ca := (← get).asserts[aid]!
      let mut fired := false
      let mut olds := ca.clockOld
      for k in [0:ca.clock.size] do
        let ev := ca.clock[k]!
        let nv ← withCtx ca.scope [] ((eval fuel) ev.e)
        if k ≥ olds.size then olds := olds.push nv
        if edgeFired ev.edge olds[k]! nv then
          let ok ← match ev.iff with
            | some c => do pure (isTrue (← withCtx ca.scope [] ((eval fuel) c)))
            | none => pure true
          if ok then fired := true
        olds := olds.set! k nv
      modify fun s => { s with asserts := s.asserts.modify aid fun c => { c with clockOld := olds } }
      if fired && !ca.tickQueued then
        modify fun s => { s with asserts := s.asserts.modify aid fun c => { c with tickQueued := true } }
        pushActive (.atick aid)
    | .adisable aid =>
      keep := w :: keep
      let ca := (← get).asserts[aid]!
      if let some d := ca.disableIff then
        if isTrue (← withCtx ca.scope [] ((eval fuel) d)) then
          modify fun s => { s with asserts := s.asserts.modify aid fun c => { c with pending := #[] } }
    | .coverOpt oid =>
      -- `option` of a covergroup instance was written (19.7)
      keep := w :: keep
      Cov.optionChanged (covHooks fuel) oid
    | .coverEv oid =>
      -- the clocking event of a covergroup instance (19.3)
      keep := w :: keep
      Cov.eventChanged (covHooks fuel) oid
  modify fun s => { s with watchers := s.watchers.modify id fun l => l ++ keep }
termination_by (fuel, 1)

/-- Signals read by an expression (for sensitivity, 9.2.2.2.1, 9.4.2). -/
def exprSigs (fuel : Nat) (e : Expr Ann) : SimM (List Nat) := do
  let fuel + 1 := fuel | outOfFuel
  match e with
  | .ident _ s n =>
    match ← resolve s n with
    | some (.sig id) => return [← baseSig id]
    | _ => return []
  | .member _ b _ | .select _ b _ =>
    if isScopeTy b.ann.self then
      match ← (try (resolveHier fuel) e catch _ => pure HRes.none) with
      | .ent (.sig id) => return [id]
      | _ => return []
    else
      match e with
      | .select _ b i => return (← (exprSigs fuel) b) ++ (← (exprSigs fuel) i)
      | .member _ b f =>
        -- a property of an object: the handle and the property
        match b.ann.self with
        | .cls k =>
          let hs ← (exprSigs fuel) b
          let fs ← try
              match ← classFieldSig k (← (eval fuel) b) f with
              | some id => pure [id]
              | none => pure []
            catch _ => pure []
          return hs ++ fs
        | _ => (exprSigs fuel) b
      | _ => (exprSigs fuel) b
  | .range _ b m l => return (← (exprSigs fuel) b) ++ (← (exprSigs fuel) m) ++ (← (exprSigs fuel) l)
  | .indexed _ b s _ w => return (← (exprSigs fuel) b) ++ (← (exprSigs fuel) s) ++ (← (exprSigs fuel) w)
  | .unary _ _ x | .castSimple _ _ x | .castPrimary _ _ x | .castSign _ _ x
  | .castConst _ x | .newCopy _ x | .incDec _ _ x | .keyMember _ _ x | .keyDefault _ x => (exprSigs fuel) x
  | .binary _ _ l r | .assign _ _ l r | .rangeItem _ l r | .keyIndex _ l r =>
    return (← (exprSigs fuel) l) ++ (← (exprSigs fuel) r)
  | .cond _ c t f => return (← (exprSigs fuel) c) ++ (← (exprSigs fuel) t) ++ (← (exprSigs fuel) f)
  | .inside _ x s => return (← (exprSigs fuel) x) ++ (← flatMapM (exprSigs fuel) s)
  | .call _ s n es =>
    let as ← flatMapM (exprSigs fuel) es
    -- `always_comb` is also sensitive to the signals that the functions
    -- it calls read, other than their own variables (9.2.2.2.1)
    let some seen := (← get).combFuns | return as
    if seen.contains n then return as
    modify fun st => { st with combFuns := some (n :: seen) }
    match ← resolveSubr s n with
    | some (.subr f sc) =>
      if f.isTask then return as
      let rws ← withCtx sc [] (f.body.mapM (stmtReads fuel))
      let ws := (rws.map (·.2)).flatten
      return as ++ ((rws.map (·.1)).flatten.filter (!ws.contains ·))
    | _ => return as
  | .concat _ es | .pattern _ es | .sysCall _ _ es | .newObj _ _ es =>
    flatMapM (exprSigs fuel) es
  | .repl _ n es => return (← (exprSigs fuel) n) ++ (← flatMapM (exprSigs fuel) es)
  | .methodCall _ o _ es =>
    let os ← if isScopeTy o.ann.self then pure [] else (exprSigs fuel) o
    return os ++ (← flatMapM (exprSigs fuel) es)
  | .newArray _ n es => return (← (exprSigs fuel) n) ++ (← flatMapM (exprSigs fuel) es)
  | .uconcat _ es => flatMapM (exprSigs fuel) es
  | .stream _ _ sl es => return (← (exprSigs fuel) sl) ++ (← flatMapM (exprSigs fuel) es)
  | .tagged _ _ x => (exprSigs fuel) x
  | .withCall _ o _ _ w => return (← (exprSigs fuel) o) ++ (← (exprSigs fuel) w)
  | .patVar .. | .patWild _ => return []
  | .matchPat _ x p => return (← (exprSigs fuel) x) ++ (← (exprSigs fuel) p)
  | .guarded _ l r => return (← (exprSigs fuel) l) ++ (← (exprSigs fuel) r)
  | .lit .. | .dollar _ | .typeArg .. | .empty _ => return []
termination_by (fuel, 0)

/-- Bind the actual arguments of a call to the formals (13.5): new
variables for an automatic subroutine, the static storage (`statics`, see
`staticScope?`) of a static one.  Returns the frame and the output
arguments. -/
def bindArgs (fuel : Nat) (f : Subroutine Ann) (args : List (Expr Ann)) (statics : Option Nat) :
    SimM (Std.HashMap String Nat × List (Expr Ann × Nat × Ty)) := do
  let mut frame : Std.HashMap String Nat := {}
  let mut outs := []
  let mut i := 0
  -- static formals: all arguments are evaluated before any is written,
  -- since they may refer to the formals (recursion)
  let mut writes : Array (Nat × Val) := #[]
  let scopes := (← get).scopes
  let stScope : Std.HashMap String Ent := match statics with
    | some c => scopes[c]!.names
    | none => {}
  for p in f.ports do
    let ty := p.d.ann.self
    -- an omitted argument (`.empty`) takes the default (13.5.3)
    let arg? : Option (Expr Ann) := match args[i]? with
      | some (Expr.empty _) => none
      | a => a
    -- `ref` and `const ref` (13.5.2): the formal is an alias of the actual
    -- (a variable, a member of an unpacked structure, an element of an
    -- unpacked array), whose selects are evaluated now
    if p.dir == .ref then
      if let some x := arg? then
        let r? ← try some <$> (lref fuel) x catch _ => pure none
        if let some r := r? then
          if !r.void then
            let id ← allocSig p.d.name ty false (← readRef r)
            modify fun s => { s with refs := s.refs.insert id r }
            frame := frame.insert p.d.name id
            i := i + 1
            continue
    let v ← match arg?, p.dir with
      | some _, .output => pure (defaultVal ty)
      | some x, _ => do pure (convert (← (eval fuel) x) x.ann.final ty)
      | none, _ =>
        match p.d.init with
        | some x => do pure (convert (← (eval fuel) x) x.ann.final ty)
        | none => pure (defaultVal ty)
    let id ← match stScope.get? p.d.name with
      | some (.sig id) =>
        -- a static output formal keeps its value until it is written
        if p.dir != .output then writes := writes.push (id, v)
        pure id
      | _ => allocSig p.d.name ty false v
    frame := frame.insert p.d.name id
    if let some x := arg? then
      if p.dir != .input then outs := outs ++ [(x, id, ty)]
    i := i + 1
  for (id, v) in writes do (writeSig fuel) id v
  return (frame, outs)
termination_by (fuel, 4)

/-- Declare the local variables of a block or subroutine in the
innermost local scope (6.21). -/
def declLocals (fuel : Nat) (ds : List (Decl Ann)) : SimM Unit := do
  for d in ds do
    match d with
    | .var _ lt _ items =>
      for x in items do
        -- a static variable: its storage, not a new variable (6.21)
        if lt == some .static then
          if let some id := staticId? x.init then
            addLocal x.name id
            continue
        let ty := x.ann.self
        let id ← allocSig x.name ty false (defaultVal ty)
        addLocal x.name id
        if let some init := x.init then
          let v ← (eval fuel) init
          (writeSig fuel) id (convert v init.ann.final ty)
    | .param _ _ items =>
      for x in items do
        let ty := x.ann.self
        let v ← match x.init with
          | some init => do pure (convert (← (eval fuel) init) init.ann.final ty)
          | none => pure (defaultVal ty)
        let id ← allocSig x.name ty false v
        addLocal x.name id
    | _ => pure ()
termination_by (fuel, 4)

/-- Call a function (13.4); functions run to completion. -/
def callFunction (fuel : Nat) (f : Subroutine Ann) (defScope : Nat) (args : List (Expr Ann)) : SimM Val := do
  let fuel + 1 := fuel | outOfFuel
  (callFunctionO fuel) f defScope args none
termination_by (fuel, 0)

/-- `callFunction`; `obj` is the frame with the properties of the object of
a method (8.11). -/
def callFunctionO (fuel : Nat) (f : Subroutine Ann) (defScope : Nat) (args : List (Expr Ann))
    (obj : Option (Std.HashMap String Nat)) : SimM Val := do
  let fuel + 1 := fuel | outOfFuel
  if f.name.startsWith "DPI:" then
    unsupported s!"call of the DPI imported function '{(f.name.drop 4).toString}' (35.5)"
  if (← get).funDepth ≥ maxCallDepth then
    simError s!"function calls nested too deeply (more than {maxCallDepth} nested calls, at '{f.name}')"
  let statics ← staticScope? defScope f.name
  let (frame, outs) ← (bindArgs fuel) f args statics
  let s ← get
  let saved := (s.stack, s.scope, s.locals, s.retVal, s.suspended)
  set { s with stack := [], scope := defScope, locals := frame :: obj.toList, retVal := none,
               suspended := false, funDepth := s.funDepth + 1 }
  try
    (declLocals fuel) f.decls
    let retTy := f.ann.self
    let retId ← if f.isTask || retTy matches .void then pure none
      else do
        -- the result variable of a static function is static (13.4.1)
        let stRet ← match statics with
          | some c => pure (((← get).scopes[c]!).names.get? f.name)
          | none => pure none
        let id ← match stRet with
          | some (.sig id) => pure id
          | _ => allocSig f.name retTy false (defaultVal retTy)
        addLocal f.name id
        pure (some id)
    -- the block events of the function (19.3): `begin` with the
    -- arguments bound, `end` after its last statement or a `return`
    let watched := (← get).cov.blockEvents
    let self ← if watched then frameObj obj else pure none
    if watched then blockTrigger (covHooks fuel) defScope f.name self true
    modify fun s => { s with stack := f.body.map K.stmt ++ [K.funRet] }
    (runUntilFunRet fuel)
    if watched && !(← get).finished then blockTrigger (covHooks fuel) defScope f.name self false
    let st ← get
    let res ← match st.retVal, retId with
      | some (v, t), _ => pure (convert v t retTy)
      | none, some id => readSig id
      | none, none => pure Val.null
    let outVals ← outs.mapM fun (x, id, t) => do pure (x, ← readSig id, t)
    let owned := (st.locals.headD {}).toList.map (·.2)
    modify fun s => { s with stack := saved.1, scope := saved.2.1, locals := saved.2.2.1,
                             retVal := saved.2.2.2.1, suspended := saved.2.2.2.2,
                             funDepth := s.funDepth - 1 }
    for (x, v, t) in outVals do (assignTo fuel) x v t
    for id in owned do freeSig id
    return res
  catch e =>
    modify fun s => { s with stack := saved.1, scope := saved.2.1, locals := saved.2.2.1,
                             retVal := saved.2.2.2.1, suspended := saved.2.2.2.2,
                             funDepth := s.funDepth - 1 }
    throw e
termination_by (fuel, 0)

def runUntilFunRet (fuel : Nat) : SimM Unit := do
  let mut steps := 0
  -- the last round, if reached, fails with "function does not terminate"
  for _ in [0:maxFunSteps + 1] do
    let s ← get
    if s.finished then break
    match s.stack with
    | [] => break
    | .funRet :: rest =>
      set { s with stack := rest }
      break
    | k :: rest =>
      set { s with stack := rest }
      (execK fuel) k
      if (← get).suspended then simError "timing control in a function (13.4)"
      steps := steps + 1
      if steps > maxFunSteps then simError "function does not terminate"
termination_by (fuel, 10)

/-- Call a task (13.3): its body runs on the stack of the calling
process. -/
def callTask (fuel : Nat) (f : Subroutine Ann) (defScope : Nat) (args : List (Expr Ann)) : SimM Unit := do
  let fuel + 1 := fuel | outOfFuel
  (callTaskO fuel) f defScope args none
termination_by (fuel, 5)

/-- `callTask`; `obj` is the frame with the properties of the object of a
method (8.11). -/
def callTaskO (fuel : Nat) (f : Subroutine Ann) (defScope : Nat) (args : List (Expr Ann))
    (obj : Option (Std.HashMap String Nat)) : SimM Unit := do
  if f.name.startsWith "DPI:" then
    unsupported s!"call of the DPI imported task '{(f.name.drop 4).toString}' (35.5)"
  if (← get).funDepth > 0 then simError s!"task '{f.name}' called from a function (13.4)"
  let (frame, outs) ← (bindArgs fuel) f args (← staticScope? defScope f.name)
  let s ← get
  let (callerScope, callerLocals) := (s.scope, s.locals)
  set { s with scope := defScope, locals := frame :: obj.toList }
  (declLocals fuel) f.decls
  let fr := (← get).locals.headD {}
  -- the block events of the task (19.3): `begin` with the arguments
  -- bound; `end` after its last statement or a `return`, not when it is
  -- disabled
  let cend ← if (← get).cov.blockEvents then do
      let self ← frameObj obj
      blockTrigger (covHooks fuel) defScope f.name self true
      pure [K.coverEnd defScope f.name self]
    else pure []
  modify fun s => { s with
    -- `disable` of the task (9.6.2) ends it like a block of its name
    stack := f.body.map K.stmt ++ cend ++ [K.blockEnd f.name, K.taskRet outs callerScope callerLocals fr] ++ s.stack }
termination_by (fuel, 5)

/-- Call the subroutine `f` found in scope `sc`: a method of a class is
called on the object `this` of the caller (8.11), dispatched on its class
if it is virtual (8.20). -/
def callEnt (fuel : Nat) (f : Subroutine Ann) (sc : Nat) (args : List (Expr Ann)) : SimM Val := do
  let fuel + 1 := fuel | outOfFuel
  let st ← get
  let isMethod := match st.scopes[sc]!.cls with
    | some k => match (st.classes.get? k).bind (·.methods.get? f.name) with
      | some m => if m.quals.isStatic then none else some k
      | none => none
    | none => none
  match isMethod with
  | some k => (callMethodOn fuel) (← thisObj) k f.name args false
  | none =>
    if f.isTask then
      (callTask fuel) f sc args
      return .null
    else (callFunction fuel) f sc args
termination_by (fuel, 6)

/-- Call the method `n` of the object `oid`, found through a handle of
the static class type `k`; `viaSuper` is a call `super.n(...)`, which is
not dispatched on the class of the object (8.15). -/
def callMethodOn (fuel : Nat) (oid : Nat) (k n : String) (args : List (Expr Ann))
    (viaSuper : Bool) : SimM Val := do
  let fuel + 1 := fuel | outOfFuel
  let st ← get
  let cs := st.classes
  let o := st.objs[oid]!
  -- an object of a covergroup has the methods of its own class (19.8)
  let k := if (cs.get? o.cls).any (·.cover) then o.cls else k
  let _ ← classR k
  let start := if !viaSuper && isVirtualMeth cs k n then o.cls else k
  match findMethod cs start n with
  | none => unsupported s!"the built-in method '{n}' of class '{k}' (18.6-18.9)"
  | some (owner, m) =>
    let ci := cs[owner]!
    if m.quals.isPure then simError s!"the pure virtual method '{n}' of '{owner}' is called (8.21)"
    let fr := if m.quals.isStatic then none else some (objFrame cs o owner)
    if m.f.isTask then
      (callTaskO fuel) m.f ci.scope args fr
      return .null
    else (callFunctionO fuel) m.f ci.scope args fr
termination_by (fuel, 6)

/-- Run the constructor of class `k` on the object `oid` (8.7, 8.15). -/
def runCtor (fuel : Nat) (k : String) (oid : Nat) (args : List (Expr Ann)) : SimM Unit := do
  let fuel + 1 := fuel | outOfFuel
  let ci ← classR k
  let some f := ci.ctor | simError s!"class '{k}' has no constructor"
  let st ← get
  discard ((callFunctionO fuel) f ci.scope args (some (objFrame st.classes st.objs[oid]! k)))
termination_by (fuel, 6)

/-- A call `o.n(args)` of a method of a class: `o` is an object handle of
the static type `k`, or `super` (8.15). -/
def callClassMethod (fuel : Nat) (o : Expr Ann) (k n : String) (args : List (Expr Ann)) : SimM Val := do
  let fuel + 1 := fuel | outOfFuel
  match o with
  | .ident _ none "super" =>
    let oid ← thisObj
    if n == "new" then
      (runCtor fuel) k oid args
      return .null
    (callMethodOn fuel) oid k n args true
  | _ =>
    let (oid, _) ← objOf (← (eval fuel) o)
    (callMethodOn fuel) oid k n args false
termination_by (fuel, 6)

/-- The functions of the interpreter that the covergroups use
(`Cov.Hooks`), with one less of the nesting budget. -/
def covHooks (fuel : Nat) : Cov.Hooks :=
  match fuel with
  | 0 =>
    { eval := fun _ => outOfFuel, read := readSig, write := fun _ _ => outOfFuel,
      alloc := fun _ _ _ => outOfFuel, allocObj := fun _ => outOfFuel, bind := fun _ _ => outOfFuel,
      sigs := fun _ => outOfFuel, edge := edgeFired, hier := fun _ => outOfFuel }
  | fuel + 1 =>
    { eval := fun e => (eval fuel) e, read := readSig,
      write := fun id v => (writeSig fuel) id v,
      alloc := fun n t v => allocSig n t false v, allocObj := allocObject,
      bind := fun f args => do return (← (bindArgs fuel) f args none).1,
      sigs := fun e => (exprSigs fuel) e, edge := edgeFired,
      hier := fun e => do
        match ← (resolveHier fuel) e with
        | .ent (.scope sid) => return some (sid, "")
        | .ent (.subr f sc) => return some (sc, f.name)
        | _ => return none }
termination_by (fuel, 0)

/-- Built-in methods of strings, enums and arrays (6.16, 6.19.5, 7.5,
7.10, 7.12). -/
def builtinMethod (fuel : Nat) (o : Expr Ann) (n : String) (args : List (Expr Ann)) (rty : Ty) :
    SimM Val := do
  let ot := o.ann.self
  let argInt (k : Nat) : SimM Int := do
    match args[k]? with
    | some x => pure ((valInt? (← (eval fuel) x) x.ann.final.signed).getD 0)
    | none => pure 0
  match ot with
  | .string =>
    let v ← (eval fuel) o
    let s := match v with | .str s => s | v => (v.toBV 8).toStr
    match n with
    | "len" => return .bv (BV.ofNat 32 s.length)
    | "toupper" => return .str s.toUpper
    | "tolower" => return .str s.toLower
    | "substr" =>
      let i ← argInt 0
      let j ← argInt 1
      if i < 0 || j < i || j ≥ s.length then return .str ""
      return .str (String.ofList ((s.toList.drop i.toNat).take (j - i + 1).toNat))
    | "getc" =>
      let i ← argInt 0
      let cs := s.toList
      return .bv (BV.ofNat 8 (if i ≥ 0 && i.toNat < cs.length then (cs[i.toNat]!).toNat else 0))
    | "compare" | "icompare" =>
      let t ← match args[0]? with
        | some x => do
          match ← (eval fuel) x with
          | .str t => pure t
          | v => pure ((v.toBV 8).toStr)
        | none => pure ""
      let (a, b) := if n == "icompare" then (s.toLower, t.toLower) else (s, t)
      return .bv (BV.ofInt 32 (if a < b then -1 else if a == b then 0 else 1))
    | "atoi" | "atohex" | "atooct" | "atobin" | "atoreal" => return strToNum n s
    | "putc" =>
      let i ← argInt 0
      let c ← argInt 1
      let r ← (lref fuel) o
      (writeRef fuel) r (updatePath v [.char i] (.bv (BV.ofInt 8 c)))
      return .null
    | "itoa" | "hextoa" | "octtoa" | "bintoa" | "realtoa" =>
      let some x := args[0]? | return .null
      let t := numToStr n (← (eval fuel) x) x.ann.final
      let r ← (lref fuel) o
      (writeRef fuel) r (.str t)
      return .null
    | _ => unsupported s!"string method '{n}'"
  | .enum _ _ items | .packedArr (.enum _ _ items) _ =>
    let v ← (eval fuel) o
    let cur := (valInt? v ot.signed).getD 0
    let idx := items.findIdx? (·.2 == cur)
    let w := ot.width
    let mkV (x : Int) := Val.bv (BV.ofInt w x)
    match n with
    | "name" => return .str ((idx.map fun i => (items[i]!).1).getD "")
    | "num" => return .bv (BV.ofNat 32 items.length)
    | "first" => return mkV ((items.head?.map (·.2)).getD 0)
    | "last" => return mkV ((items.getLast?.map (·.2)).getD 0)
    | "next" | "prev" =>
      let k ← if args.isEmpty then pure 1 else argInt 0
      match idx with
      | none => return mkV 0
      | some i =>
        let len := items.length
        let j := if n == "next" then (i + k.toNat) % len else (i + len - k.toNat % len) % len
        return mkV (items[j]!).2
    | _ => unsupported s!"enum method '{n}'"
  | .unpacked et d =>
    let v ← (eval fuel) o
    let es := match v with | .arr es => es | _ => #[]
    match n with
    | "size" | "num" =>
      match v with
      | .assoc kvs => return .bv (BV.ofNat 32 kvs.size)
      | _ => return .bv (BV.ofNat 32 es.size)
    | "exists" =>
      let k ← match args[0]? with
        | some x => (keyVal fuel) d x
        | none => pure .null
      match v with
      | .assoc kvs => return .bv (BV.ofNat 32 (if kvs.any (·.1 == k) then 1 else 0))
      | _ => return .bv (BV.zero 32)
    | "sum" | "product" | "and" | "or" | "xor" =>
      let w := et.width
      let init := match n with
        | "product" => BV.ofNat w 1 | "and" => ⟨w, mask w, 0⟩ | _ => BV.zero w
      let r := es.foldl (fun acc x =>
        let y := x.toBV w
        match n with
        | "sum" => acc.add y | "product" => acc.mul y | "and" => acc.band y
        | "or" => acc.bor y | _ => acc.bxor y) init
      return .bv r
    | "delete" =>
      let r ← (lref fuel) o
      match v, args with
      | .assoc kvs, [x] =>
        let k ← (keyVal fuel) d x
        (writeRef fuel) r (.assoc (kvs.filter (·.1 != k)))
      | .assoc _, _ => (writeRef fuel) r (.assoc #[])
      | _, [] => (writeRef fuel) r (.arr #[])
      | _, _ =>
        let i ← argInt 0
        (writeRef fuel) r (.arr (if i ≥ 0 && i.toNat < es.size then es.eraseIdx! i.toNat else es))
      return .null
    | "push_back" | "push_front" =>
      let some x := args[0]? | simError s!"{n} without an argument"
      let x' := convert (← (eval fuel) x) x.ann.final et
      let r ← (lref fuel) o
      (writeRef fuel) r (.arr (if n == "push_back" then es.push x' else #[x'] ++ es))
      return .null
    | "insert" =>
      let i ← argInt 0
      let some x := args[1]? | simError "insert without a value"
      let x' := convert (← (eval fuel) x) x.ann.final et
      let r ← (lref fuel) o
      let i := min (max i 0).toNat es.size
      (writeRef fuel) r (.arr ((es.extract 0 i).push x' ++ es.extract i es.size))
      return .null
    | "pop_back" | "pop_front" =>
      if es.isEmpty then return defaultVal et
      let r ← (lref fuel) o
      if n == "pop_back" then
        (writeRef fuel) r (.arr es.pop)
        return es.back!
      else
        (writeRef fuel) r (.arr (es.extract 1 es.size))
        return es[0]!
    | "min" | "max" | "unique" | "unique_index" | "sort" | "rsort" | "reverse" | "shuffle" =>
      let elems := arrElems d v
      (arrayOp fuel) n o d et elems (elems.map (·.2)) et rty
    | "first" | "last" | "next" | "prev" =>
      let .assoc _ := v | return .bv (BV.zero 32)
      let some x := args[0]? | simError s!"{n} without an argument"
      let kt := d.indexTy
      let ks := (arrElems d v).map (·.1)
      let cur := convert (← (eval fuel) x) x.ann.final kt
      let pick := match n with
        | "first" => ks[0]?
        | "last" => ks.back?
        | "next" => ks.find? (fun k => valLt kt cur k)
        | _ => ks.reverse.find? (fun k => valLt kt k cur)
      match pick with
      | some k =>
        (writeRef fuel) (← (lref fuel) x) (convert k kt x.ann.self)
        return .bv (BV.ofNat 32 1)
      | none => return .bv (BV.zero 32)
    | _ => unsupported s!"array method '{n}'"
  | .cls _ => unsupported "classes"
  | t =>
    let _ := rty
    unsupported s!"method '{n}' of type '{t}'"
termination_by (fuel, 6)

/-- The locator, ordering, reduction and `map` methods of arrays (7.12):
`elems` are the elements with their indices, `ws` the values of the
`with` expression of type `wt` for them (the elements without a `with`
clause). -/
def arrayOp (fuel : Nat) (n : String) (o : Expr Ann) (d : UDim) (et : Ty) (elems : Array (Val × Val))
    (ws : Array Val) (wt rty : Ty) : SimM Val := do
  let _ := et
  let items := elems.zip ws
  match n with
  | "find" => return .arr ((items.filter (isTrue ·.2)).map (·.1.2))
  | "find_index" => return .arr ((items.filter (isTrue ·.2)).map (·.1.1))
  | "find_first" | "find_first_index" | "find_last" | "find_last_index" =>
    let hits := items.filter (isTrue ·.2)
    let pick := if n.startsWith "find_first" then hits[0]? else hits.back?
    match pick with
    | none => return .arr #[]
    | some ((k, x), _) => return .arr #[if n.endsWith "_index" then k else x]
  | "min" | "max" =>
    let best := items.foldl (init := none) fun acc it =>
      match acc with
      | none => some it
      | some b => if (if n == "min" then valLt wt it.2 b.2 else valLt wt b.2 it.2) then some it else acc
    match best with
    | none => return .arr #[]
    | some ((_, x), _) => return .arr #[x]
  | "unique" | "unique_index" =>
    let mut seen : Array Val := #[]
    let mut out := #[]
    for ((k, x), w) in items do
      unless seen.any (· == w) do
        seen := seen.push w
        out := out.push (if n == "unique" then x else k)
    return .arr out
  | "sum" | "product" | "and" | "or" | "xor" =>
    let w := rty.width
    let init := match n with
      | "product" => BV.ofNat w 1 | "and" => ⟨w, mask w, 0⟩ | _ => BV.zero w
    let r := ws.foldl (fun acc x =>
      let y := x.toBV w
      match n with
      | "sum" => acc.add y | "product" => acc.mul y | "and" => acc.band y
      | "or" => acc.bor y | _ => acc.bxor y) init
    return .bv r
  | "sort" | "rsort" =>
    -- a stable sort by the `with` values
    let l := items.toList.mergeSort fun a b =>
      if n == "sort" then !(valLt wt b.2 a.2) else !(valLt wt a.2 b.2)
    (writeRef fuel) (← (lref fuel) o) (.arr (l.map (·.1.2)).toArray)
    return .null
  | "reverse" =>
    (writeRef fuel) (← (lref fuel) o) (.arr (elems.map (·.2)).reverse)
    return .null
  | "shuffle" =>
    let mut es := elems.map (·.2)
    for i in [0:es.size] do
      let j := i + (← nextRandom) % (es.size - i)
      es := es.swapIfInBounds i j
    (writeRef fuel) (← (lref fuel) o) (.arr es)
    return .null
  | "map" =>
    match d with
    | .assoc _ => return .assoc (items.map fun ((k, _), w) => (k, w))
    | _ => return .arr ws
  | _ => unsupported s!"array method '{n}'"
termination_by (fuel, 5)

/-- Format the arguments of `$display` and friends (21.2.1). -/
def formatArgs (fuel : Nat) (args : List (Expr Ann)) (radix : Char) : SimM String := do
  let fuel + 1 := fuel | outOfFuel
  match args with
  | [] => return ""
  | .lit _ (.str s) :: rest =>
    let (txt, rest') ← (fmtString fuel) s.toList rest ""
    return txt ++ (← (formatArgs fuel) rest' radix)
  | .empty _ :: rest =>
    -- an empty argument prints a single space (21.2.1.1)
    return " " ++ (← (formatArgs fuel) rest radix)
  | x :: rest =>
    let v ← (eval fuel) x
    return fmtDefault v x.ann.final radix ++ (← (formatArgs fuel) rest radix)
termination_by (fuel, 0)

/-- Process a format string; returns the text and the remaining
arguments. -/
def fmtString (fuel : Nat) (cs : List Char) (args : List (Expr Ann)) (acc : String) :
    SimM (String × List (Expr Ann)) := do
  let fuel + 1 := fuel | outOfFuel
  match cs with
  | [] => return (acc, args)
  | '%' :: rest =>
    let digits := rest.takeWhile (fun c => c.isDigit || c == '.' || c == '-')
    let rest := rest.drop digits.length
    let prec : Option Nat := match digits.dropWhile (· != '.') with
      | '.' :: ds => (String.ofList (ds.takeWhile Char.isDigit)).toNat?
      | _ => none
    let leftJ := digits.head? == some '-'
    let wspec : Option Nat :=
      (String.ofList ((digits.dropWhile (· == '-')).takeWhile Char.isDigit)).toNat?
    let padLeft (s : String) (n : Nat) (c : Char := ' ') : String :=
      if leftJ then (if s.length ≥ n then s else s.pushn ' ' (n - s.length)) else padLeft s n c
    match rest with
    | [] => return (acc ++ "%", args)
    | c :: rest =>
      let upper := c == 'E' || c == 'G'
      let c := c.toLower
      if c == '%' then return ← (fmtString fuel) rest args (acc ++ "%")
      if c == 'm' then return ← (fmtString fuel) rest args (acc ++ (← scopeName))
      if c == 'l' then return ← (fmtString fuel) rest args (acc ++ "work")
      match args with
      | [] => (fmtString fuel) rest args (acc ++ "%" ++ String.ofList digits ++ String.singleton c)
      | x :: args' =>
        if c == 'v' then
          -- the strength of each bit, the most significant first (21.2.1.4)
          let cs ← (exprCodes fuel) x
          let txt := String.join (cs.toList.reverse.map scFormat)
          return ← (fmtString fuel) rest args' (acc ++ (match wspec with
            | some n => if n == 0 then txt else padLeft txt n
            | none => txt))
        let v ← (eval fuel) x
        let t := x.ann.final
        let pad (s : String) : String := match wspec with
          | some n => if n == 0 then s else padLeft s n
          | none => s
        let bvOf := v.toBV t.width
        let (tu, _, pg) ← curTimeScale
        let tf := (← get).timeFormat
        let txt := match c with
          | 'd' =>
            match v with
            | .real r => pad (toString (floatToInt r))
            | _ =>
              match wspec with
              | some 0 => fmtDec bvOf t.signed false
              | some n => padLeft (fmtDec bvOf t.signed false) n
              | none => fmtDec bvOf t.signed true
          | 'b' | 'o' | 'h' | 'x' =>
            let k := if c == 'b' then 1 else if c == 'o' then 3 else 4
            match wspec with
            | some 0 => fmtRadix bvOf k false
            | some n => padLeft (fmtRadix bvOf k false) n '0'
            | none => fmtRadix bvOf k true
          | 's' =>
            match v with
            | .str s => pad s
            | _ => pad bvOf.toStr
          | 't' =>
            -- in the format of `$timeformat` (20.4.3)
            let s := match fmtTime v t.signed tu pg tf with
              | some s => s
              | none => fmtDec bvOf false false
            match wspec with
            | some 0 => s
            | some n => padLeft s n
            | none => padLeft s tf.width
          | 'c' => String.singleton (Char.ofNat (bvOf.a % 256))
          | 'f' => pad (fmtFixedP (v.toReal t.signed) (prec.getD 6))
          | 'e' => pad ((fmtExpP (v.toReal t.signed) (prec.getD 6)).map fun ch => if upper then ch.toUpper else ch)
          | 'g' => pad ((fmtGenP (v.toReal t.signed) (prec.getD 6)).map fun ch => if upper then ch.toUpper else ch)
          | 'p' => fmtDefault v t 'd'
          | _ => fmtDefault v t 'd'
        (fmtString fuel) rest args' (acc ++ txt)
  | c :: rest => (fmtString fuel) rest args (acc.push c)
termination_by (fuel, 0)

/-- The message of `$error`, `$warning`, ... (20.10). -/
def severityMsg (fuel : Nat) (args : List (Expr Ann)) : SimM String := do
  let s ← (formatArgs fuel) args 'd'
  return s
termination_by (fuel, 1)

/-- System functions (Clause 20). -/
def sysFun (fuel : Nat) (n : String) (args : List (Expr Ann)) (a : Ann) : SimM Val := do
  let argV (k : Nat) : SimM Val := do
    match args[k]? with
    | some x => (eval fuel) x
    | none => pure .null
  let argI (k : Nat) : SimM (Option Int) := do
    match args[k]? with
    | some x => pure (valInt? (← (eval fuel) x) x.ann.final.signed)
    | none => pure none
  let st ← get
  if n.startsWith "$unsupported:" then unsupported (n.drop 13).toString
  -- the built-in methods of covergroups and `$get_coverage` (19.8, 19.9)
  if n.startsWith "$covergroup:" then return ← covCall (covHooks fuel) n
  if n == "$get_coverage" then return ← covCall (covHooks fuel) "$covergroup:overall"
  if n.contains '#' then return ← sampledFun n args a
  match n with
  | "$cast" =>
    -- dynamic cast (6.24.2): an enum destination takes only the values of
    -- its constants
    let [d, s] := args | simError "$cast takes two arguments"
    let dt := d.ann.self
    if let .cls k := dt then
      -- a handle is assigned if it is null or its object is of the class of
      -- the destination or derived from it (8.16)
      let v ← (eval fuel) s
      let ok ← match v with
        | .obj id => isDerivedFrom (← get).objs[id]!.cls k
        | _ => pure true
      if ok then (assignTo fuel) d v dt
      return .bv (BV.ofNat 32 (if ok then 1 else 0))
    let v := convert (← (eval fuel) s) s.ann.final dt
    let ok := match dt with
      | .enum _ _ items | .packedArr (.enum _ _ items) _ =>
        items.any fun (_, x) => valInt? v dt.signed == some x
      | _ => true
    if ok then (assignTo fuel) d v dt
    return .bv (BV.ofNat 32 (if ok then 1 else 0))
  | "$time" | "$stime" | "$realtime" =>
    -- in the time unit of the caller (20.3)
    let (u, _, pg) ← curTimeScale
    if n == "$realtime" then return .real (Float.ofNat st.time / pow10F (u - pg))
    return .bv (BV.ofNat (if n == "$time" then 64 else 32) (timeInUnit st.time u pg))
  | "$random" =>
    match args[0]? with
    | some x =>
      -- the seed argument is an inout variable (20.14.1)
      let sd := (← (eval fuel) x).toBV 32
      let (r, ns) := rtlRandom (if sd.b != 0 then 0 else sd.a)
      try (assignTo fuel) x (.bv (BV.ofNat 32 ns)) (Ty.bv 32 true true) catch _ => pure ()
      return .bv (BV.ofInt 32 r)
    | none =>
      let (r, ns) := rtlRandom st.rseed
      modify fun s => { s with rseed := ns }
      return .bv (BV.ofInt 32 r)
  | "$urandom" =>
    if let some x := args[0]? then
      if let some sd := valInt? (← (eval fuel) x) x.ann.final.signed then
        if st.time == 0 && st.seed == 0 then modify fun s => { s with seed := sd.toNat }
    return .bv (BV.ofNat 32 (← nextRandom))
  | "$urandom_range" =>
    let hi := (← argI 0).getD 0
    let lo := (← argI 1).getD 0
    let (lo, hi) := if lo ≤ hi then (lo, hi) else (hi, lo)
    let r ← nextRandom
    return .bv (BV.ofInt 32 (lo + (r % (hi - lo + 1).toNat : Nat)))
  | "$signed" | "$unsigned" =>
    let v ← argV 0
    return .bv (v.toBV a.self.width)
  | "$bits" =>
    match args[0]? with
    | some x =>
      let t := x.ann.self
      let w ← match t with
        | .string => do
          match ← (eval fuel) x with
          | .str s => pure (8 * s.length)
          | _ => pure 0
        | t => pure (bitsOf t)
      return .bv (BV.ofNat 32 w)
    | none => return .bv (BV.zero 32)
  | "$clog2" =>
    let v := (← argI 0).getD 0
    return .bv (BV.ofNat 32 (clog2 v.toNat))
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
      -- `$countbits(e, c...)`: count the bits equal to one of the controls
      let mut cnt := 0
      for k in [0:x.w] do
        let bit := lsbOf (.bv (x.extract k 1))
        let mut hit := false
        for c in args.drop 1 do
          let cv := lsbOf (← (eval fuel) c)
          if cv == bit || (cv == 2 && bit == 2) then hit := true
        if hit then cnt := cnt + 1
      return .bv (BV.ofNat 32 cnt)
  | "$size" | "$left" | "$right" | "$low" | "$high" | "$increment" | "$dimensions"
  | "$unpacked_dimensions" =>
    let some x := args[0]? | simError s!"{n} without an argument"
    let t := x.ann.self
    let r ← match t with
      | .unpacked _ (.range r) => pure r
      | .unpacked _ _ => do
        match ← (eval fuel) x with
        | .arr es => pure ⟨0, (es.size : Int) - 1⟩
        | .assoc kvs => pure ⟨0, (kvs.size : Int) - 1⟩
        | _ => pure ⟨0, -1⟩
      | .string => do
        match ← (eval fuel) x with
        | .str s => pure ⟨0, (s.length : Int) - 1⟩
        | _ => pure ⟨0, -1⟩
      | t => pure (leadDim t).1
    let res : Int :=
      if n == "$size" then (r.width : Int)
      else if n == "$left" then r.msb else if n == "$right" then r.lsb
      else if n == "$low" then min r.msb r.lsb else if n == "$high" then max r.msb r.lsb
      else if n == "$increment" then (if r.msb ≥ r.lsb then 1 else -1)
      else 1
    let res := if n == "$size" && r.msb == 0 && r.lsb == -1 then 0 else res
    return .bv (BV.ofInt 32 res)
  | "$itor" =>
    let some x := args[0]? | simError "$itor"
    return .real ((← (eval fuel) x).toReal x.ann.final.signed)
  | "$rtoi" =>
    let v ← argV 0
    let f := v.toReal true
    let t := if f < 0 then -((-f).floor) else f.floor
    return .bv (BV.ofInt 32 (floatToInt t))
  | "$realtobits" => return .bv (BV.ofNat 64 ((← argV 0).toReal true).toBits.toNat)
  | "$bitstoreal" => return .real (Float.ofBits ((← argV 0).toBV 64).a.toUInt64)
  | "$shortrealtobits" => return .bv (BV.ofNat 32 ((← argV 0).toReal true).toFloat32.toBits.toNat)
  | "$bitstoshortreal" => return .real (Float32.ofBits ((← argV 0).toBV 32).a.toUInt32).toFloat
  | "$sqrt" | "$ln" | "$log10" | "$exp" | "$floor" | "$ceil" | "$sin" | "$cos" | "$tan"
  | "$asin" | "$acos" | "$atan" | "$sinh" | "$cosh" | "$tanh" | "$asinh" | "$acosh" | "$atanh" =>
    let some x := args[0]? | simError s!"{n} without an argument"
    let f := (← (eval fuel) x).toReal x.ann.final.signed
    return .real (match n with
      | "$sqrt" => f.sqrt | "$ln" => f.log | "$log10" => f.log10 | "$exp" => f.exp
      | "$floor" => f.floor | "$ceil" => f.ceil | "$sin" => f.sin | "$cos" => f.cos
      | "$tan" => f.tan | "$asin" => f.asin | "$acos" => f.acos | "$atan" => f.atan
      | "$sinh" => f.sinh | "$cosh" => f.cosh | "$tanh" => f.tanh | "$asinh" => f.asinh
      | "$acosh" => f.acosh | _ => f.atanh)
  | "$pow" | "$atan2" | "$hypot" =>
    let some x := args[0]? | simError s!"{n}"
    let some y := args[1]? | simError s!"{n}"
    let fx := (← (eval fuel) x).toReal x.ann.final.signed
    let fy := (← (eval fuel) y).toReal y.ann.final.signed
    return .real (match n with
      | "$pow" => Float.pow fx fy | "$atan2" => Float.atan2 fx fy
      | _ => Float.sqrt (fx * fx + fy * fy))
  | "$sampled" =>
    let some x := args[0]? | simError "$sampled"
    withReadMode 1 ((eval fuel) x)
  -- file I/O (21.3)
  | "$fopen" =>
    let some x := args[0]? | simError "$fopen without a file name"
    let ty ← match args[1]? with
      | some t => some <$> textOf <$> (eval fuel) t
      | none => pure none
    return .bv (BV.ofNat 32 (← openFile (textOf (← (eval fuel) x)) ty))
  | "$feof" =>
    let r ← withFile (descriptor (← argV 0)) fun f => pure (f.eof && f.back.isEmpty, f)
    return .bv (BV.ofNat 32 (if r.getD true then 1 else 0))
  | "$ferror" =>
    -- of the file, or, without one, of the most recent operation (21.3.7)
    let d := descriptor (← argV 0)
    let e := match (if d ≥ fdBit then st.files.fds[d - fdBit]?.join else none) with
      | some f => f.err
      | none => st.files.err
    if let some x := args[1]? then
      (assignTo fuel) x (.str (e.map (·.2) |>.getD "")) .string
    return .bv (BV.ofNat 32 (e.map (·.1) |>.getD 0))
  | "$fgetc" =>
    let r ← withFile (descriptor (← argV 0)) (File.guarded none File.getc)
    return .bv (match r.join with | some c => BV.ofNat 32 c.toNat | none => BV.ofInt 32 (-1))
  | "$ungetc" =>
    let c ← argV 0
    let r ← withFile (descriptor (← argV 1)) (File.ungetc (((c.toBV 32).a % 256).toUInt8))
    return .bv (BV.ofInt 32 (if r.isSome then 0 else -1))
  | "$fgets" =>
    let some x := args[0]? | simError "$fgets without arguments"
    let t := x.ann.self
    let n := if t.isIntegral then t.width / 8 else File.maxField
    let bs := (← withFile (descriptor (← argV 1)) (File.guarded .empty (File.readBytes true n))).getD .empty
    if !bs.isEmpty then (assignTo fuel) x (.str (bytesStr bs)) .string
    return .bv (BV.ofNat 32 bs.size)
  | "$ftell" =>
    let r ← withFile (descriptor (← argV 0)) fun f => pure (f.tell, f)
    return .bv (match r with | some n => BV.ofNat 32 n | none => BV.ofInt 32 (-1))
  | "$fseek" | "$rewind" =>
    let d := descriptor (← argV 0)
    let r ← if n == "$rewind" then withFile d (File.guarded false (File.seek 0 0))
      else do
        let some off := ← argI 1 | return .bv (BV.ofInt 32 (-1))
        let some op := ← argI 2 | return .bv (BV.ofInt 32 (-1))
        withFile d (File.guarded false (File.seek off op))
    return .bv (BV.ofInt 32 (if r == some true then 0 else -1))
  | "$fscanf" | "$sscanf" =>
    let some fx := args[1]? | simError s!"{n} without a format"
    let fmt ← match fx with
      | .lit _ (.str s) => pure s
      | x => textOf <$> (eval fuel) x
    let items := File.formatItems fmt
    for i in items do
      if let .conv c _ _ := i then
        unless "bodhxfegtcsmuzv".contains c do unsupported s!"the conversion '%{c}' of {n} (21.3.4.3)"
    let convs := items.filterMap fun | .conv c false _ => some c | _ => none
    let targets := args.drop 2
    for (c, x) in convs.zip targets do
      if (c == 'u' || c == 'z') && !x.ann.self.isIntegral then
        unsupported s!"the conversion '%{c}' of {n} to a variable of type '{x.ann.self}' (21.3.4.3)"
    let src ← argV 0
    let act := File.scan (← scopeName) (targets.map (·.ann.self.width)) items
    let (vals, early) ← if n == "$sscanf" then do pure (← (File.guarded (#[], true) act).run (.ofString (textOf src))).1
      else do pure ((← withFile (descriptor src) (File.guarded (#[], true) act)).getD (#[], true))
    -- `%t` is in the time unit of `$timeformat`, the variable in that of
    -- the caller
    let (tu, _, pg) ← curTimeScale
    let scale := pow10F (st.timeFormat.unit.getD pg - tu)
    for (((v, t), c), x) in (vals.toList.zip convs).zip targets do
      let v := match c, v with
        | 't', .real f => .real (f * scale)
        | _, v => v
      (assignTo fuel) x v t
    if vals.size > targets.length then
      simError s!"{n}: the format has more conversions than there are arguments (21.3.4.3)"
    return .bv (BV.ofInt 32 (if early && vals.isEmpty then -1 else vals.size))
  | "$fread" =>
    let some x := args[0]? | simError "$fread without arguments"
    let fd := descriptor (← argV 1)
    let count? := (← argI 3).map Int.toNat
    let start? ← argI 2
    let r ← (lref fuel) x
    let (v, got) ← readMem fd (← readRef r) r.ty start? count?
    let fuel + 1 := fuel | outOfFuel
    if got > 0 then (writeRef fuel) r v
    return .bv (BV.ofNat 32 got)
  | "$sformatf" | "$psprintf" => return .str (← (formatArgs fuel) args 'd')
  | "$test$plusargs" | "$value$plusargs" => return .bv (BV.zero 32)
  | "$typename" =>
    match args[0]? with
    | some x => return .str (toString x.ann.self)
    | none => return .str ""
  | "$past" | "$rose" | "$fell" | "$stable" | "$changed" =>
    unsupported s!"{n} outside of a concurrent assertion"
  | _ => unsupported s!"system function '{n}'"
termination_by (fuel, 1)

/-- System tasks (Clause 20, 21). -/
def sysTask (fuel : Nat) (n : String) (args : List (Expr Ann)) : SimM Unit := do
  let st ← get
  match n with
  | "$display" | "$displayb" | "$displayh" | "$displayo"
  | "$write" | "$writeb" | "$writeh" | "$writeo" =>
    let radix := if n.endsWith "b" then 'b' else if n.endsWith "h" then 'h'
      else if n.endsWith "o" then 'o' else 'd'
    let s ← (formatArgs fuel) args radix
    emit (if n.startsWith "$display" then s ++ "\n" else s)
  | "$strobe" | "$strobeb" | "$strobeh" | "$strobeo" =>
    let radix := if n.endsWith "b" then 'b' else if n.endsWith "h" then 'h'
      else if n.endsWith "o" then 'o' else 'd'
    modify fun s => { s with strobes := s.strobes.push { args, scope := st.scope, locals := st.locals, radix } }
  | "$monitor" | "$monitorb" | "$monitorh" | "$monitoro" =>
    let radix := if n.endsWith "b" then 'b' else if n.endsWith "h" then 'h'
      else if n.endsWith "o" then 'o' else 'd'
    let m : Monitor := { args, scope := st.scope, locals := st.locals, radix }
    modify fun s => { s with monitors := (s.monitors.filter (·.file)).push m }
  | "$monitoron" => modify fun s => { s with monitorOn := true }
  | "$monitoroff" => modify fun s => { s with monitorOn := false }
  | "$finish" | "$stop" | "$fatal" =>
    -- The first arguments are the position of the call, for `$fatal` the
    -- scope of the call below the design element, and the diagnostic
    -- level (`finishCall`); those of `$fatal` follow with its message
    -- (20.10).  The level selects the diagnostic messages (20.2,
    -- Table 20-2): 0 none, 1 the simulation time and location, 2 also
    -- statistics about CPU time and memory.  A value other than 0 and 2,
    -- or with x/z bits, counts as 1.  `$stop` ends the simulation, as there
    -- is no interactive mode; `$fatal` calls `$finish` implicitly.
    let (pos, sub, args) := match n, args with
      | "$fatal", .lit _ (.str p) :: .lit _ (.str sub) :: rest => (p, sub, rest)
      | "$fatal", _ => ("", "", args)
      | _, .lit _ (.str p) :: rest => (p, "", rest)
      | _, _ => ("", "", args)
    let (level, msg) ← match args with
      | a :: rest => pure ((valInt? (← (eval fuel) a) a.ann.final.signed).getD 1, rest)
      | _ => simError s!"{n}: unexpected arguments"
    if n == "$fatal" then
      emit (← severityLine (locText pos) "Fatal" st.scope (← (severityMsg fuel) msg) sub)
      modify fun s => { s with failures := s.failures + 1, fatal := true }
    if level != 0 then emit s!"{locText pos}: {n} called at time {st.time}\n"
    if level == 2 then
      let r ← Std.IO.Process.getResourceUsage
      let ms := Std.Time.Internal.UnitVal.toInt r.cpuUserTime +
        Std.Time.Internal.UnitVal.toInt r.cpuSystemTime
      emit s!"CPU time: {ms} ms\nPeak resident set size: {r.peakResidentSetSizeKb} kB\n"
    modify fun s => { s with finished := true }
  | "$exit" =>
    modify fun s => { s with finished := true }
  | "$error" | "$warning" | "$info" =>
    -- the first arguments are the position and the scope of the call
    -- below the design element (`finishCall`)
    let (pos, sub, args) := match args with
      | .lit _ (.str p) :: .lit _ (.str sub) :: rest => (p, sub, rest)
      | _ => ("", "", args)
    let msg ← (severityMsg fuel) args
    let kind := match n with
      | "$error" => "Error" | "$warning" => "Warning" | _ => "Info"
    emit (← severityLine (locText pos) kind st.scope msg sub)
    if n == "$error" then modify fun s => { s with failures := s.failures + 1 }
  | "$sformat" | "$swrite" | "$swriteb" | "$swriteh" | "$swriteo" =>
    match args with
    | lhs :: rest =>
      let s ← (formatArgs fuel) rest (radixOf n)
      (assignTo fuel) lhs (.str s) .string
    | [] => pure ()
  | "$srandom" =>
    if let some x := args[0]? then
      if let some sd := valInt? (← (eval fuel) x) x.ann.final.signed then
        modify fun s => { s with seed := sd.toNat }
  | "$fdisplay" | "$fdisplayb" | "$fdisplayh" | "$fdisplayo"
  | "$fwrite" | "$fwriteb" | "$fwriteh" | "$fwriteo" =>
    let fd :: rest := args | simError s!"{n} without a file descriptor"
    let d := descriptor (← (eval fuel) fd)
    let s ← (formatArgs fuel) rest (radixOf n)
    emitTo d (if n.startsWith "$fdisplay" then s ++ "\n" else s)
  | "$fstrobe" | "$fstrobeb" | "$fstrobeh" | "$fstrobeo"
  | "$fmonitor" | "$fmonitorb" | "$fmonitorh" | "$fmonitoro" =>
    let fd :: rest := args | simError s!"{n} without a file descriptor"
    let dest := descriptor (← (eval fuel) fd)
    let m : Monitor := { dest, file := true, args := rest, scope := st.scope, locals := st.locals,
                         radix := radixOf n }
    if n.startsWith "$fstrobe" then modify fun s => { s with strobes := s.strobes.push m }
    else modify fun s => { s with monitors := s.monitors.push m }
  | "$fclose" =>
    let some fd := args[0]? | simError "$fclose without a file descriptor"
    closeFiles (descriptor (← (eval fuel) fd))
  | "$fflush" =>
    flushFiles (← args[0]?.mapM fun fd => do pure (descriptor (← (eval fuel) fd)))
  | "$readmemb" | "$readmemh" | "$writememb" | "$writememh" =>
    let fx :: x :: rest := args | simError s!"{n} needs a file name and a memory"
    let path := textOf (← (eval fuel) fx)
    let addrs ← rest.mapM fun a => do pure (valInt? (← (eval fuel) a) a.ann.final.signed)
    if addrs.any Option.isNone then simError s!"{n}: an address is x or z"
    let r ← (lref fuel) x
    let old ← readRef r
    let .unpacked e d := r.ty | simError s!"{n}: the argument is not a memory"
    let some (ps, wt) := memWords e | unsupported s!"{n} of an array of '{e}'"
    let range := memRange d old
    let first := addrs[0]?.join
    let last := addrs[1]?.join
    -- the addresses are within the memory (21.4)
    for a in [first, last] do
      if let (some a, some (lo, hi)) := (a, range) then
        if a < lo || a > hi then
          simError s!"{n}: the address {a} is not an address of the memory"
    if n.startsWith "$readmem" then
      let some v ← loadMem n path old d ps wt first last | return
      let fuel + 1 := fuel | outOfFuel
      (writeRef fuel) r v
    else
      storeMem n path old d e ps wt first last
  | "$timeformat" =>
    -- (20.4.3); without arguments, the defaults
    let int (k : Nat) : SimM (Option Int) := do
      match args[k]? with
      | some x => pure (valInt? (← (eval fuel) x) x.ann.final.signed)
      | none => pure none
    let u ← int 0
    let p ← int 1
    let sfx ← match args[2]? with
      | some x => do
        match ← (eval fuel) x with
        | .str s => pure (some s)
        | .bv b => pure (some b.toStr)
        | _ => pure none
      | none => pure none
    let w ← int 3
    let d : TimeFormat := {}
    modify fun s => { s with timeFormat :=
      { unit := (u.map fun u => max (-15) (min 2 u)) <|> d.unit,
        prec := (p.map Int.toNat).getD d.prec, suffix := sfx.getD d.suffix,
        width := (w.map Int.toNat).getD d.width } }
  | "$printtimescale" =>
    -- (20.4.2): of the current design element, or the given one
    let s ← get
    let sid ← match args[0]? with
      | none => pure (some s.scope)
      | some x =>
        match ← (resolveHier fuel) x with
        | .ent (.scope sid) => pure (some sid)
        | _ => pure none
    let some sid := sid | simError "$printtimescale: the argument is not a design element"
    -- the enclosing instance or package
    let rec up (k : Nat) (sid : Nat) : Nat :=
      match k with
      | 0 => sid
      | k + 1 =>
        match s.scopes[sid]? with
        | some sc => if sc.unit.isSome || sc.parent == some s.unitScope || sc.parent.isNone then sid
          else up k (sc.parent.getD sid)
        | none => sid
    let sid := up s.scopes.size sid
    let sc := s.scopes[sid]!
    let (u, p) := if sid == s.rootScope then (s.prec, s.prec) else (sc.tu, sc.tp)
    emit s!"Time scale of ({sc.name}) is {fmtTimeUnit u} / {fmtTimeUnit p}\n"
  | "$dumpfile" | "$dumpvars" | "$dumpon" | "$dumpoff"
  | "$dumpall" | "$assertoff" | "$asserton" | "$assertkill" => pure ()
  -- there is no coverage database (19.9)
  | "$set_coverage_db_name" | "$load_coverage_db" => pure ()
  | _ => unsupported s!"system task '{n}'"
termination_by (fuel, 2)

/-- Expressions used as statements: calls, increments, assignments. -/
def execExprStmt (fuel : Nat) (e : Expr Ann) : SimM Unit := do
  match e with
  | .call _ s n args =>
    match ← resolveSubr s n with
    | some (.subr f sc) => discard ((callEnt fuel) f sc args)
    | _ =>
      if n == "randomize" then unsupported "scope randomization std::randomize (18.12)"
      simError s!"unknown subroutine '{n}'"
  | .methodCall _ o n args =>
    if isScopeTy o.ann.self then
      match ← (resolveHier fuel) o with
      | .ent (.scope sid) =>
        match (← get).scopes[sid]!.names.get? n with
        | some (.subr f sc) =>
          if f.isTask then (callTask fuel) f sc args else discard ((callFunction fuel) f sc args)
        | _ => simError s!"no subroutine '{n}'"
      | _ => simError s!"cannot resolve the prefix of the call of '{n}'"
    else if let .cls k := o.ann.self then discard ((callClassMethod fuel) o k n args)
    else discard ((builtinMethod fuel) o n args e.ann.self)
  | .sysCall _ "$cast" _ =>
    -- a failing `$cast` called as a task is a run-time error (8.16)
    if valInt? (← (eval fuel) e) false == some 0 then
      simError "$cast: the value is not a value of the destination type (6.24.2)"
  | .sysCall _ n args =>
    if isSysTask n then (sysTask fuel) n args else discard ((eval fuel) e)
  | e => discard ((eval fuel) e)

-- The statement machine
termination_by (fuel, 7)

/-- The action of a deferred assertion (16.4): the arguments of a
subroutine call that are passed by value are evaluated now, into new
variables (`frame`) that replace them; `ref` arguments are read when the
call is executed. -/
def captureArgs (fuel : Nat) (s : Stmt Ann) : SimM (Stmt Ann × Std.HashMap String Nat) := do
  let fuel + 1 := fuel | outOfFuel
  let capture (byVal : List Bool) (args : List (Expr Ann)) :
      SimM (List (Expr Ann) × Std.HashMap String Nat) := do
    let mut frame : Std.HashMap String Nat := {}
    let mut out := #[]
    for (x, k) in args.zipIdx do
      if !(byVal[k]?.getD true) || x matches .lit .. || x matches .empty _ then
        out := out.push x
        continue
      let t := x.ann.final
      let n := s!"$arg{k}"
      let id ← allocSig n t false (← (eval fuel) x)
      frame := frame.insert n id
      out := out.push (.ident (Ann.same t) none n)
    return (out.toList, frame)
  match s with
  | .expr (.sysCall a n args) vc =>
    let (args, frame) ← capture [] args
    return (.expr (.sysCall a n args) vc, frame)
  | .expr (.call a sc n args) vc =>
    let byVal := match ← resolveSubr sc n with
      | some (.subr f _) => f.ports.map (·.dir != .ref)
      | _ => []
    let (args, frame) ← capture byVal args
    return (.expr (.call a sc n args) vc, frame)
  | s => return (s, {})
termination_by (fuel, 0)

/-- The value of a delay in steps of the global time precision (3.14.1,
3.14.3): scaled by the time unit of the current scope; a real delay is
rounded to the precision of the scope; negative and unknown delays are
0. -/
def delayValue (fuel : Nat) (e : Expr Ann) : SimM Nat := do
  let v ← (eval fuel) e
  let s ← get
  let sc := s.scopes[s.scope]!
  match v with
  | .real r =>
    let n := floatToInt (r * sc.uPrec)
    return if n ≤ 0 then 0 else n.toNat * sc.pSteps
  | v =>
    match valInt? v e.ann.final.signed with
    | some i => return if i ≤ 0 then 0 else i.toNat * sc.uSteps
    | none => return 0
termination_by (fuel, 1)

/-- Suspend at an event control (9.4.2). -/
def suspendEvents (fuel : Nat) (evs : List (EventExpr Ann)) : SimM Unit := do
  let mut sens := []
  let mut ws := #[]
  for ev in evs do
    -- `@s` with a named sequence `s` (9.4.2.4), set up by the builder
    if let .ident a none n := ev.e then
      if a.self == .void && (← resolve none n).isNone then
        unsupported s!"event control on the sequence '{n}' (9.4.2.4): only sequences without arguments, in initial and always procedures, are simulated"
    sens := sens ++ (← (exprSigs fuel) ev.e)
    ws := ws.push (ev, ← (eval fuel) ev.e)
  if sens.isEmpty then
    -- nothing can change: the process waits forever
    suspendOn [] #[]
  else suspendOn sens ws
termination_by (fuel, 1)

/-- Index tuples of a `foreach` loop (12.7.3). -/
def foreachTuples (fuel : Nat) (arr : Expr Ann) (vars : List (Option String)) : SimM (List (List Int)) := do
  let v ← (eval fuel) arr
  let dims := (foreachDims arr.ann.self (some v)).take vars.length
  -- only the dimensions with a loop variable are iterated
  let used := (dims.zip vars).filterMap fun (d, x) => x.map fun _ => d
  return used.foldr (fun d acc => d.flatMap fun i => acc.map (i :: ·)) [[]]
termination_by (fuel, 1)

/-- Execute one continuation. -/
def execK (fuel : Nat) (k : K) : SimM Unit := do
  match k with
  | .stmt s => (execStmt fuel) s
  | .popLocals free => popLocalsM free
  | .blockEnd _ => pure ()
  | .whileK c body =>
    if isTrue (← (eval fuel) c) then pushK [.stmt body, .whileK c body]
  | .forK c step body =>
    for x in step do (execExprStmt fuel) x
    let ok ← match c with
      | some c => do pure (isTrue (← (eval fuel) c))
      | none => pure true
    if ok then pushK [.stmt body, .forK c step body]
  | .repeatK n body => if n > 0 then pushK [.stmt body, .repeatK (n - 1) body]
  | .foreverK body => pushK [.stmt body, .foreverK body]
  | .doWhileK body c => if isTrue (← (eval fuel) c) then pushK [.stmt body, .doWhileK body c]
  | .foreachK vars tuples body =>
    match tuples with
    | [] => pure ()
    | t :: ts =>
      for (id, i) in vars.zip t do (writeSig fuel) id (.bv (BV.ofInt 32 i))
      pushK [.stmt body, .foreachK vars ts body]
  | .combK sens body =>
    pushK [.stmt body, .combK sens body]
    suspendOn sens #[]
  | .assignK lhs v vty => (assignTo fuel) lhs v vty
  | .nbaK lhs v vty => for e in ← (nbaEvents fuel) lhs v vty do pushNBA e
  | .waitK c body =>
    if isTrue (← (eval fuel) c) then pushK [.stmt body]
    else
      pushK [.waitK c body]
      suspendOn (← (exprSigs fuel) c) #[]
  | .taskRet outs scope locals frame =>
    let outVals ← outs.mapM fun (x, id, t) => do pure (x, ← readSig id, t)
    modify fun s => { s with scope, locals }
    for (x, v, t) in outVals do (assignTo fuel) x v t
    for (_, id) in frame.toList do freeSig id
  | .funRet => pure ()
  | .coverEnd sid n o => blockTrigger (covHooks fuel) sid n o false
  | .forkDone fid =>
    let s ← get
    let fk := s.forks[fid]!
    modify fun s => { s with forks := s.forks.modify fid fun f => { f with finished := f.finished + 1 } }
    let p := s.procs[fk.parent]!
    if p.status == .waiting then
      if let some (.joinK f) := p.stack.head? then
        if f == fid then pushActive (.run fk.parent p.token)
  | .joinK fid =>
    let fk := (← get).forks[fid]!
    let done : Bool := match fk.kind with
      | .join => decide (fk.finished ≥ fk.total)
      | .join_any => decide (fk.finished ≥ 1) || fk.total == 0
      | .join_none => true
    unless done do
      pushK [.joinK fid]
      suspendOn [] #[]
termination_by (fuel, 9)

/-- Does value `v` of type `t` match the pattern `pat` (12.6)?  The pattern
identifiers are bound as local variables of the innermost frame.  `kind`
makes `x` and `z` bits of constant patterns wildcards for `casex` and
`casez` (12.6.1). -/
def patMatch (fuel : Nat) (kind : CaseKind) (v : Val) (t : Ty) (pat : Expr Ann) : SimM Bool := do
  let fuel + 1 := fuel | outOfFuel
  let a := pat.ann
  match pat with
  | .patWild _ => return true
  | .patVar _ n =>
    let id ← allocSig n a.self false v
    addLocal n id
    return true
  | .tagged .. => unsupported "tagged patterns"
  | .pattern _ items =>
    let t := a.self
    let member (f : String) : SimM (Val × Ty) := do
      match t, v with
      | .struct _ _ true _ _, _ =>
        match memberLayout t f with
        | some (off, w, mt) => return (.bv ((v.toBV t.width).extract off w), mt)
        | none => simError s!"no member '{f}'"
      | .struct _ _ false _ _, .strct fs =>
        match memberIndex t f with
        | some (i, mt) => return (fs[i]!, mt)
        | none => simError s!"no member '{f}'"
      | _, _ => simError "structure pattern matched against a non-structure"
    let .struct _ _ _ _ ms := t | simError "structure pattern matched against a non-structure"
    let names := ms.toList.map (·.1)
    let mut ok := true
    let mut i := 0
    for it in items do
      if !ok then break
      let (f, p) := match it with
        | .keyMember _ n p => (n, p)
        | p => (names[i]!, p)
      i := i + 1
      let (mv, mt) ← member f
      ok ← (patMatch fuel kind mv mt p)
    return ok
  -- a constant nested in a structure pattern
  | .matchPat _ (.empty _) p => (patMatch fuel kind v t p)
  | _ =>
    -- a constant expression pattern, evaluated at its common type with `v`
    -- (`matchCtx`)
    let pv ← (eval fuel) pat
    match v, pv with
    | .bv x, .bv y => return caseEqBV kind (x.resize y.w (t.signed && a.final.signed)) y
    | .real x, y => return x == y.toReal a.final.signed
    | x, y => return x == y
termination_by (fuel, 1)

/-- Evaluate a predicate (12.6.2) or a pattern-matching case item label
(12.6.1): the clauses `e` and `e matches p` joined by `&&&`, from left to
right.  As for `&&` (11.4.7), a false clause ends the evaluation and an
unknown one makes the result unknown unless a later one is false.  The
value of `e` is `v` in a case item. -/
def matchPred (fuel : Nat) (kind : CaseKind) (v : Option Val) (c : Expr Ann) : SimM B3 := do
  let fuel + 1 := fuel | outOfFuel
  match c with
  | .guarded _ l r =>
    let lv ← (matchPred fuel kind v l)
    if lv == .f then return .f
    return lv.and (← (matchPred fuel kind none r))
  | .matchPat _ x pat =>
    let val ← match x, v with
      | .empty _, some v => pure v
      | x, _ => (eval fuel) x
    return .ofBool (← (patMatch fuel kind val x.ann.self pat))
  | e => return truthOf (← (eval fuel) e)
termination_by (fuel, 1)

/-- Does case item label `l` match value `v` (12.5, 12.5.1)? -/
def caseMatch (fuel : Nat) (kind : CaseKind) (inside : Bool) (v : Val) (l : Expr Ann) : SimM Bool := do
  if inside then
    match l with
    | .rangeItem _ lo hi =>
      let lv ← (eval fuel) lo
      let hv ← (eval fuel) hi
      match v, lv, hv with
      | .bv x, .bv a, .bv b =>
        let sg := l.ann.final.signed
        return (BV.lt x a sg).not == .t && (BV.lt b x sg).not == .t
      | _, _, _ => return false
    | _ =>
      match v, ← (eval fuel) l with
      | .bv x, .bv y => return x.wildEq (y.resize x.w false) == .t
      | x, y => return x == y
  let lv ← (eval fuel) l
  match v, lv with
  | .bv x, .bv y => return caseEqBV kind x y
  | x, y => return x == y
termination_by (fuel, 1)

/-- Signals read by a statement, excluding the variables it writes
(for `always_comb` and `@*`, 9.2.2.2.1, 9.4.2.2). -/
def stmtReads (fuel : Nat) (s : Stmt Ann) : SimM (List Nat × List Nat) := do
  let fuel + 1 := fuel | outOfFuel
  let lvSigs (e : Expr Ann) : SimM (List Nat) := do
    match ← (try some <$> (lref fuel) e catch _ => pure none) with
    | some r => pure [r.sig]
    | none => pure []
  let lvIdx (e : Expr Ann) : SimM (List Nat) := do
    match e with
    | .select _ b i => return (← (exprSigs fuel) i) ++ (← match b with
        | .ident .. => pure []
        | b => (exprSigs fuel) b)
    | .range _ _ m l => return (← (exprSigs fuel) m) ++ (← (exprSigs fuel) l)
    | .indexed _ _ st _ w => return (← (exprSigs fuel) st) ++ (← (exprSigs fuel) w)
    | _ => return []
  match s with
  | .null | .brk | .cont | .disable _ | .waitFork | .disableFork | .ret _ none | .concurrent _ => return ([], [])
  | .blocking l _ _ r | .nonblocking l _ r =>
    return ((← (exprSigs fuel) r) ++ (← lvIdx l), ← lvSigs l)
  | .expr e _ =>
    match e with
    | .incDec _ _ x => return ([], ← lvSigs x)
    | .assign _ _ l r => return (← (exprSigs fuel) r, ← lvSigs l)
    | .sysCall _ n as => if n.startsWith "$display" || n.startsWith "$write" then
        return (← flatMapM (exprSigs fuel) as, []) else return (← flatMapM (exprSigs fuel) as, [])
    | e => return (← (exprSigs fuel) e, [])
  | .ifStmt _ c t e =>
    let (r1, w1) ← (stmtReads fuel) t
    let (r2, w2) ← match e with
      | some e => (stmtReads fuel) e
      | none => pure ([], [])
    return ((← (exprSigs fuel) c) ++ r1 ++ r2, w1 ++ w2)
  | .caseStmt _ _ _ e items =>
    let mut rs ← (exprSigs fuel) e
    let mut ws := []
    for it in items do
      match it with
      | .mk ls b =>
        rs := rs ++ (← flatMapM (exprSigs fuel) ls)
        let (r, w) ← (stmtReads fuel) b
        rs := rs ++ r; ws := ws ++ w
    return (rs, ws)
  | .randcase items =>
    let mut rs := []
    let mut ws := []
    for it in items do
      match it with
      | .mk ls b =>
        rs := rs ++ (← flatMapM (exprSigs fuel) ls)
        let (r, w) ← (stmtReads fuel) b
        rs := rs ++ r; ws := ws ++ w
    return (rs, ws)
  | .randsequence .. => return ([], [])
  | .block _ _ _ body =>
    let mut rs := []
    let mut ws := []
    for b in body do
      let (r, w) ← (stmtReads fuel) b
      rs := rs ++ r; ws := ws ++ w
    return (rs, ws)
  | .forLoop _ c step body =>
    let (r, w) ← (stmtReads fuel) body
    let cs ← match c with
      | some c => (exprSigs fuel) c
      | none => pure []
    return (cs ++ (← flatMapM (exprSigs fuel) step) ++ r, w)
  | .whileLoop c b | .doWhile b c | .repeatLoop c b | .wait c b =>
    let (r, w) ← (stmtReads fuel) b
    return ((← (exprSigs fuel) c) ++ r, w)
  | .forever b | .timed _ b => (stmtReads fuel) b
  | .procAssign _ l r =>
    return (← match r with | some r => (exprSigs fuel) r | none => pure [], ← lvSigs l)
  | .foreach a _ b =>
    let (r, w) ← (stmtReads fuel) b
    return ((← (exprSigs fuel) a) ++ r, w)
  | .ret _ (some e) | .trigger e | .ntrigger _ e => return (← (exprSigs fuel) e, [])
  | .assertion _ _ _ c pa fa =>
    let (r1, w1) ← match pa with
      | some x => (stmtReads fuel) x
      | none => pure ([], [])
    let (r2, w2) ← match fa with
      | some x => (stmtReads fuel) x
      | none => pure ([], [])
    return ((← (exprSigs fuel) c) ++ r1 ++ r2, w1 ++ w2)
termination_by (fuel, 0)

/-- Sensitivity of `always_comb`: the signals read and not written. -/
def combSens (fuel : Nat) (s : Stmt Ann) : SimM (List Nat) := do
  let (rs, ws) ← (stmtReads fuel) s
  return (rs.filter (!ws.contains ·)).eraseDups
termination_by (fuel, 1)

/-- Execute a statement. -/
def execStmt (fuel : Nat) (s : Stmt Ann) : SimM Unit := do
  match s with
  | .null => pure ()
  | .blocking lhs op ctl rhs =>
    if op == .eq then
      let v ← (eval fuel) rhs
      match ctl with
      | none => (assignTo fuel) lhs v rhs.ann.final
      | some (.delay d) =>
        pushK [.assignK lhs v rhs.ann.final]
        suspendDelay (← (delayValue fuel) d)
      | some (.event evs) =>
        pushK [.assignK lhs v rhs.ann.final]
        (suspendEvents fuel) evs
      | some (.repeat_ n ev) =>
        -- `repeat (n) @ev`: wait for n occurrences of the event (9.4.5)
        let k := ((valInt? (← (eval fuel) n) n.ann.final.signed).getD 0)
        if k ≤ 0 then (assignTo fuel) lhs v rhs.ann.final
        else pushK [.repeatK k.toNat (.timed ev .null), .assignK lhs v rhs.ann.final]
      | some .star => (assignTo fuel) lhs v rhs.ann.final
    else discard ((opAssign fuel) lhs op rhs)
  | .nonblocking lhs ctl rhs =>
    let v ← (eval fuel) rhs
    match ctl with
    | some (.delay d) =>
      let ev ← (nbaEvents fuel) lhs v rhs.ann.final
      let dv ← (delayValue fuel) d
      let t := (← get).time + dv
      for e in ev do schedAt t e
    | some (.event evs) =>
      -- the update is scheduled when the event occurs (9.4.5); the
      -- process continues
      spawnK [.stmt (.timed (.event evs) .null), .nbaK lhs v rhs.ann.final]
    | some (.repeat_ n ev) =>
      let k := ((valInt? (← (eval fuel) n) n.ann.final.signed).getD 0)
      if k ≤ 0 then for e in ← (nbaEvents fuel) lhs v rhs.ann.final do pushNBA e
      else spawnK [.repeatK k.toNat (.timed ev .null), .nbaK lhs v rhs.ann.final]
    | _ => for e in ← (nbaEvents fuel) lhs v rhs.ann.final do pushNBA e
  | .expr e _ => (execExprStmt fuel) e
  | .ifStmt _ c t e =>
    if c.hasMatch then
      -- the pattern identifiers are visible in the true branch (12.6.2)
      pushLocals
      if (← (matchPred fuel .case none c)) == .t then pushK [.stmt t, .popLocals true]
      else
        popLocalsM true
        if let some e := e then pushK [.stmt e]
    else if isTrue (← (eval fuel) c) then pushK [.stmt t]
    else if let some e := e then pushK [.stmt e]
  | .randcase items =>
    -- a branch with probability weight / (sum of the weights) (18.16);
    -- none if all weights are 0
    let mut ws := []
    for it in items do
      match it with
      | .mk ls b =>
        let w ← match ls with
          | [w] => pure (((valInt? (← (eval fuel) w) w.ann.final.signed).getD 0).toNat)
          | _ => pure 0
        ws := ws ++ [(w, b)]
    let total := ws.foldl (· + ·.1) 0
    if total > 0 then
      let mut r := (← nextRandom) % total
      for (w, b) in ws do
        if r < w then pushK [.stmt b]; break
        r := r - w
  | .randsequence .. => unsupported "randsequence"
  | .caseStmt _ k ins e items =>
    if items.any (fun | .mk ls _ => ls.any (·.hasMatch)) then
      -- pattern-matching case statement (12.6.1): the pattern identifiers
      -- of an item are visible in its statement
      let v ← (eval fuel) e
      for it in items do
        match it with
        | .mk ls b =>
          pushLocals
          let mut ok := false
          for l in ls do
            if !ok then ok := (← (matchPred fuel k (some v) l)) == .t
          if ok then
            pushK [.stmt b, .popLocals true]
            return
          popLocalsM true
      if let some b := items.findSome? fun | .mk [] b => some b | _ => none then
        pushK [.stmt b]
      return
    let v ← (eval fuel) e
    let mut chosen : Option (Stmt Ann) := none
    for it in items do
      if chosen.isSome then break
      match it with
      | .mk ls b =>
        for l in ls do
          if chosen.isNone then
            if ← (caseMatch fuel) k ins v l then chosen := some b
    if chosen.isNone then
      chosen := items.findSome? fun | .mk [] b => some b | _ => none
    if let some b := chosen then pushK [.stmt b]
  | .block name none decls body =>
    -- a named block that a block event may name (19.3): `begin` before
    -- its first statement, `end` after its last one, unless it is
    -- disabled
    let (mark, body) := coverMark? body
    let ends := match name with
      | some n => [K.blockEnd n]
      | none => []
    let cend := match mark with
      | some sid => [K.coverEnd sid "" none]
      | none => []
    if decls.isEmpty then
      if let some sid := mark then blockTrigger (covHooks fuel) sid "" none true
      pushK (body.map K.stmt ++ cend ++ ends)
    else
      pushLocals
      (declLocals fuel) decls
      if let some sid := mark then blockTrigger (covHooks fuel) sid "" none true
      pushK (body.map K.stmt ++ cend ++ ends ++ [.popLocals true])
  | .block name (some jk) decls body =>
    let (mark, body) := coverMark? body
    if !decls.isEmpty then
      pushLocals
      (declLocals fuel) decls
    -- a named fork block (19.3): `begin` before its processes start,
    -- `end` when the parent process leaves it (after the join)
    if let some sid := mark then blockTrigger (covHooks fuel) sid "" none true
    let st ← get
    let fid := st.forks.size
    modify fun s => { s with forks := s.forks.push { parent := st.cur, total := body.length, kind := jk } }
    for b in body do
      let pid := (← get).procs.size
      modify fun s => { s with procs := s.procs.push { stack := [.stmt b, .forkDone fid],
                                                       scope := st.scope, locals := st.locals } }
      pushActive (.run pid 0)
    let ends := match name with
      | some n => [K.blockEnd n]
      | none => []
    let ends := match mark with
      | some sid => K.coverEnd sid "" none :: ends
      | none => ends
    pushK ((if jk == .join_none then [] else [K.joinK fid]) ++ ends ++
      (if decls.isEmpty then [] else [.popLocals false]))
  | .forLoop init c step body =>
    pushLocals
    for i in init do
      match i with
      | .decl _ d =>
        let ty := d.ann.self
        let id ← allocSig d.name ty false (defaultVal ty)
        addLocal d.name id
        if let some x := d.init then (writeSig fuel) id (convert (← (eval fuel) x) x.ann.final ty)
      | .assign l r => (assignTo fuel) l (← (eval fuel) r) r.ann.final
    let ok ← match c with
      | some c => do pure (isTrue (← (eval fuel) c))
      | none => pure true
    if ok then pushK [.stmt body, .forK c step body, .popLocals true]
    else pushK [.popLocals true]
  | .whileLoop c b => pushK [.whileK c b]
  | .doWhile b c => pushK [.stmt b, .doWhileK b c]
  | .repeatLoop n b =>
    let k := ((valInt? (← (eval fuel) n) n.ann.final.signed).getD 0)
    pushK [.repeatK (if k < 0 then 0 else k.toNat) b]
  | .forever b => pushK [.foreverK b]
  | .timed ctl body =>
    pushK [.stmt body]
    match ctl with
    | .delay d => suspendDelay (← (delayValue fuel) d)
    | .event evs => (suspendEvents fuel) evs
    | .star => suspendOn (← (combSens fuel) body) #[]
    | .repeat_ .. => simError "repeat event control outside of an intra-assignment timing control"
  | .wait c body => pushK [.waitK c body]
  | .procAssign k lhs rhs => (procAssign fuel) k lhs rhs
  | .ret _ e =>
    if let some e := e then
      let v ← (eval fuel) e
      modify fun s => { s with retVal := some (v, e.ann.final) }
    let ends ← unwind (fun | .funRet | .taskRet .. => true | _ => false) false "return"
    -- a jump statement leaves the named blocks and the task: their end
    -- (19.3)
    for (sid, n, o) in ends do blockTrigger (covHooks fuel) sid n o false
  | .brk =>
    for (sid, n, o) in ← unwind isLoopK true "break" do blockTrigger (covHooks fuel) sid n o false
  | .cont =>
    for (sid, n, o) in ← unwind isLoopK false "continue" do blockTrigger (covHooks fuel) sid n o false
  | .disable n => disableBlock n
  | .waitFork => unsupported "wait fork (9.6.1)"
  | .ntrigger .. => unsupported "nonblocking event trigger ->> (15.5.1)"
  | .disableFork => unsupported "disable fork (9.6.3)"
  | .trigger e =>
    let r ← (lref fuel) e
    let v ← readRef r
    (writeRef fuel) r (.bv ((v.toBV 32).add (BV.ofNat 32 1)))
  | .assertion p k d c pa fa =>
    let ok := isTrue (← (eval fuel) c)
    let isCover := k == .cover || k == .coverSeq
    if d.isDeferred then
      -- a deferred assertion (16.4.1): the report goes to the deferred
      -- assertion report queue of the process
      let act := if ok then pa else if isCover then none else fa
      if act.isSome || (!ok && !isCover) then
        let (act, frame) ← match act with
          | some x => do
            let (x, fr) ← (captureArgs fuel) x
            pure (some x, fr)
          | none => pure (none, {})
        let s ← get
        let r : DReport := { pid := s.cur, final := d == .final, pos := p, fail := !ok,
                             action := act, scope := s.scope, locals := s.locals, frame }
        set { s with deferred := s.deferred.push r }
      return
    match k with
    | .cover | .coverSeq => if ok then if let some x := pa then pushK [.stmt x]
    | _ =>
      if ok then
        if let some x := pa then pushK [.stmt x]
      else
        modify fun s => { s with failures := s.failures + 1 }
        match fa with
        | some x => pushK [.stmt x]
        | none => emit (← severityLine (toString p) "Error" (← get).scope "assertion failed")
  | .concurrent (.mk p .expect ..) =>
    -- `expect` (16.17): block until the single attempt, started at the
    -- next clock tick, succeeds or fails; the assertion resumes the process
    let s ← get
    let some aid := s.expects.get? s!"{s.scope}:{p}" |
      unsupported s!"{p.loc}: expect statement outside of an initial or always procedure, or with an unsupported property (16.17)"
    let pid := s.cur
    let tok := s.procs[pid]!.token + 1
    set { s with procs := s.procs.modify pid fun q => { q with token := tok, status := .waiting },
                 suspended := true,
                 asserts := s.asserts.modify aid fun c => { c with armed := true, waiter := some pid } }
  | .concurrent _ => pure ()
  | .foreach arr vars body =>
    let tuples ← (foreachTuples fuel) arr vars
    pushLocals
    let mut ids := []
    for v in vars do
      if let some n := v then
        let id ← allocSig n Ty.int false (.bv (BV.zero 32))
        addLocal n id
        ids := ids ++ [id]
    pushK [.foreachK ids tuples body, .popLocals true]
termination_by (fuel, 8)

/-- The updates of a nonblocking assignment (10.4.2): the lvalue is
resolved now. -/
def nbaEvents (fuel : Nat) (lhs : Expr Ann) (v : Val) (vty : Ty) : SimM (List Ev) := do
  let fuel + 1 := fuel | outOfFuel
  match lhs with
  | .concat _ es =>
    let total := es.foldl (fun s x => s + x.ann.self.width) 0
    let bv := (v.toBV total).resize total vty.signed
    let mut off := total
    let mut out := []
    for x in es do
      let w := x.ann.self.width
      off := off - w
      out := out ++ (← (nbaEvents fuel) x (.bv (bv.extract off w)) (Ty.bv w false true))
    return out
  | _ =>
    let r ← (lref fuel) lhs
    return [.update r (convert v vty r.ty)]
termination_by (fuel, 0)

/-- The signal denoted by an expression that names a whole signal. -/
def sigOfExpr? (fuel : Nat) (e : Expr Ann) : SimM (Option Nat) := do
  match e with
  | .ident _ s n =>
    match ← resolve s n with
    | some (.sig id) => return some id
    | some _ => return none
    | none =>
      match ← (try (resolveHier fuel) e catch _ => pure HRes.none) with
      | .ent (.sig id) => return some id
      | _ => return none
  | .member _ b _ =>
    if isScopeTy b.ann.self then
      match ← (try (resolveHier fuel) e catch _ => pure HRes.none) with
      | .ent (.sig id) => return some id
      | _ => return none
    else return none
  | _ => return none
termination_by (fuel, 1)

/-- The strength codes of the value of an expression (LSB first): those of
a resolved net or of a bit of it, strong otherwise. -/
def exprCodes (fuel : Nat) (e : Expr Ann) : SimM (Array Nat) := do
  let s ← get
  if !s.ns.netOf.isEmpty then
    match e with
    | .ident .. | .member .. =>
      if let some id ← (sigOfExpr? fuel) e then
        if let some nid := s.ns.netOf.get? id then
          if let some n := s.ns.nets[nid]? then return netCodes s n
    | .select _ b i =>
      if !isScopeTy b.ann.self && b.ann.self.isIntegral then
        if let some id ← (sigOfExpr? fuel) b then
          if let some nid := s.ns.netOf.get? id then
            if let some n := s.ns.nets[nid]? then
              match valInt? (← (eval fuel) i) i.ann.final.signed with
              | some k =>
                match selLayout b.ann.self k with
                | some (off, 1) =>
                  if off ≥ 0 then
                    return #[(netCodes s n)[off.toNat]?.getD scZ]
                | _ => pure ()
              | none => pure ()
    | _ => pure ()
  let v ← (eval fuel) e
  return codesOfBV (v.toBV e.ann.final.width)
termination_by (fuel, 2)

/-- A terminal of a gate as a 1-bit vector. -/
def termBit (fuel : Nat) (t : GTerm) : SimM BV := do
  let v ← (eval fuel) t.e
  match v, t.bit with
  | .bv x, none => if x.w == 1 then return x else return x.extract 0 1
  | _, _ => return (v.toBV t.e.ann.final.width).extract (t.bit.getD 0) 1
termination_by (fuel, 1)

/-- The strength code of a terminal. -/
def termCode (fuel : Nat) (t : GTerm) : SimM Nat := do
  let cs ← (exprCodes fuel) t.e
  return cs[t.bit.getD 0]?.getD scZ
termination_by (fuel, 3)

/-- Write the new values of the nets affected by a change of the drivers
of net `nid` (`Net.resolveNet`). -/
def applyNet (fuel : Nat) (nid : Nat) : SimM Unit := do
  let s ← get
  for (k, r) in resolveNet s nid do
    let some n := (← get).ns.nets[k]? | continue
    match r with
    | .inl v =>
      if n.str.isSome then
        modifyNs fun s => { s with nets := s.nets.modify k fun n => { n with str := none } }
      let old := (← get).vals[n.sig]!
      (writeSigRaw fuel) n.sig (.bv v)
      if old == .bv v && n.str.isSome then (notify fuel) n.sig
    | .inr (cs, stored) =>
      let changed := n.str != some cs
      let mut cap := n.capacitive
      let mut epoch := n.epoch
      if let .trireg _ (some d) := n.kind then
        -- charge decay (28.16.2): from the time the drivers of the net
        -- turn off
        let s ← get
        let now := (List.range n.w).any fun i =>
          n.node[i]?.getD 0 == 0 && drivenCode s n i == scZ && !n.forceMask.testBit i
        if now && !cap then
          epoch := epoch + 1
          schedAt (s.time + d) (.decay k epoch)
        cap := now
      modifyNs fun s => { s with nets := s.nets.modify k fun n =>
        { n with str := some cs, stored, capacitive := cap, epoch } }
      let v := Val.bv (bvOfCodes cs)
      let old := (← get).vals[n.sig]!
      (writeSigRaw fuel) n.sig v
      if old == v && changed then (notify fuel) n.sig
termination_by (fuel, 3)

/-- A new value of a driver of a resolved net. -/
def driveSlot (fuel : Nat) (did : Nat) (v : DV) : SimM Unit := do
  let s ← get
  let some d := s.ns.drivers[did]? | return
  if d.val == v then return
  set { s with ns := { s.ns with drivers := s.ns.drivers.set! did { d with val := v } } }
  (applyNet fuel) d.net
termination_by (fuel, 4)

/-- The value of the right-hand side of a continuous assignment, its
type, and, for a source with strengths, the strength codes of its bits. -/
def evalRhs (fuel : Nat) (ca : CAssign) : SimM (Val × Ty × Option (Array Nat)) := do
  let st := ca.strength
  let s0 := lvlOf st.s0
  let s1 := lvlOf st.s1
  let bit1 : Ty := Ty.logic true false []
  match ca.rhs with
  | .expr e sid => return (← withCtx sid [] ((eval fuel) e), e.ann.final, none)
  | .sig id ty =>
    let v ← readSig id
    let s ← get
    let cs := if st.isDefault && !s.ns.netOf.isEmpty then
        match s.ns.netOf.get? id with
        | some nid => (s.ns.nets[nid]?.bind (·.str))
        | none => none
      else none
    return (v, ty, cs)
  | .gate k ins sid =>
    let bs ← withCtx sid [] (ins.mapM (termBit fuel))
    let b := gateOut4 k bs
    let v : BV := match b with
      | 0 => ⟨1, 0, 0⟩ | 1 => ⟨1, 1, 0⟩ | 3 => ⟨1, 0, 1⟩ | _ => ⟨1, 1, 1⟩
    let cs := if st.isDefault && b < 4 then none else some #[scDrive s0 s1 b]
    return (.bv v, bit1, cs)
  | .sw k d ctl sid =>
    let (dc, cbs) ← withCtx sid [] do
      pure (← (termCode fuel) d, ← ctl.mapM fun c => do pure (bvBit (← (termBit fuel) c) 0))
    let res := k.startsWith "r"
    let c0 := cbs.headD 2
    let c := match k with
      | "nmos" | "rnmos" => mosOut 1 res dc c0
      | "pmos" | "rpmos" => mosOut 0 res dc c0
      | _ => scComb 0 (mosOut 1 res dc c0) (mosOut 0 res dc (cbs[1]?.getD 2))
    return (.bv (bvOfCodes #[c]), bit1, some #[c])
  | .pull one =>
    let c := scDrive s0 s1 (if one then 1 else 0)
    return (.bv (bvOfCodes #[c]), bit1, some #[c])
  | .udp inst ins sid =>
    let bs ← withCtx sid [] (ins.mapM (termBit fuel))
    let ivs := bs.toArray.map fun x => min (bvBit x 0) 2
    let s ← get
    let some u := s.ns.udps[inst]? | return (.bv (BV.allX 1), bit1, none)
    let tbl := s.ns.udpTbls[u.tbl]!
    let out ← if !tbl.sequential then pure (udpComb tbl ivs) else do
      -- the changed inputs, one at a time, in the order of their
      -- changes (29.6)
      let mut stv := u.state
      let mut cur := u.last
      for i in u.order ++ (List.range ivs.size).toArray do
        let old := cur[i]?.getD 2
        if ivs[i]?.getD 2 != old then
          cur := cur.set! i ivs[i]!
          stv := udpStep tbl stv cur i old
      modifyNs fun s => { s with udps := s.udps.modify inst fun u =>
        { u with state := stv, last := cur, fresh := false, order := #[] } }
      pure stv
    if !tbl.sequential then
      modifyNs fun s => { s with udps := s.udps.modify inst fun u => { u with fresh := false } }
    let v : BV := match out with
      | 0 => ⟨1, 0, 0⟩ | 1 => ⟨1, 1, 0⟩ | _ => ⟨1, 1, 1⟩
    let cs := if st.isDefault then none else some #[scDrive s0 s1 (min out 2)]
    return (.bv v, bit1, cs)
  | _ => return (.null, .void, none)
termination_by (fuel, 4)

/-- Update the target of a continuous assignment with the value `v` of
its right-hand side (of type `vty`, with the strength codes `cs`). -/
def assignNow (fuel : Nat) (ca : CAssign) (v : Val) (vty : Ty) (cs : Option (Array Nat)) :
    SimM Unit := do
  let bit1 : Ty := Ty.logic true false []
  match ca.lhs with
  | .expr e sid => withCtx sid [] ((assignTo fuel) e v vty)
  | .sig id ty => (writeSig fuel) id (convert v vty ty)
  | .bitOf e bit sid => withCtx sid [] do
    let r ← (lref fuel) e
    (writeRef fuel) (addBits r bit 1 bit1) (convert v vty bit1)
  | .drv parts sid =>
    for (p, x, dv) in drvValues ca parts v vty cs do
      match p.slot, p.e with
      | some did, _ => (driveSlot fuel) did dv
      | none, some e => withCtx sid [] do
        match p.bit with
        | some b =>
          let r ← (lref fuel) e
          (writeRef fuel) (addBits r b 1 bit1) (.bv x)
        | none => (assignTo fuel) e (.bv x) (Ty.bv p.w false true)
      | none, none => pure ()
  | _ => pure ()
termination_by (fuel, 5)

/-- Evaluate a continuous assignment (10.3), port connection, gate,
switch or UDP instance, and update its target. -/
def runAssign (fuel : Nat) (aid : Nat) : SimM Unit := do
  let fuel + 1 := fuel | outOfFuel
  modify fun s => { s with assigns := s.assigns.modify aid fun c => { c with pending := false } }
  let ca := (← get).assigns[aid]!
  if ca.dead then return
  -- the common case: an expression or signal, without delay or strength
  if ca.delay.isEmpty && ca.netDelay.isEmpty && ca.strength.isDefault then
    match ca.lhs, ca.rhs with
    | .expr e sid, .expr r rsid =>
      let v ← withCtx rsid [] ((eval fuel) r)
      withCtx sid [] ((assignTo fuel) e v r.ann.final)
      return
    | .sig id ty, .expr r rsid =>
      let v ← withCtx rsid [] ((eval fuel) r)
      (writeSig fuel) id (convert v r.ann.final ty)
      return
    | .expr e sid, .gate k ins gsid =>
      if (gateClass? k) != some .enable then
        let bs ← withCtx gsid [] (ins.mapM (termBit fuel))
        withCtx sid [] ((assignTo fuel) e (.bv (BV.gateOut k bs)) (Ty.logic true false []))
        return
    | .expr e sid, .sig id ty =>
      if (← get).ns.netOf.isEmpty then
        let v ← readSig id
        withCtx sid [] ((assignTo fuel) e v ty)
        return
    | _, _ => pure ()
  if let .tranCtl sw ctl sid := ca.rhs then
    let c := bvBit (← withCtx sid [] ((termBit fuel) ctl)) 0
    let s ← get
    let some t := s.ns.trans[sw]? | return
    let en := (t.ctl.map (·.2.2)).getD 1
    let on := if c == en then 1 else if c == 1 - en then 0 else 2
    if on != t.on then
      set { s with ns := { s.ns with trans := s.ns.trans.set! sw { t with on } } }
      if let some (nid, _) := s.ns.nodes[t.a]? then (applyNet fuel) nid
    return
  let s ← get
  let fresh : Bool := match ca.rhs with
    | .udp inst .. => ((s.ns.udps[inst]?).map (·.fresh)).getD false
    | _ => false
  let (v, vty, cs) ← (evalRhs fuel) ca
  if let .pca .. := ca.lhs then
    (applyPCA fuel) aid v vty
    return
  let ctxSid := (ca.lhs.scope? <|> ca.rhs.scope?).getD 0
  let bit1 : Ty := Ty.logic true false []
  let key := (v, cs)
  -- the initial value of a sequential UDP is not delayed (29.7)
  if fresh || (ca.delay.isEmpty && ca.netDelay.isEmpty) then
    if fresh then
      modify fun s => { s with assigns := s.assigns.modify aid fun c =>
        { c with gen := c.gen + 1, sched := none, out := some key } }
    (assignNow fuel) ca v vty cs
    return
  -- inertial delay (10.3.3, 28.16): a propagation of the value that is
  -- already scheduled stays; another one is descheduled, and none is
  -- scheduled for the value last propagated
  if ca.sched == some key then return
  if ca.out == some key then
    modify fun s => { s with assigns := s.assigns.modify aid fun c =>
      { c with gen := c.gen + 1, sched := none } }
    return
  let scalar := vty.width == 1
  let dv := pickDelay (← withCtx ctxSid [] (ca.delay.mapM (delayValue fuel))) v scalar
  -- a net delay is added to the delay of each driver of the net (10.3.3)
  let nd ← if ca.netDelay.isEmpty then pure [] else
    withCtx ca.netDelayScope [] (ca.netDelay.mapM (delayValue fuel))
  let dv := dv + pickDelay nd v scalar
  let mut evs : Array Ev := #[]
  match ca.lhs with
  | .expr e sid =>
    evs := evs ++ (← withCtx sid [] ((nbaEvents fuel) e v vty))
  | .sig id ty => evs := evs.push (.updateSig id (convert v vty ty))
  | .bitOf e bit sid =>
    let r ← withCtx sid [] ((lref fuel) e)
    evs := evs.push (.update (addBits r bit 1 bit1) (convert v vty bit1))
  | .drv parts sid =>
    for (p, x, d) in drvValues ca parts v vty cs do
      match p.slot, p.e with
      | some did, _ => evs := evs.push (.drive did d)
      | none, some e =>
        match p.bit with
        | some b =>
          let r ← withCtx sid [] ((lref fuel) e)
          evs := evs.push (.update (addBits r b 1 bit1) (.bv x))
        | none =>
          evs := evs ++ (← withCtx sid [] ((nbaEvents fuel) e (.bv x) (Ty.bv p.w false true)))
      | none, none => pure ()
  | _ => pure ()
  let gen := ca.gen + 1
  modify fun s => { s with assigns := s.assigns.modify aid fun c =>
    { c with gen, sched := some key } }
  let ev := Ev.delayed aid gen evs
  if dv == 0 then pushInactive ev else schedAt ((← get).time + dv) ev

-- Procedural continuous assignments (10.6)
termination_by (fuel, 5)

/-- The targets of `force`, `release`, `assign` and `deassign`: whole
signals or bits of resolved nets, as `(sig, voff, w, off)`. -/
def pcaTargets (fuel : Nat) (lhs : Expr Ann) (voff : Nat) : SimM (Array (Nat × Nat × Nat × Nat)) := do
  let fuel + 1 := fuel | outOfFuel
  match lhs with
  | .concat _ es =>
    let total := es.foldl (fun s x => s + x.ann.self.width) 0
    let mut off := total
    let mut out := #[]
    for x in es do
      let w := x.ann.self.width
      off := off - w
      out := out ++ (← (pcaTargets fuel) x (voff + off))
    return out
  | _ =>
    let r ← (lref fuel) lhs
    if r.void then return #[]
    match r.path with
    | [] => return #[(r.sig, voff, lhs.ann.self.width, 0)]
    | [.bits o w] =>
      if o < 0 then return #[]
      return #[(r.sig, voff, w, o.toNat)]
    | _ => unsupported "a procedural continuous assignment of an element or member (10.6)"
termination_by (fuel, 0)

/-- Apply the value of a procedural continuous assignment to its targets
that it still owns. -/
def applyPCA (fuel : Nat) (aid : Nat) (v : Val) (vty : Ty) : SimM Unit := do
  let ca := (← get).assigns[aid]!
  let .pca isForce tgts _ := ca.lhs | return
  let total := tgts.foldl (fun n (_, _, w, _) => n + w) 0
  let bv := (v.toBV total).resize total vty.signed
  let mut live := false
  for (sig, voff, w, off) in tgts do
    let s ← get
    let owned := if isForce then (s.ns.forced.get? sig).map (·.1) == some aid
      else s.ns.assigned.get? sig == some aid && !s.ns.forced.contains sig
    unless owned do
      if !isForce && s.ns.assigned.get? sig == some aid then live := true
      continue
    live := true
    let part := bv.extract voff w
    match s.ns.netOf.get? sig with
    | some nid =>
      let some n := s.ns.nets[nid]? | continue
      let fv := (if n.forceVal.w == n.w then n.forceVal else BV.zero n.w).insert off part
      modifyNs fun s => { s with nets := s.nets.modify nid fun n =>
        { n with forceMask := n.forceMask ||| (mask w <<< off), forceVal := fv } }
      (applyNet fuel) nid
    | none =>
      let ty := s.sigs[sig]!.ty
      let nv := if tgts.size == 1 && off == 0 && (s.ns.forced.get? sig).all (·.2.isNone) then
          convert v vty ty
        else .bv ((s.vals[sig]!.toBV ty.width).insert off part)
      (writeSigRaw fuel) sig nv
  unless live do
    modify fun s => { s with assigns := s.assigns.modify aid fun c => { c with dead := true } }
termination_by (fuel, 4)

/-- Re-establish the drivers of a signal that is released (10.6.2). -/
def reestablish (fuel : Nat) (sig : Nat) : SimM Unit := do
  let s ← get
  if let some aid := s.ns.assigned.get? sig then
    if let .expr e sid := s.assigns[aid]!.rhs then
      let v ← withCtx sid [] ((eval fuel) e)
      (applyPCA fuel) aid v e.ann.final
    return
  for aid in (s.ns.sigDrivers.get? sig).getD [] do (runAssign fuel) aid
termination_by (fuel, 6)

/-- `assign`, `deassign`, `force`, `release` (10.6). -/
def procAssign (fuel : Nat) (k : ProcAssignKind) (lhs : Expr Ann) (rhs : Option (Expr Ann)) : SimM Unit := do
  let tgts ← (pcaTargets fuel) lhs 0
  match k, rhs with
  | .force, some r | .assign, some r =>
    let isForce := k == .force
    let s ← get
    let aid := s.assigns.size
    set { s with assigns := s.assigns.push { lhs := .pca isForce tgts s.scope, rhs := .expr r s.scope } }
    for (sig, _, w, off) in tgts do
      let s ← get
      if isForce then
        let whole := off == 0 && w ≥ (s.sigs[sig]!.ty.width) && !s.ns.netOf.contains sig
        let m : Option Nat := if whole then none else
          match s.ns.forced.get? sig with
          | some (_, some m') => some (m' ||| (mask w <<< off))
          | some (_, none) => none
          | none => some (mask w <<< off)
        set { s with ns := { s.ns with forced := s.ns.forced.insert sig (aid, m) } }
      else
        set { s with ns := { s.ns with assigned := s.ns.assigned.insert sig aid } }
    for id in (← (exprSigs fuel) r).eraseDups do
      modify fun s => { s with watchers := s.watchers.modify id fun l => .assign aid :: l }
    (applyPCA fuel) aid (← (eval fuel) r) r.ann.final
  | .release, _ =>
    for (sig, _, w, off) in tgts do
      let s ← get
      let some (aid, m) := s.ns.forced.get? sig | continue
      let bits := mask w <<< off
      let rest : Option Nat := match m with
        | some m' => if (m' ||| bits) ^^^ bits == 0 then none else some ((m' ||| bits) ^^^ bits)
        | none => if off == 0 && w ≥ s.sigs[sig]!.ty.width then none else some (mask s.sigs[sig]!.ty.width ^^^ bits)
      set { s with ns := { s.ns with forced := match rest with
        | some r => s.ns.forced.insert sig (aid, some r)
        | none => s.ns.forced.erase sig } }
      match s.ns.netOf.get? sig with
      | some nid =>
        modifyNs fun s => { s with nets := s.nets.modify nid fun n =>
          { n with forceMask := (n.forceMask ||| bits) ^^^ bits } }
        (applyNet fuel) nid
      | none =>
        -- a net gets the value of its drivers; a variable keeps its value
        -- unless it is continuously assigned (10.6.2)
        if s.sigs[sig]!.isNet then
          if ((s.ns.sigDrivers.get? sig).getD []).isEmpty then
            (writeSigRaw fuel) sig (defaultVal s.sigs[sig]!.ty true)
          else (reestablish fuel) sig
        else (reestablish fuel) sig
  | .deassign, _ =>
    for (sig, _, _, _) in tgts do
      modifyNs fun s => { s with assigned := s.assigned.erase sig }
  | _, none => simError "procedural continuous assignment without a value"
termination_by (fuel, 7)

end

end Fuel

set_option maxHeartbeats 200000
set_option wf.preprocess true

/-! ### Entry points of the interpreter, with the full nesting budget -/

@[inline] def resolveHier := Fuel.resolveHier topFuel
@[inline] def indexIn := Fuel.indexIn topFuel
@[inline] def keyVal := Fuel.keyVal topFuel
@[inline] def eval := Fuel.eval topFuel
@[inline] def hierValue := Fuel.hierValue topFuel
@[inline] def evalBinary := Fuel.evalBinary topFuel
@[inline] def sliceSize := Fuel.sliceSize topFuel
@[inline] def streamPack := Fuel.streamPack topFuel
@[inline] def evalPattern := Fuel.evalPattern topFuel
@[inline] def lref := Fuel.lref topFuel
@[inline] def writeRef := Fuel.writeRef topFuel
@[inline] def assignTo := Fuel.assignTo topFuel
@[inline] def opAssign := Fuel.opAssign topFuel
@[inline] def writeSig := Fuel.writeSig topFuel
@[inline] def writeSigRaw := Fuel.writeSigRaw topFuel
@[inline] def notify := Fuel.notify topFuel
@[inline] def exprSigs := Fuel.exprSigs topFuel
@[inline] def bindArgs := Fuel.bindArgs topFuel
@[inline] def declLocals := Fuel.declLocals topFuel
@[inline] def callFunction := Fuel.callFunction topFuel
@[inline] def runUntilFunRet := Fuel.runUntilFunRet topFuel
@[inline] def callTask := Fuel.callTask topFuel
@[inline] def builtinMethod := Fuel.builtinMethod topFuel
@[inline] def arrayOp := Fuel.arrayOp topFuel
@[inline] def formatArgs := Fuel.formatArgs topFuel
@[inline] def fmtString := Fuel.fmtString topFuel
@[inline] def severityMsg := Fuel.severityMsg topFuel
@[inline] def sysFun := Fuel.sysFun topFuel
@[inline] def sysTask := Fuel.sysTask topFuel
@[inline] def execExprStmt := Fuel.execExprStmt topFuel
@[inline] def delayValue := Fuel.delayValue topFuel
@[inline] def suspendEvents := Fuel.suspendEvents topFuel
@[inline] def foreachTuples := Fuel.foreachTuples topFuel
@[inline] def execK := Fuel.execK topFuel
@[inline] def caseMatch := Fuel.caseMatch topFuel
@[inline] def matchPred := Fuel.matchPred topFuel
@[inline] def patMatch := Fuel.patMatch topFuel
@[inline] def stmtReads := Fuel.stmtReads topFuel
@[inline] def combSens := Fuel.combSens topFuel
@[inline] def execStmt := Fuel.execStmt topFuel
@[inline] def nbaEvents := Fuel.nbaEvents topFuel
@[inline] def sigOfExpr? := Fuel.sigOfExpr? topFuel
@[inline] def exprCodes := Fuel.exprCodes topFuel
@[inline] def termBit := Fuel.termBit topFuel
@[inline] def termCode := Fuel.termCode topFuel
@[inline] def applyNet := Fuel.applyNet topFuel
@[inline] def driveSlot := Fuel.driveSlot topFuel
@[inline] def evalRhs := Fuel.evalRhs topFuel
@[inline] def runAssign := Fuel.runAssign topFuel
@[inline] def assignNow := Fuel.assignNow topFuel
@[inline] def pcaTargets := Fuel.pcaTargets topFuel
@[inline] def applyPCA := Fuel.applyPCA topFuel
@[inline] def reestablish := Fuel.reestablish topFuel
@[inline] def procAssign := Fuel.procAssign topFuel

/-- The functions of the interpreter that the covergroups use
(`CoverRun.lean`). -/
def covHooks : Cov.Hooks := Fuel.covHooks topFuel

/-- The charge of a `trireg` net decays to x (28.16.2): the bits in the
capacitive state become x. -/
def decayNet (nid epoch : Nat) : SimM Unit := do
  let s ← get
  let some n := s.ns.nets[nid]? | return
  if n.epoch != epoch || !n.capacitive then return
  let mut st := n.stored
  for i in [0:n.w] do
    if n.node[i]?.getD 0 == 0 && drivenCode s n i == scZ && !n.forceMask.testBit i then
      if bvBit st i != 3 then st := st.insert i (BV.allX 1)
  modifyNs fun s => { s with nets := s.nets.modify nid fun n => { n with stored := st } }
  applyNet nid


end SV.Sim
