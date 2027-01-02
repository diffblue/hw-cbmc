/-
  Resolution of the drivers of nets (6.6, 28.12–28.15), and of the nets
  connected by bidirectional switches (28.8): pure functions of the
  simulator state.  `Exec.applyNet` writes the results.

  A resolved net combines the values of its drivers bit by bit.  When
  all drivers drive with strong strength and the net type is `wire`,
  `tri`, `wand`, `wor` (or `triand`, `trior`), the combination is done on
  whole vectors with the truth tables of 6.6 (Tables 6-2 to 6-4);
  otherwise each bit is combined from the strength codes of its drivers
  (`Strength.scComb`), with the implicit driver of `tri0`/`tri1` (pull
  strength, 28.15.1) and `supply0`/`supply1` (supply strength,
  28.15.3).

  A net that is an unpacked array or an unpacked structure of integral
  types is resolved as the vector of its bits (`Val.flatten`).

  A `trireg` net (6.6.4) stores the value of each bit: when the drivers
  of a bit drive z, the bit is in the capacitive state and has its stored
  value with the charge strength of the net.

  Bits of resolved nets connected by bidirectional switches form a
  network of nodes.  The value of each node is the fixpoint of combining
  its own drivers with the values of the neighbouring nodes passed
  through the switches that conduct (with the strength reduction of
  28.13 and 28.14, and joined with HiZ through a switch with an x or z
  control).  Nodes whose value is z then share the charges of the
  `trireg` nets among them in the same way (6.6.4.1).
-/
import simulation.State

namespace SV.Sim

open SV

def NetKind.mode : NetKind → Nat
  | .wand => 1
  | .wor => 2
  | _ => 0

/-- The implicit driver of a bit of a net of kind `k` (28.15). -/
def NetKind.implicit : NetKind → Nat
  | .tri0 => mkSC (-5) (-5)
  | .tri1 => mkSC 5 5
  | .supply0 => mkSC (-7) (-7)
  | .supply1 => mkSC 7 7
  | _ => scZ

def NetKind.isTrireg : NetKind → Bool
  | .trireg .. => true
  | _ => false

def NetKind.charge : NetKind → Nat
  | .trireg c _ => c
  | _ => 0

/-- Can the net be resolved bitwise on vectors? -/
def NetKind.plain : NetKind → Bool
  | .wire | .wand | .wor => true
  | _ => false

/-- The current value of a net, as a vector. -/
def netBV (s : State) (n : NetR) : BV :=
  match s.vals[n.sig]? with
  | some v => v.flatten n.ty n.w
  | none => BV.allZ n.w

/-- The current strength codes of a net. -/
def netCodes (s : State) (n : NetR) : Array Nat :=
  match n.str with
  | some cs => cs
  | none => codesOfBV (netBV s n)

/-- The code of a driver at bit `i` of its net, if it drives the bit. -/
@[inline] def Driver.codeAt (d : Driver) (i : Nat) : Option Nat :=
  if i < d.off then none else
  let k := i - d.off
  match d.val with
  | .v x => if k < x.w then some (scDrive 6 6 (bvBit x k)) else none
  | .s cs => cs[k]?

/-- The combination of the drivers of bit `i` of net `n` (without the
charge of a `trireg` and without `force`). -/
def drivenCode (s : State) (n : NetR) (i : Nat) : Nat := Id.run do
  let mode := n.kind.mode
  let mut c := n.kind.implicit
  for did in n.drivers do
    match s.ns.drivers[did]? with
    | some d =>
      match d.codeAt i with
      | some x => c := scComb mode c x
      | none => pure ()
    | none => pure ()
  return c

/-- The resolution of a net whose drivers all drive with strong strength,
on vectors; `none` if the net needs strength codes. -/
def resolveFast (s : State) (n : NetR) : Option BV := Id.run do
  if !n.kind.plain || !n.node.isEmpty then return none
  let mode := n.kind.mode
  let w := n.w
  let mut r := BV.allZ w
  for did in n.drivers do
    let some d := s.ns.drivers[did]? | continue
    match d.val with
    | .v x =>
      -- the driven bits, z elsewhere
      let xw := min x.w (w - min d.off w)
      let m := mask xw <<< d.off
      let full : BV := ⟨w, (x.a % 2 ^ xw) <<< d.off, ((x.b % 2 ^ xw) <<< d.off) ||| (mask w ^^^ m)⟩
      r := resolveBV mode r full
    | .s _ => return none
  if n.forceMask != 0 then
    let fm := n.forceMask
    let keep := mask w ^^^ fm
    r := ⟨w, (r.a &&& keep) ||| (n.forceVal.a &&& fm), (r.b &&& keep) ||| (n.forceVal.b &&& fm)⟩
  return some r

/-- The value of a bit after `force` and the charge of a `trireg`: the
driven code `c`, or for an undriven `trireg` bit its stored value with
the charge strength.  Returns the code and the new stored value. -/
def finishBit (n : NetR) (i : Nat) (c : Nat) : Nat × Nat :=
  if n.forceMask.testBit i then
    let b := bvBit n.forceVal i
    (scDrive 6 6 b, b)
  else if n.kind.isTrireg then
    if c == scZ then
      let b := bvBit n.stored i
      let q := n.kind.charge
      (if b == 3 then scZ else scDrive q q b, b)
    else (c, scBit c)
  else (c, 0)

/-! ### Networks of bidirectional switches -/

/-- The code passed through switch `t` from one of its nodes. -/
def passSw (t : TranSw) (c : Nat) : Nat :=
  let c := match t.kind with
    | 0 => c
    | 1 => scReduce c
    | _ => scReduceR c
  if t.on == 2 then scWithZ c else c

/-- Does the switch conduct (possibly, for an unknown control)? -/
@[inline] def TranSw.conducts (t : TranSw) : Bool := t.on != 0

/-- The nodes connected to `start` by switches, whether they conduct or
not.  Each node is expanded once, and each switch is in the lists
`nodeSw` of its two nodes, so at most `2 * trans.size` nodes are added to
the work list: the rounds are bounded by its initial length plus that. -/
def component (s : State) (start : List Nat) : Array Nat := Id.run do
  let mut seen : Std.HashMap Nat Unit := {}
  let mut out : Array Nat := #[]
  let mut todo := start
  for _ in [0:start.length + 2 * s.ns.trans.size + 1] do
    match todo with
    | [] => break
    | k :: rest =>
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k ()
      out := out.push k
      for sw in (s.ns.nodeSw[k]?.getD []) do
        if let some t := s.ns.trans[sw]? then
          let o := if t.a == k then t.b else t.a
          unless seen.contains o do todo := o :: todo
  return out

/-- The fixpoint of combining the values `own` of the nodes `comp` (by
position) with their neighbours, through the conducting switches among
`active` nodes. -/
def propagate (s : State) (comp : Array Nat) (pos : Std.HashMap Nat Nat) (own : Array Nat)
    (active : Array Bool) : Array Nat := Id.run do
  let mut val := own
  -- the switches inside the component
  let mut sws : Array TranSw := #[]
  let mut seen : Std.HashMap Nat Unit := {}
  for k in comp do
    for sw in (s.ns.nodeSw[k]?.getD []) do
      if seen.contains sw then continue
      seen := seen.insert sw ()
      if let some t := s.ns.trans[sw]? then
        if t.conducts then sws := sws.push t
  let mut rounds := 0
  -- the last round, `rounds = comp.size + 3`, ends the loop
  for _ in [0:comp.size + 3] do
    let mut nv := own
    for t in sws do
      let (some ia, some ib) := (pos.get? t.a, pos.get? t.b) | continue
      if !active[ia]! || !active[ib]! then continue
      let va := val[ia]!
      let vb := val[ib]!
      if va != scZ then nv := nv.set! ib (scComb 0 nv[ib]! (passSw t va))
      if vb != scZ then nv := nv.set! ia (scComb 0 nv[ia]! (passSw t vb))
    rounds := rounds + 1
    if nv == val || rounds > comp.size + 2 then
      val := nv
      break
    val := nv
  return val

/-- The values of the nodes connected to the nodes `start`: for each
node, its net, bit, code and stored value. -/
def resolveNodes (s : State) (start : List Nat) : Array (Nat × Nat × Nat × Nat) := Id.run do
  let comp := component s start
  let mut pos : Std.HashMap Nat Nat := {}
  for (k, i) in comp.zipIdx do pos := pos.insert k i
  let info := comp.map fun k => (s.ns.nodes[k]?.getD (0, 0))
  let own := info.map fun (nid, bit) =>
    match s.ns.nets[nid]? with
    | some n =>
      if n.forceMask.testBit bit then scDrive 6 6 (bvBit n.forceVal bit)
      else drivenCode s n bit
    | none => scZ
  let val := propagate s comp pos own (comp.map fun _ => true)
  -- undriven nodes share the charges of `trireg` nets (6.6.4.1)
  let undriven := val.map (· == scZ)
  let charges := (info.zip undriven).map fun ((nid, bit), u) =>
    if !u then scZ else
    match s.ns.nets[nid]? with
    | some n => (finishBit n bit scZ).1
    | none => scZ
  let val2 := if undriven.any id && charges.any (· != scZ) then
      propagate s comp pos charges undriven
    else charges
  let mut out := #[]
  for i in [0:comp.size] do
    let (nid, bit) := info[i]!
    let some n := s.ns.nets[nid]? | continue
    let c := if undriven[i]! then val2[i]! else val[i]!
    let (c, st) :=
      if n.forceMask.testBit bit then finishBit n bit c
      else if n.kind.isTrireg then
        if undriven[i]! then (c, if c == scZ then bvBit n.stored bit else scBit c)
        else (c, scBit c)
      else (c, 0)
    out := out.push (nid, bit, c, st)
  return out

/-- The new strength codes and stored values of the nets affected by a
change of the drivers of net `nid`.  `.inl v`: a vector (all strong);
`.inr (codes, stored)`. -/
def resolveNet (s : State) (nid : Nat) : Array (Nat × (BV ⊕ (Array Nat × BV))) := Id.run do
  let some n := s.ns.nets[nid]? | return #[]
  if let some v := resolveFast s n then return #[(nid, .inl v)]
  let mut codes : Array Nat := Array.mkEmpty n.w
  let mut stored := n.stored
  let mut starts : List Nat := []
  for i in [0:n.w] do
    let k := n.node[i]?.getD 0
    if k != 0 then
      starts := (k - 1) :: starts
      codes := codes.push scZ
    else
      let (c, st) := finishBit n i (drivenCode s n i)
      codes := codes.push c
      if n.kind.isTrireg then stored := BV.insert stored i (bvOfCodes #[scDrive 6 6 st])
  if starts.isEmpty then return #[(nid, .inr (codes, stored))]
  -- the bits in switch networks, and the other nets of these networks
  let mut res : Std.HashMap Nat (Array Nat × BV) := {}
  res := res.insert nid (codes, stored)
  for (onid, bit, c, st) in resolveNodes s starts do
    let some m := s.ns.nets[onid]? | continue
    let (cs, sv) := match res.get? onid with
      | some x => x
      | none => (netCodes s m, m.stored)
    let cs := cs.set! bit c
    let sv := if m.kind.isTrireg then
        BV.insert sv bit (bvOfCodes #[scDrive 6 6 st]) else sv
    res := res.insert onid (cs, sv)
  return res.toArray.map fun (k, x) => (k, .inr x)

end SV.Sim
