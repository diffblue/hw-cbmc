/-
  A cycle-based evaluator of the RTL netlist, for validation.

  * `schedule` orders the nodes and the combinational drivers
    topologically (Kahn's algorithm); a read of bits of a signal
    (`extract` of a `sig` node) depends only on the drivers of those bits.
    The vertices that cannot be ordered are on or after a combinational
    loop.
  * `settle` evaluates the combinational logic, updates the latches
    (transparent while enabled), and fires the registers whose clock had
    the edge, or one of whose asynchronous controls became active, since
    the previous evaluation; all registers that fire take their new value
    at once, and this repeats until nothing changes.

  A stimulus is a text with one command per line:

    set NAME BITS      set signal NAME (an input, or the state of a register
                       or latch) to the binary value BITS
    init               evaluate without firing registers (the start state)
    settle             evaluate, firing the registers with an edge
    print NAME...      print a line `NAME=BITS ...` with the values
    # ...              a comment
-/
import synthesis.Rtl
import Std.Data.HashMap

namespace SV.Rtl

/-- The evaluation order: vertex `i < nodes.size` is node `i`, vertex
`nodes.size + k` the `k`-th driver (combinational ones only).  Returns
the order and the vertices that are not ordered. -/
def schedule (d : Design) : Array Nat × Array Nat := Id.run do
  let n := d.nodes.size
  let nv := n + d.drivers.size
  -- the combinational drivers of each signal
  let mut combOf : Array (Array Nat) := Array.replicate d.sigs.size #[]
  for k in [0:d.drivers.size] do
    let dr := d.drivers[k]!
    if dr.kind matches .comb _ then
      if dr.sig < combOf.size then combOf := combOf.modify dr.sig (·.push k)
  let mut succ : Array (Array Nat) := Array.replicate nv #[]
  let mut indeg : Array Nat := Array.replicate nv 0
  for i in [0:n] do
    let nd := d.nodes[i]!
    let deps : Array Nat := match nd.op with
      | .sig s => (combOf[s]?.getD #[]).map (n + ·)
      | .extract a lo =>
        match ((d.nodes[a]?).map Node.op) with
        | some (.sig s) =>
          ((combOf[s]?.getD #[]).filter fun k =>
            let dr := d.drivers[k]!
            dr.lo < lo + nd.width && lo < dr.lo + dr.width).map (n + ·)
        | _ => #[a]
      | op => op.args.toArray
    for u in deps do
      if u < nv then
        succ := succ.modify u (·.push i)
        indeg := indeg.modify i (· + 1)
  for k in [0:d.drivers.size] do
    if let .comb x := d.drivers[k]!.kind then
      if x < n then
        succ := succ.modify x (·.push (n + k))
        indeg := indeg.modify (n + k) (· + 1)
  let mut queue : Array Nat := #[]
  for v in [0:nv] do
    if indeg[v]! == 0 then queue := queue.push v
  let mut head := 0
  -- each vertex enters the queue once
  for _ in [0:nv] do
    if head < queue.size then
      let v := queue[head]!
      head := head + 1
      for w in succ[v]! do
        indeg := indeg.modify w (· - 1)
        if indeg[w]! == 0 then queue := queue.push w
  let mut done : Array Bool := Array.replicate nv false
  for v in queue do done := done.set! v true
  let rest := (List.range nv).filter (fun v => !done[v]!) |>.toArray
  return (queue, rest)

/-- The operands of a concatenation node, least significant first, with
their offsets. -/
def concatParts (d : Design) (as : List Nat) : List (Nat × Nat) :=
  (as.reverse.foldl (fun (acc, lo) a =>
    let w := ((d.nodes[a]?).map Node.width).getD 0
    (acc ++ [(a, lo)], lo + w)) ([], 0)).1

/-- The width of node `x` of `ns`. -/
def nodeW (ns : Array Node) (x : Nat) : Nat := ((ns[x]?).map Node.width).getD 0

/-- The parts that cover the bits `[s, t)` of a value with the parts `ps`
(least significant first): the part containing bit `s`, or an `extract`
of it (appended to `ns`), and the end of that part. -/
def partAt (ns : Array Node) (ps : Array (Nat × Nat)) (s t : Nat) : Array Node × Nat :=
  match ps.find? (fun (p, o) => o ≤ s && s < o + nodeW ns p) with
  | some (p, o) =>
    if s == o && t == o + nodeW ns p then (ns, p)
    else (ns.push { op := .extract p (s - o), width := t - s }, ns.size)
  | none => (ns, 0)

/-- The decompositions that `valueParts` found, by node. -/
abbrev PartsCache := Std.HashMap Nat (Option (Array (Nat × Nat)))

/-- A decomposition of node `y` into parts `(node, offset)`, least
significant first, covering all bits: the operands of a concatenation
(or their parts),
the parts of the operands that bits of an `extract` cover, and for a
multiplexer one of whose operands decomposes, a multiplexer per part of
the common refinement of the decompositions of both operands (new
`extract` and `mux` nodes are appended to the nodes); a part that is the
same in both operands does not depend on the condition.  Each node is
decomposed once (`PartsCache`), so that the work is linear in the size of
the netlist. -/
def valueParts (fuel : Nat) (y : Nat) :
    StateM (Array Node × PartsCache) (Option (Array (Nat × Nat))) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    if let some r := (← get).2.get? y then return r
    let ns := (← get).1
    let r ← match (ns[y]?).map Node.op with
      | some (.concat as) =>
        let d : Design := { name := "", nodes := ns }
        -- the operands that decompose are replaced by their parts
        let mut out : Array (Nat × Nat) := #[]
        for (p, o) in concatParts d as do
          match ← valueParts fuel p with
          | some qs => out := out ++ qs.map fun (q, o') => (q, o + o')
          | none => out := out.push (p, o)
        pure (some out)
      | some (.extract z e) =>
        let w := nodeW ns y
        match ← valueParts fuel z with
        | none => pure none
        | some ps =>
          let mut out : Array (Nat × Nat) := #[]
          for (p, o) in ps do
            let ns := (← get).1
            let wp := nodeW ns p
            let s := max e o
            let t := min (e + w) (o + wp)
            if s < t then
              if s == o && t == o + wp then out := out.push (p, s - e)
              else
                modify fun (ns, c) => (ns.push { op := .extract p (s - o), width := t - s }, c)
                out := out.push (ns.size, s - e)
          pure (some out)
      | some (.mux c a b) =>
        let pa ← valueParts fuel a
        let pb ← valueParts fuel b
        if pa.isNone && pb.isNone then pure none else
        let ns := (← get).1
        let pa := pa.getD #[(a, 0)]
        let pb := pb.getD #[(b, 0)]
        let w := nodeW ns y
        -- the boundaries of the parts of both operands
        let cuts := ((pa.map (·.2) ++ pb.map (·.2)).push w).qsort (· < ·)
        let mut out : Array (Nat × Nat) := #[]
        let mut s := 0
        for t in cuts do
          if s < t && t ≤ w then
            let ns := (← get).1
            let (ns, xa) := partAt ns pa s t
            let (ns, xb) := partAt ns pb s t
            if xa == xb || ns[xa]? == ns[xb]? then
              modify fun (_, m) => (ns, m)
              out := out.push (xa, s)
            else
              modify fun (_, m) => (ns.push { op := .mux c xa xb, width := t - s }, m)
              out := out.push (ns.size, s)
            s := t
        pure (some out)
      | _ => pure none
    modify fun (ns, c) => (ns, c.insert y r)
    return r

/-- The parts of a value: the combinational drivers whose value
decomposes (`valueParts`) are split into drivers of the parts, so that
the schedule and the check for combinational loops see the bits of each
part separately (an aggregate assembled from members of other aggregates,
7.2). -/
def splitValue (fuel : Nat) (orig : Nat) (sig lo x : Nat) :
    StateM (Array Node × PartsCache) (Array Driver) := do
  let whole := fun (ns : Array Node) =>
    #[({ sig, lo, width := nodeW ns x, kind := .comb x } : Driver)]
  match fuel with
  | 0 => return whole (← get).1
  | fuel + 1 =>
    match ← valueParts 32 x with
    | some ps =>
      if ps.isEmpty || ps.any (·.1 == x) then return whole (← get).1
      -- the new nodes of the parts (`extract`, `mux`) are already split as
      -- far as their operands are
      let mut ds : Array Driver := #[]
      for (p, off) in ps do
        if p < orig then ds := ds ++ (← splitValue fuel orig sig (lo + off) p)
        else ds := ds.push { sig, lo := lo + off, width := nodeW (← get).1 p, kind := .comb p }
      return ds
    | none => return whole (← get).1

/-- `d` with the combinational drivers split by `splitValue`. -/
def splitDrivers (d : Design) : Design := Id.run do
  let orig := d.nodes.size
  let mut st : Array Node × PartsCache := (d.nodes, {})
  let mut out : Array Driver := #[]
  for dr in d.drivers do
    match dr.kind with
    | .comb x =>
      let (ds, st') := (splitValue 32 orig dr.sig dr.lo x).run st
      st := st'
      out := out ++ ds
    | _ => out := out.push dr
  return { d with nodes := st.1, drivers := out }

/-- The names of the signals driven by the drivers that are on or after a
combinational loop. -/
def loopSignals (d : Design) (rest : Array Nat) : List String :=
  let n := d.nodes.size
  (rest.toList.filterMap fun v =>
    if v ≥ n then (d.drivers[v - n]?.bind fun dr => d.sigs[dr.sig]?.map (·.name)) else none).eraseDups

structure SimState where
  sig : Array Nat
  node : Array Nat
  /-- per driver: the previous values of the clock and the asynchronous
  controls (registers only) -/
  prev : Array (List Nat)
  /-- the values of the signals in the previous state (`held` nodes): those
  at the start of the evaluation step -/
  held : Array Nat := #[]

def setSlice (old lo w v : Nat) : Nat :=
  let m := mask w <<< lo
  (old &&& (mask (lo + w + old.log2 + 1) ^^^ m)) ||| ((v % 2 ^ w) <<< lo)

def getSlice (v lo w : Nat) : Nat := (v >>> lo) % 2 ^ w

structure Sim where
  d : Design
  order : Array Nat
  rest : Array Nat
  st : SimState

def Sim.init (d : Design) : Sim :=
  let d := splitDrivers d
  let (order, rest) := schedule d
  let sig := Id.run do
    let mut sv : Array Nat := Array.replicate d.sigs.size 0
    for dr in d.drivers do
      if let some v := dr.init then
        sv := sv.modify dr.sig fun o => setSlice o dr.lo dr.width v
    return sv
  { d, order, rest, st := { sig, node := Array.replicate d.nodes.size 0,
                            prev := Array.replicate d.drivers.size [] } }

def Sim.evalVertex (s : Sim) (st : SimState) (v : Nat) : SimState :=
  let n := s.d.nodes.size
  if v < n then
    let nd := s.d.nodes[v]!
    let val := match nd.op with
      | .extract a lo =>
        match ((s.d.nodes[a]?).map Node.op) with
        | some (.sig sg) => getSlice (st.sig[sg]?.getD 0) lo nd.width
        | _ => evalOp nd.width nd.op (fun j => st.node[j]?.getD 0) (widthIn s.d.nodes)
            (fun sg => st.sig[sg]?.getD 0) (fun sg => st.held[sg]?.getD 0)
      | op => evalOp nd.width op (fun j => st.node[j]?.getD 0) (widthIn s.d.nodes)
          (fun sg => st.sig[sg]?.getD 0) (fun sg => st.held[sg]?.getD 0)
    { st with node := st.node.set! v val }
  else
    let dr := s.d.drivers[v - n]!
    match dr.kind with
    | .comb x => { st with sig := st.sig.modify dr.sig fun o => setSlice o dr.lo dr.width (st.node[x]?.getD 0) }
    | _ => st

/-- Evaluate the combinational logic (the vertices after a loop in index
order, as far as possible). -/
def Sim.evalComb (s : Sim) (st : SimState) : SimState :=
  let st := s.order.foldl s.evalVertex st
  s.rest.foldl s.evalVertex st

/-- The trigger values of a register: the clock and the controls. -/
def trigVals (st : SimState) (dr : Driver) : List Nat :=
  match dr.kind with
  | .reg c _ _ as => (st.node[c]?.getD 0 % 2) :: as.map fun a => st.node[a.cond]?.getD 0 % 2
  | _ => []

/-- The maximum number of evaluation rounds of one `settle`. -/
def maxRounds : Nat := 1000

/-- Evaluate to a stable state; with `edges`, registers fire. -/
def Sim.settle (s : Sim) (edges : Bool) : Sim × Bool := Id.run do
  let mut st := { s.st with held := s.st.sig }
  let mut stable := false
  for _ in [0:maxRounds] do
    if stable then break
    st := s.evalComb st
    let mut changed := false
    -- latches
    for dr in s.d.drivers do
      if let .latch en x := dr.kind then
        let q := getSlice (st.sig[dr.sig]!) dr.lo dr.width
        let ev := st.node[en]?.getD 0
        let dv := st.node[x]?.getD 0
        let new := if widthIn s.d.nodes en == 1 && dr.width != 1 then (if ev % 2 == 1 then dv else q)
          else (ev &&& dv) ||| ((mask dr.width ^^^ ev) &&& q)
        if new != q then
          st := { st with sig := st.sig.modify dr.sig fun o => setSlice o dr.lo dr.width new }
          changed := true
    if changed then continue
    -- registers
    let mut updates : Array (Nat × Nat × Nat × Nat) := #[]
    for k in [0:s.d.drivers.size] do
      let dr := s.d.drivers[k]!
      if let .reg c pos x as := dr.kind then
        let now := trigVals st dr
        let prev := st.prev[k]!
        st := { st with prev := st.prev.set! k now }
        if !edges || prev.isEmpty then continue
        let clkNow := (st.node[c]?.getD 0) % 2
        let clkPrev := prev.headD clkNow
        let clkEdge := if pos then clkPrev == 0 && clkNow == 1 else clkPrev == 1 && clkNow == 0
        let actives := as.map fun a => ((st.node[a.cond]?.getD 0) % 2 == 1) == a.high
        let prevActs := (prev.drop 1).zip as |>.map fun (p, a) => (p == 1) == a.high
        let arstEdge := (actives.zip prevActs).any fun (n, p) => n && !p
        if clkEdge || arstEdge then
          let new := match (as.zip actives).find? (·.2) with
            | some (a, _) => some (st.node[a.val]?.getD 0)
            | none => if clkEdge then some (st.node[x]?.getD 0) else none
          if let some v := new then
            let q := getSlice (st.sig[dr.sig]!) dr.lo dr.width
            if v % 2 ^ dr.width != q then updates := updates.push (dr.sig, dr.lo, dr.width, v)
    for (sg, lo, w, v) in updates do
      st := { st with sig := st.sig.modify sg fun o => setSlice o lo w v }
    if updates.isEmpty then stable := true
  return ({ s with st }, stable)

def bitsText (v w : Nat) : String :=
  String.ofList ((List.range w).reverse.map fun i => if v.testBit i then '1' else '0')

def parseBits (s : String) : Option Nat :=
  s.foldl (fun acc c => acc.bind fun a =>
    if c == '0' then some (2 * a) else if c == '1' then some (2 * a + 1) else none) (some 0)

/-- Run a stimulus (see above); returns the output lines, or an error. -/
def runStimulus (d : Design) (text : String) : Except String (Array String) := do
  let names : Std.HashMap String Nat := (List.range d.sigs.size).foldl
    (fun m i => m.insert d.sigs[i]!.name i) {}
  let mut sim := Sim.init d
  let mut out : Array String := #[]
  let mut lineNo := 0
  for line in text.splitOn "\n" do
    lineNo := lineNo + 1
    let ws := (line.splitOn " ").filter (· != "")
    match ws with
    | [] => pure ()
    | w :: _ =>
      if w.startsWith "#" then continue
      match ws with
      | ["set", n, v] =>
        let some i := names.get? n | throw s!"line {lineNo}: unknown signal '{n}'"
        let some x := parseBits v | throw s!"line {lineNo}: bad value '{v}'"
        let wd := (d.sigs[i]! : Signal).width
        sim := { sim with st := { sim.st with sig := sim.st.sig.set! i (x % 2 ^ wd) } }
      | ["init"] =>
        let (s', _) := sim.settle false
        sim := s'
      | ["settle"] =>
        let (s', ok) := sim.settle true
        sim := s'
        if !ok then out := out.push "# not stable"
      | "print" :: ns =>
        let mut parts : Array String := #[]
        for n in ns do
          match names.get? n with
          | some i => parts := parts.push s!"{n}={bitsText (sim.st.sig[i]!) (d.sigs[i]! : Signal).width}"
          | none => parts := parts.push s!"{n}=?"
        out := out.push (" ".intercalate parts.toList)
      | _ => throw s!"line {lineNo}: unknown command '{line}'"
  return out

end SV.Rtl
