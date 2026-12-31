/-
  The assertions for model checking (`McOpts.asserts`, the EBMC bridge):
  the assertions recorded during the synthesis (`Props.lean`) become
  properties over the signals of the netlist.

  * The property is a tree in JSON (`bridge/README.md`) with the
    operators of sequences and properties (16.7–16.13); its Boolean
    leaves are 1-bit auxiliary signals driven by the lowered expressions
    (the leaves of a concurrent assertion are read in the context of the
    assertion: the signals, and the temporaries of the procedure).
  * The sampled value functions (`$past`, `$rose`, ...) are registers
    (`pastOf`); clocking events are not part of the property: every
    transition of the model is a clock tick, as for the registers.
  * An immediate assertion is the Boolean `enabled → condition`; a
    procedural concurrent assertion (16.14.6) is `enabled |-> property`.
    The instances of one assertion (in an unrolled loop) are conjoined.
  * A local variable with an initial value (a `local input` formal, or
    `int x = e;`) that is not assigned by a match item has the value of
    `e` when the instance starts.  It is supported if each of its uses is
    a fixed number `k` of ticks after the start: then it is `$past(e, k)`
    (`Lv`), or if `e` has the same value at every tick (`steady`).
  * An assertion that uses a construct that is not supported (other local
    variables, match items, a construct that is not synthesized) is
    reported (a warning) and left out.
-/
import synthesis.Lower
import synthesis.Print

namespace SV.Synth

open SV SV.Rtl

namespace PropJ

abbrev PM := ExceptT String SM

def jbool (b : Bool) : String := if b then "true" else "false"

def jobj (fields : List (String × String)) : String :=
  "{" ++ ", ".intercalate (fields.map fun (k, v) => Rtl.jsonStr k ++ ": " ++ v) ++ "}"

def jop (op : String) (args : List String) (extra : List (String × String) := []) : String :=
  jobj ([("op", Rtl.jsonStr op)] ++ extra ++ [("args", Rtl.jsonList args)])

/-- A Boolean leaf: the 1-bit node `n` as an auxiliary signal. -/
def leafNode (n : Nat) : SM String := do
  let s ← wireOf n s!"$prop{(← get).net.sigs.size}"
  return jobj [("op", Rtl.jsonStr "bool"), ("signal", toString s)]

/-- A local variable with an initial value (16.10): the value at the tick
where it is declared, and the number of ticks since then, if fixed. -/
structure Lv where
  name : String
  ty   : Ty
  val  : Agg Nat
  off  : Option Nat

/-- The local variables `d` ticks later (`none`: not a fixed number). -/
def later (d : Option Nat) (lvs : List Lv) : List Lv :=
  lvs.map fun v => { v with off := do return (← v.off) + (← d) }

/-- Does node `i` have the same value at every tick: does it only depend on
constants and on nets that are driven by such nodes?  `idx` has the
drivers of each signal.  The state has the results so far; a node on a
combinational loop is not steady. -/
def steadyNode (net : Net) (idx : Std.HashMap Nat (Array PDrv)) :
    Nat → Nat → StateM (Std.HashMap Nat Bool) Bool
  | 0, _ => return false
  | fuel + 1, i => do
    if let some b := (← get).get? i then return b
    modify (·.insert i false)
    let some nd := net.nodes[i]? | return false
    let r ← match nd.op with
      | .sig s => do
        let mut cover := 0
        let mut ok := true
        for pd in idx.getD s #[] do
          if !ok then break
          match pd.kind with
          | .comb n =>
            cover := cover ||| (mask pd.width <<< pd.lo)
            ok ← steadyNode net idx fuel n
          | _ => ok := false
        -- a bit without a driver is not known to be constant
        pure (ok && cover &&& mask nd.width == mask nd.width)
      | op => op.args.allM (steadyNode net idx fuel)
    modify (·.insert i r)
    return r

/-- Do the nodes `ns` have the same value at every tick? -/
def steady (ns : List Nat) : SM Bool := do
  let s ← get
  let idx := s.pdrvs.foldl (init := {}) fun (m : Std.HashMap Nat (Array PDrv)) pd =>
    m.insert pd.sig ((m.getD pd.sig #[]).push pd)
  return ((ns.allM (steadyNode s.net idx synFuel)).run' {}).run

/-- Lower `e` with `m`, where the local variables that it reads are
temporaries with their values at the current tick. -/
def withLvs (lvs : List Lv) (e : Expr Ann) (m : SM α) : PM α := do
  let ids := e.idents
  let used := lvs.filter fun v => ids.any fun (_, s, n) => s.isNone && n == v.name
  if used.isEmpty then return ← m
  modify fun s => { s with frames := {} :: s.frames }
  for v in used do
    let isC ← (v.val.leaves aggFuel).allM fun n => return (← constOf? n).isSome
    let k ← match v.off, isC with
      | _, true => pure 0
      | some k, _ => pure k
      | none, false =>
        if ← steady (v.val.leaves aggFuel) then pure 0 else
        throw "a local variable read at a varying distance from its initialization (16.10)"
    let some ag ← allocVar aggFuel v.name v.ty false
      | throw s!"a local variable of type '{v.ty}' (16.10)"
    declare v.name (.var ag v.ty)
    discard <| Agg.zipM aggFuel (fun var n => do
      let vi ← varInfo var
      writeLeaf var (.c 0) vi.width (← pastOf n k) true (fresh := true)
      pure 0) ag v.val
  let r ← m
  modify fun s => { s with frames := s.frames.drop 1 }
  return r

/-- A Boolean leaf of an expression. -/
def leaf (lvs : List Lv) (e : Expr Ann) : PM String := do
  let n ← withLvs lvs e do truth (← Lower.cE synFuel e)
  leafNode n

/-- A constant natural number (a delay, a repetition count, a range). -/
def constNat (e : Expr Ann) : PM Nat := do
  match ← Lower.constIntOf synFuel e with
  | some v => if v ≥ 0 then return v.toNat else throw "a negative delay, count or range"
  | none => throw "a non-constant delay, count or range"

/-- The fields `lo` and `hi` of a range: `hi` is missing for a single
value and `"$"` for an unbounded range. -/
def range (r : SRange Ann) : PM (List (String × String)) := do
  let lo ← constNat r.lo
  match r.hi with
  | none => return [("lo", toString lo)]
  | some none => return [("lo", toString lo), ("hi", Rtl.jsonStr "$")]
  | some (some h) =>
    let hi ← constNat h
    if hi < lo then throw "a range with a lower bound greater than the upper bound"
    return [("lo", toString lo), ("hi", toString hi)]

/-- The value of a range with one value. -/
def fixed (r : SRange Ann) : PM (Option Nat) := do
  let lo ← constNat r.lo
  match r.hi with
  | none => return some lo
  | some none => return none
  | some (some h) => return if (← constNat h) == lo then some lo else none

/-- The number of ticks from the start to the end of every match of a
sequence, if it is fixed. -/
def seqLen : Sva Ann → PM (Option Nat)
  | .bool _ => return some 0
  | .delay none r x => do
    let d ← fixed r
    let n ← seqLen x
    return do return (← d) + (← n)
  | .delay (some l) r x => do
    let m ← seqLen l
    let d ← fixed r
    let n ← seqLen x
    return do return (← m) + (← d) + (← n)
  | .rep .consecutive x r => do
    let n ← seqLen x
    let c ← fixed r
    -- an empty match has no end tick
    return do
      let c ← c
      if c == 0 then none else return c * ((← n) + 1) - 1
  | .and_ l r => do
    let m ← seqLen l
    let n ← seqLen r
    return do return max (← m) (← n)
  | .or_ l r => do
    let m ← seqLen l
    let n ← seqLen r
    return if m == n then m else none
  | .intersect l r => do
    let m ← seqLen l
    let n ← seqLen r
    return m <|> n
  | .within _ x | .throughout _ x | .firstMatch x | .clocked _ x | .locals _ x => seqLen x
  | _ => return none

/-- A sequence or property as a tree in JSON, with the local variables
`lvs` at the tick where it starts. -/
def sva (fuel : Nat) (lvs : List Lv) (s : Sva Ann) : PM String := do
  let fuel + 1 := fuel | throw "the property is nested too deeply"
  let go := sva fuel lvs
  let goAt (d : Option Nat) := sva fuel (later d lvs)
  match s with
  | .bool e => leaf lvs e
  | .inst _ n _ => throw s!"the instance of '{n}' with arguments that are not expressions"
  | .delay l r rhs =>
    let lj ← match l with
      | some l => go l
      | none => pure "null"
    let d ← fixed r
    let n ← match l with
      | some l => seqLen l
      | none => pure (some 0)
    let rj ← goAt (do return (← n) + (← d)) rhs
    return jobj ([("op", Rtl.jsonStr "delay"), ("lhs", lj)] ++ (← range r) ++ [("rhs", rj)])
  | .rep k x r =>
    let kind := match k with
      | .consecutive => "star"
      | .goto => "goto"
      | .nonconsecutive => "nonconsecutive"
    if k != .consecutive && !(x matches .bool _) then
      throw "goto and nonconsecutive repetitions of sequences"
    -- the later iterations and the ticks of `[->n]` and `[=n]`
    let once := k == .consecutive && (← fixed r) == some 1
    return jop "rep" [← goAt (if once then some 0 else none) x] ([("kind", Rtl.jsonStr kind)] ++ (← range r))
  | .and_ l r => return jop "and" [← go l, ← go r]
  | .or_ l r => return jop "or" [← go l, ← go r]
  | .intersect l r => return jop "intersect" [← go l, ← go r]
  | .within l r => return jop "within" [← goAt none l, ← go r]
  | .throughout c x =>
    let .bool ce := c | throw "throughout with an operand that is not Boolean"
    return jop "throughout" [← leaf (later none lvs) ce, ← go x]
  | .firstMatch x => return jop "first_match" [← go x]
  -- every transition is a clock tick
  | .clocked t x =>
    -- the condition of `@(... iff c)` restricts the ticks of the clock:
    -- it must not be dropped (9.4.2.3)
    if let .event evs := t then
      if evs.any (·.iff.isSome) then
        throw "clocking events with iff (9.4.2.3)"
    go x
  | .strong x => return jop "strong" [← go x]
  | .weak x => return jop "weak" [← go x]
  | .not_ x => return jop "not" [← go x]
  | .implication o l r =>
    let n ← seqLen l
    return jop "implication" [← go l, ← goAt (n.map (· + if o then 0 else 1)) r] [("overlap", jbool o)]
  | .followedBy o l r =>
    let n ← seqLen l
    return jop "followed_by" [← go l, ← goAt (n.map (· + if o then 0 else 1)) r] [("overlap", jbool o)]
  | .implies l r => return jop "implies" [← go l, ← go r]
  | .iff l r => return jop "iff" [← go l, ← go r]
  | .ifElse c t e =>
    let ej ← match e with
      | some e => pure [← go e]
      | none => pure []
    return jop "if" ([← leaf lvs c, ← go t] ++ ej)
  | .nexttime st n x =>
    let (d, nf) ← match n with
      | some n => do
        let k ← constNat n
        pure (k, [("n", toString k)])
      | none => pure (1, [])
    return jop "nexttime" [← goAt (some d) x] ([("strong", jbool st)] ++ nf)
  | .always st r x =>
    let (d, rf) ← match r with
      | some r => pure (← fixed r, ← range r)
      | none => pure (none, [])
    return jop "always" [← goAt d x] ([("strong", jbool st)] ++ rf)
  | .eventually st r x =>
    let (d, rf) ← match r with
      | some r => pure (← fixed r, ← range r)
      | none => pure (none, [])
    return jop "eventually" [← goAt d x] ([("strong", jbool st)] ++ rf)
  | .until st o l r => return jop "until" [← goAt none l, ← goAt none r] [("strong", jbool st), ("with", jbool o)]
  | .abort acc sync c x =>
    return jop "abort" [← leaf (later none lvs) c, ← go x] [("accept", jbool acc), ("sync", jbool sync)]
  | .matchItems .. => throw "sequence match items (16.10, 16.11)"
  | .locals ds x =>
    let mut lvs := lvs
    for d in ds do
      if let .var _ _ _ xs := d then
        for v in xs do
          -- a variable without an initial value is only read after an
          -- assignment (F.5.4), which is a match item
          let some e := v.init | continue
          let ty := v.ann.self
          let ag ← withLvs lvs e (Lower.cA synFuel e)
          let val ← match ag with
            | .leaf n => do
              let some i := ty.intInfo? | throw s!"a local variable of type '{ty}' (16.10)"
              pure (.leaf (← resize n i.width e.ann.final.signed))
            | ag => pure ag
          lvs := { name := v.name, ty, val, off := some 0 } :: lvs
    sva fuel lvs x

/-- The 1-bit node of the first event of a clocking event, for the
registers of `$past`. -/
def clockNode (t : Option (Timing Ann)) : SM (Option Nat) := do
  match t with
  | some (.event (ev :: _)) =>
    let n ← Lower.cE synFuel ev.e
    let b ← if (← wOf n) == 1 then pure n else mk (.extract n 0) 1
    if ev.edge matches some .negedge then return some (← notN b)
    return some b
  | _ => return none

/-- The property of a recorded assertion, or why it is not supported. -/
def lowerRec (r : PropRec) : SM (Except String String) := do
  match r.src with
  | .bad why => return .error why
  | .imm _ n =>
    let c ← if ← isConst1 r.guard then pure n else do orN (← notN r.guard) n
    return .ok (← leafNode c)
  | .conc c env frames =>
    let .mk _ k _ clock dis prop _ _ := c
    if k == .expect then return .error "expect statements (16.17)"
    -- the condition of `@(... iff c)` restricts the ticks of the clock:
    -- it must not be dropped (9.4.2.3)
    if let some (.event evs) := clock then
      if evs.any (·.iff.isSome) then
        return .error "clocking events with iff (9.4.2.3)"
    -- the context of the assertion
    let s0 ← get
    let fresh ← freshPSt
    modify fun s => { s with cur := r.scope, inst := r.inst, pos := r.pos, frames,
                             p := { fresh with env }, inProc := true, inAssert := true,
                             blocks := r.blocks }
    let clk ← clockNode clock
    modify fun s => { s with propClock := clk }
    let d0 := (← get).diags.size
    let res ← (do
        let pj ← sva synFuel [] prop
        let pj ← if ← isConst1 r.guard then pure pj
          else pure (jop "implication" [← leafNode r.guard, pj] [("overlap", "true")])
        match dis with
        | some d => do
          let dn ← truth (← Lower.cE synFuel d)
          return jop "disable_iff" [← leafNode dn, pj]
        | none => return pj : PM String).run
    let errs ← takeErrors d0
    modify fun s => { s with cur := s0.cur, inst := s0.inst, pos := s0.pos, frames := s0.frames,
                             p := s0.p, inProc := s0.inProc, inAssert := false, propClock := none,
                             blocks := s0.blocks }
    match errs, res with
    | some why, _ => return .error why
    | none, .error why => return .error why
    | none, .ok j => return .ok j

end PropJ

/-- The kind of a property for EBMC. -/
def kindName : AssertKind → String
  | .assume | .restrict => "assume"
  | .cover | .coverSeq => "cover"
  | _ => "assert"

/-- Translate the recorded assertions into properties (`SynSt.propOuts`);
the assertions that are not supported are reported. -/
def processProps : SM Unit := do
  let recs := (← get).props
  -- the instances of each assertion, in the order of the first one
  let mut order : Array String := #[]
  let mut groups : Std.HashMap String (Array PropRec) := {}
  for r in recs do
    match groups.get? r.name with
    | some g => groups := groups.insert r.name (g.push r)
    | none =>
      order := order.push r.name
      groups := groups.insert r.name #[r]
  let top := (← get).topName
  for name in order do
    let g := (groups.get? name).getD #[]
    let some r0 := g[0]? | continue
    let mut parts : Array String := #[]
    let mut bad : Option String := none
    -- the immediate assertions of a group: one condition
    let mut immCond : Option Nat := none
    for r in g do
      match r.src with
      | .imm _ n =>
        let c ← if ← isConst1 r.guard then pure n else do orN (← notN r.guard) n
        immCond ← match immCond with
          | some c0 => some <$> andN c0 c
          | none => pure (some c)
      | _ =>
        match ← PropJ.lowerRec r with
        | .ok j => parts := parts.push j
        | .error why => if bad.isNone then bad := some why
    if let some c := immCond then parts := parts.push (← PropJ.leafNode c)
    match bad, parts.toList with
    | some why, _ =>
      modify fun s => { s with inst := r0.inst, pos := r0.pos }
      swarn s!"the {kindName r0.kind} '{top}.{name}' is not supported ({why}): ignored"
    | none, [] => pure ()
    | none, p :: ps =>
      let json := ps.foldl (fun acc q => PropJ.jop "and" [acc, q]) p
      let out : PropOut := { name, kind := kindName r0.kind, initial := r0.initial,
                             desc := r0.desc, json, pos := r0.pos }
      modify fun s => { s with propOuts := s.propOuts.push out }

end SV.Synth
