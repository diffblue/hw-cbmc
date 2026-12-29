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
  * An immediate assertion or assumption is the Boolean `enabled →
    condition`; a procedural concurrent one (16.14.6) is `enabled |->
    property`.  The instances of one assertion (in an unrolled loop) are
    conjoined.
  * A cover statement is only attempted when it is executed (16.3,
    16.14.6): an immediate one is the Boolean `enabled && condition`, a
    procedural concurrent one is `enabled #-# property`, the dual of the
    implication (16.12.9), or the sequence `enabled ##0 sequence` if the
    property is a sequence.  It is covered when one of its instances is:
    the instances are disjoined.
  * An assertion that uses a construct that is not supported (local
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

/-- A Boolean leaf of an expression. -/
def leaf (e : Expr Ann) : PM String := do
  let n ← truth (← Lower.cE synFuel e)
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

/-- A sequence or property as a tree in JSON. -/
def sva (fuel : Nat) (s : Sva Ann) : PM String := do
  let fuel + 1 := fuel | throw "the property is nested too deeply"
  let go := sva fuel
  match s with
  | .bool e => leaf e
  | .inst _ n _ => throw s!"the instance of '{n}' with arguments that are not expressions"
  | .delay l r rhs =>
    let lj ← match l with
      | some l => go l
      | none => pure "null"
    return jobj ([("op", Rtl.jsonStr "delay"), ("lhs", lj)] ++ (← range r) ++ [("rhs", ← go rhs)])
  | .rep k x r =>
    let kind := match k with
      | .consecutive => "star"
      | .goto => "goto"
      | .nonconsecutive => "nonconsecutive"
    if k != .consecutive && !(x matches .bool _) then
      throw "goto and nonconsecutive repetitions of sequences"
    return jop "rep" [← go x] ([("kind", Rtl.jsonStr kind)] ++ (← range r))
  | .and_ l r => return jop "and" [← go l, ← go r]
  | .or_ l r => return jop "or" [← go l, ← go r]
  | .intersect l r => return jop "intersect" [← go l, ← go r]
  | .within l r => return jop "within" [← go l, ← go r]
  | .throughout c x =>
    let .bool ce := c | throw "throughout with an operand that is not Boolean"
    return jop "throughout" [← leaf ce, ← go x]
  | .firstMatch x => return jop "first_match" [← go x]
  -- every transition is a clock tick
  | .clocked _ x => go x
  | .strong x => return jop "strong" [← go x]
  | .weak x => return jop "weak" [← go x]
  | .not_ x => return jop "not" [← go x]
  | .implication o l r => return jop "implication" [← go l, ← go r] [("overlap", jbool o)]
  | .followedBy o l r => return jop "followed_by" [← go l, ← go r] [("overlap", jbool o)]
  | .implies l r => return jop "implies" [← go l, ← go r]
  | .iff l r => return jop "iff" [← go l, ← go r]
  | .ifElse c t e =>
    let ej ← match e with
      | some e => pure [← go e]
      | none => pure []
    return jop "if" ([← leaf c, ← go t] ++ ej)
  | .nexttime st n x =>
    let nf ← match n with
      | some n => pure [("n", toString (← constNat n))]
      | none => pure []
    return jop "nexttime" [← go x] ([("strong", jbool st)] ++ nf)
  | .always st r x =>
    let rf ← match r with
      | some r => range r
      | none => pure []
    return jop "always" [← go x] ([("strong", jbool st)] ++ rf)
  | .eventually st r x =>
    let rf ← match r with
      | some r => range r
      | none => pure []
    return jop "eventually" [← go x] ([("strong", jbool st)] ++ rf)
  | .until st o l r => return jop "until" [← go l, ← go r] [("strong", jbool st), ("with", jbool o)]
  | .abort acc sync c x =>
    return jop "abort" [← leaf c, ← go x] [("accept", jbool acc), ("sync", jbool sync)]
  | .matchItems .. => throw "sequence match items (16.10, 16.11)"
  | .locals .. => throw "local variables of sequences and properties (16.10)"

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

/-- Is this a cover statement, as opposed to an assertion or an
assumption? -/
def isCover (k : AssertKind) : Bool := k == .cover || k == .coverSeq

/-- The condition `n` of an immediate assertion with its enabling
condition `guard` (16.3): an assertion or assumption holds unless the
statement is executed and the condition is false; a cover statement is
covered when the statement is executed and the condition is true. -/
def immediate (cover : Bool) (guard n : Nat) : SM Nat := do
  if ← isConst1 guard then return n
  if cover then andN guard n else orN (← notN guard) n

/-- The property of a recorded assertion, or why it is not supported. -/
def lowerRec (r : PropRec) : SM (Except String String) := do
  match r.src with
  | .bad why => return .error why
  | .imm _ n =>
    return .ok (← leafNode (← immediate (isCover r.kind) r.guard n))
  | .conc c env frames =>
    let .mk _ k _ clock dis prop _ _ := c
    if k == .expect then return .error "expect statements (16.17)"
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
        let pj ← sva synFuel prop
        -- There is an attempt when the statement is executed (16.14.6):
        -- an assertion or assumption holds unless there is an attempt
        -- that fails; a cover statement needs an attempt that passes.
        let pj ← if ← isConst1 r.guard then pure pj
          else if isCover k && prop.isSeq then
            -- `enabled ##0 sequence`, which is `enabled #-# sequence`
            -- (16.12.9), remains a sequence: the disable condition of a
            -- cover statement then applies to the cycles of each match
            pure (jobj [("op", Rtl.jsonStr "delay"), ("lhs", ← leafNode r.guard),
                        ("lo", "0"), ("rhs", pj)])
          else
            let op := if isCover k then "followed_by" else "implication"
            pure (jop op [← leafNode r.guard, pj] [("overlap", "true")])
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
    -- An assertion holds if all its instances do; a cover statement is
    -- covered if one of its instances is.
    let cover := PropJ.isCover r0.kind
    -- the immediate assertions of a group: one condition
    let mut immCond : Option Nat := none
    for r in g do
      match r.src with
      | .imm _ n =>
        let c ← PropJ.immediate cover r.guard n
        immCond ← match immCond with
          | some c0 => some <$> (if cover then orN c0 c else andN c0 c)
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
      let json := ps.foldl (fun acc q => PropJ.jop (if cover then "or" else "and") [acc, q]) p
      let out : PropOut := { name, kind := kindName r0.kind, initial := r0.initial,
                             desc := r0.desc, json, pos := r0.pos }
      modify fun s => { s with propOuts := s.propOuts.push out }

end SV.Synth
