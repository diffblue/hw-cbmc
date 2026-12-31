/-
  Support for model checking (`McOpts`, the EBMC bridge): auxiliary and
  free signals, the registers of `$past`, and the assertions found during
  the synthesis, with their names and their descriptions in source form as
  the Verilog front end of EBMC shows them.  `Assertions.lean` translates
  the recorded assertions into properties.
-/
import synthesis.Synth

namespace SV.Synth

open SV SV.Rtl

/-! ## Auxiliary and free signals -/

/-- A new auxiliary signal (not shown in traces). -/
def hiddenSignal (name : String) (w : Nat) : SM Nat := do
  let s ← newSignal name w
  modify fun st => { st with hidden := st.hidden.push s }
  return s

/-- A node of `w` bits that has an arbitrary value in every state: the
value of a free signal (x and z bits, `McOpts.nondet`). -/
def freeNode (w : Nat) : SM Nat := do
  let k := (← get).freeCount
  modify fun s => { s with freeCount := k + 1 }
  let s ← hiddenSignal s!"$free{k}" w
  modify fun st => { st with free := st.free.push s }
  mk (.sig s) w

/-- A combinational driver of signal `s` (all bits) with node `n`. -/
def driveAll (s : Nat) (n : Nat) (what : String) : SM Unit := do
  let w ← wOf n
  modify fun st => { st with
    pdrvs := st.pdrvs.push { sig := s, lo := 0, width := w, kind := .comb n, src := st.srcCount, what },
    srcCount := st.srcCount + 1 }

/-- An auxiliary signal with the value of node `n`. -/
def wireOf (n : Nat) (name : String) : SM Nat := do
  let s ← hiddenSignal name (← wOf n)
  driveAll s n "assertion"
  return s

/-- `$past(n, k)` (16.9.3): the value of node `n` `k` clock ticks
earlier, by a chain of `k` registers with the clock of the assertion.
Before the first ticks the value is 0, as for `$past` in EBMC. -/
def pastOf (n : Nat) : Nat → SM Nat
  | 0 => return n
  | k + 1 => do
    if let some r := (← get).pasts.get? (n, k + 1) then return r
    let prev ← pastOf n k
    let w ← wOf n
    let clk ← match (← get).propClock with
      | some c => pure c
      | none => zero1
    let s ← hiddenSignal s!"$past{(← get).pasts.size}" w
    modify fun st => { st with
      pdrvs := st.pdrvs.push { sig := s, lo := 0, width := w, kind := .reg clk true prev [],
                               src := st.srcCount, what := "$past" },
      srcCount := st.srcCount + 1,
      inits := st.inits.insert s (0, mask w) }
    let r ← mk (.sig s) w
    modify fun st => { st with pasts := st.pasts.insert (n, k + 1) r }
    return r

/-- Remove the errors reported since there were `d0` diagnostics, keeping
the warnings: the first message, if any.  The constructs that an
assertion uses and that are not synthesized make the assertion
unsupported instead of the design. -/
def takeErrors (d0 : Nat) : SM (Option String) := do
  let s ← get
  let new := s.diags.extract d0 s.diags.size
  let errs := new.filter (·.err)
  if errs.isEmpty then return none
  let seen := errs.foldl (fun m d => m.erase s!"{d.err}|{d.ctx}|{d.msg}") s.seen
  modify fun st => { st with diags := st.diags.extract 0 d0 ++ new.filter (!·.err), seen }
  return errs[0]?.map (·.msg)

/-! ## Descriptions

The description of a property is its source form, as `expr2verilog` of
EBMC prints it (`src/verilog/expr2verilog.cpp`), so that the results are
those of the Verilog front end: names are hierarchical (`main.u1.x`),
literals are printed from their value and their self-determined type, and
the parentheses follow the precedences of `expr2verilog`. -/

namespace Prec
def max : Nat := 19
def member : Nat := 18
def not_ : Nat := 17
def concat : Nat := 18
def relation : Nat := 12
def if_ : Nat := 5
def min : Nat := 0
end Prec

/-- A printed expression: its precedence, the text, and for sequences and
properties the number of operands of the expression of EBMC and its kind
(for the rules of `expr2verilog` for parentheses). -/
structure PP where
  prec : Nat
  s    : String
  ops  : Nat := 0
  /-- `delay` for a cycle delay -/
  op   : String := ""
  /-- 0: Boolean, 1: sequence, 2: property -/
  kind : Nat := 0
  deriving Inhabited

def binText : BinOp → String × Nat
  | .add => ("+", 14) | .sub => ("-", 14) | .mul => ("*", 15) | .div => ("/", 15)
  | .mod => ("%", 15) | .pow => ("**", 16)
  | .eq => ("==", 11) | .neq => ("!=", 11) | .caseEq => ("===", 11) | .caseNeq => ("!==", 11)
  | .wildEq => ("==?", 11) | .wildNeq => ("!=?", 11)
  | .land => ("&&", 7) | .lor => ("||", 6) | .implies => ("->", 4) | .equiv => ("<->", 4)
  | .lt => ("<", 12) | .le => ("<=", 12) | .gt => (">", 12) | .ge => (">=", 12)
  | .band => ("&", 10) | .bor => ("|", 8) | .bxor => ("^", 9) | .bxnor => ("~^", 9)
  | .shl => ("<<", 13) | .shr => (">>", 13) | .ashl => ("<<<", 13) | .ashr => (">>>", 13)

def unText : UnOp → String
  | .plus => "+" | .minus => "-" | .lnot => "!" | .bnot => "~"
  | .redAnd => "&" | .redNand => "~&" | .redOr => "|" | .redNor => "~|"
  | .redXor => "^" | .redXnor => "~^"

def paren (b : Bool) (s : String) : String := if b then "(" ++ s ++ ")" else s

/-- The digits of `v` in base `b` (2 or 16), at least `n` of them. -/
def digitsOf (v b n : Nat) : String :=
  let ds := Nat.toDigits b v
  let ds := ds.map Char.toUpper
  String.ofList (List.replicate (n - ds.length) '0' ++ ds)

/-- A literal, from its value at its self-determined type (as
`expr2verilogt::convert_constant`). -/
def litText (l : Literal) (a : Ann) : String :=
  match l with
  | .unbased c => s!"'{c}"
  | .str s => "\"" ++ s ++ "\""
  | .real t | .time t => t
  | .null => "null"
  | .int _ =>
    match Sim.evalLit l (Ann.same a.self) with
    | .bv x =>
      let w := x.w
      let sg := a.self.signed
      let s := if sg then "s" else ""
      if x.b != 0 then
        -- a 4-state value: binary, with x and z
        let bits := (List.range w).reverse.map fun i =>
          if (x.b >>> i) % 2 == 1 then (if (x.a >>> i) % 2 == 1 then 'x' else 'z')
          else if (x.a >>> i) % 2 == 1 then '1' else '0'
        s!"{w}'{s}b{String.ofList bits}"
      else
        let i : Int := if sg then toInt x.a w else x.a
        if i ≥ 256 then s!"{w}'h{s}{digitsOf x.a 16 1}"
        else if w ≤ 7 then s!"{w}'{s}b{digitsOf x.a 2 w}"
        else toString i
    | _ => "?"

/-- The path of the named blocks around the current statement. -/
def blockPath : SM String := do
  return (← curScope).path ++ String.join ((← get).blocks.reverse.map (· ++ "."))

/-- The generate block or instance that declares `n`, upwards from the
current scope. -/
def declScope (n : String) : SM (Option ScopeInfo) := do
  let s ← get
  let rec go : Nat → Nat → Option ScopeInfo
    | 0, _ => none
    | k + 1, sid =>
      match s.scopes[sid]? with
      | none => none
      | some sc => if sc.names.contains n then some sc else sc.parent.bind (go k)
  return go (s.scopes.size + 1) s.cur

/-- The path of the scope that declares `n`, as seen from the current
scope: the names of a procedure (block-local variables, loop variables)
are in the named blocks around the statement. -/
def declPath (n : String) : SM String := do
  if (← get).frames.any (·.contains n) then return ← blockPath
  match ← declScope n with
  | some sc => return sc.path
  | none => return (← curScope).path

/-- Is `n` the genvar of a generate loop around the current scope? -/
def isGenvar (n : String) : SM Bool := do
  if (← get).frames.any (·.contains n) then return false
  return (← declScope n).any (·.genvar == some n)

/-- The value of an expression without identifiers and calls, with
4-state values (at its final type), if it has no x or z bits. -/
def constFold4 (e : Expr Ann) : Option Nat :=
  let hooks : CEval.Hooks := { call := fun _ _ _ => throw "a call" }
  match (CEval.evalA hooks e).run' {} with
  | .ok (.bv v) => if v.b == 0 then some v.a else none
  | _ => none

/-- The hierarchical name of an identifier, as shown by EBMC; a local
variable of a sequence or property (`x k`, `svaExpand`) is shown as in
the source. -/
def identText (pkg : Option String) (n : String) : SM String := do
  if let x :: _ :: _ := n.splitOn " " then return x
  match pkg with
  | some p => return s!"{p}::{n}"
  | none => return s!"{(← get).topName}.{← declPath n}{n}"

/-- The hierarchical name of the generate block or instance that `e`
denotes, from the top-level module: the first component is resolved like
in `Lower.hierEnt` (23.6, 23.8), and the indices of generate blocks and
instances are constants (`cst`).  An interface port is shown with the name
of the port. -/
def scopeText (cst : Expr Ann → SM (Option Int)) (fuel : Nat) (e : Expr Ann) : SM (Option String) := do
  let fuel + 1 := fuel | return none
  match e with
  | .ident _ none n =>
    let s ← get
    if s.frames.any (·.contains n) || (← declScope n).isSome then return some (← identText none n)
    -- an upward reference to an enclosing instance or one of its instances
    let some sc := (upward s.scopes s.cur n).bind (s.scopes[·]?) | return none
    return some (if sc.path.isEmpty then s.topName else s!"{s.topName}.{sc.path.dropEnd 1}")
  | .member _ b f => return (← scopeText cst fuel b).map (s!"{·}.{f}")
  | .select _ b i =>
    let some k ← cst i | return none
    match b with
    | .ident _ none n =>
      -- the block of an iteration is declared as `n[k]`
      if (← declScope s!"{n}[{k}]").isSome then return some (← identText none s!"{n}[{k}]")
      return some s!"{← identText none n}[{k}]"
    | b => return (← scopeText cst fuel b).map (s!"{·}[{k}]")
  | _ => return none

/-- The source form of an expression; `cst` gives the values of the
constant bounds of part-selects and of the indices of generate blocks and
instances in hierarchical names.  A genvar is shown as its value, except
as the operand of a select. -/
def ppE (cst : Expr Ann → SM (Option Int)) (fuel : Nat) (e : Expr Ann) : SM PP := do
  let fuel + 1 := fuel | return { prec := Prec.max, s := "..." }
  let r := ppE cst fuel
  let bound (b : Expr Ann) : SM String := do
    match ← cst b with
    | some v => return toString v
    | none => return (← r b).s
  let atom (s : String) : PP := { prec := Prec.max, s }
  -- the operand of a select
  let base (b : Expr Ann) : SM PP := do
    match b with
    | .ident _ s n => return atom (← identText s n)
    | b => r b
  -- the member `f` of an object, or the name `f` in a scope (23.6)
  let member (b : Expr Ann) (f : String) : SM PP := do
    if Sim.isScopeTy b.ann.self then
      if let some p ← scopeText cst fuel b then return { prec := Prec.member, s := p ++ "." ++ f, ops := 1 }
    let pb ← r b
    return { prec := Prec.member, s := paren (Prec.member > pb.prec) pb.s ++ "." ++ f, ops := 1 }
  match e with
  | .lit a l => return atom (litText l a)
  | .ident _ s n =>
    if s.isNone && (← isGenvar n) then
      if let some v ← cst e then
        return { prec := if v < 0 then Prec.not_ else Prec.max, s := toString v }
    return atom (← identText s n)
  | .select _ b i =>
    let pb ← base b
    return { prec := Prec.member, s := paren (Prec.member > pb.prec) pb.s ++ "[" ++ (← r i).s ++ "]", ops := 2 }
  | .range _ b m l =>
    let pb ← base b
    return { prec := Prec.member, ops := 3,
             s := paren (Prec.member > pb.prec) pb.s ++ "[" ++ (← bound m) ++ ":" ++ (← bound l) ++ "]" }
  | .indexed _ b st up w =>
    let pb ← base b
    return { prec := Prec.member, ops := 3,
             s := paren (Prec.member > pb.prec) pb.s ++ "[" ++ (← r st).s ++ (if up then "+:" else "-:") ++
               (← bound w) ++ "]" }
  | .member _ b f => member b f
  | .unary _ op x =>
    let px ← r x
    -- `~` of a 1-bit scalar is `!` for the Verilog front end (its type is
    -- bool)
    let sym := match op, x.ann.self with
      | .bnot, .logic _ false [] => "!"
      | _, _ => unText op
    return { prec := Prec.not_, s := sym ++ paren (Prec.not_ > px.prec) px.s, ops := 1 }
  | .binary _ op x y =>
    let (sym, p) := binText op
    let px ← r x
    let py ← r y
    -- -> and <-> are right-associative, the others left-associative
    let right := p == 4
    let lp := p > px.prec || (p == px.prec && right)
    let rp := p > py.prec || (p == py.prec && !right)
    return { prec := p, s := paren lp px.s ++ " " ++ sym ++ " " ++ paren rp py.s, ops := 2 }
  | .cond _ c t f =>
    let pc ← r c
    let pt ← r t
    let pf ← r f
    let b := Prec.if_ > pc.prec
    return { prec := Prec.if_, s := paren b pc.s ++ " ? " ++ paren b pt.s ++ " : " ++ paren b pf.s, ops := 3 }
  | .inside _ x set =>
    let px ← r x
    let items ← set.mapM fun i => do
      match i with
      | .rangeItem _ lo hi => return "[" ++ (← r lo).s ++ ":" ++ (← r hi).s ++ "]"
      | i => return (← r i).s
    return { prec := Prec.relation, ops := 2,
             s := paren (Prec.relation > px.prec) px.s ++ " inside {" ++ ", ".intercalate items ++ "}" }
  | .concat _ es =>
    let items ← es.mapM fun x => do
      let px ← r x
      return paren (Prec.concat > px.prec) px.s
    return { prec := Prec.concat, s := "{ " ++ ", ".intercalate items ++ " }", ops := es.length }
  | .repl _ n es =>
    let inner ← match es with
      | [x] => pure (← r x).s
      | es => do
        let items ← es.mapM fun x => do return (← r x).s
        pure ("{ " ++ ", ".intercalate items ++ " }")
    return { prec := Prec.concat, s := "{ " ++ (← r n).s ++ " { " ++ inner ++ " } }", ops := 2 }
  | .sysCall _ n args =>
    let items ← args.mapM fun x => do return (← r x).s
    return atom (n ++ "(" ++ ", ".intercalate items ++ ")")
  | .call _ s n args =>
    let items ← args.mapM fun x => do return (← r x).s
    return { prec := Prec.member, s := (← identText s n) ++ "(" ++ ", ".intercalate items ++ ")", ops := 2 }
  | .methodCall _ o n args =>
    let items ← args.mapM fun x => do return (← r x).s
    return { prec := Prec.member, s := (← member o n).s ++ "(" ++ ", ".intercalate items ++ ")", ops := 2 }
  | .castSign _ sg x =>
    return atom ((if sg == .signed then "signed" else "unsigned") ++ "'(" ++ (← r x).s ++ ")")
  | .castPrimary _ t x => return atom ((← r t).s ++ "'(" ++ (← r x).s ++ ")")
  | .castConst _ x => return atom ("const'(" ++ (← r x).s ++ ")")
  | .rangeItem _ lo hi => return atom ("[" ++ (← r lo).s ++ ":" ++ (← r hi).s ++ "]")
  | .dollar _ => return atom "$"
  | _ => return atom "..."

/-- A range of a cycle delay, repetition or ranged operator. -/
def rangeText (cst : Expr Ann → SM (Option Int)) (r : SRange Ann) : SM (String × Option String) := do
  let num (e : Expr Ann) : SM String := do
    match ← cst e with
    | some v => return toString v
    | none => return (← ppE cst synFuel e).s
  let lo ← num r.lo
  match r.hi with
  | none => return (lo, none)
  | some none => return (lo, some "$")
  | some (some h) => return (lo, some (← num h))

/-- The source form of a sequence or property, as EBMC prints the
expression of its Verilog front end (`expr2verilogt::convert_sva_*`):
Booleans in sequences and sequences in properties are converted
implicitly and invisibly; clocking events are not shown. -/
def ppS (cst : Expr Ann → SM (Option Int)) (fuel : Nat) (s : Sva Ann) : SM PP := do
  let fuel + 1 := fuel | return { prec := Prec.min, s := "...", kind := 2 }
  let r := ppS cst fuel
  let mn (s : String) (ops kind : Nat) (op := "") : PP := { prec := Prec.min, s, ops, kind, op }
  -- the operand of `name` (convert_sva_unary): a sequence counts with its operands
  let unary (name : String) (x : PP) (kind := 2) : PP :=
    mn (name ++ " " ++ paren (x.prec == Prec.min && x.ops ≥ 2) x.s) 1 kind
  -- the operand of a ranged operator: a sequence is one operand
  let ranged (name : String) (rg : String) (x : PP) : PP :=
    let n := if x.kind == 1 then 1 else x.ops
    mn (name ++ " " ++ rg ++ " " ++ paren (x.prec == Prec.min && n ≥ 2) x.s) 3 2
  let binary (name : String) (x y : PP) (kind : Nat) : PP :=
    mn (paren (x.prec == Prec.min) x.s ++ " " ++ name ++ " " ++ paren (y.prec == Prec.min) y.s) 2 kind
  let both (x y : PP) : Nat := if x.kind == 2 || y.kind == 2 then 2 else 1
  match s with
  | .bool e => ppE cst synFuel e
  | .inst _ n _ => return mn n 0 2
  | .delay l rg rhs =>
    let (lo, hi) ← rangeText cst rg
    let rs := match hi with
      | none => lo
      | some h => "[" ++ lo ++ ":" ++ h ++ "]"
    let lt ← match l with
      | some l => do
        let pl ← r l
        pure (paren (pl.prec == Prec.min && pl.op != "delay") pl.s ++ " ")
      | none => pure ""
    let pr ← r rhs
    return mn (lt ++ "##" ++ rs ++ " " ++ paren (pr.prec == Prec.min) pr.s) 4 1 "delay"
  | .rep k x rg =>
    let px ← r x
    let (lo, hi) ← rangeText cst rg
    let name := match k with
      | .consecutive => "*"
      | .goto => "->"
      | .nonconsecutive => "="
    let reps := match hi with
      | none => lo
      | some h => lo ++ ":" ++ h
    return mn (paren (px.prec == Prec.min) px.s ++ " [" ++ name ++ reps ++ "]") 3 1
  | .and_ x y => do
    let px ← r x
    let py ← r y
    return binary "and" px py (both px py)
  | .or_ x y => do
    let px ← r x
    let py ← r y
    return binary "or" px py (both px py)
  | .intersect x y => return binary "intersect" (← r x) (← r y) 1
  | .within x y => return binary "within" (← r x) (← r y) 1
  | .throughout x y => return binary "throughout" (← r x) (← r y) 1
  | .firstMatch x => return { prec := Prec.max, s := "first_match(" ++ (← r x).s ++ ")", ops := 2, kind := 1 }
  | .clocked _ x => r x
  | .strong x => return { prec := Prec.max, s := "strong(" ++ (← r x).s ++ ")", ops := 1, kind := 2 }
  | .weak x => return { prec := Prec.max, s := "weak(" ++ (← r x).s ++ ")", ops := 1, kind := 2 }
  | .not_ x => return unary "not" (← r x)
  | .implication o x y => return binary (if o then "|->" else "|=>") (← r x) (← r y) 2
  | .followedBy o x y => return binary (if o then "#-#" else "#=#") (← r x) (← r y) 2
  | .implies x y => return binary "implies" (← r x) (← r y) 2
  | .iff x y => return binary "iff" (← r x) (← r y) 2
  | .ifElse c t e =>
    let pc ← ppE cst synFuel c
    let pt ← r t
    match e with
    | some e => return mn ("if(" ++ pc.s ++ ") " ++ pt.s ++ " else " ++ (← r e).s) 3 2
    | none => return mn ("if(" ++ pc.s ++ ") " ++ pt.s) 3 2
  | .nexttime st n x =>
    let name := if st then "s_nexttime" else "nexttime"
    let px ← r x
    match n with
    | some n =>
      let ns := match ← cst n with
        | some v => toString v
        | none => "?"
      return mn (name ++ "[" ++ ns ++ "] " ++ paren (px.prec == Prec.min) px.s) 2 2
    | none => return unary name px
  | .always st rg x =>
    let px ← r x
    match rg with
    | some rg =>
      let (lo, hi) ← rangeText cst rg
      return ranged (if st then "s_always" else "always") ("[" ++ lo ++ ":" ++ hi.getD lo ++ "]") px
    | none => return { unary "always" px with op := "always" }
  | .eventually st rg x =>
    let px ← r x
    match rg with
    | some rg =>
      let (lo, hi) ← rangeText cst rg
      return ranged (if st then "s_eventually" else "eventually") ("[" ++ lo ++ ":" ++ hi.getD lo ++ "]") px
    | none => return unary (if st then "s_eventually" else "eventually") px
  | .until st o x y =>
    let name := (if st then "s_" else "") ++ (if o then "until_with" else "until")
    return binary name (← r x) (← r y) 2
  | .abort acc sync c x =>
    let name := (if sync then "sync_" else "") ++ (if acc then "accept_on" else "reject_on")
    return mn (name ++ " (" ++ (← ppE cst synFuel c).s ++ ") " ++ (← r x).s) 2 2
  | .matchItems x _ => r x
  | .locals _ x => r x

/-- The description of an assertion: the property in source form with
the implicit `always` of assertions and assumptions outside of `initial`
procedures, marked as an assumption (outside of module items) or a cover
(as `verilog_transition_relationt::convert_properties` of EBMC). -/
def describe (k : AssertKind) (initial moduleLevel : Bool) (core : PP) : String :=
  let cover := k == .cover || k == .coverSeq
  let wrap (name : String) (x : PP) : PP :=
    { prec := Prec.min, s := name ++ " " ++ paren (x.prec == Prec.min && x.ops ≥ 2) x.s, ops := 1, kind := 2 }
  let p := if !initial && !cover && core.op != "always" then wrap "always" core else core
  let p := if (k == .assume || k == .restrict) && !moduleLevel then wrap "assume" p
    else if cover then wrap "cover" p else p
  p.s

/-! ## Recording assertions -/

/-- The name of an assertion in the current scope, relative to the
top-level module: `label`, or `assert.N` (`assume.N`, `cover.N`) with the
assertions without a label numbered per instance in the order of the
source, after the names of the generate blocks and named blocks around it
(as the Verilog front end of EBMC names them; unnamed blocks are not
part of the name). -/
def propName (k : AssertKind) (label : Option String) (pos : Pos) : SM String := do
  let s ← get
  let path := (s.scopes[s.cur]?.map (·.path)).getD ""
  let blocks := String.join (s.blocks.reverse.map (· ++ "."))
  let base ← match label with
    | some l => pure l
    | none =>
      let key := s!"{s.inst}|{pos.file}:{pos.line}:{pos.col}"
      let n ← match s.propNums.get? key with
        | some n => pure n
        | none =>
          let n := s.propCounts.getD s.inst 0 + 1
          modify fun st => { st with propNums := st.propNums.insert key n,
                                     propCounts := st.propCounts.insert st.inst n }
          pure n
      let kw := match k with
        | .assume | .restrict => "assume"
        | .cover | .coverSeq => "cover"
        | _ => "assert"
      pure s!"{kw}.{n}"
  return path ++ blocks ++ base

/-- Record an assertion executed in the current context. -/
def recordProp (k : AssertKind) (label : Option String) (pos : Pos) (desc : String)
    (src : PropSrc) (moduleLevel : Bool) : SM Unit := do
  let name ← propName k label pos
  let guard ← if moduleLevel then one1 else do
    let a ← (← get).propPath.foldlM (init := (← get).p.alive) fun a (c, pol) => do
      andN a (← if pol then pure c else notN c)
    match (← get).propGuard with
    | some g => andN a g
    | none => pure a
  let s ← get
  let r : PropRec := { name, kind := k, pos, inst := s.inst, scope := s.cur,
                       initial := s.propInitial, moduleLevel, guard, blocks := s.blocks, desc, src }
  modify fun st => { st with props := st.props.push r }

/-- Record a concurrent assertion (16.14): in a procedure (16.14.6) with
the values of its temporaries (loop variables); the Boolean leaves are
sampled, so the other variables have their values from before the
procedure. -/
def recordConc (cst : Expr Ann → SM (Option Int)) (c : ConcAssert Ann) (moduleLevel : Bool) :
    SM Unit := do
  let .mk pos k label _ dis prop _ _ := c
  let s ← get
  let env := s.p.env.fold (init := {}) fun m v e =>
    if (s.vars[v]?.bind (·.sig)).isNone then m.insert v e else m
  let core ← ppS cst synFuel prop
  let core ← match dis with
    | some d => pure { prec := Prec.min, s := "disable iff (" ++ (← ppE cst synFuel d).s ++ ") " ++ core.s,
                       ops := 2, kind := 2 : PP }
    | none => pure core
  -- a sequence as the property of `cover sequence` is shown as it is
  recordProp k label pos (describe k s.propInitial moduleLevel core) (.conc c env s.frames) moduleLevel

end SV.Synth
