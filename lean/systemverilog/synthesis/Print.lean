/-
  Text and JSON formats of the RTL netlist (`synthesis/README.md`,
  "Output format").
-/
import synthesis.Rtl

namespace SV.Rtl

def hexDigits (v : Nat) : String :=
  String.ofList (Nat.toDigits 16 v)

/-- A constant as `W'hX`. -/
def constText (v w : Nat) : String := s!"{w}'h{hexDigits v}"

def BinK.name : BinK → String
  | .and => "and" | .or => "or" | .xor => "xor" | .add => "add" | .sub => "sub"
  | .mul => "mul" | .udiv => "udiv" | .sdiv => "sdiv" | .umod => "umod" | .smod => "smod"

def CmpK.name : CmpK → String
  | .eq => "eq" | .ult => "ult" | .ule => "ule" | .slt => "slt" | .sle => "sle"

def ShK.name : ShK → String
  | .shl => "shl" | .lshr => "lshr" | .ashr => "ashr"

def Op.name : Op → String
  | .const _ => "const" | .sig _ => "sig" | .not _ => "not" | .neg _ => "neg"
  | .redAnd _ => "redand" | .redOr _ => "redor" | .redXor _ => "redxor"
  | .bin k .. => k.name | .cmp k .. => k.name | .shift k .. => k.name
  | .pow sa sb .. => s!"pow.{if sa then "s" else "u"}{if sb then "s" else "u"}"
  | .mux .. => "mux" | .concat _ => "concat" | .extract .. => "extract"
  | .zext _ => "zext" | .sext _ => "sext" | .repl .. => "repl" | .amux .. => "amux"

def ref (i : Nat) : String := s!"%{i}"

/-- The text of node `i`. -/
def Design.nodeText (d : Design) (i : Nat) (n : Node) : String :=
  let args := match n.op with
    | .const v => constText v n.width
    | .sig s => ((d.sigs[s]?).map Signal.name).getD s!"?{s}"
    | .extract a lo => s!"{ref a} {lo}"
    | .repl k a => s!"{k} {ref a}"
    | .amux i as dflt => s!"{ref i} [{", ".intercalate (as.map ref)}] {ref dflt}"
    | op => " ".intercalate (op.args.map ref)
  s!"  {ref i} : {n.width} = {n.op.name} {args}"

def Design.target (d : Design) (dr : Driver) : String :=
  let s := d.sigs[dr.sig]!
  if dr.lo == 0 && dr.width == s.width then s.name
  else s!"{s.name}[{dr.lo + dr.width - 1}:{dr.lo}]"

def Design.driverText (d : Design) (dr : Driver) : String :=
  let init := match dr.init with
    | some v => s!" init {constText v dr.width}"
    | none => match dr.initNode with
      | some n => s!" init {ref n}"
      | none => ""
  match dr.kind with
  | .comb n => s!"  assign {d.target dr} = {ref n}"
  | .reg c pos x as =>
    let ar := String.join (as.map fun a => s!" arst({ref a.cond}={if a.high then 1 else 0}: {ref a.val})")
    s!"  dff {d.target dr} = {ref x} @({if pos then "posedge" else "negedge"} {ref c}){ar}{init}"
  | .latch en x => s!"  latch {d.target dr} = {ref x} en {ref en}{init}"

def PortDir.text : PortDir → String
  | .input => "input" | .output => "output" | .none => "signal"

/-- The netlist as text, one line per item; `write` receives the lines. -/
def Design.writeText (d : Design) (write : String → IO Unit) : IO Unit := do
  write s!"design {d.name}\n"
  for s in d.sigs do write s!"  {s.dir.text} {s.name} : {s.width}\n"
  for a in d.arrays do write s!"  array {a.name} : {a.elems} x {a.width}\n"
  for i in [0:d.nodes.size] do write (d.nodeText i d.nodes[i]! ++ "\n")
  for dr in d.drivers do write (d.driverText dr ++ "\n")
  write "end\n"

def jsonStr (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    if c == '"' then out := out ++ "\\\""
    else if c == '\\' then out := out ++ "\\\\"
    else if c.toNat < 32 then out := out ++ s!"\\u{String.ofList ((Nat.toDigits 16 c.toNat).leftpad 4 '0')}"
    else out := out.push c
  return out ++ "\""

def jsonList (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

def Design.nodeJson (n : Node) : String :=
  let base := s!"\"op\": {jsonStr n.op.name}, \"width\": {n.width}"
  let extra := match n.op with
    | .const v => s!", \"value\": {jsonStr (hexDigits v)}"
    | .sig s => s!", \"signal\": {s}"
    | .extract a lo => s!", \"args\": [{a}], \"lo\": {lo}"
    | .repl k a => s!", \"args\": [{a}], \"count\": {k}"
    | .amux i as dflt => s!", \"index\": {i}, \"args\": {jsonList (as.map toString)}, \"default\": {dflt}"
    | op => s!", \"args\": {jsonList (op.args.map toString)}"
  "{" ++ base ++ extra ++ "}"

def Design.driverJson (dr : Driver) : String :=
  let base := s!"\"signal\": {dr.sig}, \"lo\": {dr.lo}, \"width\": {dr.width}"
  let init := match dr.init with
    | some v => s!", \"init\": {jsonStr (hexDigits v)}"
    | none => match dr.initNode with
      | some n => s!", \"init_node\": {n}"
      | none => ""
  let k := match dr.kind with
    | .comb n => s!", \"kind\": \"comb\", \"node\": {n}"
    | .reg c pos x as =>
      let ar := jsonList (as.map fun a =>
        s!"\{\"cond\": {a.cond}, \"active\": {if a.high then 1 else 0}, \"value\": {a.val}}")
      s!", \"kind\": \"dff\", \"clock\": {c}, \"edge\": {jsonStr (if pos then "posedge" else "negedge")}, \"d\": {x}, \"async\": {ar}"
    | .latch en x => s!", \"kind\": \"latch\", \"enable\": {en}, \"d\": {x}"
  "{" ++ base ++ k ++ init ++ "}"

def Design.writeJson (d : Design) (write : String → IO Unit) : IO Unit := do
  write s!"\{\"design\": {jsonStr d.name},\n \"signals\": [\n"
  let mut first := true
  for s in d.sigs do
    let sep := if first then "  " else " ,"
    first := false
    write s!"{sep}\{\"name\": {jsonStr s.name}, \"width\": {s.width}, \"dir\": {jsonStr s.dir.text}}\n"
  write " ],\n \"arrays\": [\n"
  first := true
  for a in d.arrays do
    let sep := if first then "  " else " ,"
    first := false
    write s!"{sep}\{\"name\": {jsonStr a.name}, \"elements\": {a.elems}, \"width\": {a.width}}\n"
  write " ],\n \"nodes\": [\n"
  first := true
  for n in d.nodes do
    let sep := if first then "  " else " ,"
    first := false
    write (sep ++ Design.nodeJson n ++ "\n")
  write " ],\n \"drivers\": [\n"
  first := true
  for dr in d.drivers do
    let sep := if first then "  " else " ,"
    first := false
    write (sep ++ Design.driverJson dr ++ "\n")
  if d.free.isEmpty then write " ]}\n"
  else write s!" ],\n \"nondet\": {jsonList (d.free.toList.map toString)}}\n"

def Stats.lines (s : Stats) : List String :=
  [s!"inputs: {s.inputs} ({s.inputBits} bits)",
   s!"outputs: {s.outputs} ({s.outputBits} bits)",
   s!"signals: {s.signals}",
   s!"nodes: {s.nodes} ({s.constNodes} constants)",
   s!"combinational drivers: {s.combDrivers}",
   s!"registers: {s.regs} ({s.regBits} bits, {s.asyncRegs} with asynchronous controls)",
   s!"latches: {s.latches} ({s.latchBits} bits)",
   s!"memories (flattened arrays): {s.arrays} ({s.arrayBits} bits)"]

end SV.Rtl
