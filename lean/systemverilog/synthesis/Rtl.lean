/-
  A word-level RTL netlist: the output of partial synthesis
  (`synthesis/Synth.lean`).

  The design is flattened: every signal of every instance is a signal of
  the netlist with its hierarchical name relative to the top-level module
  (`u1.g[0].q`).  Values are 2-state bit vectors (see `README.md` for the
  treatment of x and z).

  * `nodes` is a DAG of combinational operators over bit vectors in
    topological order: the operands of node `i` are nodes `< i`.  Every
    node has a width (at least 1); the operators carry no signedness, the
    signed operations are separate operators (`sdiv`, `slt`, `ashr`,
    `sext`, ...).  A node `sig s` reads signal `s`.
  * `sigs`: named signals with widths; inputs and outputs of the top-level
    module are marked.
  * `drivers`: every bit of a signal that is not an input of the
    top-level module is driven by exactly one driver; a driver drives a
    range of bits of one signal and is a combinational assignment, an
    edge-triggered register (with optional asynchronous controls, in
    priority order) or a latch.

  `WF` is the well-formedness predicate of the nodes; `checkNodes` decides
  it (`checkNodes_sound`), and `checkDesign` checks the nodes and the
  drivers after synthesis.
-/

namespace SV.Rtl

/-! ## Operators -/

/-- Binary operators whose operands and result have the same width. -/
inductive BinK where
  | and | or | xor | add | sub | mul | udiv | sdiv | umod | smod
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Comparisons: operands of the same width, a 1-bit result. -/
inductive CmpK where
  | eq | ult | ule | slt | sle
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Shifts: the result has the width of the first operand; the shift
amount (second operand) is unsigned and of any width. -/
inductive ShK where
  | shl | lshr | ashr
  deriving DecidableEq, Repr, Inhabited, Hashable

inductive Op where
  /-- a constant; the value is less than `2 ^ width` -/
  | const (v : Nat)
  /-- the value of signal `s` -/
  | sig (s : Nat)
  /-- the value of signal `s` in the previous state: what a latch holds
  while it is closed, and what an `always_latch` procedure reads for a
  variable that it writes, before it writes it -/
  | held (s : Nat)
  | not (a : Nat)
  | neg (a : Nat)
  | redAnd (a : Nat)
  | redOr (a : Nat)
  | redXor (a : Nat)
  | bin (k : BinK) (a b : Nat)
  | cmp (k : CmpK) (a b : Nat)
  | shift (k : ShK) (a b : Nat)
  /-- `a ** b` (11.4.3, Table 11-4) with the signedness of base and
  exponent; the result has the width of `a` -/
  | pow (sa sb : Bool) (a b : Nat)
  /-- `c ? a : b` with a 1-bit `c` -/
  | mux (c a b : Nat)
  /-- concatenation, most significant operand first -/
  | concat (as : List Nat)
  /-- bits `[lo, lo + width)` of `a` -/
  | extract (a lo : Nat)
  /-- zero / sign extension of `a` to the width of the node -/
  | zext (a : Nat)
  | sext (a : Nat)
  /-- `n` copies of `a` -/
  | repl (n a : Nat)
  /-- element `i` (unsigned) of `as`, or `d` if `i` is out of range: a
  read port of a flattened array -/
  | amux (i : Nat) (as : List Nat) (d : Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

structure Node where
  op : Op
  width : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- The operands of an operator (nodes). -/
def Op.args : Op → List Nat
  | .const _ | .sig _ | .held _ => []
  | .not a | .neg a | .redAnd a | .redOr a | .redXor a | .extract a _ | .zext a | .sext a
  | .repl _ a => [a]
  | .bin _ a b | .cmp _ a b | .shift _ a b | .pow _ _ a b => [a, b]
  | .mux c a b => [c, a, b]
  | .concat as => as
  | .amux i as d => i :: d :: as

/-! ## Signals and drivers -/

inductive PortDir where
  | none | input | output
  deriving DecidableEq, Repr, Inhabited

structure Signal where
  name  : String
  width : Nat
  dir   : PortDir := .none
  deriving Inhabited

/-- An asynchronous control of a register: while node `cond` (1 bit) is
`active` (1 for `high`), the register takes the value of node `val`. -/
structure AsyncCtl where
  cond : Nat
  high : Bool
  val  : Nat
  deriving Inhabited, Repr

inductive DriverKind where
  /-- a combinational assignment of node `n` -/
  | comb (n : Nat)
  /-- an edge-triggered register: on an edge of node `clk` (1 bit, the
  rising edge if `pos`), or when an asynchronous control becomes active,
  the first active control gives the new value, else node `d` -/
  | reg (clk : Nat) (pos : Bool) (d : Nat) (arst : List AsyncCtl)
  /-- a latch: transparent while node `en` is 1 (`en` has 1 bit, or one
  bit per bit of the latch) -/
  | latch (en d : Nat)
  deriving Inhabited, Repr

structure Driver where
  sig   : Nat
  lo    : Nat
  width : Nat
  kind  : DriverKind
  /-- the initial value of a register or latch (6.8, 1364.1 initial
  values), if given -/
  init  : Option Nat := none
  deriving Inhabited

/-- A flattened unpacked array: its name, element count and the width of
an element (statistics only). -/
structure ArrayInfo where
  name  : String
  elems : Nat
  width : Nat
  deriving Inhabited

structure Design where
  name    : String
  nodes   : Array Node := #[]
  sigs    : Array Signal := #[]
  drivers : Array Driver := #[]
  arrays  : Array ArrayInfo := #[]
  /-- free signals: not driven, an arbitrary value in every state (for
  model checking; `Synth.McOpts.nondet`) -/
  free    : Array Nat := #[]
  deriving Inhabited

/-! ## Evaluation of operators -/

def mask (w : Nat) : Nat := 2 ^ w - 1

/-- The value of a `w`-bit vector as a two's complement integer. -/
def toInt (v w : Nat) : Int :=
  if w > 0 && v ≥ 2 ^ (w - 1) then (v : Int) - 2 ^ w else v

def ofInt (i : Int) (w : Nat) : Nat := (i % (2 ^ w : Int)).toNat

def parity (n : Nat) (p : Bool) : Bool :=
  if h : n > 0 then parity (n / 2) (if n % 2 == 1 then !p else p) else p
termination_by n
decreasing_by omega

def powMod (b e m : Nat) : Nat := go (1 % m) (b % m) e
where
  go (r b e : Nat) : Nat :=
    if h : e > 0 then go (if e % 2 == 1 then r * b % m else r) (b * b % m) (e / 2) else r
  termination_by e
  decreasing_by omega

/-- `a ** b` (Table 11-4) at width `w`; `wb` is the width of `b`. -/
def powVal (w a wb b : Nat) (sa sb : Bool) : Nat :=
  let e : Int := if sb then toInt b wb else b
  if e ≥ 0 then powMod a e.toNat (2 ^ w)
  else
    let x : Int := if sa then toInt a w else a
    -- 0 ** negative is x (Table 11-4): 0 here
    if x == 1 then 1 % 2 ^ w
    else if x == -1 then ofInt (if e % 2 == 0 then 1 else -1) w
    else 0

/-- The raw result of an operator; `v` and `wd` give the values and
widths of the operands (nodes), `sv` the values of the signals, `hv` their
values in the previous state.  Division
by zero (x in 1800-2023, 11.4.2) gives all ones, remainder by zero the
dividend; an out-of-range `amux` gives `d`. -/
def evalRaw (w : Nat) (op : Op) (v wd sv hv : Nat → Nat) : Nat :=
  match op with
  | .const c => c
  | .sig s => sv s
  | .held s => hv s
  | .not a => mask w - v a % 2 ^ w
  | .neg a => (2 ^ w - v a % 2 ^ w)
  | .redAnd a => if v a == mask (wd a) then 1 else 0
  | .redOr a => if v a != 0 then 1 else 0
  | .redXor a => if parity (v a) false then 1 else 0
  | .bin k a b =>
    let x := v a
    let y := v b
    match k with
    | .and => x &&& y
    | .or => x ||| y
    | .xor => x ^^^ y
    | .add => x + y
    | .sub => x + (2 ^ w - y % 2 ^ w)
    | .mul => x * y
    | .udiv => if y == 0 then mask w else x / y
    | .umod => if y == 0 then x else x % y
    | .sdiv => if y == 0 then mask w else ofInt ((toInt x w).tdiv (toInt y w)) w
    | .smod => if y == 0 then x else ofInt ((toInt x w).tmod (toInt y w)) w
  | .cmp k a b =>
    let x := v a
    let y := v b
    let r := match k with
      | .eq => x == y
      | .ult => x < y
      | .ule => x ≤ y
      | .slt => toInt x (wd a) < toInt y (wd b)
      | .sle => toInt x (wd a) ≤ toInt y (wd b)
    if r then 1 else 0
  | .shift k a b =>
    let x := v a
    let n := v b
    match k with
    | .shl => if n ≥ w then 0 else x <<< n
    | .lshr => if n ≥ w then 0 else x >>> n
    | .ashr =>
      let neg := w > 0 && x ≥ 2 ^ (w - 1)
      let s := min n w
      (x >>> s) ||| (if neg then mask w ^^^ mask (w - s) else 0)
  | .pow sa sb a b => powVal w (v a) (wd b) (v b) sa sb
  | .mux c a b => if v c != 0 then v a else v b
  | .concat as => as.foldl (fun acc x => (acc <<< wd x) ||| v x) 0
  | .extract a lo => v a >>> lo
  | .zext a => v a
  | .sext a =>
    let wa := wd a
    if wa > 0 && v a ≥ 2 ^ (wa - 1) then v a + (mask w ^^^ mask wa) else v a
  | .repl n a => (List.range n).foldl (fun acc _ => (acc <<< wd a) ||| v a) 0
  | .amux i as d =>
    match as[v i]? with
    | some x => v x
    | none => v d

/-- The value of an operator at width `w`. -/
def evalOp (w : Nat) (op : Op) (v wd sv hv : Nat → Nat) : Nat := evalRaw w op v wd sv hv % 2 ^ w

/-- Every value computed by `evalOp` fits in the width of its node. -/
theorem evalOp_lt (w : Nat) (op : Op) (v wd sv hv : Nat → Nat) : evalOp w op v wd sv hv < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)

/-! ## Well-formedness -/

/-- The width rules of the operators: `OpWF ns sigW i op w` holds if
operator `op` of node `i` with width `w` refers only to earlier nodes of
`ns` (widths `ns[j].width`) and to signals of width `sigW s`. -/
inductive OpWF (wd : Nat → Nat) (lt : Nat → Prop) (sigW : Nat → Option Nat) : Op → Nat → Prop where
  | const : v < 2 ^ w → OpWF wd lt sigW (.const v) w
  | sig : sigW s = some w → OpWF wd lt sigW (.sig s) w
  | held : sigW s = some w → OpWF wd lt sigW (.held s) w
  | not : lt a → wd a = w → OpWF wd lt sigW (.not a) w
  | neg : lt a → wd a = w → OpWF wd lt sigW (.neg a) w
  | redAnd : lt a → OpWF wd lt sigW (.redAnd a) 1
  | redOr : lt a → OpWF wd lt sigW (.redOr a) 1
  | redXor : lt a → OpWF wd lt sigW (.redXor a) 1
  | bin : lt a → lt b → wd a = w → wd b = w → OpWF wd lt sigW (.bin k a b) w
  | cmp : lt a → lt b → wd a = wd b → OpWF wd lt sigW (.cmp k a b) 1
  | shift : lt a → lt b → wd a = w → OpWF wd lt sigW (.shift k a b) w
  | pow : lt a → lt b → wd a = w → OpWF wd lt sigW (.pow sa sb a b) w
  | mux : lt c → lt a → lt b → wd c = 1 → wd a = w → wd b = w → OpWF wd lt sigW (.mux c a b) w
  | concat : as ≠ [] → (∀ x ∈ as, lt x) → (as.map wd).sum = w → OpWF wd lt sigW (.concat as) w
  | extract : lt a → lo + w ≤ wd a → OpWF wd lt sigW (.extract a lo) w
  | zext : lt a → wd a ≤ w → OpWF wd lt sigW (.zext a) w
  | sext : lt a → 0 < wd a → wd a ≤ w → OpWF wd lt sigW (.sext a) w
  | repl : lt a → 0 < n → n * wd a = w → OpWF wd lt sigW (.repl n a) w
  | amux : lt i → lt d → wd d = w → (∀ x ∈ as, lt x ∧ wd x = w) → OpWF wd lt sigW (.amux i as d) w

/-- The width of node `j` of `ns` (0 if there is none). -/
def widthIn (ns : Array Node) (j : Nat) : Nat := (ns[j]?.map (·.width)).getD 0

def sigWidth (ss : Array Signal) (s : Nat) : Option Nat := ss[s]?.map (·.width)

/-- Well-formed nodes: every node has a positive width and satisfies the
width rules, with operands that are earlier nodes. -/
def WF (ns : Array Node) (ss : Array Signal) : Prop :=
  ∀ i (h : i < ns.size), 0 < ns[i].width ∧
    OpWF (widthIn ns) (· < i) (sigWidth ss) ns[i].op ns[i].width

/-- The decision procedure for `OpWF`. -/
def opOk (wd : Nat → Nat) (i : Nat) (sigW : Nat → Option Nat) (op : Op) (w : Nat) : Bool :=
  match op with
  | .const v => decide (v < 2 ^ w)
  | .sig s | .held s => sigW s == some w
  | .not a | .neg a => decide (a < i) && wd a == w
  | .redAnd a | .redOr a | .redXor a => decide (a < i) && w == 1
  | .bin _ a b => decide (a < i) && decide (b < i) && wd a == w && wd b == w
  | .cmp _ a b => decide (a < i) && decide (b < i) && wd a == wd b && w == 1
  | .shift _ a b | .pow _ _ a b => decide (a < i) && decide (b < i) && wd a == w
  | .mux c a b => decide (c < i) && decide (a < i) && decide (b < i) && wd c == 1 &&
      wd a == w && wd b == w
  | .concat as => !as.isEmpty && as.all (fun x => decide (x < i)) && (as.map wd).sum == w
  | .extract a lo => decide (a < i) && decide (lo + w ≤ wd a)
  | .zext a => decide (a < i) && decide (wd a ≤ w)
  | .sext a => decide (a < i) && decide (0 < wd a) && decide (wd a ≤ w)
  | .repl n a => decide (a < i) && decide (0 < n) && n * wd a == w
  | .amux j as d => decide (j < i) && decide (d < i) && wd d == w &&
      as.all (fun x => decide (x < i) && wd x == w)

theorem opOk_sound (wd : Nat → Nat) (i : Nat) (sigW : Nat → Option Nat) (op : Op) (w : Nat)
    (h : opOk wd i sigW op w = true) : OpWF wd (· < i) sigW op w := by
  cases op with
  | const v => exact .const (by simpa [opOk] using h)
  | sig s => exact .sig (by simpa [opOk] using h)
  | held s => exact .held (by simpa [opOk] using h)
  | not a => simp [opOk] at h; exact .not h.1 h.2
  | neg a => simp [opOk] at h; exact .neg h.1 h.2
  | redAnd a => simp [opOk] at h; rw [h.2]; exact .redAnd h.1
  | redOr a => simp [opOk] at h; rw [h.2]; exact .redOr h.1
  | redXor a => simp [opOk] at h; rw [h.2]; exact .redXor h.1
  | bin k a b => simp [opOk] at h; exact .bin h.1.1.1 h.1.1.2 h.1.2 h.2
  | cmp k a b => simp [opOk] at h; rw [h.2]; exact .cmp h.1.1.1 h.1.1.2 h.1.2
  | shift k a b => simp [opOk] at h; exact .shift h.1.1 h.1.2 h.2
  | pow sa sb a b => simp [opOk] at h; exact .pow h.1.1 h.1.2 h.2
  | mux c a b =>
    simp [opOk] at h
    exact .mux h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2
  | concat as =>
    simp [opOk] at h
    exact .concat h.1.1 h.1.2 h.2
  | extract a lo => simp [opOk] at h; exact .extract h.1 h.2
  | zext a => simp [opOk] at h; exact .zext h.1 h.2
  | sext a => simp [opOk] at h; exact .sext h.1.1 h.1.2 h.2
  | repl n a => simp [opOk] at h; exact .repl h.1.1 h.1.2 h.2
  | amux j as d =>
    simp [opOk] at h
    exact .amux h.1.1.1 h.1.1.2 h.1.2 h.2

/-- Check the nodes; `none` if they are well-formed, else the first bad
node. -/
def badNode? (ns : Array Node) (ss : Array Signal) : Option Nat :=
  (List.range ns.size).find? fun i =>
    match ns[i]? with
    | some n => !(decide (0 < n.width) && opOk (widthIn ns) i (sigWidth ss) n.op n.width)
    | none => true

def checkNodes (ns : Array Node) (ss : Array Signal) : Bool := (badNode? ns ss).isNone

theorem checkNodes_sound (ns : Array Node) (ss : Array Signal)
    (h : checkNodes ns ss = true) : WF ns ss := by
  intro i hi
  simp only [checkNodes, badNode?, Option.isNone_iff_eq_none, List.find?_eq_none] at h
  have := h i (List.mem_range.mpr hi)
  simp only [Array.getElem?_eq_getElem hi] at this
  have h2 : (decide (0 < ns[i].width) && opOk (widthIn ns) i (sigWidth ss) ns[i].op ns[i].width) = true := by
    revert this; cases (decide (0 < ns[i].width) && opOk (widthIn ns) i (sigWidth ss) ns[i].op ns[i].width) <;> simp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨h2.1, opOk_sound _ _ _ _ _ h2.2⟩

/-- Check the drivers: references and widths, and that the drivers of
each signal partition its bits (none for an input of the top-level
module).  Returns the error messages. -/
def checkDrivers (d : Design) : Array String := Id.run do
  let mut errs : Array String := #[]
  let wd := widthIn d.nodes
  let ok (n w : Nat) : Bool := n < d.nodes.size && wd n == w
  -- the bits of each signal that are driven
  let mut cover : Array Nat := Array.replicate d.sigs.size 0
  for dr in d.drivers do
    let some s := d.sigs[dr.sig]? | errs := errs.push s!"driver of unknown signal {dr.sig}"; continue
    if dr.width == 0 || dr.lo + dr.width > s.width then
      errs := errs.push s!"driver of '{s.name}' out of range"
      continue
    if s.dir == .input then errs := errs.push s!"input '{s.name}' is driven"
    let m := mask dr.width <<< dr.lo
    if cover[dr.sig]! &&& m != 0 then errs := errs.push s!"'{s.name}' has several drivers"
    cover := cover.modify dr.sig (· ||| m)
    let good := match dr.kind with
      | .comb n => ok n dr.width
      | .reg c _ dn as => ok c 1 && ok dn dr.width && as.all fun a => ok a.cond 1 && ok a.val dr.width
      | .latch en dn => (ok en 1 || ok en dr.width) && ok dn dr.width
    unless good do errs := errs.push s!"driver of '{s.name}': bad node or width"
    if let some v := dr.init then
      unless v < 2 ^ dr.width do errs := errs.push s!"initial value of '{s.name}' too wide"
  let mut isFree : Array Bool := Array.replicate d.sigs.size false
  for i in d.free do
    if cover[i]? != some 0 then errs := errs.push s!"free signal {i} is driven or unknown"
    isFree := isFree.set! i true
  for i in [0:d.sigs.size] do
    let s := d.sigs[i]!
    if s.width == 0 then errs := errs.push s!"signal '{s.name}' has width 0"
    if s.dir != .input && !isFree[i]! && cover[i]! != mask s.width then
      errs := errs.push s!"signal '{s.name}' is not fully driven"
  return errs

/-- All checks of a synthesized design. -/
def checkDesign (d : Design) : Array String :=
  let nodeErr := match badNode? d.nodes d.sigs with
    | some i => #[s!"node %{i} is not well-formed"]
    | none => #[]
  nodeErr ++ checkDrivers d

/-! ## Statistics -/

structure Stats where
  inputs : Nat := 0
  inputBits : Nat := 0
  outputs : Nat := 0
  outputBits : Nat := 0
  signals : Nat := 0
  nodes : Nat := 0
  constNodes : Nat := 0
  combDrivers : Nat := 0
  regs : Nat := 0
  regBits : Nat := 0
  asyncRegs : Nat := 0
  latches : Nat := 0
  latchBits : Nat := 0
  arrays : Nat := 0
  arrayBits : Nat := 0

def Design.stats (d : Design) : Stats := Id.run do
  let mut s : Stats := { signals := d.sigs.size, nodes := d.nodes.size }
  for x in d.sigs do
    match x.dir with
    | .input => s := { s with inputs := s.inputs + 1, inputBits := s.inputBits + x.width }
    | .output => s := { s with outputs := s.outputs + 1, outputBits := s.outputBits + x.width }
    | .none => pure ()
  for n in d.nodes do
    if n.op matches .const _ then s := { s with constNodes := s.constNodes + 1 }
  for dr in d.drivers do
    match dr.kind with
    | .comb _ => s := { s with combDrivers := s.combDrivers + 1 }
    | .reg _ _ _ as =>
      s := { s with regs := s.regs + 1, regBits := s.regBits + dr.width,
                    asyncRegs := s.asyncRegs + (if as.isEmpty then 0 else 1) }
    | .latch .. => s := { s with latches := s.latches + 1, latchBits := s.latchBits + dr.width }
  for a in d.arrays do
    s := { s with arrays := s.arrays + 1, arrayBits := s.arrayBits + a.elems * a.width }
  return s

end SV.Rtl
