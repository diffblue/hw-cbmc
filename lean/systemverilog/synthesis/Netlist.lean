/-
  Construction of the RTL netlist (`Rtl.lean`): nodes are hash-consed
  (structurally equal nodes are shared) and simplified when they are
  created: constant operands are folded with `Rtl.evalOp`, and a few
  local rewrites (neutral elements, `mux` with a constant or repeated
  condition, extraction from concatenations and extensions, shifts by a
  constant) keep the netlist small.  Every rewrite preserves the value
  and the width of the node.
-/
import synthesis.Rtl
import lexer.Token
import Std.Data.HashMap

namespace SV.Synth

open SV.Rtl

/-- A diagnostic of synthesis: an error is a construct that is not
synthesized (the result is partial), a warning a construct that is
synthesized with the usual synthesis interpretation (or ignored as
synthesis tools do). -/
structure Diag where
  err : Bool
  pos : Pos
  ctx : String
  msg : String
  deriving Inhabited

/-- The netlist under construction. -/
structure Net where
  nodes : Array Node := #[]
  memo : Std.HashMap Node Nat := {}
  sigs : Array Signal := #[]
  drivers : Array Driver := #[]
  arrays : Array ArrayInfo := #[]
  deriving Inhabited

def Net.width (n : Net) (i : Nat) : Nat := widthIn n.nodes i

def Net.op? (n : Net) (i : Nat) : Option Op := n.nodes[i]?.map (·.op)

def Net.const? (n : Net) (i : Nat) : Option Nat :=
  match n.op? i with
  | some (.const v) => some v
  | _ => none

/-- Add a node without simplification (hash-consed). -/
def Net.raw (n : Net) (op : Op) (w : Nat) : Net × Nat :=
  let nd : Node := { op, width := w }
  match n.memo.get? nd with
  | some i => (n, i)
  | none =>
    let i := n.nodes.size
    ({ n with nodes := n.nodes.push nd, memo := n.memo.insert nd i }, i)

def Net.mkConst (n : Net) (v w : Nat) : Net × Nat := n.raw (.const (v % 2 ^ w)) w

/-- The maximum number of simplification steps for one new node. -/
def simpFuel : Nat := 64

/-- The run `(lo, k)` of ones of a mask `c` of width `w` that has a single
run of ones (not all ones). -/
def oneRun (c w : Nat) : Option (Nat × Nat) :=
  if c == 0 || c ≥ mask w then none else
  let lo := (List.range w).find? (c.testBit ·) |>.getD 0
  let r := c >>> lo
  let k := (r + 1).log2
  if r + 1 == 2 ^ k then some (lo, k) else none

/-- Append a node (without hash-consing): the fallback of `Net.ensure`. -/
def Net.push (n : Net) (op : Op) (w : Nat) : Net × Nat :=
  ({ n with nodes := n.nodes.push { op, width := w } }, n.nodes.size)

/-- The result `r` of a simplification of node `op` of width `w` if it has
width `w`, else the node `op` itself.  So `Net.node` returns a node of the
requested width by construction (`Net.node_width`); for operands with the
widths required by `OpWF` the simplifications preserve the width and the
fallback is not taken. -/
@[inline] def Net.ensure (op : Op) (w : Nat) (r : Net × Nat) : Net × Nat :=
  if r.1.width r.2 == w then r else r.1.push op w

/-- Simplify and add a node.  The operands must be existing nodes with
the widths required by `OpWF`. -/
def Net.node (fuel : Nat) (n : Net) (op : Op) (w : Nat) : Net × Nat :=
  Net.ensure op w <|
  match fuel with
  | 0 => n.raw op w
  | fuel + 1 =>
  let wd := n.width
  let cst := n.const?
  let args := op.args
  -- constant folding (no signal reads)
  let isSig := op matches .sig _
  if !isSig && args.all (fun a => (cst a).isSome) && !(op matches .const _) then
    n.mkConst (evalOp w op (fun a => (cst a).getD 0) wd (fun _ => 0)) w
  else
  let ones := mask w
  let isC (a : Nat) (v : Nat) : Bool := cst a == some v
  match op with
  | .not a =>
    match n.op? a with
    | some (.not b) => (n, b)
    | _ => n.raw op w
  | .bin k a b =>
    -- constants on the right for commutative operators
    let comm := k == .and || k == .or || k == .xor || k == .add || k == .mul
    if comm && (cst a).isSome && (cst b).isNone then n.node fuel (.bin k b a) w
    else
    match k with
    | .and =>
      if isC b 0 then n.mkConst 0 w else if isC b ones || a == b then (n, a) else
      -- a mask with one run of ones: a part-select (exact bit dependencies)
      match (cst b).bind (oneRun · w) with
      | some (lo, k) =>
        let (n1, e) := n.node fuel (.extract a lo) k
        let (n2, hi) := if lo + k < w then
            let (n2, z) := n1.mkConst 0 (w - lo - k)
            (n2, [z])
          else (n1, [])
        let (n3, low) := if lo > 0 then
            let (n3, z) := n2.mkConst 0 lo
            (n3, [z])
          else (n2, [])
        n3.node fuel (.concat (hi ++ [e] ++ low)) w
      | none => n.raw op w
    | .or =>
      if isC b 0 || a == b then (n, a) else if isC b ones then n.mkConst ones w else n.raw op w
    | .xor => if isC b 0 then (n, a) else if a == b then n.mkConst 0 w else n.raw op w
    | .add | .sub => if isC b 0 then (n, a) else n.raw op w
    | .mul => if isC b 1 then (n, a) else if isC b 0 then n.mkConst 0 w else n.raw op w
    | _ => n.raw op w
  | .mux c a b =>
    match cst c with
    | some v => (n, if v != 0 then a else b)
    | none =>
    if a == b then (n, a) else
    match n.op? c with
    | some (.not c') => n.node fuel (.mux c' b a) w
    | _ =>
    -- a repeated condition in a branch
    let a := match n.op? a with
      | some (.mux c2 x _) => if c2 == c then x else a
      | _ => a
    let b := match n.op? b with
      | some (.mux c2 _ y) => if c2 == c then y else b
      | _ => b
    if a == b then (n, a) else
    if w == 1 then
      if isC a 1 && isC b 0 then (n, c)
      else if isC a 0 && isC b 1 then n.node fuel (.not c) 1
      else if isC b 0 then n.node fuel (.bin .and c a) 1
      else if isC a 1 then n.node fuel (.bin .or c b) 1
      else if isC a 0 then
        let (n, nc) := n.node fuel (.not c) 1
        n.node fuel (.bin .and nc b) 1
      else if isC b 1 then
        let (n, nc) := n.node fuel (.not c) 1
        n.node fuel (.bin .or nc a) 1
      else n.raw (.mux c a b) w
    else
    -- all ones or all zeros: the replicated condition
    if isC a ones && isC b 0 then n.node fuel (.repl w c) w
    else if isC a 0 && isC b ones then
      let (n, nc) := n.node fuel (.not c) 1
      n.node fuel (.repl w nc) w
    else
    match n.op? a, n.op? b with
    | some (.repl k x), some (.repl k' y) =>
      if k == k' && wd x == wd y then
        let (n, m) := n.node fuel (.mux c x y) (wd x)
        n.node fuel (.repl k m) w
      else n.raw (.mux c a b) w
    | _, _ => n.raw (.mux c a b) w
  | .redAnd a | .redOr a | .redXor a =>
    if wd a == 1 then (n, a)
    else match op, n.op? a with
      | .redOr _, some (.zext b) => n.node fuel (.redOr b) 1
      | _, _ => n.raw op w
  | .cmp k a b =>
    if a == b then n.mkConst (if k == .eq || k == .ule || k == .sle then 1 else 0) 1
    else
    match k, cst b with
    | .eq, some v =>
      if wd a == 1 then (if v == 1 then (n, a) else n.node fuel (.not a) 1)
      else match n.op? a with
        | some (.zext x) =>
          if v < 2 ^ wd x then
            let (n, c) := n.mkConst v (wd x)
            n.node fuel (.cmp .eq x c) 1
          else n.mkConst 0 1
        | _ => n.raw op w
    | .ult, some 0 => n.mkConst 0 1
    | _, _ => n.raw op w
  | .shift k a b =>
    match cst b with
    | some s =>
      if s == 0 then (n, a)
      else if s ≥ w then
        match k with
        | .ashr =>
          let (n, msb) := n.node fuel (.extract a (w - 1)) 1
          n.node fuel (.repl w msb) w
        | _ => n.mkConst 0 w
      else
        match k with
        | .shl =>
          let (n, lo) := n.node fuel (.extract a 0) (w - s)
          let (n, z) := n.mkConst 0 s
          n.node fuel (.concat [lo, z]) w
        | .lshr =>
          let (n, hi) := n.node fuel (.extract a s) (w - s)
          let (n, z) := n.mkConst 0 s
          n.node fuel (.concat [z, hi]) w
        | .ashr =>
          let (n, hi) := n.node fuel (.extract a s) (w - s)
          let (n, msb) := n.node fuel (.extract a (w - 1)) 1
          let (n, ext) := n.node fuel (.repl s msb) s
          n.node fuel (.concat [ext, hi]) w
    | none => n.raw op w
  | .extract a lo =>
    if lo == 0 && w == wd a then (n, a) else
    match n.op? a with
    | some (.extract b lo2) => n.node fuel (.extract b (lo + lo2)) w
    | some (.zext b) =>
      if lo + w ≤ wd b then n.node fuel (.extract b lo) w
      else if lo ≥ wd b then n.mkConst 0 w
      else
        let (n, x) := n.node fuel (.extract b lo) (wd b - lo)
        n.node fuel (.zext x) w
    | some (.sext b) =>
      if lo + w ≤ wd b then n.node fuel (.extract b lo) w else n.raw op w
    | some (.concat parts) =>
      -- the parts, least significant first, with their offsets
      let rec find (ps : List Nat) (off : Nat) : Option (Nat × Nat) :=
        match ps with
        | [] => none
        | p :: rest =>
          if lo ≥ off && lo + w ≤ off + wd p then some (p, lo - off)
          else if lo < off + wd p then none
          else find rest (off + wd p)
      match find parts.reverse 0 with
      | some (p, l) => n.node fuel (.extract p l) w
      | none =>
        -- the slice spans several parts: the concatenation of their
        -- slices, from the least significant part (`off` is its offset)
        let (net, acc, _) := parts.reverse.foldl (fun (net, acc, off) p =>
            let wp := wd p
            let l := max lo off
            let h := min (lo + w) (off + wp)
            if l < h then
              let (n', x) := net.node fuel (.extract p (l - off)) (h - l)
              (n', x :: acc, off + wp)
            else (net, acc, off + wp)) (n, ([] : List Nat), 0)
        net.node fuel (.concat acc) w
    | some (.repl _ b) =>
      let wb := wd b
      if wb > 0 && lo % wb + w ≤ wb then n.node fuel (.extract b (lo % wb)) w else n.raw op w
    | _ => n.raw op w
  | .zext a =>
    if wd a == w then (n, a)
    else match n.op? a with
      | some (.zext b) => n.node fuel (.zext b) w
      | _ => n.raw op w
  | .sext a =>
    if wd a == w then (n, a)
    else match n.op? a with
      | some (.sext b) => n.node fuel (.sext b) w
      | some (.zext b) => if wd b < wd a then n.node fuel (.zext b) w else n.raw op w
      | _ => n.raw op w
  | .repl k a => if k == 1 then (n, a) else n.raw op w
  | .concat as =>
    -- flatten nested concatenations, merge adjacent constants and
    -- adjacent extractions of the same node
    let flat := as.flatMap fun a => match n.op? a with
      | some (.concat bs) => bs
      | _ => [a]
    let step (acc : Net × List Nat) (x : Nat) : Net × List Nat :=
      let (n, out) := acc
      match out with
      | [] => (n, [x])
      | p :: rest =>
        match n.op? p, n.op? x with
        -- (the widths in the current net: `p` may be a node of this fold)
        | some (.const u), some (.const v) =>
          let (n, c) := n.mkConst ((u <<< n.width x) ||| v) (n.width p + n.width x)
          (n, c :: rest)
        | some (.extract b l1), some (.extract b' l2) =>
          if b == b' && l2 + n.width x == l1 then
            let (n, e) := n.node 0 (.extract b l2) (n.width p + n.width x)
            (n, e :: rest)
          else (n, x :: out)
        | _, _ => (n, x :: out)
    let (n, rev) := flat.foldl step (n, [])
    match rev.reverse with
    | [x] =>
      -- a whole extraction is its base
      match n.op? x with
      | some (.extract b 0) => if wd b == w then (n, b) else (n, x)
      | _ => (n, x)
    | parts => n.raw (.concat parts) w
  | .amux i as d =>
    match cst i with
    | some v => (n, (as[v]?).getD d)
    | none => if as.all (· == d) then (n, d) else n.raw op w
  | _ => n.raw op w

end SV.Synth
