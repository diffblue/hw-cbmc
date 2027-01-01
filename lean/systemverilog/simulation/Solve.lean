/-
  The solver of the constraints of `randomize` (Clause 18 of IEEE
  1800-2023): `Random.lean` translates the constraints to a Boolean
  circuit, and `solve` finds random values of the variables that satisfy
  it.

  * `Sat`: a CDCL satisfiability solver with assumptions.  It decides
    whether there is a solution, so `randomize` fails only when there is
    none.  What it concludes is checked by `Refute.lean`.
  * `solve`: the values.  They are drawn uniformly from the domains of
    the variables until the constraints hold, which gives each solution
    the same probability (18.3).  When that does not find a solution, a
    solution of the SAT solver is the start of a random walk between
    solutions, which approximates the uniform distribution.

  The answers carry their proofs (`Answer`); `SolveProof.lean` states what
  is proved.
-/

import simulation.Refute
import Std.Data.HashSet

namespace SV.Sim.Rand

/-! ## Random numbers -/

/-- The next state and the output of the generator SplitMix64. -/
def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (s, z ^^^ (z >>> 31))

/-- Computations with a random number generator. -/
abbrev RM := StateM UInt64

def next : RM UInt64 := modifyGet fun s => let (s, z) := splitmix s; (z, s)

/-- A random number below `n` (`0` for `n = 0`). -/
def below (n : Nat) : RM Nat := do
  if n ≤ 1 then return 0
  -- 64 bits more than needed: the bias of the remainder is negligible
  let mut x := 0
  for _ in [0:n.log2 / 64 + 2] do x := (x <<< 64) ||| (← next).toNat
  return x % n

/-! ## Evaluation -/

/-- The number of assignments that are evaluated at a time: their values
are the bits of a natural number that is stored without a box. -/
def lanes : Nat := 60
def allLanes : Nat := 2 ^ lanes - 1

/-- The values of the nodes `order` (in ascending order, without inputs)
for `lanes` assignments of the inputs. -/
def Aig.eval (g : Aig) (order : Array Nat) (inputs : Array Nat) : Array Nat := Id.run do
  let mut v := inputs
  for i in order do
    let (a, b) := g.nodes[i]!
    let x := v[a / 2]!
    let x := if a % 2 == 1 then x ^^^ allLanes else x
    let y := v[b / 2]!
    let y := if b % 2 == 1 then y ^^^ allLanes else y
    v := v.set! i (x &&& y)
  return v

/-- The values of a literal. -/
def litVal (v : Array Nat) (l : Lit) : Nat :=
  if l % 2 == 1 then v[l / 2]! ^^^ allLanes else v[l / 2]!

/-- The nodes that the literals `ls` depend on. -/
def Aig.cone (g : Aig) (ls : Array Lit) : Array Bool := Id.run do
  let mut m := Array.replicate g.nodes.size false
  for l in ls do m := m.set! (l / 2) true
  for k in [0:g.nodes.size] do
    let i := g.nodes.size - 1 - k
    if m[i]! then
      let (a, b) := g.nodes[i]!
      m := (m.set! (a / 2) true).set! (b / 2) true
  return m

/-- The nodes to be evaluated for the literals `ls`. -/
def Aig.order (g : Aig) (ls : Array Lit) : Array Nat := Id.run do
  let m := g.cone ls
  let mut out := #[]
  for i in [1:g.nodes.size] do
    if m[i]! && g.nodes[i]! != (0, 0) then out := out.push i
  return out

/-! ## Satisfiability -/

/-- The state of the SAT solver; the variables are the nodes of a circuit. -/
structure Sat where
  clauses : Array (Array Lit) := #[]
  /-- the clauses watched by each literal -/
  watches : Array (Array Nat)
  /-- 0: false, 1: true, 2: not assigned -/
  value   : Array UInt8
  level   : Array Nat
  /-- the clause that implied the variable, plus 1 -/
  reason  : Array Nat
  trail   : Array Lit := #[]
  lims    : Array Nat := #[]
  qhead   : Nat := 0
  act     : Array Float
  inc     : Float := 1
  phase   : Array Bool
  /-- a binary heap of variables by activity, and their positions plus 1 -/
  heap    : Array Nat := #[]
  pos     : Array Nat
  /-- the variables seen in the analysis of a conflict -/
  seen    : Array Bool
  /-- a conflict without decisions was found -/
  unsat   : Bool := false
  /-- the literals of the trail that `Db.fix` has seen -/
  nfix    : Nat := 0
  deriving Inhabited

namespace Sat

def init (n : Nat) : Sat :=
  { watches := Array.replicate (2 * n) #[], value := Array.replicate n 2,
    level := Array.replicate n 0, reason := Array.replicate n 0,
    act := Array.replicate n 0, phase := Array.replicate n false,
    pos := Array.replicate n 0, seen := Array.replicate n false }

@[inline] def valOf (s : Sat) (l : Lit) : UInt8 :=
  let v := s.value[l / 2]!
  if v == 2 then 2 else if l % 2 == 1 then 1 - v else v

def heapSwap (s : Sat) (i j : Nat) : Sat :=
  let x := s.heap[i]!
  let y := s.heap[j]!
  { s with heap := (s.heap.set! i y).set! j x, pos := (s.pos.set! y (i + 1)).set! x (j + 1) }

def heapUp (s : Sat) (i : Nat) : Sat := Id.run do
  let mut s := s
  let mut i := i
  for _ in [0:64] do
    if i == 0 then break
    let p := (i - 1) / 2
    if s.act[s.heap[i]!]! > s.act[s.heap[p]!]! then
      s := s.heapSwap i p
      i := p
    else break
  return s

def heapDown (s : Sat) : Sat := Id.run do
  let mut s := s
  let mut i := 0
  for _ in [0:64] do
    let l := 2 * i + 1
    if l ≥ s.heap.size then break
    let c := if l + 1 < s.heap.size && s.act[s.heap[l + 1]!]! > s.act[s.heap[l]!]! then l + 1 else l
    if s.act[s.heap[c]!]! > s.act[s.heap[i]!]! then
      s := s.heapSwap i c
      i := c
    else break
  return s

def heapInsert (s : Sat) (v : Nat) : Sat :=
  if s.pos[v]! != 0 then s
  else
    let n := s.heap.size
    heapUp { s with heap := s.heap.push v, pos := s.pos.set! v (n + 1) } n

def heapPop (s : Sat) : Nat × Sat :=
  let v := s.heap[0]!
  let s := s.heapSwap 0 (s.heap.size - 1)
  (v, heapDown { s with heap := s.heap.pop, pos := s.pos.set! v 0 })

def assign (s : Sat) (l : Lit) (reason : Nat) : Sat :=
  let v := l / 2
  { s with value := s.value.set! v (if l % 2 == 1 then 0 else 1), reason := s.reason.set! v reason,
           level := s.level.set! v s.lims.size, trail := s.trail.push l }

/-- Undo the decisions after the first `lvl`. -/
def backtrack (s : Sat) (lvl : Nat) : Sat := Id.run do
  if s.lims.size ≤ lvl then return s
  let n := s.lims[lvl]!
  let mut s := s
  for _ in [n:s.trail.size] do
    let l := s.trail.back!
    let v := l / 2
    s := { s with trail := s.trail.pop, value := s.value.set! v 2, phase := s.phase.set! v (l % 2 == 0) }
    s := s.heapInsert v
  return { s with lims := s.lims.extract 0 lvl, qhead := n }

/-- Unit propagation; the index of a conflicting clause, if any. -/
def propagate (s : Sat) : Option Nat × Sat := Id.run do
  let mut s := s
  -- each round takes one assigned literal
  for _ in [0:s.value.size + 1] do
    if s.qhead ≥ s.trail.size then break
    let q := lnot s.trail[s.qhead]!
    let ws := s.watches[q]!
    s := { s with qhead := s.qhead + 1, watches := s.watches.set! q #[] }
    let mut keep : Array Nat := #[]
    let mut confl : Option Nat := none
    for k in [0:ws.size] do
      let ci := ws[k]!
      if confl.isSome then keep := keep.push ci; continue
      if s.clauses[ci]![0]! == q then
        s := { s with clauses := s.clauses.modify ci fun c => c.swapIfInBounds 0 1 }
      let first := s.clauses[ci]![0]!
      if s.valOf first == 1 then keep := keep.push ci; continue
      let mut found := 0
      for j in [2:s.clauses[ci]!.size] do
        if s.valOf (s.clauses[ci]![j]!) != 0 then found := j; break
      if found != 0 then
        let l := s.clauses[ci]![found]!
        s := { s with clauses := s.clauses.modify ci fun c => c.swapIfInBounds 1 found,
                      watches := s.watches.modify l fun a => a.push ci }
      else
        keep := keep.push ci
        if s.valOf first == 0 then confl := some ci
        else s := s.assign first (ci + 1)
    s := { s with watches := s.watches.set! q keep }
    if confl.isSome then return (confl, s)
  return (none, s)

def bump (s : Sat) (v : Nat) : Sat :=
  let s := { s with act := s.act.modify v (· + s.inc) }
  let s := if s.act[v]! > 1e100 then
      { s with act := s.act.map (· * 1e-100), inc := s.inc * 1e-100 }
    else s
  if s.pos[v]! != 0 then s.heapUp (s.pos[v]! - 1) else s

/-- Record the literals that hold without decisions in `db`. -/
def sync (db : Db F) (s : Sat) : Db F × Sat := Id.run do
  let n := if s.lims.isEmpty then s.trail.size else s.lims[0]!
  if n ≤ s.nfix then return (db, s)
  let mut db := db
  for i in [s.nfix:n] do db := db.fix (s.reason[s.trail[i]! / 2]! - 1)
  return (db, { s with nfix := n })

/-- The clause `ci` is false without decisions. -/
def concede (db : Db F) (s : Sat) (ci : Nat) : Db F × Sat :=
  let (db, s) := s.sync db
  (db.fix ci, { s with unsat := true })

/-- Add a clause without assumptions. -/
def addClause (db : Db F) (s : Sat) (c : Clause) (h : ∀ τ, F τ → Holds τ c) : Db F × Sat :=
  let s := s.backtrack 0
  if s.unsat || c.any (fun l => s.valOf l == 1) then (db, s)
  else
    let db := db.add c h
    let i := s.clauses.size
    let c := c.filter fun l => s.valOf l != 0
    let s := { s with clauses := s.clauses.push c }
    match c.size with
    | 0 => s.concede db i
    | 1 =>
      match (s.assign c[0]! (i + 1)).propagate with
      | (some ci, s) => s.concede db ci
      | (none, s) => (db, s)
    | _ => (db, { s with watches := (s.watches.modify c[0]! (·.push i)).modify c[1]! (·.push i) })

/-- The clause learned from a conflict (first unique implication point),
the clauses that imply it, and the level to return to. -/
def analyze (s : Sat) (confl : Nat) : Array Lit × List Nat × Nat × Sat := Id.run do
  let mut s := s
  let mut marked : Array Nat := #[]
  let mut learnt : Array Lit := #[0]
  let mut open_ := 0
  let mut ci := confl
  let mut hints := [confl]
  let mut idx := s.trail.size
  let mut p : Option Lit := none
  for _ in [0:s.trail.size + 1] do
    let c := s.clauses[ci]!
    for l in c do
      if some l == p then continue
      let v := l / 2
      if !s.seen[v]! && s.level[v]! > 0 then
        s := { s with seen := s.seen.set! v true }
        marked := marked.push v
        s := s.bump v
        if s.level[v]! ≥ s.lims.size then open_ := open_ + 1
        else learnt := learnt.push l
    -- the last assigned variable of the current level in the clause
    for _ in [0:s.trail.size] do
      idx := idx - 1
      if s.seen[s.trail[idx]! / 2]! then break
    let l := s.trail[idx]!
    p := some l
    open_ := open_ - 1
    if open_ == 0 then
      learnt := learnt.set! 0 (lnot l)
      break
    ci := s.reason[l / 2]! - 1
    hints := ci :: hints
  for v in marked do s := { s with seen := s.seen.set! v false }
  -- the second watched literal has the highest level of the others
  let mut lvl := 0
  for i in [1:learnt.size] do
    let k := s.level[learnt[i]! / 2]!
    if k > lvl then
      lvl := k
      learnt := learnt.swapIfInBounds 1 i
  return (learnt, hints, lvl, { s with inc := s.inc * 1.05 })

/-- The number of conflicts after which a problem is given up. -/
def maxConflicts : Nat := 100000

/-- Is there an assignment that satisfies `F` and the assumptions `as`? -/
inductive Verdict (F : (Nat → Bool) → Prop) (as : Array Lit) where
  /-- the assignment is in `Sat.value` -/
  | sat
  | unsat (h : Db.Refuted F as)
  /-- given up -/
  | unknown
  deriving Inhabited

def Verdict.isSat : Verdict F as → Bool
  | .sat => true
  | _ => false

/-- There is none if `F` has been refuted. -/
def noModel (db : Db F) (as : Array Lit) : Verdict F as :=
  if h : db.refuted = true then .unsat fun τ hτ => (db.refuted_ok h τ hτ).elim else .unknown

def solve (db : Db F) (s : Sat) (assumps : Array Lit) : Verdict F assumps × Db F × Sat := Id.run do
  let mut s := s.backtrack 0
  let mut db := db
  if s.unsat then return (noModel db assumps, db, s)
  let mut conflicts := 0
  let mut limit := 100
  -- each round is a conflict or a decision
  for _ in [0:maxConflicts * 1000] do
    let (r, s') := s.propagate
    s := s'
    match r with
    | some ci =>
      if s.lims.isEmpty then
        let (db', s') := s.concede db ci
        return (noModel db' assumps, db', s')
      conflicts := conflicts + 1
      if conflicts > maxConflicts then return (.unknown, db, s)
      let (c, hints, lvl, s') := s.analyze ci
      let (db', s') := s'.sync db
      let (ok, db') := db'.learn c hints
      db := db'
      s := s'.backtrack lvl
      if !ok then return (.unknown, db, s)
      let i := s.clauses.size
      s := { s with clauses := s.clauses.push c }
      if c.size > 1 then
        s := { s with watches := (s.watches.modify c[0]! (·.push i)).modify c[1]! (·.push i) }
      s := s.assign c[0]! (i + 1)
    | none =>
      if conflicts ≥ limit then
        limit := conflicts + limit / 2 + 100
        s := s.backtrack 0
        continue
      let mut dec : Option Lit := none
      if s.lims.size < assumps.size then
        let a := assumps[s.lims.size]!
        match s.valOf a with
        | 0 =>
          -- the assumptions so far imply its negation
          let (db', s') := s.sync db
          let hints := s'.trail.foldr (fun l hs =>
            let r := s'.reason[l / 2]!
            if r == 0 then hs else (r - 1) :: hs) []
          let (r, db') := db'.refute assumps hints
          if h : r.1 = true then return (.unsat (r.2 h), db', s')
          return (.unknown, db', s')
        | 1 => s := { s with lims := s.lims.push s.trail.size }; continue
        | _ => dec := some a
      else
        for _ in [0:s.heap.size] do
          let (v, s') := s.heapPop
          s := s'
          if s.value[v]! == 2 then
            dec := some (if s.phase[v]! then 2 * v else 2 * v + 1)
            break
      match dec with
      | none => return (.sat, db, s)
      | some l => s := { s with lims := s.lims.push s.trail.size }.assign l 0
  return (.unknown, db, s)

end Sat

/-! ## Domains -/

/-- A set of integers: disjoint intervals in ascending order. -/
abbrev Dom := Array (Int × Int)

namespace Dom

def inter (x y : Dom) : Dom := Id.run do
  let mut out := #[]
  let mut i := 0
  let mut j := 0
  for _ in [0:x.size + y.size] do
    if i ≥ x.size || j ≥ y.size then break
    let (a, b) := x[i]!
    let (c, d) := y[j]!
    if max a c ≤ min b d then out := out.push (max a c, min b d)
    if b < d then i := i + 1 else j := j + 1
  return out

/-- The union of intervals in any order. -/
def ofRanges (rs : Array (Int × Int)) : Dom := Id.run do
  let mut out : Dom := #[]
  for (a, b) in (rs.filter fun (a, b) => a ≤ b).qsort fun p q => p.1 < q.1 do
    match out.back? with
    | some (c, d) => if a ≤ d + 1 then out := out.pop.push (c, max b d) else out := out.push (a, b)
    | none => out := out.push (a, b)
  return out

def union (x y : Dom) : Dom := ofRanges (x ++ y)

/-- The integers of `[lo, hi]` that are not in `x`. -/
def compl (x : Dom) (lo hi : Int) : Dom := Id.run do
  let mut out : Dom := #[]
  let mut a := lo
  for (c, d) in x do
    if a < c then out := out.push (a, min hi (c - 1))
    a := max a (d + 1)
  if a ≤ hi then out := out.push (a, hi)
  return out.filter fun (a, b) => a ≤ b

def card (x : Dom) : Nat := x.foldl (fun n (a, b) => n + (b - a + 1).toNat) 0

def contains (x : Dom) (v : Int) : Bool := x.any fun (a, b) => a ≤ v && v ≤ b

/-- The `k`-th element. -/
def nth (x : Dom) (k : Nat) : Int := Id.run do
  let mut k := k
  for (a, b) in x do
    let n := (b - a + 1).toNat
    if k < n then return a + k
    k := k - n
  return (x[0]?.map (·.1)).getD 0

def sample (x : Dom) : RM Int := return x.nth (← below x.card)

end Dom

/-! ## Problems -/

/-- A random variable: its bits (inputs of the circuit), whether its value
is signed, a set that contains all its legal values, and for a `randc`
variable (18.4.2) the values of its current cycle so far. -/
structure RVar where
  bits   : Bits
  signed : Bool
  dom    : Dom
  used   : Option (Std.HashSet Int) := none
  deriving Inhabited

/-- A condition that may be required, with domains that then hold. -/
structure Choice where
  lit  : Lit
  doms : Array (Nat × Dom) := #[]
  deriving Inhabited

structure Problem where
  aig   : Aig
  vars  : Array RVar
  hard  : Array Lit
  /-- soft constraints (18.5.13), the highest priority first -/
  soft  : Array Choice := #[]
  /-- distributions (18.5.3): the items with their weights -/
  dists : Array (Array (Nat × Choice)) := #[]
  /-- the variables to be solved before the others (18.5.9), in order -/
  first : Array Nat := #[]
  deriving Inhabited

inductive Outcome where
  /-- the values of the variables, and the `randc` variables that start a
  new cycle -/
  | sat (vals : Array Int) (cycles : Array Nat)
  | unsat
  | unknown
  deriving Inhabited

/-- The bits of the value `x`. -/
def pattern (w : Nat) (x : Int) : Nat := (x % (2 ^ w : Int)).toNat

/-- The value of the bits `n`. -/
def valueOf (v : RVar) (n : Nat) : Int :=
  if v.signed && n.testBit (v.bits.size - 1) then (n : Int) - 2 ^ v.bits.size else n

/-- Set the variable `v` to `x` in the assignments `mask`. -/
def setLanes (inp : Array Nat) (v : RVar) (x : Int) (mask : Nat) : Array Nat := Id.run do
  let n := pattern v.bits.size x
  let mut inp := inp
  for i in [0:v.bits.size] do
    let k := v.bits[i]! / 2
    let old := inp[k]!
    inp := inp.set! k (if n.testBit i then old ||| mask else old &&& (mask ^^^ allLanes))
  return inp

/-- The assignments of the nodes of `g` in which the literals `ls` hold. -/
def Models (g : Aig) (ls : Array Lit) (τ : Nat → Bool) : Prop :=
  ∃ env, τ = g.val env ∧ ∀ l, l ∈ ls → litv τ l = true

/-- A literal that holds in all assignments that satisfy `F`. -/
def Implied (F : (Nat → Bool) → Prop) := {l : Lit // ∀ τ, F τ → litv τ l = true}

instance : Inhabited (Implied (Models g ls)) := ⟨1, by
  rintro τ ⟨env, rfl, _⟩; simp [litv, val_zero]⟩

/-- The operands of a conjunction that holds. -/
theorem implied_gate {g : Aig} {ls : Array Lit} {l a b : Nat}
    (hl : ∀ τ, Models g ls τ → litv τ l = true) (h0 : l % 2 = 0) (h : g.gate? (l / 2) = some (a, b)) :
    (∀ τ, Models g ls τ → litv τ a = true) ∧ (∀ τ, Models g ls τ → litv τ b = true) := by
  have : ∀ τ, Models g ls τ → litv τ a = true ∧ litv τ b = true := by
    intro τ hτ
    have h1 := hl τ hτ
    obtain ⟨env, rfl, _⟩ := hτ
    unfold litv at h1
    rw [h0, val_gate env h] at h1
    simpa using h1
  exact ⟨fun τ h => (this τ h).1, fun τ h => (this τ h).2⟩

/-- The literals that the conjunction of `ls` consists of. -/
def conjuncts (g : Aig) (ls : Array Lit) : Array (Implied (Models g ls)) := Id.run do
  let mut todo : Array (Implied (Models g ls)) :=
    ls.attach.map fun ⟨l, h⟩ => ⟨l, by rintro τ ⟨_, _, a⟩; exact a l h⟩
  let mut out := #[]
  let mut seen : Std.HashSet Lit := {}
  for _ in [0:2 * g.nodes.size + ls.size + 1] do
    let some l := todo.back? | break
    todo := todo.pop
    if l.1 == 1 || seen.contains l.1 then continue
    seen := seen.insert l.1
    if h0 : l.1 % 2 = 0 then
      match h : g.gate? (l.1 / 2) with
      | some (a, b) =>
        have hab := implied_gate l.2 h0 h
        todo := (todo.push ⟨a, hab.1⟩).push ⟨b, hab.2⟩
      | none => out := out.push l
    else out := out.push l
  return out

/-- Independent parts of a problem: variables and the constraints on them. -/
structure Part (F : (Nat → Bool) → Prop) where
  vars : Array Nat
  lits : Array (Implied F)
  deriving Inhabited

/-- The variables that a literal depends on; `owner` maps the inputs to
the variables. -/
def support (g : Aig) (owner : Std.HashMap Nat Nat) (l : Lit) : Array Nat := Id.run do
  let mut todo := #[l / 2]
  let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert (l / 2)
  let mut vs : Std.HashSet Nat := {}
  for _ in [0:g.nodes.size + 1] do
    let some n := todo.back? | break
    todo := todo.pop
    let (a, b) := g.nodes[n]!
    if a == 0 && b == 0 then
      if let some v := owner.get? n then vs := vs.insert v
    else
      for m in #[a / 2, b / 2] do
        if !seen.contains m then
          seen := seen.insert m
          todo := todo.push m
  return vs.toArray.qsort (· < ·)

def ownerOf (vars : Array RVar) : Std.HashMap Nat Nat :=
  vars.zipIdx.foldl (fun m (v, i) => v.bits.foldl (fun m b => m.insert (b / 2) i) m) {}

/-- The representative of the class of `i` in the forest `rep`, whose
parents have smaller indices. -/
def find (rep : Array Nat) (i : Nat) : Nat := Id.run do
  let mut i := i
  for _ in [0:rep.size] do
    if rep[i]! == i then break
    i := rep[i]!
  return i

/-- The parts of the constraints `lits`: variables are in the same part if
a constraint, or a node that two constraints share, depends on both. -/
def partsOf (g : Aig) (vars : Array RVar) (lits : Array (Implied F)) : Array (Part F) := Id.run do
  let mut rep := Array.range g.nodes.size
  let join (rep : Array Nat) (x y : Nat) : Array Nat :=
    if x == 0 || y == 0 then rep else
    let (a, b) := (find rep x, find rep y)
    let m := min a b
    -- with shorter paths
    (((rep.set! a m).set! b m).set! x m).set! y m
  for v in vars do
    for b in v.bits do rep := join rep (v.bits[0]! / 2) (b / 2)
  for i in g.order (lits.map (·.1)) do
    let (a, b) := g.nodes[i]!
    rep := join (join rep i (a / 2)) i (b / 2)
  let mut idx : Std.HashMap Nat Nat := {}
  let mut out : Array (Part F) := #[]
  for i in [0:vars.size] do
    let r := find rep ((vars[i]!.bits[0]?.getD 0) / 2)
    match idx.get? r with
    | some k => out := out.modify k fun p => { p with vars := p.vars.push i }
    | none =>
      idx := idx.insert r out.size
      out := out.push { vars := #[i], lits := #[] }
  for l in lits do
    if let some k := idx.get? (find rep (l.1 / 2)) then
      out := out.modify k fun p => { p with lits := p.lits.push l }
  return out

/-- The first of the assignments in `m`. -/
def firstLane (m : Nat) : Option Nat :=
  if m == 0 then none else (List.range lanes).find? m.testBit

/-- How often a circuit of `n` nodes is evaluated. -/
def rounds (n : Nat) : Nat := min 64 (4194304 / (n + 1) + 1)

/-- Random values of the variables from their domains that satisfy the
constraints; `none` for the variables of the parts for which no such
values were found. -/
def trySample (g : Aig) (vars : Array RVar) (parts : Array (Part F)) : RM (Array (Option Int)) := do
  let mut out : Array (Option Int) := Array.replicate vars.size none
  let mut todo : Array (Part F) := #[]
  for p in parts do
    if p.lits.isEmpty then
      for v in p.vars do out := out.set! v (some (← vars[v]!.dom.sample))
    else if p.vars.all fun v => !vars[v]!.dom.isEmpty then todo := todo.push p
  let mut order := g.order (todo.flatMap (·.lits.map (·.1)))
  for _ in [0:rounds order.size] do
    if todo.isEmpty then break
    let mut inp := Array.replicate g.nodes.size 0
    let mut vals : Std.HashMap Nat (Array Int) := {}
    for p in todo do
      for v in p.vars do
        let mut xs := #[]
        for lane in [0:lanes] do
          let x ← vars[v]!.dom.sample
          inp := setLanes inp vars[v]! x (1 <<< lane)
          xs := xs.push x
        vals := vals.insert v xs
    let r := g.eval order inp
    let mut rest := #[]
    for p in todo do
      match firstLane (p.lits.foldl (fun m l => m &&& litVal r l.1) allLanes) with
      | some lane => for v in p.vars do out := out.set! v (some (vals.getD v #[])[lane]!)
      | none => rest := rest.push p
    if rest.size != todo.size then order := g.order (rest.flatMap (·.lits.map (·.1)))
    todo := rest
  return out

/-- A random walk between the solutions of the part `p`, from the solution
`vals`.  A move is proposed with the same probability as its reverse, so
the walk tends to the uniform distribution on the solutions that it can
reach. -/
def walk (g : Aig) (vars : Array RVar) (p : Part F) (vals : Array Int) : RM (Array Int) := do
  let mut vals := vals
  let mut moves := 0
  let nv := p.vars.size
  let order := g.order (p.lits.map (·.1))
  let mut idle := 0
  for _ in [0:4 * rounds order.size] do
    -- isolated solutions are not left
    if moves ≥ 16 + 4 * nv || idle ≥ 32 then break
    let mut inp := Array.replicate g.nodes.size 0
    for v in p.vars do inp := setLanes inp vars[v]! vals[v]! allLanes
    let mut props : Array (List (Nat × Int)) := #[]
    for lane in [0:lanes] do
      let v := p.vars[← below nv]!
      let x := vars[v]!
      let w := x.bits.size
      let wrap (x : RVar) (i : Int) : Int := valueOf x (pattern x.bits.size i)
      let step : RM Int := do
        let d : Int := 1 + (← below (2 ^ (← below w)))
        return if (← below 2) == 0 then d else -d
      let ch ← match ← below 4 with
        | 0 =>
          let y ← x.dom.sample
          pure [(v, if x.dom.contains vals[v]! then y else vals[v]!)]
        | 1 => pure [(v, valueOf x (pattern w vals[v]! ^^^ 2 ^ (← below w)))]
        | 2 => pure [(v, wrap x (vals[v]! + (← step)))]
        | _ =>
          -- keeps a sum
          let u := p.vars[← below nv]!
          let d ← step
          if u == v then pure [] else
          pure [(v, wrap x (vals[v]! + d)), (u, wrap vars[u]! (vals[u]! - d))]
      for (v, i) in ch do inp := setLanes inp vars[v]! i (1 <<< lane)
      props := props.push ch
    let r := g.eval order inp
    if let some lane := firstLane (p.lits.foldl (fun m l => m &&& litVal r l.1) allLanes) then
      for (v, i) in props[lane]! do vals := vals.set! v i
      moves := moves + 1
      idle := 0
    else idle := idle + 1
  return vals

/-- The values of the variables in a satisfying assignment. -/
def model (s : Sat) (vars : Array RVar) : Array Int :=
  vars.map fun v => valueOf v (v.bits.foldr (fun b n => 2 * n + (if s.valOf b == 1 then 1 else 0)) 0)

/-- The clauses of a conjunction hold. -/
theorem gate_clauses {g : Aig} {ls : Array Lit} {n a b : Nat} (h : g.gate? n = some (a, b))
    (τ : Nat → Bool) (hτ : Models g ls τ) :
    Holds τ #[2 * n + 1, a] ∧ Holds τ #[2 * n + 1, b] ∧ Holds τ #[2 * n, lnot a, lnot b] := by
  obtain ⟨env, rfl, _⟩ := hτ
  have hn := val_gate env h
  have e0 : litv (g.val env) (2 * n) = g.val env n := by
    unfold litv
    rw [show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega]; simp
  have e1 : litv (g.val env) (2 * n + 1) = !g.val env n := by
    unfold litv
    rw [show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega]; simp
  unfold Holds
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, e0, e1, litv_lnot, hn]
  cases litv (g.val env) a <;> cases litv (g.val env) b <;> simp

/-- A SAT solver for the constraints `lits` on the variables with the bits
`inputs`, and the conditions `others`, with random initial phases. -/
def satOf (g : Aig) (hard : Array Lit) (lits : Array (Implied (Models g hard))) (others inputs : Array Lit) :
    RM (Db (Models g hard) × Sat) := do
  let cone := g.cone (lits.map (·.1) ++ others ++ inputs)
  let mut s := Sat.init g.nodes.size
  let mut db := Db.empty (Models g hard) g.nodes.size
  let mut ph : Array Bool := #[]
  for _ in [0:g.nodes.size / 64 + 1] do
    let r ← next
    for i in [0:64] do ph := ph.push ((r >>> i.toUInt64) &&& 1 == 1)
  s := { s with phase := ph }
  for n in [0:g.nodes.size] do
    if cone[n]! then s := s.heapInsert n
  (db, s) := s.addClause db #[1] (by
    rintro τ ⟨env, rfl, _⟩; exact ⟨1, by simp, by simp [litv, val_zero]⟩)
  for n in [1:g.nodes.size] do
    if !cone[n]! then continue
    match h : g.gate? n with
    | none => pure ()
    | some (a, b) =>
      (db, s) := s.addClause db #[2 * n + 1, a] fun τ hτ => (gate_clauses h τ hτ).1
      (db, s) := s.addClause db #[2 * n + 1, b] fun τ hτ => (gate_clauses h τ hτ).2.1
      (db, s) := s.addClause db #[2 * n, lnot a, lnot b] fun τ hτ => (gate_clauses h τ hτ).2.2
  for l in lits do
    (db, s) := s.addClause db #[l.1] fun τ hτ => ⟨l.1, by simp, l.2 τ hτ⟩
  return (db, s)

/-- The literals that fix the variable to the value `x`. -/
def fixLits (v : RVar) (x : Int) : Array Lit :=
  let n := pattern v.bits.size x
  v.bits.mapIdx fun i b => if n.testBit i then b else lnot b

/-- Values for all variables, given a solver whose last assignment
satisfies the constraints `lits`. -/
def finish (g : Aig) (vars : Array RVar) (lits : Array Lit) (s : Sat) :
    RM (Array Int) := do
  let parts := partsOf g vars (conjuncts g lits)
  let some' ← trySample g vars parts
  if some'.all (·.isSome) then return some'.map (·.getD 0)
  let m := model s vars
  let mut vals := some'.zipIdx.map fun (x, i) => x.getD m[i]!
  for p in parts do
    if p.vars.any fun v => some'[v]!.isNone then vals ← walk g vars p vals
  return vals

/-! ## Answers with their proofs -/

/-- `env` gives the variables the values `vals`. -/
structure Assigns (g : Aig) (vars : Array RVar) (vals : Array Int) (env : Nat → Bool) : Prop where
  size : vals.size = vars.size
  /-- the bits of each variable are those of its value -/
  bits : ∀ i, i < vars.size → ∀ j, j < vars[i]!.bits.size →
    litv (g.val env) vars[i]!.bits[j]! = (pattern vars[i]!.bits.size vals[i]!).testBit j
  /-- the value is one of the type of the variable -/
  range : ∀ i, i < vars.size → valueOf vars[i]! (pattern vars[i]!.bits.size vals[i]!) = vals[i]!

/-- The hard constraints hold. -/
def Problem.Feasible (p : Problem) (env : Nat → Bool) : Prop :=
  ∀ l, l ∈ p.hard → litv (p.aig.val env) l = true

/-- The soft constraint `i` holds. -/
def Problem.Soft (p : Problem) (i : Nat) (env : Nat → Bool) : Prop :=
  litv (p.aig.val env) p.soft[i]!.lit = true

/-- A soft constraint is only given up if it cannot hold together with the
hard constraints and the soft constraints of higher priority that hold
(18.5.13.1). -/
def Problem.SoftOk (p : Problem) (env : Nat → Bool) : Prop :=
  ∀ i, i < p.soft.size → p.Soft i env ∨
    ¬ ∃ env', p.Feasible env' ∧ (∀ k, k < i → p.Soft k env → p.Soft k env') ∧ p.Soft i env'

/-- The values `vals` are a solution. -/
def Problem.Solution (p : Problem) (vals : Array Int) : Prop :=
  ∃ env, Assigns p.aig p.vars vals env ∧ p.Feasible env ∧ p.SoftOk env

inductive Answer (p : Problem) where
  /-- the values, and the `randc` variables that start a new cycle -/
  | sat (vals : Array Int) (cycles : Array Nat) (h : p.Solution vals)
  | unsat (h : ¬ ∃ env, p.Feasible env)
  | unknown
  deriving Inhabited

def Answer.outcome : Answer p → Outcome
  | .sat vals cycles _ => .sat vals cycles
  | .unsat _ => .unsat
  | .unknown => .unknown

theorem unsat_of_refuted {p : Problem} (h : Db.Refuted (Models p.aig p.hard) #[]) :
    ¬ ∃ env, p.Feasible env := fun ⟨env, he⟩ => h _ ⟨env, rfl, he⟩ (by simp)

/-! ### Evaluation of the values found -/

theorem push_get (a : Array Bool) (x : Bool) (i : Nat) :
    (a.push x)[i]! = if i = a.size then x else a[i]! := by
  simp only [getElem!_def, Array.getElem?_push]
  by_cases h : i = a.size <;> simp [h]

/-- The values of all nodes for the inputs `inp`. -/
def values (g : Aig) (inp : Array Bool) (a : Array Bool)
    (h : ∀ i, i < a.size → a[i]! = g.val (fun n => inp[n]!) i) :
    {a : Array Bool // g.nodes.size ≤ a.size ∧ ∀ i, i < a.size → a[i]! = g.val (fun n => inp[n]!) i} :=
  if hs : a.size < g.nodes.size then
    let n := a.size
    match hg : g.gate? n with
    | some (x, y) =>
      values g inp (a.push ((a[x / 2]! != (x % 2 == 1)) && (a[y / 2]! != (y % 2 == 1)))) (by
        intro i hi
        have hlt := Aig.gate?_lt hg
        rw [push_get]
        split
        · rename_i e
          subst e
          rw [val_gate _ hg, h _ hlt.1, h _ hlt.2]; rfl
        · exact h i (by simp at hi; omega))
    | none =>
      values g inp (a.push (n != 0 && inp[n]!)) (by
        intro i hi
        rw [push_get]
        split
        · rename_i e
          subst e
          by_cases h0 : a.size = 0
          · rw [h0, val_zero]; simp [n, h0]
          · rw [val_input _ h0 hg]; simp [n, h0]
        · exact h i (by simp at hi; omega))
  else ⟨a, by omega, h⟩
termination_by g.nodes.size - a.size

/-- Do the variables have the values `vals` and the literals `lits` hold, in
the assignment `v` of the nodes? -/
def holdsFor (vars : Array RVar) (lits : Array Lit) (vals : Array Int) (v : Array Bool) : Bool :=
  let lit (l : Nat) : Bool := l / 2 < v.size && (v[l / 2]! != (l % 2 == 1))
  vals.size == vars.size &&
  ((List.range vars.size).all fun i =>
    let x := vars[i]!
    let n := pattern x.bits.size vals[i]!
    valueOf x n == vals[i]! &&
    (List.range x.bits.size).all fun j =>
      decide (x.bits[j]! / 2 < v.size) && (v[x.bits[j]! / 2]! != (x.bits[j]! % 2 == 1)) == n.testBit j) &&
  lits.all lit

/-- Check the values `vals` for the constraints `lits`. -/
def certify (g : Aig) (vars : Array RVar) (lits : Array Lit) (vals : Array Int) :
    {b : Bool // b = true → ∃ env, Assigns g vars vals env ∧ ∀ l, l ∈ lits → litv (g.val env) l = true} :=
  -- the inputs
  let inp : Array Bool := Id.run do
    let mut inp := Array.replicate g.nodes.size false
    for i in [0:vars.size] do
      let x := vars[i]!
      let n := pattern x.bits.size vals[i]!
      for j in [0:x.bits.size] do
        let b := x.bits[j]!
        inp := inp.set! (b / 2) (n.testBit j != (b % 2 == 1))
    return inp
  let v := values g inp #[] (by intro i h; simp at h)
  ⟨holdsFor vars lits vals v.1, by
    intro h
    have hv := v.2.2
    simp only [holdsFor, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      Array.all_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨fun n => inp[n]!, ⟨h1, fun i hi j hj => ?_, fun i hi => (h2 i hi).1⟩, fun l hl => ?_⟩
    · have := (h2 i hi).2 j hj
      rw [← this.2, hv _ this.1]; rfl
    · have := h3 l hl
      rw [hv _ this.1] at this; exact this.2⟩

/-! ### Soft constraints -/

/-- The soft constraints below `i` that are kept. -/
structure Kept (p : Problem) (i : Nat) where
  lits : Array Lit := #[]
  sub  : ∀ a, a ∈ lits → ∃ k, k < i ∧ p.soft[k]!.lit = a
  ok   : ∀ j, j < i → p.soft[j]!.lit ∈ lits ∨
    ∀ env, p.Feasible env → (∀ k, k < j → p.soft[k]!.lit ∈ lits → p.Soft k env) → ¬ p.Soft j env

def Kept.none (p : Problem) : Kept p 0 :=
  { sub := by intro a h; simp at h, ok := by intro j h; omega }

def Kept.keep (k : Kept p i) : Kept p (i + 1) where
  lits := k.lits.push p.soft[i]!.lit
  sub := by
    intro a ha
    rcases Array.mem_push.1 ha with h | rfl
    · obtain ⟨j, hj, e⟩ := k.sub a h; exact ⟨j, by omega, e⟩
    · exact ⟨i, by omega, rfl⟩
  ok := by
    intro j hj
    by_cases e : j = i
    · subst e; left; simp
    · rcases k.ok j (by omega) with h | h
      · left; exact Array.mem_push.2 (.inl h)
      · right; intro env he hk
        exact h env he fun l hl hm => hk l hl (Array.mem_push.2 (.inl hm))

def Kept.drop (k : Kept p i) (h : Db.Refuted (Models p.aig p.hard) (k.lits.push p.soft[i]!.lit)) :
    Kept p (i + 1) where
  lits := k.lits
  sub := by intro a ha; obtain ⟨j, hj, e⟩ := k.sub a ha; exact ⟨j, by omega, e⟩
  ok := by
    intro j hj
    by_cases e : j = i
    · subst e
      right; intro env he hk hs
      refine h _ ⟨env, rfl, he⟩ fun a ha => ?_
      rcases Array.mem_push.1 ha with ha | rfl
      · obtain ⟨l, hl, e⟩ := k.sub a ha
        have := hk l hl (e ▸ ha)
        rw [← e]; exact this
      · exact hs
    · exact k.ok j (by omega)

/-- With the constraints `lits` satisfied, the soft constraints are treated
as they should. -/
theorem Kept.softOk (k : Kept p p.soft.size) {env : Nat → Bool}
    (h : ∀ a, a ∈ k.lits → litv (p.aig.val env) a = true) : p.SoftOk env := by
  intro i hi
  rcases k.ok i hi with h' | h'
  · left; exact h _ h'
  · right
    rintro ⟨env', he, hk, hs⟩
    exact h' env' he (fun l hl hm => hk l hl (h _ hm)) hs

/-- Restrict the domains of the variables to those of a condition. -/
def refine (vars : Array RVar) (c : Choice) : Array RVar :=
  c.doms.foldl (fun vs (i, d) => vs.modify i fun v => { v with dom := v.dom.inter d }) vars

/-- Each soft constraint is kept if it can hold with those of higher
priority (18.5.13.1); `none`: given up. -/
def softs (p : Problem) (i : Nat) (hi : i ≤ p.soft.size) (k : Kept p i) (db : Db (Models p.aig p.hard))
    (s : Sat) (vars : Array RVar) :
    Option (Kept p p.soft.size) × Db (Models p.aig p.hard) × Sat × Array RVar :=
  if h : i < p.soft.size then
    match s.solve db (k.lits.push p.soft[i]!.lit) with
    | (.sat, db, s) => softs p (i + 1) h k.keep db s (refine vars p.soft[i]!)
    | (.unsat hr, db, s) => softs p (i + 1) h (k.drop hr) db s vars
    | (.unknown, db, s) => (none, db, s, vars)
  else (some ((Nat.le_antisymm hi (Nat.not_lt.1 h)) ▸ k), db, s, vars)
termination_by p.soft.size - i

/-- The answer with the values `vals`, if they are a solution. -/
def answer (p : Problem) (k : Kept p p.soft.size) (asm : Array Lit) (vals : Array Int) (cycles : Array Nat) :
    Answer p :=
  let c := certify p.aig p.vars (p.hard ++ k.lits ++ asm) vals
  if h : c.1 = true then
    .sat vals cycles (by
      obtain ⟨env, ha, hl⟩ := c.2 h
      exact ⟨env, ha, fun l hm => hl l (by simp [hm]), k.softOk fun a hm => hl a (by simp [hm])⟩)
  else .unknown

/-! ## Solving -/

/-- Solve a problem without soft constraints, distributions and an order:
the parts are independent. -/
def solveParts (p : Problem) (hs : p.soft.size = 0) : RM (Answer p) := do
  let g := p.aig
  let parts := partsOf g p.vars (conjuncts g p.hard)
  let some' ← trySample g p.vars parts
  let mut vals := some'.map (·.getD 0)
  for q in parts do
    if q.vars.all fun v => some'[v]!.isSome then continue
    let (db, s) ← satOf g p.hard q.lits #[] (q.vars.flatMap (p.vars[·]!.bits))
    match s.solve db #[] with
    | (.unknown, _) => return .unknown
    | (.unsat h, _) => return .unsat (unsat_of_refuted h)
    | (.sat, _, s) =>
      for v in q.vars do vals := vals.set! v (model s #[p.vars[v]!])[0]!
      vals ← walk g p.vars q vals
  return answer p (hs ▸ Kept.none p) #[] vals #[]

def solveAll (p : Problem) : RM (Answer p) := do
  let g := p.aig
  let others := (p.soft.map (·.lit)) ++ p.dists.flatMap (·.map (·.2.lit))
  let hard : Array (Implied (Models g p.hard)) :=
    p.hard.attach.map fun ⟨l, h⟩ => ⟨l, by rintro τ ⟨_, _, a⟩; exact a l h⟩
  let (db, s) ← satOf g p.hard hard others (p.vars.flatMap (·.bits))
  let mut db := db
  let mut s := s
  match s.solve db #[] with
  | (.unknown, _) => return .unknown
  | (.unsat h, _) => return .unsat (unsat_of_refuted h)
  | (.sat, db', s') => db := db'; s := s'
  let (kept?, db', s', vars) := softs p 0 (Nat.zero_le _) (.none p) db s p.vars
  db := db'
  s := s'
  let some kept := kept? | return .unknown
  let mut vars := vars
  let mut asm := kept.lits
  -- `randc` variables are solved first (18.5.9)
  let mut cycles := #[]
  for i in [0:vars.size] do
    let v := vars[i]!
    let some used := v.used | continue
    let n := v.dom.card
    let mut done := false
    -- the values that are left in this cycle, then those of a new one
    for new in [false, true] do
      if done then break
      let left := if new then n else n - used.size
      if left == 0 then continue
      let cands : Array Int ← if n ≤ 65536 then do
          let mut xs := (Array.range n).map v.dom.nth
          if !new then xs := xs.filter (!used.contains ·)
          for k in [0:xs.size] do xs := xs.swapIfInBounds k (k + (← below (xs.size - k)))
          pure xs
        else do
          let xs ← (Array.range 256).mapM fun _ => v.dom.sample
          pure (if new then xs else xs.filter (!used.contains ·))
      for x in cands do
        let (r, db', s') := s.solve db (asm ++ fixLits v x)
        db := db'
        s := s'
        if r.isSat then
          asm := asm ++ fixLits v x
          vars := vars.modify i fun v => { v with dom := #[(x, x)] }
          if new then cycles := cycles.push i
          done := true
          break
  -- distributions: an item is drawn by the weights; if it is not
  -- possible, one of the others
  for d in p.dists do
    let mut items := d.filter (·.1 > 0)
    for _ in [0:d.size] do
      let total := items.foldl (fun n (w, _) => n + w) 0
      if total == 0 then break
      let mut k ← below total
      let mut j := 0
      for i in [0:items.size] do
        if k < items[i]!.1 then j := i; break
        k := k - items[i]!.1
      let c := items[j]!.2
      let (r, db', s') := s.solve db (asm.push c.lit)
      db := db'
      s := s'
      if r.isSat then
        asm := asm.push c.lit
        vars := refine vars c
        break
      items := items.eraseIdxIfInBounds j
  -- `solve ... before`: the values of these variables are drawn without
  -- regard to the number of values of the others (18.5.9)
  for i in p.first do
    let v := vars[i]!
    let mut x? : Option Int := none
    for _ in [0:64] do
      if v.dom.isEmpty then break
      let x ← v.dom.sample
      let (r, db', s') := s.solve db (asm ++ fixLits v x)
      db := db'
      s := s'
      if r.isSat then x? := some x; break
    if x?.isNone then
      let (r, db', s') := s.solve db asm
      db := db'
      s := s'
      if !r.isSat then return .unknown
      x? := some (← finish g vars (p.hard ++ asm) s)[i]!
    let some x := x? | return .unknown
    asm := asm ++ fixLits v x
    vars := vars.modify i fun v => { v with dom := #[(x, x)] }
  let (r, db', s') := s.solve db asm
  db := db'
  s := s'
  if !r.isSat then return .unknown
  return answer p kept asm (← finish g vars (p.hard ++ asm) s) cycles

/-- Solve a problem, with a proof of the answer. -/
def solveWithProof (p : Problem) : RM (Answer p) := do
  if h : 0 ∈ p.hard then
    return .unsat fun ⟨env, he⟩ => by have := he 0 h; simp [litv, val_zero] at this
  if h : p.soft.size = 0 then
    if p.dists.isEmpty && p.first.isEmpty && p.vars.all (·.used.isNone) then return ← solveParts p h
  solveAll p

/-- Solve a problem. -/
def solve (p : Problem) : RM Outcome := return (← solveWithProof p).outcome

end SV.Sim.Rand
