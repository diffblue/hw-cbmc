/-
Module: Implementation — a fast, unverified Ramsey inclusion test

The test of `Impl/RamseyCert.lean` with graphs as bit sets, for searches
that try many candidates (`Impl/Redirect.lean`).  Nothing here is trusted
or proved: a candidate it accepts is checked again by `inclRamsey`.

The acceptance sets of `B` that a path visits are a mask `f < 2^k`; a
graph is one bit set per source state `q`, with bit `q' * 2^k + f` for a
path to `q'` visiting exactly the sets `f`.  Per letter class, the bits
that one more letter reaches from each bit are precomputed, so a graph
one letter longer is the union of these over the bits of each row.  Arcs
are `(p, p', F, g)` with `F` a mask of the sets of `A` and `g` the number
of a graph.
-/

import Ltl2tgba.Impl.RamseyCert

namespace Ltl2tgba
namespace RamseyFast

/-- The mask of the sets below `n` in `l`. -/
def mask (n : Nat) (l : List Nat) : Nat :=
  l.foldl (fun m j => if j < n then m ||| (1 <<< j) else m) 0

/-- Fold `f` over the positions of the set bits of `x` (at most `fuel`),
highest first. -/
def foldBits {α : Type} (f : α → Nat → α) : Nat → Nat → α → α
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
      if x == 0 then acc
      else
        let b := x.log2
        foldBits f fuel (x ^^^ (1 <<< b)) (f acc b)

/-- The positions of the set bits of `x` below `w`. -/
def bits (x w : Nat) : List Nat := foldBits (fun l b => b :: l) w x []

/-- What one letter of a class reaches from each bit `q1 * 2^k + f` of
`B`. -/
def trans (B : GAut) (eo : Nat → List IEdge) : Array Nat :=
  let s := 1 <<< B.numSets
  (List.range (B.numStates * s)).toArray.map fun b =>
    let q1 := b / s
    let f := b % s
    let sm := mask B.numSets (B.marksOf q1)
    (eo q1).foldl (fun m e => m ||| (1 <<< (e.dst * s + (f ||| sm ||| mask B.numSets e.marks)))) 0

/-- A graph: one row per state of `B`. -/
abbrev FGraph := Array Nat

/-- The graph one letter longer, for the table `t` of the letter. -/
def step (w : Nat) (t : Array Nat) (g : FGraph) : FGraph :=
  g.map fun row => foldBits (fun m b => m ||| t.getD b 0) w row 0

/-- The bits at the positions `q * 2^k` (set 0 of every state), for `w`
bits. -/
def evenMask (s w : Nat) : Nat :=
  (List.range (w / s)).foldl (fun m q => m ||| (1 <<< (q * s))) 0

/-- A row whose paths are extended by the sets `f1`: bit `q2 * s + f2`
moves to `q2 * s + (f1 ||| f2)` (`ev` is `evenMask s w`). -/
def orSets (s w ev row f1 : Nat) : Nat :=
  if f1 == 0 then row
  else if s == 2 then ((row &&& ev) <<< 1) ||| (row &&& (ev <<< 1))
  else foldBits (fun m c => m ||| (1 <<< ((c / s) * s + (f1 ||| (c % s))))) w row 0

/-- Row `q` of the composition of `e` with itself. -/
def composeRow (s w ev : Nat) (e : FGraph) (row : Nat) : Nat :=
  foldBits (fun m b => m ||| orSets s w ev (e.getD (b / s) 0) (b % s)) w row 0

/-- `e·e = e`, row by row. -/
def isIdem (s w : Nat) (e : FGraph) : Bool :=
  let ev := evenMask s w
  e.all fun row => composeRow s w ev e row == row

/-- What the generator needs to know about `A` and `B`. -/
structure Ctx where
  /-- `2^k` for the `k` sets of `B`, and the bits of a row. -/
  s : Nat
  w : Nat
  nB : Nat
  startA : Nat
  startB : Nat
  fullA : Nat
  /-- Per class: what one letter reaches from each bit, and the edges of
  `A` from each state with their masks. -/
  ts : Array (Array Nat)
  ea : Array (Array (List (Nat × Nat)))

/-- The generator's state; `bad` once a prefix arc and a loop arc fail
the lasso test. -/
structure St where
  gs : Array FGraph
  idx : Std.HashMap FGraph Nat
  memo : Std.HashMap (Nat × Nat) Nat
  seen : Std.HashSet (Nat × Nat × Nat × Nat)
  work : List (Nat × Nat × Nat × Nat)
  cost : Nat
  /-- Per graph: when idempotent, the bits of the states with a loop on it
  visiting every set of `B`. -/
  idem : Std.HashMap Nat (Option Nat)
  /-- Per state: the graphs of its idempotent loop arcs with their masks,
  and the graphs of the prefix arcs to it. -/
  loops : Std.HashMap Nat (List (Nat × Nat))
  pre : Std.HashMap Nat (List Nat)
  bad : Bool

/-- The number of graph `g` one letter of class `c` longer. -/
def succGraph (cx : Ctx) (g c : Nat) (st : St) : Nat × St :=
  match st.memo[(g, c)]? with
  | some j => (j, st)
  | none =>
      let g0 := st.gs.getD g #[]
      let h := step cx.w (cx.ts.getD c #[]) g0
      let cost := st.cost + g0.size * cx.w
      match st.idx[h]? with
      | some j => (j, { st with memo := st.memo.insert (g, c) j, cost })
      | none =>
          let j := st.gs.size
          (j, { st with gs := st.gs.push h, idx := st.idx.insert h j,
                        memo := st.memo.insert (g, c) j, cost })

/-- Whether graph `g` is idempotent, and then the bits of the states with
a loop on it visiting every set. -/
def idemOf (cx : Ctx) (g : Nat) (st : St) : Option Nat × St :=
  match st.idem[g]? with
  | some r => (r, st)
  | none =>
      let e := st.gs.getD g #[]
      let r :=
        if isIdem cx.s cx.w e then
          some ((List.range cx.nB).foldl (fun m q =>
            if (e.getD q 0).testBit (q * cx.s + (cx.s - 1)) then m ||| (((1 <<< cx.s) - 1) <<< (q * cx.s))
            else m) 0)
        else none
      (r, { st with idem := st.idem.insert g r })

/-- The prefix graph `g2` and the loop graph `g` (bits `fm`) give a lasso
of `B`. -/
def pairOk (cx : Ctx) (st : St) (g fm g2 : Nat) : Bool :=
  let e := st.gs.getD g #[]
  let row := (st.gs.getD g2 #[]).getD cx.startB 0
  foldBits (fun found b => found || (e.getD (b / cx.s) 0) &&& fm != 0) cx.w row false

/-- Record a new arc for the lasso test. -/
def note (cx : Ctx) (y : Nat × Nat × Nat × Nat) (st : St) : St :=
  let (p, p', F, g) := y
  let st :=
    if p == p' && F == cx.fullA then
      match idemOf cx g st with
      | (some fm, st) =>
          let l := st.loops.getD p []
          if l.any (·.1 == g) then st
          else
            { st with loops := st.loops.insert p ((g, fm) :: l),
                      bad := st.bad || (st.pre.getD p []).any fun g2 => !pairOk cx st g fm g2 }
      | (none, st) => st
    else st
  if p == cx.startA then
    let l := st.pre.getD p' []
    if l.contains g then st
    else
      { st with pre := st.pre.insert p' (g :: l),
                bad := st.bad || (st.loops.getD p' []).any fun (g1, fm) => !pairOk cx st g1 fm g }
  else st

/-- Add the arcs one edge longer than `x`. -/
def expand (cx : Ctx) (x : Nat × Nat × Nat × Nat) (st : St) : St :=
  let (p, p', F, g) := x
  (List.range cx.ea.size).foldl (fun st c =>
    match (cx.ea.getD c #[]).getD p' [] with
    | [] => st
    | es =>
        let (j, st) := succGraph cx g c st
        es.foldl (fun st (d, m) =>
          let y := (p, d, F ||| m, j)
          if st.seen.contains y then st
          else note cx y { st with seen := st.seen.insert y, work := y :: st.work })
          st) st

/-- The most bit tests of the graph computations. -/
def maxCost : Nat := 20000000

/-- Expand until the work list is empty or the lasso test fails, within
the limits. -/
def closure (cx : Ctx) (limit : Nat) : Nat → St → Option St
  | 0, _ => none
  | fuel + 1, st =>
      if st.bad then some st
      else
        match st.work with
        | [] => some st
        | x :: rest =>
            if st.seen.size > limit || st.gs.size > limit || st.cost > maxCost then none
            else closure cx limit fuel (expand cx x { st with work := rest })

/-- Whether `L(A) ⊆ L(B)` by the Ramsey test, and the number of arcs
(`limit` when the limits are exceeded, with answer `false`). -/
def quick (A B : GAut) (maxLetters limit : Nat) : Bool × Nat :=
  match Ramsey.atoms maxLetters (Ramsey.labelsOf A ++ Ramsey.labelsOf B) with
  | none => (false, limit)
  | some cls =>
      let s := 1 <<< B.numSets
      let cx : Ctx := {
        s, w := B.numStates * s, nB := B.numStates, startA := A.start, startB := B.start,
        fullA := (1 <<< A.numSets) - 1
        ts := cls.toArray.map fun c => trans B (Ramsey.outOn B c)
        ea := cls.toArray.map fun c => (List.range A.numStates).toArray.map fun p =>
          (Ramsey.outOn A c p).map fun e =>
            (e.dst, mask A.numSets e.marks ||| mask A.numSets (A.marksOf p)) }
      let id : FGraph := (List.range B.numStates).toArray.map fun q => 1 <<< (q * s)
      let st0 : St := ⟨#[id], ({} : Std.HashMap FGraph Nat).insert id 0, {}, {}, [], 0, {}, {}, {},
        false⟩
      let st1 := (List.range A.numStates).foldl (fun st p => expand cx (p, p, 0, 0) st) st0
      match closure cx limit (limit + 1) st1 with
      | none => (false, limit)
      | some st => (!st.bad, st.seen.size)

end RamseyFast
end Ltl2tgba
