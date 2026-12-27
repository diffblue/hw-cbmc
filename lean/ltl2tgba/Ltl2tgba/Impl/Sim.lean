/-
Module: Implementation — merging states that simulate each other

Direct simulation: `q'` simulates `q` when `q'` has at least the marks of
`q`, and every edge of `q` is matched, on every letter it reads, by edges
of `q'` with at least the same marks into states that simulate the
destination.  States that simulate each other are merged: each state is
replaced by its *representative*, the first state related to it in both
directions.

The relation is computed by refinement without proof (by rounds over all
pairs for small automata; for larger ones by a worklist, `gfp`, starting
from the pairs whose words of a few letters are included, `wordMasks`,
which `Impl/RevSim.lean` uses too) and then *checked*
(`simCheck`); when the check fails, or the automaton is large, the pass
returns the automaton unchanged, so the proof (`Proof/Sim.lean`) relies
only on the check.
-/

import Ltl2tgba.Impl.Post
import Ltl2tgba.Impl.Classes

namespace Ltl2tgba

/-- The number of edges. -/
def GAut.numEdges (A : GAut) : Nat := A.edges.foldl (fun n l => n + l.length) 0

namespace Sim

/-- `R[q][q']`: `q'` simulates `q`. -/
abbrev Rel := Array (Array Bool)

def rel (R : Rel) (q q' : Nat) : Bool := (R.getD q #[]).getD q' false

/-- All marks of `m` are in `m'`. -/
def subMarks (m m' : List Nat) : Bool := m.all fun x => m'.contains x

/-- The labels of the edges of `q'` that can match edge `e` of `q`. -/
def matching (A : GAut) (R : Rel) (e : IEdge) (q' : Nat) : Bdd :=
  (A.out q').foldl (fun acc e' =>
    if subMarks e.marks e'.marks && rel R e.dst e'.dst then acc.or e'.label else acc) .ff

/-- Every edge of `q` is matched by edges of `q'`. -/
def covered (A : GAut) (R : Rel) (q q' : Nat) : Bool :=
  (A.out q).all fun e => e.label.and (matching A R e q').not = .ff

/-- The edges of each state as destination, label and marks, the label
as a mask over the classes of the labels of the automaton and the marks
as a bit mask (`Impl/Classes.lean`). -/
abbrev MEdges := Array (Array (Nat × Nat × Nat))

/-- The edges of `A` as masks, unless its labels have too many classes. -/
def maskEdges (A : GAut) : Option MEdges :=
  match Classes.Masks.of (A.edges.toList.flatMap fun es => es.map (·.label)) with
  | some M => some (A.edges.map fun es =>
      (es.map fun e => (e.dst, M.get e.label, Classes.bits e.marks)).toArray)
  | none => none

/-- `covered` on masks: the union of the masks of the matching edges
contains the mask of each edge. -/
def coveredM (E : MEdges) (R : Rel) (q q' : Nat) : Bool :=
  let es' := E.getD q' #[]
  (E.getD q #[]).all fun (d, l, m) =>
    let cov := es'.foldl (fun acc (d', l', m') =>
      if m &&& m' == m && rel R d d' then acc ||| l' else acc) 0
    l &&& cov == l

/-- `covered`, on masks when there are masks. -/
def coveredE (A : GAut) (E : Option MEdges) (R : Rel) (q q' : Nat) : Bool :=
  match E with
  | some E => coveredM E R q q'
  | none => covered A R q q'

/-- The state of the worklist computation of a greatest fixpoint: the
relation, and for each row the columns still related. -/
structure Work where
  R : Rel
  cand : Array (Array Nat)
  queued : Array Bool

/-- Greatest fixpoint by a worklist: pop a row, drop the columns `ok`
rejects (reading the current relation), and when the row shrank queue the
rows in `deps` of it, whose test reads it.  The queue is `todo` followed
by the reverse of `next`, so rows are processed in rounds.  Unverified;
the results are checked by their users. -/
def gfpLoop (ok : Rel → Nat → Nat → Bool) (deps : Array (List Nat)) :
    Nat → Work → List Nat → List Nat → Work
  | 0, w, _, _ => w
  | _ + 1, w, [], [] => w
  | fuel + 1, w, [], next => gfpLoop ok deps fuel w next.reverse []
  | fuel + 1, w, c :: todo, next =>
      let row := w.cand.getD c #[]
      let (keep, drop) := row.partition fun q => ok w.R c q
      let queued := w.queued.set! c false
      if drop.isEmpty then gfpLoop ok deps fuel { w with queued := queued } todo next
      else
        let R := w.R.modify c fun r => drop.foldl (fun r q => r.set! q false) r
        let (queued, next) := (deps.getD c []).foldl (fun (qd, t) d =>
          if qd.getD d true then (qd, t) else (qd.set! d true, d :: t)) (queued, next)
        gfpLoop ok deps fuel { R := R, cand := w.cand.set! c keep, queued := queued } todo next

/-- The greatest relation below `R0` (rows `n`, columns `m`) closed under
`ok`. -/
def gfp (n m : Nat) (R0 : Rel) (ok : Rel → Nat → Nat → Bool) (deps : Array (List Nat)) : Rel :=
  let cand := (Array.range n).map fun c => (Array.range m).filter fun q => rel R0 c q
  let total := cand.foldl (fun t r => t + r.size) 0
  let fuel := (total + 1) * ((deps.foldl (fun t l => t + l.length) 0) + n + 1)
  (gfpLoop ok deps fuel { R := R0, cand := cand, queued := Array.replicate n true }
    (List.range n) []).R

/-- One more than the largest proposition read by `A`. -/
def numVars (A : GAut) : Nat :=
  A.edges.foldl (fun m es => es.foldl (fun m e => e.label.vars.foldl (fun m v => max m (v + 1)) m) m) 0

/-- Word masks span at most `2 ^ maskBits` words. -/
def maskBits : Nat := 12

/-- Masks are used with at most this many propositions, since the
letters of every edge are enumerated. -/
def maskVars : Nat := 6

/-- The length of the words in the masks over `k` propositions: as many
letters as fit in `maskBits` bits, at most 3; `0` disables the masks. -/
def wordLen (k : Nat) : Nat := if k = 0 || maskVars < k then 0 else min 3 (maskBits / k)

/-- The letters of `b`, as numbers below `2 ^ k`. -/
def letters (k : Nat) (b : Bdd) : List Nat :=
  (List.range (2 ^ k)).filter fun i => b.eval (fun v => i.testBit v)

/-- Word masks.  `steps[q]` lists the neighbours of `q` with the letters
of the edge between them; bit `w` of the result for `q` is set when some
path of `wordLen k` steps from `q` reads the word numbered `w` (the first
letter as most significant digit in base `2 ^ k`).  All masks are `0`
when the words do not fit. -/
def wordMasks (k : Nat) (steps : Array (List (Nat × List Nat))) : Array Nat :=
  let L := wordLen k
  if L = 0 then steps.map fun _ => 0
  else
    let M1 := steps.map fun ns => ns.foldl (fun m (_, ls) =>
      ls.foldl (fun m a => m ||| Classes.pow2 a) m) 0
    (List.range (L - 1)).foldl (fun M l =>
      let sh := 2 ^ (k * (l + 1))
      steps.map fun ns => ns.foldl (fun m (d, ls) =>
        let md := M.getD d 0
        ls.foldl (fun m a => m ||| (md <<< (a * sh))) m) 0) M1

/-- The letters read by some label in `ls`. -/
def unionOf (ls : List Bdd) : Bdd := ls.foldl Bdd.or .ff

/-- All bits of `a` are in `b`. -/
def subMask (a b : Nat) : Bool := a &&& b == a

/-- The words of `wordLen` letters readable from each state. -/
def outMasks (A : GAut) : Array Nat :=
  let k := numVars A
  if wordLen k = 0 then Array.replicate A.numStates 0
  else wordMasks k ((Array.range A.numStates).map fun q =>
    (A.out q).map fun e => (e.dst, letters k e.label))

/-- One refinement step on the rows of the states marked in `dirty`. -/
def refineStep (A : GAut) (E : Option MEdges) (R : Rel) (dirty : Array Bool) : Rel :=
  (List.range A.numStates).toArray.map fun q =>
    if dirty.getD q false then
      (List.range A.numStates).toArray.map fun q' => rel R q q' && coveredE A E R q q'
    else R.getD q #[]

/-- Refine to a fixpoint by rounds.  The row of a state depends only on
the rows of its successors, so it is recomputed only when one of those
changed in the previous round. -/
def loop (A : GAut) (E : Option MEdges) : Nat → Rel → Array Bool → Rel
  | 0, R, _ => R
  | fuel + 1, R, dirty =>
      let R' := refineStep A E R dirty
      let changed := (List.range A.numStates).toArray.map fun q => R'.getD q #[] != R.getD q #[]
      if changed.any id then
        loop A E fuel R' ((List.range A.numStates).toArray.map fun q =>
          (A.out q).any fun e => changed.getD e.dst false)
      else R

/-- Below this many states the relations are refined by rounds over all
pairs; above, by the worklist `gfp` from word masks. -/
def smallAut : Nat := 48

/-- The simulation relation candidate.  For larger automata, a state can
only be simulated by one that reads at least its letters and from which
at least its words of `wordLen` letters can be read, which the initial
relation checks on label unions and word masks.  The refinement reads the
labels as masks when there are few classes (`maskEdges`). -/
def relation (A : GAut) : Rel :=
  let n := A.numStates
  let E := maskEdges A
  if n ≤ smallAut then
    let R0 : Rel := (List.range n).toArray.map fun q =>
      (List.range n).toArray.map fun q' => subMarks (A.marksOf q) (A.marksOf q')
    loop A E (n * n + 1) R0 (Array.replicate n true)
  else
    let M := outMasks A
    let U := (Array.range n).map fun q => unionOf ((A.out q).map (·.label))
    let R0 : Rel := (Array.range n).map fun q => (Array.range n).map fun q' =>
      subMarks (A.marksOf q) (A.marksOf q') && subMask (M.getD q 0) (M.getD q' 0) &&
        (U.getD q .ff).andNot (U.getD q' .ff) = .ff
    -- the row of `q` is read by the rows of the states with an edge into `q`
    let deps := (List.range n).foldl (fun acc p => (A.out p).foldl (fun acc e =>
      if e.dst < n then acc.modify e.dst (p :: ·) else acc) acc) (Array.replicate n [])
    let R := gfp n n R0 (fun R q q' => coveredE A E R q q') deps
    (List.range n).toArray.map fun q => (List.range n).toArray.map fun q' => rel R q q'

/-- The checked simulation property. -/
def simCheck (A : GAut) (R : Rel) : Bool :=
  (List.range A.numStates).all fun q => (List.range A.numStates).all fun q' =>
    !(rel R q q') || (subMarks (A.marksOf q) (A.marksOf q') && covered A R q q')

/-- The representative of a state: the first state simulating it both
ways, or itself. -/
def rep (A : GAut) (R : Rel) (q : Nat) : Nat :=
  match (List.range A.numStates).find? fun q' => rel R q q' && rel R q' q with
  | some q' => q'
  | none => q

/-- The quotient: states are representatives. -/
def quotientSAut (A : GAut) (R : Rel) : SAut Nat where
  init := rep A R A.start
  succ c := (A.out c).map fun e => (rep A R e.dst, e.label, e.marks)
  smarks c := A.marksOf c
  numSets := A.numSets

end Sim

/-- The simulation passes run on automata of at most `simLimit` states,
and on automata of at most `simSparseLimit` states with at most eight
edges per state. -/
def simLimit : Nat := 400

def simSparseLimit : Nat := 1024

/-- Whether the simulation passes run on `A`. -/
def simOk (A : GAut) : Bool :=
  decide (A.numStates ≤ simLimit) ||
    (decide (A.numStates ≤ simSparseLimit) && decide (A.numEdges ≤ 8 * A.numStates))

/-- Merge states that simulate each other. -/
def simReduce (A : GAut) (limit : Nat) : Except String GAut :=
  if simOk A then
    let R := Sim.relation A
    if Sim.simCheck A R then do
      let (_, B) ← explore (Sim.quotientSAut A R) limit A.stateBased
      return mergeParallel B
    else .ok A
  else .ok A

end Ltl2tgba
