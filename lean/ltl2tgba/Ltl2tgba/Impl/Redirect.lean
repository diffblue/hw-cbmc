/-
Module: Implementation — removing an accepting sink by redirecting its edges

A state `q` whose `tt` self-loop carries every acceptance set accepts
every word.  The candidate drops `q` and sends every edge into `q` to all
other states instead (with the edge's label and marks); then a budgeted
search drops targets while the inclusion of the input's language still
holds, by the fast unverified test of `Impl/RamseyFast.lean`: for each
edge, half of its targets at a time, halving a part that cannot be
dropped.  The typical case is `!c <-> Xc`: the
union of the other states accepts everything, so the edges into the sink
can be spread over them, which no simulation can justify.

Nothing about the candidate is proved.  The stage keeps it only when it is
well formed, has the input's acceptance kind and number of sets, its
product with the automaton of the negation is empty
(`L(C) ⊆ L(φ)`, `Impl/Empty.lean`) and a Ramsey certificate shows
`L(R) ⊆ L(C)` (`Impl/RamseyCert.lean`); otherwise the input is kept
(`redirectWith` and `redirectWith_spec` in `Impl/Pipeline.lean` and
`Proof/Pipeline.lean`).
-/

import Ltl2tgba.Impl.RamseyFast
import Ltl2tgba.Impl.Post

namespace Ltl2tgba
namespace Redirect

/-- `q` has a `tt` self-loop that, with the marks of `q`, carries every
set. -/
def isSink (A : GAut) (q : Nat) : Bool :=
  (A.out q).any fun e => e.dst == q && e.label == .tt &&
    (List.range A.numSets).all fun j => e.marks.contains j || (A.marksOf q).contains j

/-- The number of state `r` once `q` is removed. -/
def ren (q r : Nat) : Nat := if r < q then r else r - 1

/-- The states other than `q`. -/
def others (A : GAut) (q : Nat) : List Nat := (List.range A.numStates).filter (· != q)

/-- `A` without `q`, where edge number `j` of state `p` into `q` goes to
the states `tg p j` instead. -/
def build (A : GAut) (q : Nat) (tg : Nat → Nat → List Nat) : GAut where
  start := ren q A.start
  edges := ((others A q).map fun p => ((A.out p).zipIdx).flatMap fun (e, j) =>
    if e.dst == q then (tg p j).map fun r => { e with dst := ren q r }
    else [{ e with dst := ren q e.dst }]).toArray
  stateMarks := ((others A q).map fun p => A.marksOf p).toArray
  numSets := A.numSets
  stateBased := A.stateBased

/-- The targets of edge `j` of `p` once the triples `(p, j, r)` of
`dropped` are removed. -/
def targets (A : GAut) (q : Nat) (dropped : List (Nat × Nat × Nat)) (p j : Nat) : List Nat :=
  (others A q).filter fun r => !dropped.contains (p, j, r)

/-- The candidate for the drop list. -/
def cand (A : GAut) (q : Nat) (dropped : List (Nat × Nat × Nat)) : GAut :=
  mergeParallel (build A q (targets A q dropped))

/-- A chunk of redirected targets: edge number `j` of state `p` and some
of its targets. -/
abbrev Chunk := Nat × Nat × List Nat

/-- The two halves of a chunk. -/
def halves (c : Chunk) : List Chunk :=
  let k := c.2.2.length / 2
  [(c.1, c.2.1, c.2.2.take k), (c.1, c.2.1, c.2.2.drop k)]

/-- The redirected targets `ts`, as the halves of the target list of
every edge into `q`. -/
def chunks (A : GAut) (q : Nat) (ts : List Nat) : List Chunk :=
  (others A q).flatMap fun p => ((A.out p).zipIdx).flatMap fun (e, j) =>
    if e.dst == q then halves (p, j, ts) else []

/-- The limits of the Ramsey certificates: letter classes and arcs. -/
def maxLetters : Nat := 64

/-- The most arcs of a certificate. -/
def maxArcs : Nat := 5000

/-- The most chunks the search looks at. -/
def maxTrials : Nat := 400

/-- The most arcs the search may generate in all. -/
def shrinkBudget : Nat := 5000

/-- Drop chunks of targets while `L(A)` stays included, splitting a chunk
that cannot be dropped, by certificates of at most `lim` arcs and at most
`budget` arcs in all (unverified search; the stage checks the result). -/
def shrink (A : GAut) (q lim : Nat) : Nat → Nat → List Chunk →
    List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | 0, _, _, dropped => dropped
  | _ + 1, _, [], dropped => dropped
  | fuel + 1, budget, c :: rest, dropped =>
      let (p, j, rs) := c
      let d' := rs.map (fun r => (p, j, r)) ++ dropped
      let split := if rs.length > 1 then halves c ++ rest else rest
      if rs.isEmpty then shrink A q lim fuel budget rest dropped
      else if (targets A q d' p j).isEmpty then shrink A q lim fuel budget split dropped
      else if budget < lim then dropped
      else
        let (ok, n) := RamseyFast.quick A (cand A q d') maxLetters lim
        if ok then shrink A q lim fuel (budget - n) rest d'
        else shrink A q lim fuel (budget - n) split dropped

end Redirect

end Ltl2tgba
