/-
Module: Implementation — certified merging by reverse simulation

Reverse (backward) direct simulation: `q'` reverse-simulates `q` when
`q'` is the start state if `q` is, `q'` has at least the state marks of
`q`, and every edge into `q` is matched, on every letter it reads, by
edges into `q'` with at least the same marks from states that
reverse-simulate the source.  Every finite path to `q` then has a path to
`q'` on the same letters with at least the same marks.  States that
reverse-simulate each other are merged as in `Impl/ValRed.lean` (a class
carries the edges and the state marks of all its members), alternating
with the direct-simulation quotient of `Impl/Sim.lean`, as Spot's
iterated simulation does.

Nothing here is proved except through the checker.  A candidate quotient
`B` of `A` is kept only when `checkBwd` accepts a reverse-simulation
certificate between `B` and `A` in each direction.  A certificate for
`B` against `A` lists, for each state `c` of `B`, states of `A` that are
claimed to reverse-simulate `c`.  The checker asks that every state of
`B` has such a state, that only the start state of `A` is listed for the
start state of `B`, and that every edge of `B` into `c` is matched, on
every letter, by edges of `A` into each listed state from a state listed
for the source, with at least the marks of the `B` edge (edge marks and
state marks of the source together).  `Proof/RevSim.lean` shows that
every word accepted by `B` is then accepted by `A`: each finite prefix of
an accepting run of `B` is dominated by a path of `A`, and König's lemma
gives an infinite dominating run.

The checker uses lists and structural recursion only, and the label
operations of `Impl/Cert.lean`, so that the kernel can evaluate it.  The
certificates come from an unverified greatest-fixpoint computation.
-/

import Ltl2tgba.Impl.ValRed
import Ltl2tgba.Impl.Sim

namespace Ltl2tgba
namespace RevSim

/-- The marks of `mb` below `n` are all in `ma`. -/
def dom (n : Nat) (mb ma : List Nat) : Bool := mb.all fun j => decide (n ≤ j) || ma.contains j

/-- The labels of the edges of `A` into `q` from a state in `ps` that
dominate the marks `mb` of a `B` edge. -/
def cover (A : GAut) (ps : List Nat) (q : Nat) (mb : List Nat) : Bdd :=
  ps.foldl (fun acc p =>
    (Cert.outL A p).foldl (fun acc e =>
      if decide (e.dst = q) && dom A.numSets mb (e.marks ++ Cert.marksL A p) then
        Cert.bor acc e.label
      else acc) acc) .ff

/-- The states listed for `c`. -/
def get (R : List (List Nat)) (c : Nat) : List Nat := R.getD c []

/-- The edges of `B` leaving `c` are matched into every listed state of
their destination. -/
def stateOk (B A : GAut) (R : List (List Nat)) (c : Nat) : Bool :=
  !(get R c).isEmpty &&
    (Cert.outL B c).all fun f =>
      (get R f.dst).all fun q =>
        Cert.implies [] (cover A (get R c) q (f.marks ++ Cert.marksL B c)) f.label

end RevSim

/-- The certificate `R` shows that every word accepted by `B` is accepted
by `A`. -/
def checkBwd (B A : GAut) (R : List (List Nat)) : Bool :=
  decide (B.numSets = A.numSets) &&
    (RevSim.get R B.start).all (fun q => decide (q = A.start)) &&
    (List.range B.numStates).all (RevSim.stateOk B A R)

namespace RevSim

/-- The incoming edges of every state, with their sources. -/
def preds (A : GAut) : Array (List (Nat × IEdge)) :=
  (List.range A.numStates).foldl (fun acc p =>
    (A.out p).foldl (fun acc e =>
      if e.dst < acc.size then acc.modify e.dst ((p, e) :: ·) else acc) acc)
    (Array.replicate A.numStates [])

/-- The edges into each state with their sources, by filtering. -/
def inEdges (A : GAut) : Array (List (Nat × IEdge)) :=
  (Array.range A.numStates).map fun q =>
    (List.range A.numStates).flatMap fun p =>
      ((A.out p).filter fun e => e.dst == q).map fun e => (p, e)

/-- Membership in `l` as an array of `n` flags. -/
def memRow (n : Nat) (l : List Nat) : Array Bool :=
  l.foldl (fun a p => a.set! p true) (Array.replicate n false)

/-- The labels of the edges of `A` into `q` (`ins` lists them) from a
state flagged in `mem`, that dominate the marks `mb`: `cover` by array
access. -/
def coverF (A : GAut) (ins : Array (List (Nat × IEdge))) (mem : Array Bool) (q : Nat)
    (mb : List Nat) : Bdd :=
  (ins.getD q []).foldl (fun acc (p, e) =>
    if mem.getD p false && dom A.numSets mb (e.marks ++ A.marksOf p) then acc.or e.label
    else acc) .ff

/-- `stateOk` with `coverF`, the listed states of `c` flagged in `mem`. -/
def stateOkF (B A : GAut) (ins : Array (List (Nat × IEdge))) (R : List (List Nat))
    (c : Nat) : Bool :=
  let mem := memRow A.numStates (get R c)
  !(get R c).isEmpty &&
    (B.out c).all fun f =>
      (get R f.dst).all fun q =>
        f.label.andNot (coverF A ins mem q (f.marks ++ B.marksOf c)) = .ff

end RevSim

/-- `checkBwd` by array access, for large certificates (`checkBwdF_sound`
in `Proof/RevSim.lean`); the same checks, not evaluable by the kernel. -/
def checkBwdF (B A : GAut) (R : List (List Nat)) : Bool :=
  let ins := RevSim.inEdges A
  decide (B.numSets = A.numSets) &&
    (RevSim.get R B.start).all (fun q => decide (q = A.start)) &&
    (List.range B.numStates).all (RevSim.stateOkF B A ins R)

namespace RevSim

/-- `R[c][q]`: `q` (of `A`) reverse-simulates `c` (of `B`). -/
abbrev Rel := Array (Array Bool)

def rel (R : Rel) (c q : Nat) : Bool := (R.getD c #[]).getD q false

/-- The pair `(c, q)` survives one refinement step. -/
def pairOk (B A : GAut) (pb pa : Array (List (Nat × IEdge))) (R : Rel) (c q : Nat) : Bool :=
  (pb.getD c []).all fun (x, f) =>
    let mb := f.marks ++ B.marksOf x
    let cov := (pa.getD q []).foldl (fun acc (p, e) =>
      if rel R x p && dom A.numSets mb (e.marks ++ A.marksOf p) then acc.or e.label
      else acc) .ff
    f.label.andNot cov = .ff

/-- The incoming edges of each state as source, label and marks, the
label as a mask over the classes of the labels of both automata and the
marks (the edge's and the source's) as a bit mask
(`Impl/Classes.lean`). -/
abbrev MPreds := Array (Array (Nat × Nat × Nat))

/-- `pb` and `pa` as masks, unless the labels have too many classes; the
marks of `pb` are those below `A.numSets`, which `dom` compares. -/
def maskPreds (B A : GAut) (pb pa : Array (List (Nat × IEdge))) : Option (MPreds × MPreds) :=
  let labels := fun (C : GAut) => C.edges.toList.flatMap fun es => es.map (·.label)
  match Classes.Masks.of (labels B ++ labels A) with
  | some M =>
      let conv := fun (C : GAut) (keep : Nat → Bool) (ps : Array (List (Nat × IEdge))) =>
        ps.map fun l => (l.map fun (x, e) =>
          (x, M.get e.label, Classes.bits ((e.marks ++ C.marksOf x).filter keep))).toArray
      some (conv B (fun j => decide (j < A.numSets)) pb, conv A (fun _ => true) pa)
  | none => none

/-- `pairOk` on masks. -/
def pairOkM (P : MPreds × MPreds) (R : Rel) (c q : Nat) : Bool :=
  let ins := P.2.getD q #[]
  (P.1.getD c #[]).all fun (x, l, m) =>
    let cov := ins.foldl (fun acc (p, l', m') =>
      if rel R x p && m &&& m' == m then acc ||| l' else acc) 0
    l &&& cov == l

/-- `pairOk`, on masks when there are masks. -/
def pairOkE (B A : GAut) (pb pa : Array (List (Nat × IEdge))) (P : Option (MPreds × MPreds))
    (R : Rel) (c q : Nat) : Bool :=
  match P with
  | some P => pairOkM P R c q
  | none => pairOk B A pb pa R c q

/-- One refinement step over all pairs. -/
def refineStep (B A : GAut) (pb pa : Array (List (Nat × IEdge))) (P : Option (MPreds × MPreds))
    (R : Rel) : Rel :=
  (Array.range B.numStates).map fun c =>
    (Array.range A.numStates).map fun q => rel R c q && pairOkE B A pb pa P R c q

/-- Refine to a fixpoint by rounds. -/
def loop (B A : GAut) (pb pa : Array (List (Nat × IEdge))) (P : Option (MPreds × MPreds)) :
    Nat → Rel → Rel
  | 0, R => R
  | fuel + 1, R =>
      let R' := refineStep B A pb pa P R
      if R' == R then R else loop B A pb pa P fuel R'

/-- The words of `Sim.wordLen k` letters read by paths ending in each
state (the last letter as most significant digit). -/
def inMasks (k : Nat) (pa : Array (List (Nat × IEdge))) : Array Nat :=
  if Sim.wordLen k = 0 then pa.map fun _ => 0
  else Sim.wordMasks k (pa.map fun ps => ps.map fun (p, e) => (p, Sim.letters k e.label))

/-- The initial relation: start state to start state, at least the state
marks, and at least the letters of the edges into the state and the words
of `Sim.wordLen` letters of the paths ending in it (necessary conditions,
checked on label unions and word masks). -/
def initRel (B A : GAut) (pb pa : Array (List (Nat × IEdge))) : Rel :=
  let k := max (Sim.numVars A) (Sim.numVars B)
  let mb := inMasks k pb
  let ma := inMasks k pa
  let ub := pb.map fun ps => Sim.unionOf (ps.map (·.2.label))
  let ua := pa.map fun ps => Sim.unionOf (ps.map (·.2.label))
  (Array.range B.numStates).map fun c =>
    (Array.range A.numStates).map fun q =>
      (c != B.start || q == A.start) &&
        dom A.numSets (B.marksOf c) (A.marksOf q) && Sim.subMask (mb.getD c 0) (ma.getD q 0) &&
        (ub.getD c .ff).andNot (ua.getD q .ff) = .ff

/-- The rows that read the row of each state of `B`: the destinations of
its edges. -/
def deps (B : GAut) : Array (List Nat) := (Array.range B.numStates).map fun x => (B.out x).map (·.dst)

/-- The greatest reverse simulation between `B` and `A`: by rounds over
all pairs for small automata, by the worklist from `initRel` otherwise;
labels are read as masks when there are few classes (`maskPreds`). -/
def relation (B A : GAut) : Rel :=
  let pb := preds B
  let pa := preds A
  let P := maskPreds B A pb pa
  if B.numStates ≤ Sim.smallAut && A.numStates ≤ Sim.smallAut then
    let R0 : Rel := (Array.range B.numStates).map fun c =>
      (Array.range A.numStates).map fun q =>
        (c != B.start || q == A.start) && dom A.numSets (B.marksOf c) (A.marksOf q)
    loop B A pb pa P (B.numStates * A.numStates + 1) R0
  else
    Sim.gfp B.numStates A.numStates (initRel B A pb pa) (fun R c q => pairOkE B A pb pa P R c q)
      (deps B)

/-- The certificate of a relation. -/
def certOf (B A : GAut) (R : Rel) : List (List Nat) :=
  (List.range B.numStates).map fun c => (List.range A.numStates).filter fun q => rel R c q

/-- A certificate that `B` is included in `A`; unverified. -/
def solve (B A : GAut) : List (List Nat) := certOf B A (relation B A)

/-- `B` is smaller than `A`, and certificates show that they accept the
same words. -/
def accept (A B : GAut) : Bool :=
  decide (B.numStates < A.numStates) && checkBwd B A (solve B A) && checkBwd A B (solve A B)

/-- The representatives that the states of `ValRed.quotD A r` stand for
(unverified; empty when the exploration fails). -/
def quotStates (A : GAut) (r : Array Nat) : Array Nat :=
  match explore (ValRed.quotSAut A r) (2 * A.numStates + 2) A.stateBased with
  | .ok (sts, _) => sts
  | .error _ => #[]

/-- `B` is smaller than `A`, and certificates show that they accept the
same words.  For a quotient `B` of `A` by the relation `R`, whose states
stand for the representatives `sts`, the certificates read off `R` are
tried before new ones are computed: a state of `B` lists the states of
`A` that reverse-simulate its representative, and a state of `A` the
states of `B` whose representative reverse-simulates it. -/
def acceptWith (A B : GAut) (R : Rel) (sts : Array Nat) : Bool :=
  let toA := (List.range B.numStates).map fun b =>
    (List.range A.numStates).filter fun q => rel R (sts.getD b 0) q
  let toB := (List.range A.numStates).map fun c =>
    (List.range B.numStates).filter fun b => rel R c (sts.getD b 0)
  decide (B.numStates < A.numStates) &&
    (checkBwdF B A toA || checkBwdF B A (solve B A)) &&
    (checkBwdF A B toB || checkBwdF A B (solve A B))

end RevSim

namespace RevSim

/-- An estimate of the first refinement round of `relation A A`: the
pairs of the initial relation, weighted by the product of their numbers
of incoming edges. -/
def cost (A : GAut) : Nat :=
  let pa := preds A
  let R0 := initRel A A pa pa
  (List.range A.numStates).foldl (fun t c => (List.range A.numStates).foldl (fun t q =>
    if rel R0 c q then t + (pa.getD c []).length * (pa.getD q []).length else t) t) 0

end RevSim

/-- The reverse-simulation passes run on automata of at most
`revSimLimit` states, on automata of at most `revSimMidLimit` states whose
`RevSim.cost` is at most `revSimBudget`, and on sparse automata (at most
two edges per state) of at most `revSimSparseLimit` states. -/
def revSimLimit : Nat := 400

def revSimMidLimit : Nat := 1024

def revSimBudget : Nat := 60000000

def revSimSparseLimit : Nat := 4096

/-- Whether the reverse-simulation passes run on `A`. -/
def revSimOk (A : GAut) : Bool :=
  decide (A.numStates ≤ revSimLimit) ||
    (decide (A.numStates ≤ revSimSparseLimit) && decide (A.numEdges ≤ 2 * A.numStates)) ||
    (decide (A.numStates ≤ revSimMidLimit) && decide (RevSim.cost A ≤ revSimBudget))

/-- Merge the states that reverse-simulate each other according to the
relation `R` (unverified, normally `RevSim.relation A A`), keeping the
result only when certificates of equivalence check. -/
def revRedWith (R : RevSim.Rel) (A : GAut) : GAut :=
  if revSimOk A then
    let r := ValRed.repOf A.numStates R
    if ValRed.isId r then A
    else
      let B := ValRed.quotD A r
      if RevSim.acceptWith A B R (RevSim.quotStates A r) then B else A
  else A

/-- Merge states that reverse-simulate each other (the size test comes
first, so that the relation is computed only when it is used). -/
def revRed (A : GAut) : GAut := if revSimOk A then revRedWith (RevSim.relation A A) A else A

/-- Alternate the reverse-simulation reduction with the direct-simulation
quotient of `Impl/Sim.lean`, at most `k` times, while states are removed. -/
def revIter (limit : Nat) : Nat → GAut → GAut
  | 0, A => A
  | k + 1, A =>
      let B := revRed A
      if B.numStates < A.numStates then
        match simReduce B limit with
        | .ok C => revIter limit k C
        | .error _ => B
      else A

/-- How often `revIter` alternates in the pipeline. -/
def revIterFuel : Nat := 4

end Ltl2tgba
