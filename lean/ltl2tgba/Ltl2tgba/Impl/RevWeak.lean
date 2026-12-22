/-
Module: Implementation — merging transient states by reverse simulation

Spot's cosimulation merges a state `s` that lies on no cycle into a
state `i` that lies on one when the paths into both read the same words,
whatever their marks.  A run passes `s` at most once, so the marks on
the way into `s` do not matter for acceptance.  `Impl/RevSim.lean`
cannot show this, since its certificates compare marks at every step.

The merged automaton `B` (`s`'s edges move to `i`) is kept only when
`checkBwdW` accepts a certificate that every word accepted by `B` is
accepted by `A`, and `checkBwdF` one for the converse.  A certificate for
`B` against `A` has, for each state `c` of `B`, *strong* states of `A`
(as in `checkBwd`, and at least one) and *weak* states, together with a
rank for each state of `B` that no edge of `B` increases.  An edge of `B`
into `c` must be matched, on every letter, by edges of `A`

* into each strong state of `c`, from a strong state of the source with
  at least the marks of the `B` edge, or, when the edge decreases the
  rank, from any listed state of the source with any marks;
* into each weak state of `c`, from any listed state of the source with
  any marks.

The start state of `B` lists only the start state of `A`.  An accepting
run of `B` decreases the rank only finitely often, and after the last
decrease the strong states are matched as in `checkBwd`
(`Proof/RevWeak.lean`).

Candidates: `s` and `i` reverse-simulate each other once all marks are
removed (`RevSim.relation` on the automaton without marks), `s` is alone
in its strongly connected component without a self-loop and `i` is not.
The ranks are the component numbers of `B`.  The certificates come from
unverified greatest-fixpoint computations.
-/

import Ltl2tgba.Impl.RevSim
import Ltl2tgba.Impl.Acc

namespace Ltl2tgba
namespace RevSim

/-- The rank of `c`. -/
def rankOf (rk : List Nat) (c : Nat) : Nat := rk.getD c 0

/-- The edges of `B` leaving `c` are matched into the strong and weak
states of their destinations (`ins` lists the edges into each state of
`A`, as in `checkBwdF`). -/
def stateOkW (B A : GAut) (ins : Array (List (Nat × IEdge))) (R W : List (List Nat))
    (rk : List Nat) (c : Nat) : Bool :=
  let ms := memRow A.numStates (get R c)
  let ma := memRow A.numStates (get R c ++ get W c)
  !(get R c).isEmpty &&
    (B.out c).all fun f =>
      decide (rankOf rk f.dst ≤ rankOf rk c) &&
      (get R f.dst).all (fun q =>
        f.label.andNot ((coverF A ins ms q (f.marks ++ B.marksOf c)).or
          (if decide (rankOf rk f.dst < rankOf rk c) then coverF A ins ma q [] else .ff)) = .ff) &&
      (get W f.dst).all fun q => f.label.andNot (coverF A ins ma q []) = .ff

end RevSim

/-- The certificate `(R, W, rk)` shows that every word accepted by `B` is
accepted by `A`. -/
def checkBwdW (B A : GAut) (R W : List (List Nat)) (rk : List Nat) : Bool :=
  let ins := RevSim.inEdges A
  decide (B.numSets = A.numSets) &&
    (RevSim.get R B.start).all (fun q => decide (q = A.start)) &&
    (RevSim.get W B.start).all (fun q => decide (q = A.start)) &&
    (List.range B.numStates).all (RevSim.stateOkW B A ins R W rk)

namespace RevWeak

open RevSim

/-- `A` without marks. -/
def strip (A : GAut) : GAut :=
  { A with edges := A.edges.map (·.map fun e => { e with marks := [] }),
           stateMarks := A.stateMarks.map fun _ => [] }

/-- The pair `(c, q)` survives one refinement step of the strong
relation, given the weak relation `W` and ranks `rk`. -/
def pairOkW (B A : GAut) (pb pa : Array (List (Nat × IEdge))) (W : Rel) (rk : Array Nat)
    (R : Rel) (c q : Nat) : Bool :=
  (pb.getD c []).all fun (x, f) =>
    let mb := f.marks ++ B.marksOf x
    let drop := decide (rk.getD c 0 < rk.getD x 0)
    let cov := (pa.getD q []).foldl (fun acc (p, e) =>
      if (rel R x p && dom A.numSets mb (e.marks ++ A.marksOf p)) ||
          (drop && (rel R x p || rel W x p)) then acc.or e.label
      else acc) .ff
    f.label.andNot cov = .ff

/-- A certificate that `B` is included in `A`; unverified. -/
def solveW (B A : GAut) : List (List Nat) × List (List Nat) × List Nat :=
  let W := relation (strip B) (strip A)
  let rk := Acc.components B
  let pb := preds B
  let pa := preds A
  let R := Sim.gfp B.numStates A.numStates (initRel B A pb pa)
    (fun R c q => pairOkW B A pb pa W rk R c q) (deps B)
  (certOf B A R, certOf B A W, rk.toList)

/-- States alone in their component, without a self-loop. -/
def transient (A : GAut) : Array Bool :=
  let C := Acc.components A
  let size := (List.range A.numStates).foldl (fun (acc : Array Nat) q =>
    acc.modify (C.getD q 0) (· + 1)) (Array.replicate A.numStates 0)
  (Array.range A.numStates).map fun q =>
    size.getD (C.getD q 0) 0 == 1 && !(A.out q).any (·.dst == q)

/-- Representatives: each transient state goes to the first state on a
cycle that reverse-simulates it both ways without marks.  Without
transient states, every state is its own representative. -/
def rep (A : GAut) : Array Nat :=
  let T := transient A
  if !T.any id then Array.range A.numStates else
  let pa := preds A
  let M := inMasks (Sim.numVars A) pa
  let L := pa.map fun ps => ps.foldl (fun acc (_, e) => acc.or e.label) Bdd.ff
  -- a candidate pair needs the same letters and words on the paths into
  -- both states
  let same := fun s i => M.getD s 0 == M.getD i 0 && L.getD s .ff == L.getD i .ff
  let cand := (List.range A.numStates).any fun s => T.getD s false &&
    (List.range A.numStates).any fun i => !T.getD i false && same s i
  if cand then
    let W := relation (strip A) (strip A)
    (Array.range A.numStates).map fun s =>
      if T.getD s false then
        ((List.range A.numStates).find? fun i =>
          i != s && !T.getD i false && same s i && rel W s i && rel W i s).getD s
      else s
  else Array.range A.numStates

/-- The certificate of `solveW` checks. -/
def checkW (B A : GAut) : Bool :=
  let c := solveW B A
  checkBwdW B A c.1 c.2.1 c.2.2

/-- `B` is smaller than `A`, and certificates show that they accept the
same words. -/
def accept (A B : GAut) : Bool :=
  decide (B.numStates < A.numStates) &&
    checkW B A && checkBwdF A B (solve A B)

end RevWeak

/-- Merge transient states into states on cycles with the same incoming
words, keeping the result only when certificates of equivalence check. -/
def revWeak (A : GAut) : GAut :=
  if revSimOk A then
    let r := RevWeak.rep A
    if ValRed.isId r then A
    else
      let B := ValRed.quotD A r
      if RevWeak.accept A B then B else A
  else A

end Ltl2tgba
