/-
Module: Implementation — translation-validated state merging

Two quotients that the direct simulation of `Impl/Sim.lean` misses:

* A1: states that simulate each other in the *delayed* simulation game
  are merged (a class carries the edges and the state marks of all its
  members);
* A2: then, greedily, pairs of states that simulate each other in the
  *fair* simulation game are merged, each merge kept only when the merged
  automaton still has a fair simulation into the unmerged one.

Fair-similar states cannot always be merged, and nothing here is proved:
the games are solved by an unverified solver, which also produces
certificates of language inclusion in both directions between the input
and the result.  The result is kept only when the verified checker of
`Impl/Cert.lean` accepts both certificates, so the proof
(`Proof/ValRed.lean`) relies on `checkEquiv` alone, plus the facts of
`explore` for the shape of the automaton.

Both games are played only from *candidate* pairs: distinct states that
simulate each other when all marks are removed (`candidates`).  Duplicator
has to answer every move in either game, so states that win against each
other are such a pair, and an automaton without candidates is returned
as it is.

The game between `A` and `B` has nodes `(p, q, owed)`: Spoiler moves `A`
from `p` along an edge, Duplicator answers with edges of `B` from `q`
covering every letter of it, and `owed` lists the sets `B` still owes
(exactly as in the checker).  A step is *good* when the owed list is
empty before or after it.  Duplicator wins the fair game when, on every
play, good steps occur infinitely often or Spoiler visits acceptance sets
only finitely often; in the delayed game good steps alone must occur
infinitely often.  With priorities 2 (good), 1 (Spoiler visit, or any
other step in the delayed game) and 0, this is a parity game with three
priorities, solved by the nested fixpoint `νZ. μY. νX. CPre(Z, Y, X)`.
The levels of the `μY` iteration are the certificate ranks.  The inner
`νX` is computed by a worklist that re-checks only the nodes with an
answer into a node that left `X` (`prep` lists them).  `CPre` reads the
labels as masks over the classes of the labels of both automata
(`Impl/Classes.lean`) when there are few classes.
-/

import Std.Data.HashMap
import Ltl2tgba.Impl.Cert
import Ltl2tgba.Impl.Sim

namespace Ltl2tgba
namespace ValRed

/-- A game node: a state of `A`, a state of `B`, the owed sets. -/
abbrev Key := Nat × Nat × List Nat

/-- A Duplicator answer: successor node, label of `B`'s edge, priority,
and the mask of the label (`Impl/Classes.lean`; `0` without masks). -/
structure Opt where
  succ : Nat
  label : Bdd
  prio : Nat
  mask : Nat
  deriving Inhabited

/-- A Spoiler move: the label of `A`'s edge, its mask and the answers to
it. -/
abbrev Move := Bdd × Nat × List Opt

/-- An explicit game; `masked` when its labels have masks.  `idx` maps
the code of a node (`codeOf`, for the width `width` and `nsets` sets) to
its number. -/
structure Game where
  keys : Array Key
  moves : Array (List Move)
  idx : Std.HashMap Nat Nat
  masked : Bool
  width : Nat
  nsets : Nat

/-- The code of the node `(p, q, owed)`, for `q < w` and owed sets below
`n` as the bit mask `ob`. -/
def codeOf (w n p q ob : Nat) : Nat := Classes.shl (p * w + q) n ||| ob

/-- The node of a code.  Owed lists are sorted and without duplicates
(`Cert.succOwed`), so they are the sets of their bit masks. -/
def keyOf (w n c : Nat) : Key :=
  let pq := c >>> n
  let ob := c &&& (Classes.pow2 n - 1)
  (pq / w, pq % w, (List.range n).filter ob.testBit)

/-- The number of the node `k`. -/
def Game.find (g : Game) (k : Key) : Option Nat :=
  g.idx[codeOf g.width g.nsets k.1 k.2.1 (Classes.bits k.2.2)]?

/-- The edges of each state with the masks of their labels (`0` without
masks) and their marks, the state's included, as a bit mask. -/
abbrev MEdges := Array (List (IEdge × Nat × Nat))

/-- The edges of `C` with their masks from `M`. -/
def withMasks (C : GAut) (M : Option Classes.Masks) : MEdges :=
  (Array.range C.numStates).map fun p => (C.out p).map fun e =>
    (e, (match M with | some M => M.get e.label | none => 0),
      Classes.bits (e.marks ++ C.marksOf p))

/-- The moves of the node `(p, q, ob)`, with the codes of the successors
(width `w`, `n` sets, `full` the mask of all sets); `EA` and `EB` are the
edges of `A` and `B` with their masks, the label masks used when
`masked`.  The owed sets follow `Cert.succOwed` on bit masks. -/
def nodeMoves (EA EB : MEdges) (w n full : Nat) (masked delayed : Bool) (p q ob : Nat) :
    List (Bdd × Nat × List (Nat × Bdd × Nat × Nat)) :=
  (EA.getD p []).map fun (e, m, ma) =>
    let ma := ma &&& full
    let visit := ma != 0
    (e.label, m, (EB.getD q []).filterMap fun (e', m', mb) =>
      if (if masked then m &&& m' == 0 else e.label.and e'.label = .ff) then none
      else
        let o := (ob ||| ma) &&& (full ^^^ (mb &&& full))
        let pr := if ob == 0 || o == 0 then 2 else if delayed || visit then 1 else 0
        some (codeOf w n e.dst e'.dst o, e'.label, pr, m'))

/-- Number the successors of a list of answers, adding new nodes. -/
def numberOpts (w n : Nat) (ks : List (Nat × Bdd × Nat × Nat)) (keys : Array Key)
    (idx : Std.HashMap Nat Nat) : Array Key × Std.HashMap Nat Nat × List Opt :=
  match ks with
  | [] => (keys, idx, [])
  | (c, l, pr, m) :: rest =>
      match idx[c]? with
      | some i =>
          let r := numberOpts w n rest keys idx
          (r.1, r.2.1, ⟨i, l, pr, m⟩ :: r.2.2)
      | none =>
          -- `i` is read before the push, so that `keys` stays unshared
          let i := keys.size
          let r := numberOpts w n rest (keys.push (keyOf w n c)) (idx.insert c i)
          (r.1, r.2.1, ⟨i, l, pr, m⟩ :: r.2.2)

/-- Number the successors of a list of moves. -/
def numberMoves (w n : Nat) (ms : List (Bdd × Nat × List (Nat × Bdd × Nat × Nat)))
    (keys : Array Key) (idx : Std.HashMap Nat Nat) :
    Array Key × Std.HashMap Nat Nat × List Move :=
  match ms with
  | [] => (keys, idx, [])
  | (l, m, os) :: rest =>
      let a := numberOpts w n os keys idx
      let r := numberMoves w n rest a.1 a.2.1
      (r.1, r.2.1, (l, m, a.2.2) :: r.2.2)

/-- Breadth-first construction of the game; gives up after `fuel` nodes. -/
def buildLoop (EA EB : MEdges) (w n : Nat) (masked delayed : Bool) :
    Nat → Array Key → Std.HashMap Nat Nat → Array (List Move) → Option Game
  | 0, _, _, _ => none
  | fuel + 1, keys, idx, mv =>
      if h : mv.size < keys.size then
        let (p, q, o) := keys[mv.size]
        let r := numberMoves w n
          (nodeMoves EA EB w n (Classes.pow2 n - 1) masked delayed p q (Classes.bits o)) keys idx
        buildLoop EA EB w n masked delayed fuel r.1 r.2.1 (mv.push r.2.2)
      else some ⟨keys, mv, idx, masked, w, n⟩

/-- The largest game the solver builds. -/
def gameLimit : Nat := 60000

/-- The game from the given start nodes, with masks for the labels when
the labels of `A` and `B` have few classes.  The width of the codes is
above every state of `B` and of the start nodes. -/
def build (A B : GAut) (delayed : Bool) (starts : List Key) : Option Game :=
  let n := A.numSets
  let w := B.edges.foldl (fun w es => es.foldl (fun w e => max w (e.dst + 1)) w)
    (starts.foldl (fun w k => max w (k.2.1 + 1)) (max B.numStates (B.start + 1)))
  let (keys, idx) := starts.foldl (fun (ks, ix) k =>
    let c := codeOf w n k.1 k.2.1 (Classes.bits k.2.2)
    if ix.contains c then (ks, ix) else
      let i := ks.size
      (ks.push k, ix.insert c i))
    ((#[] : Array Key), (∅ : Std.HashMap Nat Nat))
  let labels := fun (C : GAut) => C.edges.toList.flatMap fun es => es.map (·.label)
  let M := Classes.Masks.of (labels A ++ labels B)
  buildLoop (withMasks A M) (withMasks B M) w n M.isSome delayed gameLimit keys idx #[]

/-- The answer's target is in the set its priority selects. -/
def inSet (W Y X : Array Bool) (o : Opt) : Bool :=
  if o.prio = 2 then W.getD o.succ false
  else if o.prio = 1 then Y.getD o.succ false
  else X.getD o.succ false

/-- An answer encoded as `4 * succ + prio`. -/
def code (o : Opt) : Nat := 4 * o.succ + o.prio

/-- `inSet` on an encoded answer. -/
@[inline] def inSetCode (W Y X : Array Bool) (c : Nat) : Bool :=
  let s := c >>> 2
  let p := c &&& 3
  if p = 2 then W.getD s false
  else if p = 1 then Y.getD s false
  else X.getD s false

/-- A game prepared for the solver: its moves, in a game with masks
also as the mask of their label and the answers, encoded, with their
masks (`masked`), and for each node the nodes with an answer of priority
0 into it (`preds`), whose `cpre` depends on it in `νX`; `npreds` is
their total number. -/
structure Prep where
  moves : Array (List Move)
  masked : Option (Array (Array (Nat × Array (Nat × Nat))))
  preds : Array (Array Nat)
  npreds : Nat

/-- Prepare a game. -/
def prep (g : Game) : Prep := Id.run do
  let n := g.keys.size
  let mut masked : Array (Array (Nat × Array (Nat × Nat))) := Array.replicate n #[]
  let mut preds : Array (Array Nat) := Array.replicate n #[]
  let mut np := 0
  for i in [0:n] do
    let mut ms : Array (Nat × Array (Nat × Nat)) := #[]
    for (_, lm, os) in g.moves.getD i [] do
      if g.masked then ms := ms.push (lm, (os.map fun o => (code o, o.mask)).toArray)
      for o in os do
        -- nodes are visited in order, so a repeated `i` is the last entry
        if o.prio = 0 && (preds.getD o.succ #[]).back? != some i then
          preds := preds.modify o.succ (·.push i)
          np := np + 1
    masked := masked.set! i ms
  return ⟨g.moves, if g.masked then some masked else none, preds, np⟩

/-- Duplicator can answer every move of node `n` into the sets. -/
def cpre (P : Prep) (W Y X : Array Bool) (n : Nat) : Bool :=
  match P.masked with
  | some M => (M.getD n #[]).all fun (l, os) =>
      l &&& os.foldl (fun acc (c, m) => if inSetCode W Y X c then acc ||| m else acc) 0 == l
  | none => (P.moves.getD n []).all fun (lab, _, os) =>
      let cov := os.foldl (fun (acc : Bdd) o => if inSet W Y X o then acc.or o.label else acc) .ff
      lab.and cov.not = .ff

/-- `νX. CPre(W, Y, X)` below `W`, by a worklist: a node leaves `X` when
`cpre` fails, and its `preds` are checked again.  `Y` is the previous
level of `μY`, which is inside the result (`CPre` is monotone in `Y`), so
its nodes never leave `X` and are not checked.  A node on the stack is
not pushed again.  Every node is pushed once at the start and the `preds`
of a node at most once when it leaves, so the fuel suffices. -/
def nu (P : Prep) (W Y : Array Bool) : Array Bool := Id.run do
  let n := W.size
  let mut X := W
  -- the nodes to check, the smallest on top, and which are on the stack:
  -- a node is pushed again only after it was checked
  let mut st : Array Nat := Array.mkEmpty n
  let mut on : Array Bool := Array.replicate n false
  for k in [0:n] do
    let i := n - 1 - k
    if W.getD i false && !Y.getD i false then
      st := st.push i
      on := on.set! i true
  for _ in [0:st.size + P.npreds + 1] do
    match st.back? with
    | none => break
    | some m =>
        st := st.pop
        on := on.set! m false
        if X.getD m false && !cpre P W Y X m then
          X := X.set! m false
          for p in P.preds.getD m #[] do
            if X.getD p false && !Y.getD p false && !on.getD p false then
              st := st.push p
              on := on.set! p true
  return X

/-- `μY. νX. CPre(W, Y, X)`, recording for each node the level at which
it enters. -/
def mu (g : Game) (P : Prep) (W : Array Bool) :
    Nat → Array Bool → Array Nat → Nat → Array Bool × Array Nat
  | 0, Y, r, _ => (Y, r)
  | fuel + 1, Y, r, lvl =>
      let Y' := nu P W Y
      if Y' == Y then (Y, r)
      else
        let r' := (Array.range g.keys.size).map fun n =>
          if Y'.getD n false && !Y.getD n false then lvl else r.getD n 0
        mu g P W fuel Y' r' (lvl + 1)

/-- The winning region `νZ. μY. ...` and the ranks of its nodes; `none`
as soon as the node `goal` leaves `Z`, as the iterates of `Z` decrease. -/
def outer (g : Game) (P : Prep) (goal : Option Nat) :
    Nat → Array Bool → Option (Array Bool × Array Nat)
  | 0, _ => none
  | fuel + 1, Z =>
      let n := g.keys.size
      let (Y, r) := mu g P Z (n + 1) (Array.replicate n false) (Array.replicate n 0) 0
      if Y == Z then some (Z, r)
      else if goal.any (!Y.getD · false) then none
      else outer g P goal fuel Y

/-- Solve a game; with a `goal`, `none` when that node is lost. -/
def solve (g : Game) (goal : Option Nat := none) : Option (Array Bool × Array Nat) :=
  outer g (prep g) goal (g.keys.size + 1) (Array.replicate g.keys.size true)

/-- An answer allowed by the ranks at a node of rank `rn`. -/
def good (W : Array Bool) (r : Array Nat) (rn : Nat) (o : Opt) : Bool :=
  W.getD o.succ false &&
    (if o.prio = 2 then true
     else if o.prio = 1 then decide (r.getD o.succ 0 + 1 ≤ rn)
     else decide (r.getD o.succ 0 ≤ rn))

/-- The nodes reachable from the stack along allowed answers. -/
def keepLoop (g : Game) (W : Array Bool) (r : Array Nat) :
    Nat → List Nat → Array Bool → Array Bool
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, n :: st, seen =>
      let rn := r.getD n 0
      let succs := (g.moves.getD n []).flatMap fun (_, _, os) =>
        (os.filter (good W r rn)).map (·.succ)
      let a := succs.foldl (fun (acc : List Nat × Array Bool) m =>
        if acc.2.getD m true then acc else (m :: acc.1, acc.2.set! m true)) (st, seen)
      keepLoop g W r fuel a.1 a.2

/-- The certificate of a won game from node 0, sorted by `(p, q, owed)`. -/
def certOf (g : Game) (W : Array Bool) (r : Array Nat) : InclCert :=
  let n := g.keys.size
  let seen := keepLoop g W r (n + 1) [0] ((Array.replicate n false).set! 0 true)
  let es := (List.range n).filterMap fun i =>
    if seen.getD i false then
      let (p, q, o) := g.keys.getD i (0, 0, [])
      some ⟨p, q, o, r.getD i 0⟩
    else none
  es.mergeSort fun a b => !Cert.keyLt b.p b.q b.owed a.p a.q a.owed

end ValRed

/-- A certificate that every word accepted by `A` is accepted by `B`, from
the delayed (`delayed`) or fair simulation game; unverified. -/
def solveIncl (A B : GAut) (delayed : Bool) : Option InclCert :=
  if A.numSets = B.numSets then
    match ValRed.build A B delayed [(A.start, B.start, [])] with
    | none => none
    | some g =>
        match ValRed.solve g (some 0) with
        | some (W, r) => if W.getD 0 false then some (ValRed.certOf g W r) else none
        | none => none
  else none

namespace ValRed

/-- The candidate pairs of `A`: distinct states that simulate each other
in the direct simulation of `A` without its marks.  A pair of states that
win against each other in the delayed or the fair game is among them. -/
def candidates (A : GAut) : List (Nat × Nat) :=
  let n := A.numStates
  let S := Sim.relation
    { A with edges := A.edges.map (·.map fun e => { e with marks := [] }),
             stateMarks := A.stateMarks.map fun _ => [] }
  (List.range n).flatMap fun p =>
    ((List.range n).filter fun q => p != q && Sim.rel S p q && Sim.rel S q p).map fun q => (p, q)

/-- The simulation relation of `A` with itself on the pairs `cands`:
`R[p][q]` when `(p, q, [])` is won, i.e. `q` simulates `p`.  All false
when the game is too large. -/
def relation (A : GAut) (delayed : Bool) (cands : List (Nat × Nat)) : Array (Array Bool) :=
  let n := A.numStates
  let none' := (Array.range n).map fun _ => Array.replicate n false
  let starts := cands.map fun (p, q) => ((p, q, []) : Key)
  match build A A delayed starts with
  | none => none'
  | some g =>
      match solve g with
      | none => none'
      | some (W, _) =>
          (Array.range n).map fun p => (Array.range n).map fun q =>
            match g.find (p, q, []) with
            | some i => W.getD i false
            | none => false

/-- `R[p][q]`. -/
def rel (R : Array (Array Bool)) (p q : Nat) : Bool := (R.getD p #[]).getD q false

/-- The class representative of each state: the least state related to it
both ways. -/
def repOf (n : Nat) (R : Array (Array Bool)) : Array Nat :=
  (Array.range n).map fun q =>
    ((List.range q).find? fun p => rel R p q && rel R q p).getD q

/-- The members of each class. -/
def members (n : Nat) (rep : Array Nat) : Array (List Nat) :=
  (List.range n).foldr (fun q (acc : Array (List Nat)) =>
    let c := rep.getD q q
    if c < n then acc.modify c (q :: ·) else acc) (Array.replicate n [])

/-- The quotient of `A` by the classes `rep`: a class carries the edges of
all its members, redirected to representatives, and the union of their
state marks. -/
def quotSAut (A : GAut) (rep : Array Nat) : SAut Nat :=
  let cls := members A.numStates rep
  { init := rep.getD A.start A.start
    succ := fun c => (cls.getD c []).flatMap fun q =>
      (A.out q).map fun e => (rep.getD e.dst e.dst, e.label, e.marks)
    smarks := fun c => (List.range A.numSets).filter fun j =>
      (cls.getD c []).any fun q => (A.marksOf q).contains j
    numSets := A.numSets }

/-- The explicit quotient. -/
def quot (A : GAut) (rep : Array Nat) : Option GAut :=
  match explore (quotSAut A rep) (2 * A.numStates + 2) A.stateBased with
  | .ok (_, B) => some (mergeParallel B)
  | .error _ => none

/-- Every state is its own representative. -/
def isId (rep : Array Nat) : Bool := (List.range rep.size).all fun q => rep.getD q q = q

/-- The quotient, or `A` itself when nothing is merged or exploration fails. -/
def quotD (A : GAut) (rep : Array Nat) : GAut :=
  if isId rep then A else (quot A rep).getD A

/-- Representatives for mutual delayed simulation among the pairs `cands`. -/
def delayedRep (A : GAut) (cands : List (Nat × Nat)) : Array Nat :=
  repOf A.numStates (relation A true cands)

/-- The most merges A2 attempts. -/
def mergeTries : Nat := 40

/-- Greedy A2: walk the mutually fair-similar pairs among `cands`, merging
the classes of a pair when the merged automaton has a fair simulation
into `A`. -/
def fairRep (A : GAut) (cands : List (Nat × Nat)) : Array Nat :=
  let n := A.numStates
  let R := relation A false cands
  let pairs := (List.range n).flatMap fun q =>
    ((List.range q).filter fun p => rel R p q && rel R q p).map fun p => (p, q)
  let step := fun (acc : Array Nat × Nat) (pq : Nat × Nat) =>
    let (rep, tries) := acc
    let a := rep.getD pq.1 pq.1
    let b := rep.getD pq.2 pq.2
    if a = b || tries = 0 then acc
    else
      let lo := min a b
      let hi := max a b
      let rep' := rep.map fun c => if c = hi then lo else c
      match quot A rep' with
      | some C =>
          if C.numStates < A.numStates && (solveIncl C A false).isSome then (rep', tries - 1)
          else (rep, tries - 1)
      | none => (rep, tries - 1)
  (pairs.foldl step (Array.range n, mergeTries)).1

/-- `B` is smaller than `A`, and certificates from the solver show that
they accept the same words. -/
def accept (A B : GAut) : Bool :=
  decide (B.numStates < A.numStates) &&
    match solveIncl A B false, solveIncl B A false with
    | some C1, some C2 => checkEquiv A B C1 C2
    | _, _ => false

/-- The smallest of the quotient of `B1` by `r2`, `B1` itself and `A`
that certificates show to be equivalent to `A`. -/
def pick (A B1 : GAut) (r2 : Array Nat) : GAut :=
  let B := quotD B1 r2
  if accept A B then B else if !isId r2 && accept A B1 then B1 else A

end ValRed

/-- The largest automaton the validated reduction is attempted on. -/
def valRedLimit : Nat := 150

/-- Merge states by delayed simulation, then by fair simulation, keeping
the result only when certificates of equivalence check.  Nothing is done
for an automaton without candidate pairs. -/
def valRed (A : GAut) : GAut :=
  if A.numStates ≤ valRedLimit then
    let c := ValRed.candidates A
    if c.isEmpty then A
    else
      let r1 := ValRed.delayedRep A c
      let B1 := ValRed.quotD A r1
      -- an identity `r1` gives `B1 = A`, with the same candidates
      ValRed.pick A B1 (ValRed.fairRep B1 (if ValRed.isId r1 then c else ValRed.candidates B1))
  else A

end Ltl2tgba
