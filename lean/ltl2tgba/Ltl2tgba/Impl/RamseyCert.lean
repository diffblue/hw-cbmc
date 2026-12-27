/-
Module: Implementation — language inclusion by Ramsey-based certificates

A checker for `L(A) ⊆ L(B)` that, unlike the simulation certificates of
`Impl/Cert.lean`, `Impl/DelayCert.lean` and `Impl/RevSim.lean`, is
complete: it accepts whenever the inclusion holds and the certificate is
the one computed here (Fogarty and Vardi's Ramsey-based inclusion test,
with the "arcs" of Abdulla et al. for the automaton `A`).

The alphabet is split into letter classes: labels that every label of `A`
either contains or misses, and that together cover every letter.  The
graph of a finite word in `B` is the set of triples `(q, q', F)` such
that `B` has a path from `q` to `q'` on the word that visits exactly the
acceptance sets `F`, where an edge is taken on a class when its label
contains the class.  An arc `(p, p', F, g)` records a path of `A` from
`p` to `p'` on a non-empty word that visits exactly the sets `F` of `A`,
together with (the number of) the graph `g` of that word in `B`.

A certificate lists the letter classes, a table of graphs numbered from
the graph of the empty word (number 0) with, for every graph and class,
the number of the graph one letter longer, and a set of arcs (that refer
to graphs by number) that contains the arcs of every one-letter path of
`A` and is closed under appending an edge of `A`.  It is valid when, for every arc
`(A.start, p, _, s)` and every arc `(p, p, all sets, e)` whose graph is
idempotent (`e·e` has the triples of `e`), `B` has a path from its start
state on `s·e` to some `q` with `(q, q, all sets) ∈ e`.  An accepting run
of `A` is cut, by Ramsey's theorem, into a prefix and infinitely many
pieces with the same arc, which is then such a pair; the path of `B` on
the prefix and the loops on the pieces form an accepting run of `B`
(`Proof/RamseyCert.lean`).

The checker is parametrised by the normalisation `nf` of graphs (any
function that keeps the triples; it only makes equal graphs equal lists)
and by the membership test `mem` of the arc set (anything that answers
`true` only for arcs of the certificate), so that compiled code can sort
and hash while the kernel can evaluate the list versions
(`checkKernel`).  Nothing here is trusted: certificates come from
`generate` and the proof relies only on `check` returning `true`.
-/

import Ltl2tgba.Impl.Cert
import Std.Data.HashSet

namespace Ltl2tgba
namespace Ramsey

/-- A triple `(q, q', F)` of a graph: a path from `q` to `q'` visiting
exactly the sets `F` (sorted, without duplicates). -/
abbrev Triple := Nat × Nat × List Nat

/-- The graph of a word: a list of triples. -/
abbrev Graph := List Triple

/-- The sets below `n` that occur in `l`, in increasing order. -/
def norm (n : Nat) (l : List Nat) : List Nat := (List.range n).filter fun j => l.contains j

/-- Lexicographic order on triples (speed only). -/
def tripleLt (x y : Triple) : Bool :=
  decide (x.1 < y.1) || (decide (x.1 = y.1) &&
    (decide (x.2.1 < y.2.1) || (decide (x.2.1 = y.2.1) && Cert.listLt x.2.2 y.2.2)))

/-- Insertion into a sorted list without duplicates. -/
def ins (x : Triple) : Graph → Graph
  | [] => [x]
  | y :: ys => if x = y then y :: ys else if tripleLt x y then x :: y :: ys else y :: ins x ys

/-- Insertion sort without duplicates; the normalisation the kernel uses. -/
def insAll (l : List Triple) : Graph := l.foldr ins []

/-- Drop adjacent duplicates. -/
def dedupAdj : Graph → Graph
  | x :: y :: l => if x = y then dedupAdj (y :: l) else x :: dedupAdj (y :: l)
  | l => l

/-- Merge sort without duplicates; the normalisation compiled code uses. -/
def sortG (l : List Triple) : Graph := dedupAdj (l.mergeSort fun x y => !tripleLt y x)

/-- An edge with label `lab` is taken on letter class `c`: `c` implies
`lab`. -/
def enabled (c lab : Bdd) : Bool := Cert.implies [] lab c

/-- Negation by structural recursion (for the kernel). -/
def neg : Bdd → Bdd
  | .tt => .ff
  | .ff => .tt
  | .node v lo hi => .node v (neg lo) (neg hi)

/-- Class `c` misses label `lab`. -/
def misses (c lab : Bdd) : Bool := Cert.implies [] (neg lab) c

/-- The graph of the empty word. -/
def idG (B : GAut) : Graph := (List.range B.numStates).map fun q => (q, q, [])

/-- The edges of state `q` of `B` taken on class `c`. -/
def outOn (B : GAut) (c : Bdd) (q : Nat) : List IEdge :=
  (Cert.outL B q).filter fun e => enabled c e.label

/-- The graph after one more letter whose edges in `B` are `eo` (for a
class `c`, `outOn B c`). -/
def stepG (B : GAut) (nf : List Triple → Graph) (eo : Nat → List IEdge) (g : Graph) : Graph :=
  nf (g.flatMap fun t => (eo t.2.1).map fun e =>
    (t.1, e.dst, norm B.numSets (t.2.2 ++ e.marks ++ Cert.marksL B t.2.1)))

/-- The graph of the concatenation of two words. -/
def compose (n : Nat) (nf : List Triple → Graph) (g h : Graph) : Graph :=
  nf (g.flatMap fun t => (h.filter fun u => u.1 == t.2.1).map fun u =>
    (t.1, u.2.1, norm n (t.2.2 ++ u.2.2)))

/-- An arc: a path of `A` from `p` to `p'` visiting exactly the sets `F`,
on a word whose graph in `B` has number `g`. -/
structure Arc where
  p : Nat
  p' : Nat
  F : List Nat
  g : Nat
  deriving Repr, Inhabited, DecidableEq, Hashable

end Ramsey

/-- A certificate: letter classes, numbered graphs with their successor
numbers per class, and a set of arcs. -/
structure RamseyCert where
  letters : List Bdd
  graphs : Array Ramsey.Graph
  next : Array (Array Nat)
  arcs : List Ramsey.Arc
  deriving Repr, Inhabited

namespace Ramsey

/-- Graph number `i`. -/
def gr (C : RamseyCert) (i : Nat) : Graph := C.graphs.getD i []

/-- The number of graph `i` one letter of class number `c` longer. -/
def nx (C : RamseyCert) (i c : Nat) : Nat := (C.next.getD i #[]).getD c 0

/-- Per class, the edges of every state of `A` and of `B` taken on it. -/
abbrev Tables := List (Array (List IEdge) × Array (List IEdge))

/-- The tables of a list of classes. -/
def tables (A B : GAut) (cls : List Bdd) : Tables :=
  cls.map fun c => ((List.range A.numStates).toArray.map (outOn A c),
    (List.range B.numStates).toArray.map (outOn B c))

/-- The arc after one more edge `e` of `A`, read on class number `c`. -/
def arcStep (A : GAut) (C : RamseyCert) (x : Arc) (e : IEdge) (c : Nat) : Arc :=
  ⟨x.p, e.dst, norm A.numSets (x.F ++ e.marks ++ Cert.marksL A x.p'), nx C x.g c⟩

/-- The arcs one edge longer than `x`. -/
def succs (A : GAut) (C : RamseyCert) (T : Tables) (x : Arc) : List Arc :=
  T.zipIdx.flatMap fun (t, c) => (t.1.getD x.p' []).map fun e => arcStep A C x e c

/-- The empty path at `p`. -/
def startArc (p : Nat) : Arc := ⟨p, p, [], 0⟩

/-- Every letter is in some class. -/
def coverOk (cls : List Bdd) : Bool := Cert.valid [] (cls.foldr Cert.bor .ff)

/-- Every class is contained in or disjoint from every label of `A`. -/
def uniformOk (A : GAut) (cls : List Bdd) : Bool :=
  cls.all fun c => (List.range A.numStates).all fun q =>
    (Cert.outL A q).all fun e => enabled c e.label || misses c e.label

/-- Graph 0 is the graph of the empty word, and every successor number
that names a graph is right (numbers beyond the table stand for
successors that were not needed). -/
def graphsOk (B : GAut) (nf : List Triple → Graph) (C : RamseyCert) (T : Tables) : Bool :=
  decide (0 < C.graphs.size) && gr C 0 == idG B &&
    (List.range C.graphs.size).all fun i => T.zipIdx.all fun (t, c) =>
      !decide (nx C i c < C.graphs.size) || stepG B nf (t.2.getD · []) (gr C i) == gr C (nx C i c)

/-- An arc that is in the set and names a graph of the table. -/
def inSet (mem : Arc → Bool) (C : RamseyCert) (y : Arc) : Bool :=
  mem y && decide (y.g < C.graphs.size)

/-- The arc set contains the one-edge arcs and is closed under `succs`. -/
def closedOk (A : GAut) (mem : Arc → Bool) (C : RamseyCert) (T : Tables) : Bool :=
  (List.range A.numStates).all (fun p => (succs A C T (startArc p)).all (inSet mem C)) &&
    C.arcs.all fun x => (succs A C T x).all (inSet mem C)

/-- `e·e` has the triples of `e`. -/
def idem (n : Nat) (nf : List Triple → Graph) (e : Graph) : Bool :=
  let ee := compose n nf e e
  ee.all (e.contains ·) && e.all (ee.contains ·)

/-- The triples `(q, q', _)` of `e` such that `(q', q', all sets)` is in
`e`. -/
def toLoops (B : GAut) (e : Graph) : Graph :=
  e.filter fun u => e.contains (u.2.1, u.2.1, List.range B.numSets)

/-- `B` reaches, on `s·e`, a state with a loop on `e` visiting every set;
`le` is `toLoops B e`. -/
def lassoB (B : GAut) (s le : Graph) : Bool :=
  s.any fun t => t.1 == B.start && le.any fun u => u.1 == t.2.1

/-- The loop arcs: `(p, p, all sets of A, e)` with `e` idempotent
(`fl` flags the idempotent graphs). -/
def loops (A : GAut) (C : RamseyCert) (fl : Array Bool) : List Arc :=
  C.arcs.filter fun x => x.p == x.p' && x.F == List.range A.numSets && fl.getD x.g false

/-- Every prefix arc and loop arc that meet form an accepting lasso of
`B`. -/
def lassoOk (A B : GAut) (nf : List Triple → Graph) (C : RamseyCert) : Bool :=
  let fl := (List.range C.graphs.size).toArray.map fun i => idem B.numSets nf (gr C i)
  let pre := C.arcs.filter fun x => x.p == A.start
  (loops A C fl).all fun l =>
    let le := toLoops B (gr C l.g)
    pre.all fun s => s.p' != l.p || lassoB B (gr C s.g) le

/-- The certificate `C` shows `L(A) ⊆ L(B)`; `mem` must answer `true`
only for arcs of `C` (`Proof/RamseyCert.lean`). -/
def check (A B : GAut) (nf : List Triple → Graph) (mem : Arc → Bool) (C : RamseyCert) : Bool :=
  let T := tables A B C.letters
  coverOk C.letters && uniformOk A C.letters && graphsOk B nf C T && closedOk A mem C T &&
    lassoOk A B nf C

/-- The checker with list operations only, for the kernel. -/
def checkKernel (A B : GAut) (C : RamseyCert) : Bool :=
  check A B insAll (C.arcs.contains ·) C

/-! ## Generating certificates (unverified) -/

/-- The atoms of a list of labels: the non-empty conjunctions that take
every label positively or negatively, or `none` beyond `max` atoms. -/
def atoms (max : Nat) (labels : List Bdd) : Option (List Bdd) :=
  labels.foldl (fun acc l => acc.bind fun cls =>
    let cls' := cls.flatMap fun c => [Bdd.and c l, Bdd.andNot c l].filter (· != .ff)
    if cls'.length ≤ max then some cls' else none) (some [.tt])

/-- The distinct labels of an automaton. -/
def labelsOf (A : GAut) : List Bdd :=
  (A.edges.foldl (fun (s : Std.HashSet Bdd) es => es.foldl (fun s e => s.insert e.label) s) {}).toList

/-- The state of the generator: the graphs, their numbers, the successor
numbers computed so far, the arcs found and the arcs still to expand. -/
structure GenState where
  gs : Array Graph
  idx : Std.HashMap Graph Nat
  memo : Std.HashMap (Nat × Nat) Nat
  seen : Std.HashSet Arc
  work : List Arc
  /-- Triples computed so far. -/
  cost : Nat

/-- The number of the graph after `g` on class number `c` (tables `tb`),
added when new. -/
def succGraph (B : GAut) (tb : Array (List IEdge)) (g c : Nat) (st : GenState) : Nat × GenState :=
  match st.memo[(g, c)]? with
  | some j => (j, st)
  | none =>
      let g0 := st.gs.getD g []
      let h := stepG B sortG (tb.getD · []) g0
      let cost := st.cost + g0.length + h.length
      match st.idx[h]? with
      | some j => (j, { st with memo := st.memo.insert (g, c) j, cost })
      | none =>
          let j := st.gs.size
          (j, { st with gs := st.gs.push h, idx := st.idx.insert h j,
                        memo := st.memo.insert (g, c) j, cost })

/-- Add the arcs one edge longer than `x`. -/
def expand (A B : GAut) (T : Tables) (x : Arc) (st : GenState) : GenState :=
  T.zipIdx.foldl (fun st (t, c) =>
    match t.1.getD x.p' [] with
    | [] => st
    | es =>
        let (j, st) := succGraph B t.2 x.g c st
        es.foldl (fun st e =>
          let y : Arc := ⟨x.p, e.dst, norm A.numSets (x.F ++ e.marks ++ Cert.marksL A x.p'), j⟩
          if st.seen.contains y then st else { st with seen := st.seen.insert y, work := y :: st.work })
          st) st

/-- The most triples the generator computes per allowed arc. -/
def costPerArc : Nat := 40

/-- Expand the work list until it is empty, with at most `limit` arcs,
`limit` graphs and `costPerArc * limit` triples; the expanded arcs are
collected in `acc`. -/
def closure (A B : GAut) (T : Tables) (limit : Nat) :
    Nat → GenState → Array Arc → Option (GenState × Array Arc)
  | 0, _, _ => none
  | fuel + 1, st, acc =>
      match st.work with
      | [] => some (st, acc)
      | x :: rest =>
          if acc.size ≥ limit || st.gs.size > limit || st.cost > costPerArc * limit then none
          else closure A B T limit fuel (expand A B T x { st with work := rest }) (acc.push x)

/-- The certificate for `L(A) ⊆ L(B)` with sorted graphs, and its arc
set, or `none` beyond `maxLetters` classes, `limit` graphs or `limit`
arcs. -/
def generate (A B : GAut) (maxLetters limit : Nat) : Option (RamseyCert × Std.HashSet Arc) := do
  let cls ← atoms maxLetters (labelsOf A ++ labelsOf B)
  let T := tables A B cls
  let st0 : GenState := ⟨#[idG B], ({} : Std.HashMap Graph Nat).insert (idG B) 0, {}, {}, [], 0⟩
  let st1 := (List.range A.numStates).foldl (fun st p => expand A B T (startArc p) st) st0
  let (st, arcs) ← closure A B T limit (limit + 1) st1 #[]
  let n := st.gs.size
  let next := (List.range n).toArray.map fun i =>
    (List.range cls.length).toArray.map fun c => st.memo[(i, c)]?.getD n
  return (⟨cls, st.gs, next, arcs.toList⟩, st.seen)

/-- The unverified test used by searches: whether a certificate within the
limits passes the lasso test (its closure holds by construction), and its
number of arcs (`limit` when the limits are exceeded). -/
def quick (A B : GAut) (maxLetters limit : Nat) : Bool × Nat :=
  match generate A B maxLetters limit with
  | some (C, _) => (lassoOk A B sortG C, C.arcs.length)
  | none => (false, limit)

end Ramsey

/-- `L(A) ⊆ L(B)`, shown by a Ramsey certificate computed within the
limits and then checked: its number of arcs, or `none` when the limits
are exceeded or the check fails. -/
def inclRamseyN (A B : GAut) (maxLetters limit : Nat) : Option Nat :=
  match Ramsey.generate A B maxLetters limit with
  | some (C, _) =>
      let H : Std.HashSet Ramsey.Arc := Std.HashSet.ofList C.arcs
      if Ramsey.check A B Ramsey.sortG (H.contains ·) C then some C.arcs.length else none
  | none => none

/-- `L(A) ⊆ L(B)`, shown by a checked Ramsey certificate within the
limits. -/
def inclRamsey (A B : GAut) (maxLetters limit : Nat) : Bool :=
  (inclRamseyN A B maxLetters limit).isSome

end Ltl2tgba
