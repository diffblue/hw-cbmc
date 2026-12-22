/-
Module: Implementation — determinization to parity automata (`-P -D`)

A port of the core of Spot's `tgba_determinize`
(`spot/twaalgos/determinize.cc`): Safra trees in Piterman's compact form,
for a Büchi automaton with transition-based acceptance (one set), with
Spot's use of strongly connected components (braces are only opened in
accepting components and are dropped when a run leaves its component).
A state is a list of (state of the automaton, innermost brace) pairs,
sorted by state, and the parent of every brace (`-1` for none).  The
successor for a class of letters that enable the same edges follows
those edges, opens a brace on every accepting edge, keeps for each
destination the oldest nesting pattern, removes empty braces (red, colour
`2b`) and the braces inside braces without states of their own (green,
colour `2b + 1`), and renumbers the braces; the edge gets the least
colour emitted.  The result has acceptance `parity min odd` on an even
number of colours, is deterministic, and complete: the letters that
enable no edge lead to a rejecting sink (the empty tree).

Spot's simulation-based and stutter-invariance optimisations are not
ported.  Nothing here is proved: the pipeline only uses the result after
`Parity.valid` (`Impl/Parity.lean`) checked it.
-/

import Ltl2tgba.Impl.Wdba
import Ltl2tgba.Impl.Acc
import Ltl2tgba.Impl.Empty
import Ltl2tgba.Impl.Generic

namespace Ltl2tgba
namespace Safra

/-- A Safra tree: (state, innermost brace) pairs sorted by state, and the
parent of each brace. -/
abbrev Tree := List (Nat × Int) × List Int

/-- The successor under construction: the braces, and the nodes sorted by
state. -/
structure Build where
  braces : Array Int
  nodes : List (Nat × Int)

/-- The brace of `q` in a sorted node list. -/
def lookup (q : Nat) : List (Nat × Int) → Option Int
  | [] => none
  | (p, b) :: ns => if p == q then some b else if q < p then none else lookup q ns

/-- Set the brace of `q` in a sorted node list. -/
def setNode (q : Nat) (b : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => [(q, b)]
  | (p, c) :: ns =>
      if p == q then (q, b) :: ns else if q < p then (q, b) :: (p, c) :: ns
      else (p, c) :: setNode q b ns

/-- The parent of brace `b`. -/
def parent (br : Array Int) (b : Int) : Int := if b < 0 then -1 else br.getD b.toNat (-1)

/-- The nesting patterns of `a` and `b` up to their common ancestor
(innermost first). -/
def patterns (br : Array Int) : Nat → Int → Int → List Int → List Int → List Int × List Int
  | 0, _, _, pa, pb => (pa, pb)
  | fuel + 1, a, b, pa, pb =>
      if a == b then (pa, pb)
      else if a > b then patterns br fuel (parent br a) b (a :: pa) pb
      else patterns br fuel a (parent br b) pa (b :: pb)

/-- Spot's `compare_braces`: whether the pattern of `a` is smaller than
that of `b` (`nesting_cmp`, which compares the outermost braces below the
common ancestor, then prefers the longer pattern). -/
def smallerPattern (br : Array Int) (a b : Int) : Bool :=
  let (pa, pb) := patterns br (2 * br.size + 2) a b [] []
  -- `patterns` builds the lists outermost first
  match pa.head?, pb.head? with
  | some x, some y => if x != y then x < y else pa.length > pb.length
  | _, _ => pa.length > pb.length

/-- Follow an edge to `dst` from a node with brace `b`; `acc` when the
edge is accepting (step A1, A2). -/
def updateSucc (s : Build) (b : Int) (dst : Nat) (acc : Bool) : Build :=
  let (br, newb) := if acc then
      let n : Int := s.braces.size
      (s.braces.push b, n)
    else (s.braces, b)
  match lookup dst s.nodes with
  | none => ⟨br, setNode dst newb s.nodes⟩
  | some old =>
      if smallerPattern br newb old then ⟨br, setNode dst newb s.nodes⟩
      else ⟨if acc then br.pop else br, s.nodes⟩

/-- Enter the component of `dst` from another one: with a new brace when
that component is accepting. -/
def updateTop (s : Build) (dst : Nat) (acc : Bool) : Build :=
  if acc then
    let newb : Int := s.braces.size
    match lookup dst s.nodes with
    | none => ⟨s.braces.push (-1), setNode dst newb s.nodes⟩
    | some old => if old == -1 then ⟨s.braces.push (-1), setNode dst newb s.nodes⟩ else s
  else
    match lookup dst s.nodes with
    | none => ⟨s.braces, setNode dst (-1) s.nodes⟩
    | some _ => s

/-- Clear a flag. -/
def clear (a : Array Nat) (i : Nat) (f : Nat) : Array Nat := a.modify i fun x => x &&& (3 - f)

/-- Spot's `finalize_construction`: remove empty braces and the braces
inside green ones, renumber, and return the tree and the colour emitted
(`none` for none); `top` is the number of braces of the source tree. -/
def finalize (s : Build) (top : Nat) : Tree × Option Nat := Id.run do
  let n := s.braces.size
  -- bit 0: empty, bit 1: green
  let mut eg : Array Nat := Array.replicate n 3
  for (_, b0) in s.nodes do
    if b0 ≥ 0 then
      eg := clear eg b0.toNat 2
      let mut b := b0
      let mut fuel := n + 1
      while fuel > 0 && b ≥ 0 && (eg.getD b.toNat 0 &&& 1) != 0 do
        eg := clear eg b.toNat 1
        b := s.braces.getD b.toNat (-1)
        fuel := fuel - 1
  let mut hga : Array Nat := Array.replicate n 0
  let mut decrBy : Array Nat := Array.replicate n 0
  let mut decr := 0
  let mut color : Option Nat := none
  let best := fun (c : Option Nat) (x : Nat) => some ((c.elim x (min x)))
  for b in [0:n] do
    hga := hga.set! b b
    let anc := s.braces.getD b (-1)
    if anc ≥ 0 && (hga.getD anc.toNat 0 != anc.toNat || (eg.getD anc.toNat 0 &&& 2) != 0) then
      hga := hga.set! b (hga.getD anc.toNat 0)
      eg := eg.modify b (· ||| 1)
    if (eg.getD b 0 &&& 1) != 0 then
      decr := decr + 1
      if b < top then color := best color (2 * b)
    else if (eg.getD b 0 &&& 2) != 0 then
      color := best color (2 * b + 1)
    decrBy := decrBy.set! b decr
  let mut br : Array Int := Array.replicate (n - decr) (-1)
  let mut nodes : List (Nat × Int) := []
  for (q, b) in s.nodes do
    if b ≥ 0 then
      let i := hga.getD b.toNat 0
      let pi := s.braces.getD i (-1)
      let j : Int := if pi ≥ 0 then pi - (decrBy.getD pi.toNat 0 : Int) else -1
      let nb := i - decrBy.getD i 0
      br := br.set! nb j
      nodes := (q, (nb : Int)) :: nodes
    else nodes := (q, b) :: nodes
  return ((nodes.reverse, br.toList), color)

/-- The automaton to determinize, with its components: the component of
each state, and whether each component is accepting. -/
structure Input where
  aut : GAut
  comp : Array Nat
  accComp : Array Bool

/-- An edge of the input is accepting. -/
def accEdge (A : GAut) (q : Nat) (e : IEdge) : Bool :=
  A.numSets == 0 || e.marks.contains 0 || (A.marksOf q).contains 0

/-- The successor of tree `t` along the edges `es` (source, its brace,
edge) of the input. -/
def succ (I : Input) (t : Tree) (es : List (Nat × Int × IEdge)) : Tree × Option Nat :=
  let s0 : Build := ⟨t.2.toArray, []⟩
  let s := es.foldl (fun s (q, b, e) =>
    let cq := I.comp.getD q 0
    let cd := I.comp.getD e.dst 0
    if cq != cd then updateTop s e.dst (I.accComp.getD cd false)
    else updateSucc s b e.dst (accEdge I.aut q e)) s0
  finalize s t.2.length

/-- The edges of the input leaving the nodes of `t`. -/
def edgesOf (I : Input) (t : Tree) : Array (Nat × Int × IEdge) :=
  (t.1.flatMap fun (q, b) => (I.aut.out q).map fun e => (q, b, e)).toArray

/-- Breadth-first construction; `none` after `fuel` states or when the
budget of the letter splitting runs out.  Edges carry the colour. -/
def explore (I : Input) : Nat → Nat → Array Tree → Std.HashMap Tree Nat →
    Array (List IEdge) → Option (Array Tree × Array (List IEdge))
  | 0, _, _, _, _ => none
  | fuel + 1, budget, sts, idx, out =>
      if h : out.size < sts.size then
        let t := sts[out.size]
        let es := edgesOf I t
        match Wdba.split ((List.range es.size).map fun i => ((es.getD i default).2.2.label, i))
            budget with
        | none => none
        | some (parts, budget) =>
        let succs := parts.map fun (l, ix) => (l, succ I t (ix.map fun i => es.getD i default))
        -- the letters that enable no edge lead to the empty tree
        let rest := (succs.foldl (fun (b : Bdd) x => b.or x.1) .ff).not
        let succs := if rest == .ff then succs else succs ++ [(rest, (([], []), none))]
        let (sts, idx, es') := succs.foldl (fun (acc : Array Tree × Std.HashMap Tree Nat ×
            List IEdge) (l, d, c) =>
          let (sts, idx, es') := acc
          let ms := c.toList
          match idx[d]? with
          | some n => (sts, idx, ⟨n, l, ms⟩ :: es')
          | none =>
              let n := sts.size
              (sts.push d, idx.insert d n, ⟨n, l, ms⟩ :: es')) (sts, idx, [])
        explore I fuel budget sts idx (out.push es'.reverse)
      else some (sts, out)

/-- The deterministic parity automaton (`parity min odd` over its sets)
of the Büchi automaton `A` (transition-based, one set), with at most
`limit` states and `budget` units of letter splitting. -/
def determinize (A : GAut) (limit budget : Nat) : Option EAut := do
  let C := Acc.components A
  let im := Empty.internalMarks A C
  let accComp := im.map fun (hasInt, ms) => hasInt && (A.numSets == 0 || ms.contains 0)
  let I : Input := ⟨A, C, accComp⟩
  let t0 : Tree :=
    if accComp.getD (Acc.cls C A.start) false then ([(A.start, 0)], [-1]) else ([(A.start, -1)], [])
  let (_, out) ← explore I (limit + 1) budget #[t0] (({} : Std.HashMap Tree Nat).insert t0 0) #[]
  let k := out.foldl (fun k es => es.foldl (fun k e => e.marks.foldl (fun k c => max k (c + 1)) k) k) 0
  let k := k + k % 2
  return ⟨⟨0, out, Array.replicate out.size [], k, false⟩, AccCond.parity false true k⟩

/-- State-based acceptance for an automaton with transition-based
acceptance: a state is a state of `E` with the marks of the edge that
entered it (none for the start), which it carries.  Deterministic and
complete automata stay so.  Not proved (used only before `Parity.valid`). -/
def toStateBased (E : EAut) (limit : Nat) : Option EAut := do
  let A := E.aut
  -- breadth-first over (state, marks)
  let rec go : Nat → Array (Nat × List Nat) → Std.HashMap (Nat × List Nat) Nat →
      Array (List IEdge) → Option (Array (Nat × List Nat) × Array (List IEdge))
    | 0, _, _, _ => none
    | fuel + 1, sts, idx, out =>
        if h : out.size < sts.size then
          let (q, _) := sts[out.size]
          let (sts, idx, es) := (A.out q).foldl (fun (acc : Array (Nat × List Nat) ×
              Std.HashMap (Nat × List Nat) Nat × List IEdge) e =>
            let (sts, idx, es) := acc
            let d := (e.dst, e.marks)
            match idx[d]? with
            | some n => (sts, idx, ⟨n, e.label, []⟩ :: es)
            | none =>
                let n := sts.size
                (sts.push d, idx.insert d n, ⟨n, e.label, []⟩ :: es))
            (sts, idx, [])
          go fuel sts idx (out.push es.reverse)
        else some (sts, out)
  let s0 := (A.start, ([] : List Nat))
  let (sts, out) ← go (limit + 1) #[s0] (({} : Std.HashMap (Nat × List Nat) Nat).insert s0 0) #[]
  return ⟨⟨0, out, sts.map (·.2), A.numSets, true⟩, E.acc⟩

/-! ## Minimization of a deterministic automaton (colours kept) -/

/-- The signature of state `q`: its class and marks, and for each pair of
destination class and marks the disjunction of the labels. -/
def signature (A : GAut) (cls : Array Nat) (q : Nat) : Nat × List Nat × List ((Nat × List Nat) × Bdd) :=
  let m := (A.out q).foldl (fun (m : List ((Nat × List Nat) × Bdd)) e =>
    let key := (cls.getD e.dst 0, e.marks)
    match m.find? (·.1 == key) with
    | some (_, b) => m.map fun x => if x.1 == key then (key, b.or e.label) else x
    | none => (key, e.label) :: m) []
  (cls.getD q 0, A.marksOf q,
    (m.toArray.qsort (fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 < b.1.2))).toList)

/-- One refinement round: number the signatures. -/
def refineOnce (A : GAut) (cls : Array Nat) : Array Nat × Nat :=
  let r := (List.range A.numStates).foldl (fun (r : Array Nat ×
      Std.HashMap (Nat × List Nat × List ((Nat × List Nat) × Bdd)) Nat) q =>
    let s := signature A cls q
    match r.2[s]? with
    | some c => (r.1.push c, r.2)
    | none => (r.1.push r.2.size, r.2.insert s r.2.size)) (#[], {})
  (r.1, r.2.size)

/-- Refine until the number of classes is stable. -/
def refine (A : GAut) : Nat → Array Nat → Nat → Array Nat × Nat
  | 0, cls, n => (cls, n)
  | fuel + 1, cls, n =>
      let (cls', n') := refineOnce A cls
      if n' = n then (cls', n') else refine A fuel cls' n'

/-- The quotient of a deterministic automaton by the coarsest partition
that respects marks and successors (Moore's algorithm).  Not proved. -/
def minimize (E : EAut) : EAut :=
  let A := E.aut
  let (cls, n) := refine A (A.numStates + 1) (Array.replicate A.numStates 0) 1
  let reps := (List.range A.numStates).foldl (fun (r : Array (Option Nat)) q =>
    let c := cls.getD q 0
    if (r.getD c none).isNone then r.set! c (some q) else r) (Array.replicate n none)
  let edges := reps.map fun
    | none => []
    | some q => (signature A cls q).2.2.map fun ((d, ms), l) => (⟨d, l, ms⟩ : IEdge)
  let marks := reps.map fun
    | none => []
    | some q => A.marksOf q
  ⟨{ A with start := cls.getD A.start 0, edges, stateMarks := marks }, E.acc⟩

end Safra
end Ltl2tgba
