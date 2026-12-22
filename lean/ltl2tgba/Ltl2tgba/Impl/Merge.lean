/-
Module: Implementation — greedy state merging checked against the negation

Merging two states of an automaton (edges into either go to the merged
state, which has the edges and marks of both) never removes a word: a run
of the automaton is a run of the quotient.  So a quotient whose product
with an automaton of the negated formula is empty accepts exactly the
models of the formula.

`partition` tries pairs of classes, the most similar states first (shared
destinations, equal letters, equal marks), and keeps a merge when the
product of the quotient with the automaton `An` of the negation has no
accepting cycle.  A quotient by a coarser partition accepts more words,
so a rejected merge stays rejected after later merges, and one pass over
the pairs of states reaches a partition in which no two classes can be
merged (unless the attempts or the work run out).  The test during the
search is Couvreur's on-the-fly algorithm on the product, which stops at
the first accepting cycle, with the label conjunctions of pairs of states
cached across attempts; it is not verified.  The pipeline builds the
quotient of the final partition (`quotient`, after `memOk` checks that
every state is listed in its class) and keeps it only when the verified
`Empty.isEmpty` shows its product with `An` empty (`Proof/Merge.lean`,
`mergeWith_spec` in `Proof/Pipeline.lean`).
-/

import Std.Data.HashSet
import Ltl2tgba.Impl.Wdba
import Ltl2tgba.Impl.Sim

namespace Ltl2tgba
namespace Merge

/-- The class (representative) of a state. -/
def cls (σ : Array Nat) (q : Nat) : Nat := σ.getD q q

/-- The quotient of `A` by the classes `σ`, where `mem c` lists the states
of class `c`: a class has the edges of its states, redirected to classes,
and the marks of its states. -/
def quotSAut (A : GAut) (σ : Array Nat) (mem : Array (List Nat)) : SAut Nat where
  init := cls σ A.start
  succ c := (mem.getD c []).flatMap fun t => (A.out t).map fun e => (cls σ e.dst, e.label, e.marks)
  smarks c := ((mem.getD c []).flatMap A.marksOf).eraseDups
  numSets := A.numSets

/-- Every state is listed in its class. -/
def memOk (A : GAut) (σ : Array Nat) (mem : Array (List Nat)) : Bool :=
  (List.range A.numStates).all fun t => (mem.getD (cls σ t) []).contains t

/-- The reachable part of the quotient, with parallel edges merged. -/
def quotient (A : GAut) (σ : Array Nat) (mem : Array (List Nat)) : Except String GAut := do
  let (_, B) ← explore (quotSAut A σ mem) (A.numStates + 1) A.stateBased
  return mergeParallel B

/-- Merge class `b` into class `a`. -/
def mergeInto (σ : Array Nat) (mem : Array (List Nat)) (a b : Nat) :
    Array Nat × Array (List Nat) :=
  let mb := mem.getD b []
  (mb.foldl (fun σ t => σ.set! t a) σ, (mem.modify a (· ++ mb)).set! b [])

/-! ## A fast emptiness test (unverified, only used to reject merges) -/

/-- The marks as a bit mask, shifted by `off`. -/
def bits (ms : List Nat) (off : Nat) : Nat := ms.foldl (fun b m => b ||| Classes.pow2 (m + off)) 0

/-- The edges of each state of `B` with their marks (and, with `st`, those
of the state) as bit masks shifted by `off`. -/
def edgeBits (B : GAut) (off : Nat) (st : Bool) : Array (List (IEdge × Nat)) :=
  (List.range B.numStates).toArray.map fun q =>
    let mq := if st then bits (B.marksOf q) off else 0
    (B.out q).map fun e => (e, mq ||| bits e.marks off)

/-- Product states `(c, q)` are numbered `c * w + q`, for a width `w`
above every state of `B` (`width`). -/
def width (B : GAut) : Nat :=
  B.edges.foldl (fun w es => es.foldl (fun w e => max w (e.dst + 1)) w)
    (max B.numStates (B.start + 1))

/-- Product edges of pairs of states of `A` and `B`, computed once:
destinations, marks, and their number. -/
abbrev Cache := Std.HashMap Nat (List (Nat × Nat × Nat) × Nat)

/-- The product edges of the pair of states `(t, q)` (from the cache, or
computed and cached), and their cost: for each label conjunction computed
the sizes of both labels, or the number of edges read from the cache. -/
def pairEdges (aes bes : Array (List (IEdge × Nat))) (w : Nat) (c : Cache) (t q : Nat) :
    List (Nat × Nat × Nat) × Cache × Nat :=
  match c[t * w + q]? with
  | some (l, k) => (l, c, k)
  | none =>
      let eb := bes.getD q []
      let ea := aes.getD t []
      let l := ea.flatMap fun (ea, ma) =>
        eb.filterMap fun (e, mb) =>
          match ea.label.and e.label with
          | .ff => none
          | _ => some (ea.dst, e.dst, ma ||| mb)
      -- the cost of the conjunctions: the sizes of the labels
      let sa := ea.foldl (fun k x => k + Wdba.bddSize x.1.label) 0
      let sb := eb.foldl (fun k x => k + Wdba.bddSize x.1.label) 0
      (l, c.insert (t * w + q) (l, l.length), sa * eb.length + sb * ea.length)

/-- The product edges of `x = c * w + q`, where class `c` of `σ` has the
edges of its members, with destinations replaced by classes. -/
def prodSuccs (aes bes : Array (List (IEdge × Nat))) (w : Nat) (sms : Array Nat)
    (σ : Array Nat) (mem : Array (List Nat)) (c : Cache) (x : Nat) :
    List (Nat × Nat) × Cache × Nat :=
  let ms := mem.getD (x / w) []
  let q := x % w
  -- the state marks of the class: those of all its members
  let sm := ms.foldl (fun b t => b ||| (sms.getD t 0)) 0
  ms.foldl (fun (acc : List (Nat × Nat) × Cache × Nat) t =>
    let (l, c, k) := pairEdges aes bes w acc.2.1 t q
    (l.foldl (fun r (d, d', m) => (cls σ d * w + d', m ||| sm) :: r) acc.1, c, acc.2.2 + k + 1))
    ([], c, 0)

/-- The state of Couvreur's emptiness check: depth-first numbers, which
numbers are in a finished component, the live numbers, the roots (number,
marks inside, marks of the entering edge) and the depth-first stack. -/
structure CState where
  num : Std.HashMap Nat Nat
  dead : Array Bool
  live : List Nat
  roots : List (Nat × Nat × Nat)
  todo : List (Nat × List (Nat × Nat))
  cache : Cache
  work : Nat

/-- Merge the roots above number `k` into the root below, with the marks
`m` of the closing edge; returns the marks of the merged root. -/
def mergeRoots (k m : Nat) : List (Nat × Nat × Nat) → Nat × List (Nat × Nat × Nat)
  | [] => (m, [])
  | (r, a, i) :: rs =>
      if r > k then mergeRoots k (m ||| a ||| i) rs
      else (a ||| m, (r, a ||| m, i) :: rs)

/-- Mark the live numbers from `r` on as finished. -/
def popLive (r : Nat) : List Nat → Array Bool → List Nat × Array Bool
  | [], d => ([], d)
  | n :: ns, d => if n ≥ r then popLive r ns (d.set! n true) else (n :: ns, d)

/-- Couvreur's algorithm: `true` when the product has an accepting cycle
(all of `full`) or the search gives up. -/
def couvLoop (aes bes : Array (List (IEdge × Nat))) (w : Nat) (sms : Array Nat) (σ : Array Nat)
    (mem : Array (List Nat)) (full limit : Nat) : Nat → CState → Bool × Cache × Nat
  | 0, s => (true, s.cache, s.work)
  | fuel + 1, s =>
    match s.todo with
    | [] => (false, s.cache, s.work)
    | (x, []) :: rest =>
        let n := s.num.getD x 0
        match s.roots with
        | (r, _, _) :: rs =>
            if r == n then
              let (live, dead) := popLive r s.live s.dead
              couvLoop aes bes w sms σ mem full limit fuel
                { s with todo := rest, roots := rs, live := live, dead := dead }
            else couvLoop aes bes w sms σ mem full limit fuel { s with todo := rest }
        | [] => couvLoop aes bes w sms σ mem full limit fuel { s with todo := rest }
    | (x, (d, m) :: es) :: rest =>
        let s := { s with todo := (x, es) :: rest }
        match s.num[d]? with
        | none =>
            let n := s.dead.size
            if s.work ≥ limit then (true, s.cache, s.work) else
            let (es', c, k) := prodSuccs aes bes w sms σ mem s.cache d
            let s' : CState := ⟨s.num.insert d n, s.dead.push false, n :: s.live,
              (n, 0, m) :: s.roots, (d, es') :: s.todo, c, s.work + k⟩
            couvLoop aes bes w sms σ mem full limit fuel s'
        | some k =>
            if s.dead.getD k true then couvLoop aes bes w sms σ mem full limit fuel s else
            let (acc, roots) := mergeRoots k m s.roots
            if acc &&& full == full then (true, s.cache, s.work)
            else couvLoop aes bes w sms σ mem full limit fuel { s with roots := roots }

/-- The product of the quotient of `A` by `σ` with `B` may be nonempty:
an accepting cycle was found, or the search gave up after `limit` units of
work (`pairEdges`).  `aes` and `bes` are the edges of `A` and `B` with
their marks (`edgeBits`), `w` the width of `B`, `sms` the state marks of
`A`.  Also returns the updated cache and the work done. -/
def mayIntersect (A B : GAut) (aes bes : Array (List (IEdge × Nat))) (w : Nat) (sms : Array Nat)
    (σ : Array Nat) (mem : Array (List Nat)) (limit : Nat) (c : Cache) : Bool × Cache × Nat :=
  let x := cls σ A.start * w + B.start
  let full := Classes.pow2 (A.numSets + B.numSets) - 1
  let (es, c, k) := prodSuccs aes bes w sms σ mem c x
  couvLoop aes bes w sms σ mem full limit (3 * limit + 1000)
    ⟨({} : Std.HashMap Nat Nat).insert x 0, #[false], [0], [(0, 0, 0)], [(x, es)], c, k⟩

/-- The state of the search: classes, their members, the rejected pairs of
classes, the attempts and work left, the rejections left before the
search gives up (reset by each merge), and the cached product edges. -/
structure SState where
  σ : Array Nat
  mem : Array (List Nat)
  rej : Std.HashSet (Nat × Nat)
  left : Nat
  work : Nat
  fails : Nat
  cache : Cache

/-- Try the pairs in order while attempts and work are left. -/
def search (A An : GAut) (aes bes : Array (List (IEdge × Nat))) (w : Nat) (sms : Array Nat)
    (maxFails : Nat) : List (Nat × Nat) → SState → SState
  | [], s => s
  | (x, y) :: ps, s =>
      if s.left = 0 || s.work = 0 || s.fails = 0 then s else
      let a0 := cls s.σ x
      let b0 := cls s.σ y
      let a := min a0 b0
      let b := max a0 b0
      if a = b || s.rej.contains (a, b) then search A An aes bes w sms maxFails ps s else
      let (σ', mem') := mergeInto s.σ s.mem a b
      let (bad, c, k) := mayIntersect A An aes bes w sms σ' mem' s.work s.cache
      let s := { s with left := s.left - 1, cache := c, work := s.work - k }
      if !bad then
        search A An aes bes w sms maxFails ps { s with σ := σ', mem := mem', fails := maxFails }
      else
        search A An aes bes w sms maxFails ps
          { s with rej := s.rej.insert (a, b), fails := s.fails - 1 }

/-- All pairs `(p, q)` with `p < q < n`, in index order. -/
def indexPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun p => ((List.range n).filter (p < ·)).map fun q => (p, q)

/-- The letters a state reads. -/
def letters (A : GAut) (q : Nat) : Bdd := Sim.unionOf ((A.out q).map (·.label))

/-- A similarity score of two states: shared destinations, equal letters
and equal marks. -/
def score (A : GAut) (lt : Array Bdd) (p q : Nat) : Nat :=
  let dp := (A.out p).map (·.dst)
  let dq := (A.out q).map (·.dst)
  let shared := (dp.filter (dq.contains ·)).length
  let selfp := if dp.contains p && dq.contains q then 1 else 0
  2 * shared + selfp + (if lt.getD p .ff == lt.getD q .ff then 4 else 0) +
    (if A.marksOf p == A.marksOf q then 2 else 0)

/-- The pairs of states, by decreasing similarity, then by index. -/
def pairs (A : GAut) : List (Nat × Nat) :=
  let lt := (List.range A.numStates).toArray.map (letters A)
  let sc := (indexPairs A.numStates).toArray.map fun (p, q) => (score A lt p q, p, q)
  (sc.qsort (fun a b => a.1 > b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 ||
    (a.2.1 == b.2.1 && a.2.2 < b.2.2))))).toList.map (·.2)

/-- The identity partition of `n` states. -/
def identity (n : Nat) : Array Nat × Array (List Nat) :=
  ((List.range n).toArray, (List.range n).toArray.map fun q => [q])

/-- The partition found by the search, with at most `cap` attempts,
`work` units of work and `fails` rejections in a row. -/
def partition (A An : GAut) (cap work fails : Nat) : Array Nat × Array (List Nat) :=
  let (σ, mem) := identity A.numStates
  let sms := (List.range A.numStates).toArray.map fun q => bits (A.marksOf q) 0
  let s := search A An (edgeBits A 0 false) (edgeBits An A.numSets true) (width An) sms fails
    (pairs A) ⟨σ, mem, {}, cap, work, fails, {}⟩
  (s.σ, s.mem)

end Merge
end Ltl2tgba
