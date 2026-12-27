/-
Module: Implementation — emptiness of the product of two automata

`isEmpty A B limit` decides, when it returns `true`, that no word is
accepted by both `A` and `B` (`isEmpty_sound` in `Proof/Empty.lean`).
It is meant for translation validation: a smaller candidate automaton is
accepted only when products with the original and with the automaton of
the negated formula are empty.

The product is explored and its strongly connected components are computed
without proof (`certify`, Tarjan's algorithm of `Impl/Acc.lean`).  The
result is a certificate (`Cert`): a list of product states, each with a
component number, and for each component an acceptance set of the product
that its internal edges miss.  `check` then verifies, by structural
recursion over the certificate, that the start pair is listed, and that
every product edge enabled for some letter from a listed pair leads to a
listed pair whose number is smaller, or equal and then without the missing
set.  The proof relies only on `check`.

Acceptance set `j` of the product is set `j` of `A` when `j < A.numSets`
and set `j - A.numSets` of `B` otherwise.  `isEmpty` returns `false`
(no claim) when the product has more than `limit` states or has an
accepting component.
-/

import Std.Data.HashMap
import Ltl2tgba.Impl.Acc

namespace Ltl2tgba
namespace Empty

/-! ## The checked certificate -/

/-- An emptiness certificate: product states `(p, q)` with their
component numbers, and for each component number a missing set. -/
structure Cert where
  cls : List ((Nat × Nat) × Nat)
  miss : Array Nat

/-- The component numbers of the certificate as a table. -/
def table (L : List ((Nat × Nat) × Nat)) : Std.HashMap (Nat × Nat) Nat :=
  L.foldl (fun m x => m.insert x.1 x.2) {}

/-- The product edge of `ea` (from `p`) and `eb` (from `q`) does not carry
product set `j`. -/
def missOk (A B : GAut) (j p q : Nat) (ea eb : IEdge) : Bool :=
  if j < A.numSets then !(ea.marks.contains j) && !((A.marksOf p).contains j)
  else decide (j - A.numSets < B.numSets) && !(eb.marks.contains (j - A.numSets)) &&
    !((B.marksOf q).contains (j - A.numSets))

/-- The condition on one product edge from a listed pair with number `k`. -/
def edgeOk (A B : GAut) (T : Std.HashMap (Nat × Nat) Nat) (miss : Array Nat) (p q k : Nat)
    (ea eb : IEdge) : Bool :=
  ea.label.and eb.label == .ff ||
  match T[(ea.dst, eb.dst)]? with
  | none => false
  | some k' => decide (k' < k) || (k' == k && missOk A B (miss.getD k 0) p q ea eb)

/-- The certificate check. -/
def check (A B : GAut) (c : Cert) : Bool :=
  let T := table c.cls
  T[(A.start, B.start)]?.isSome &&
  c.cls.all fun x => (A.out x.1.1).all fun ea => (B.out x.1.2).all fun eb =>
    edgeOk A B T c.miss x.1.1 x.1.2 x.2 ea eb

/-! ## The product and the certificate (unverified) -/

/-- The product edges of the pair `(p, q)`, numbering new pairs.  Pairs
of destinations that `admit` rejects are known to have disjoint labels and
are skipped without computing the conjunction.  The marks of a product
edge are those of `A` and those of `B` shifted after `A`'s sets. -/
def pairEdges (A B : GAut) (admit : Nat → Nat → Bool) (p q : Nat) (sts : Array (Nat × Nat))
    (idx : Std.HashMap (Nat × Nat) Nat) :
    Array (Nat × Nat) × Std.HashMap (Nat × Nat) Nat × List IEdge :=
  let mp := A.marksOf p
  let mq := (B.marksOf q).map (· + A.numSets)
  let bes := (B.out q).map fun eb => (eb, mq ++ eb.marks.map (· + A.numSets))
  (A.out p).foldl (fun acc ea =>
    let ma := ea.marks ++ mp
    bes.foldl (fun (acc : Array (Nat × Nat) × Std.HashMap (Nat × Nat) Nat × List IEdge) (eb, mb) =>
    let (sts, idx, es) := acc
    if !admit ea.dst eb.dst then acc else
    let l := ea.label.and eb.label
    match l with
    | .ff => acc
    | _ =>
    let key := (ea.dst, eb.dst)
    let ms := if mb.isEmpty then ma else ma ++ mb
    match idx[key]? with
    | some n => (sts, idx, ⟨n, l, ms⟩ :: es)
    | none =>
        let n := sts.size
        (sts.push key, idx.insert key n, ⟨n, l, ms⟩ :: es))
    acc) (sts, idx, [])

/-- Breadth-first exploration of the product; `none` after `fuel` states. -/
def productLoop (A B : GAut) (admit : Nat → Nat → Bool) : Nat → Array (Nat × Nat) → Std.HashMap (Nat × Nat) Nat →
    Array (List IEdge) → Option (Array (Nat × Nat) × Array (List IEdge))
  | 0, _, _, _ => none
  | fuel + 1, sts, idx, out =>
      if h : out.size < sts.size then
        let (p, q) := sts[out.size]
        let (sts, idx, es) := pairEdges A B admit p q sts idx
        productLoop A B admit fuel sts idx (out.push es.reverse)
      else some (sts, out)

/-- The reachable product, as the list of pairs and an automaton whose
edges carry the product marks (`admit` as for `pairEdges`). -/
def product (A B : GAut) (limit : Nat) (admit : Nat → Nat → Bool := fun _ _ => true) :
    Option (Array (Nat × Nat) × GAut) := do
  let s := (A.start, B.start)
  let (sts, out) ← productLoop A B admit (limit + 1) #[s] (({} : Std.HashMap (Nat × Nat) Nat).insert s 0) #[]
  return (sts, ⟨0, out, Array.replicate out.size [], A.numSets + B.numSets, false⟩)

/-- For each component of `P` (numbered by `C`): whether it has an internal
edge, and the marks of its internal edges. -/
def internalMarks (P : GAut) (C : Array Nat) : Array (Bool × List Nat) :=
  (List.range P.numStates).foldl (fun acc q =>
    (P.out q).foldl (fun acc e =>
      if Acc.internal C q e then acc.modify (Acc.cls C q) fun (_, ms) => (true, e.marks ++ ms)
      else acc) acc)
    (Array.replicate (Acc.numComps C) (false, []))

/-- A certificate of emptiness, when the product is small enough and has
no accepting component. -/
def certify (A B : GAut) (limit : Nat) : Option Cert := do
  let (sts, P) ← product A B limit
  let C := Acc.components P
  let total := A.numSets + B.numSets
  let miss ← (internalMarks P C).toList.mapM fun (hasInt, ms) =>
    if hasInt then (List.range total).find? (fun j => !(ms.contains j)) else some 0
  return ⟨(List.range sts.size).map (fun i => (sts.getD i (0, 0), C.getD i 0)), miss.toArray⟩

/-- No word is accepted by both `A` and `B` (when `true`). -/
def isEmpty (A B : GAut) (limit : Nat) : Bool :=
  match certify A B limit with
  | some c => check A B c
  | none => false

end Empty
end Ltl2tgba
