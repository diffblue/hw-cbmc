/-
Module: Implementation — deterministic candidates (`-D`)

With `-D` (`--deterministic`) the translator prefers a deterministic
automaton, as Spot does for generalized Büchi and Büchi output: when the
result of the usual pipeline is not deterministic, deterministic
candidates are tried, and the smallest one that passes the validation
replaces it, even when it is larger.  Nothing about the candidates is
proved; only the validation is (`Proof/Det.lean`): a candidate `C` must
be well formed, have the acceptance the options ask for, have an empty
product with the automaton of `¬φ` (`L(C) ⊆ L(φ)`), and the automaton
of `φ` must have an empty product with `complD C`, which accepts every
word that `C` rejects (`L(φ) ⊆ L(C)`, `Impl/DetCompl.lean`).

The candidates (built in `Impl/Pipeline.lean`) are the minimal WDBA of
`Impl/Wdba.lean`, the automata the pipeline meets on the way (the
automaton of `φ`, and the results before and after the WDBA stage, which
the Büchi and state-based stages, merging and the reductions may have
made nondeterministic), and three powerset constructions on the
automaton of `φ`.  In `powCand` an edge of the powerset carries a set
when some (`all = false`) or every (`all = true`) state of its
destination is entered by an edge with that set.  `cycleCand` follows
Spot's `tba_determinize` (`spot/twaalgos/powerset.cc`, off by default in
Spot, `-x tba-det`): the powerset is refined so that each of its edges
follows a fixed set of edges of the automaton, its simple cycles are
enumerated (at most `cycleCap`), and the edges of every cycle whose
product with the automaton has an accepting cycle get mark 0.  Each
candidate is put in the shape the options ask for by the Büchi and
state-based stages (deterministic candidates stay deterministic there;
the pipeline checks it).

`Aut.isDetB` decides determinism of a printed automaton, for the HOA
`deterministic` property.
-/

import Ltl2tgba.Impl.Wdba
import Ltl2tgba.Impl.Sim
import Ltl2tgba.Impl.DetCompl
import Ltl2tgba.Spec.Omega

namespace Ltl2tgba

/-! ## Determinism of a printed automaton -/

/-- The `Bdd` of a HOA label (proposition `i` is variable `i`). -/
def Label.toBdd : Label → Bdd
  | .tt => .tt
  | .ff => .ff
  | .ap i => Bdd.lit i true
  | .not a => a.toBdd.not
  | .and a b => a.toBdd.and b.toBdd
  | .or a b => a.toBdd.or b.toBdd

/-- No two edges of the list read a common letter. -/
def pairwiseDisj : List Edge → Bool
  | [] => true
  | e :: rest => rest.all (fun e' => e.label.toBdd.and e'.label.toBdd == .ff) && pairwiseDisj rest

/-- Every state has at most one edge per letter. -/
def Aut.isDetB (A : Aut) : Bool := A.edges.all pairwiseDisj

namespace Det

/-! ## The validation -/

/-- The largest product the validation explores. -/
def emptyLimit : Nat := 50000

/-- `C` is a deterministic candidate for the language of `A1` (the
automaton of `φ`) whose product with `An` (the automaton of `¬φ`) is
empty, with one acceptance set when `buchi` and state-based acceptance
when `sb`. -/
def valid (buchi sb : Bool) (A1 An C : GAut) : Bool :=
  C.wfb && (!buchi || C.numSets == 1) && (!sb || C.stateBased) && Wdba.isDet C &&
    DetCompl.closed C && Empty.isEmpty A1 (DetCompl.complD C) emptyLimit &&
    Empty.isEmpty C An emptyLimit

/-- `C` is smaller than `D`: fewer states, or as many and at most as
many edges. -/
def smaller (C D : GAut) : Bool :=
  C.numStates < D.numStates || (C.numStates == D.numStates && C.numEdges ≤ D.numEdges)

/-- The smallest valid candidate (the first on a tie): the candidates
are sorted by size and validated in that order. -/
def best (buchi sb : Bool) (A1 An : GAut) (cs : List GAut) : Option GAut :=
  (cs.mergeSort smaller).find? (valid buchi sb A1 An)

/-! ## Powerset candidates -/

/-- Marks `0 … k-1` that satisfy `p`. -/
def marksWhere (k : Nat) (p : Nat → Bool) : List Nat := (List.range k).filter p

/-- The marks of edge `e` of `A` from `q` (state marks included). -/
def edgeMarks (A : GAut) (q : Nat) (e : IEdge) : List Nat := e.marks ++ A.marksOf q

/-- Set `i` is seen on an edge of `A` from a state of `S` into `p` that
reads a letter of `l`. -/
def seenInto (A : GAut) (S : List Nat) (l : Bdd) (p i : Nat) : Bool :=
  S.any fun q => (A.out q).any fun e =>
    e.dst == p && (edgeMarks A q e).contains i && e.label.and l != .ff

/-- Set `i` is seen on some edge of `A` from `S` that reads a letter of `l`. -/
def seenSome (A : GAut) (S : List Nat) (l : Bdd) (i : Nat) : Bool :=
  S.any fun q => (A.out q).any fun e => (edgeMarks A q e).contains i && e.label.and l != .ff

/-- The powerset of `A` (at most `limit` states, `budget` units of
splitting), with the marks of `all` as described in the module doc. -/
def powCand (A : GAut) (all : Bool) (limit budget : Nat) : Option GAut := do
  let (sets, D) ← Wdba.powerset A limit budget
  let edges := (List.range D.numStates).toArray.map fun s =>
    let S := sets.getD s []
    (D.out s).map fun e =>
      let T := sets.getD e.dst []
      let ms := marksWhere A.numSets fun i =>
        if all then !T.isEmpty && T.all fun p => seenInto A S e.label p i
        else seenSome A S e.label i
      { e with marks := ms }
  return { start := D.start, edges := edges, stateMarks := Array.replicate edges.size [],
           numSets := A.numSets, stateBased := false }

/-! ## Powerset with marks from accepting cycles (Spot's `tba_determinize`) -/

/-- The edges of `A` leaving the states of `S`, with their source. -/
def edgesFrom (A : GAut) (S : List Nat) : Array (Nat × IEdge) :=
  (S.flatMap fun q => (A.out q).map fun e => (q, e)).toArray

/-- The successors of `S`, one per class of letters that enable the same
edges of `A` (so each edge of the result knows exactly which edges of
`A` it follows): label, destination set and the indices into
`edgesFrom A S`, within the budget. -/
def succsExact (A : GAut) (S : List Nat) (budget : Nat) :
    Option (List (Bdd × List Nat × List Nat) × Nat) := do
  let es := edgesFrom A S
  let (parts, b) ← Wdba.split ((List.range es.size).map fun i => ((es.getD i default).2.label, i))
    budget
  return (parts.map fun (l, ix) =>
    (l, ix.foldl (fun d i => Wdba.insertSorted (es.getD i default).2.dst d) [], ix), b)

/-- Breadth-first exploration of the exact powerset; for each state its
set and for each edge the indices of the edges of `A` it follows. -/
def powExact (A : GAut) : Nat → Nat → Array (List Nat) → Std.HashMap (List Nat) Nat →
    Array (List (IEdge × List Nat)) → Option (Array (List Nat) × Array (List (IEdge × List Nat)))
  | 0, _, _, _, _ => none
  | fuel + 1, budget, sts, idx, out =>
      if h : out.size < sts.size then
        let S := sts[out.size]
        match succsExact A S budget with
        | none => none
        | some (succs, budget) =>
        let (sts, idx, es) := succs.foldl (fun (acc : Array (List Nat) ×
            Std.HashMap (List Nat) Nat × List (IEdge × List Nat)) (l, D, ix) =>
          let (sts, idx, es) := acc
          match idx[D]? with
          | some n => (sts, idx, (⟨n, l, []⟩, ix) :: es)
          | none =>
              let n := sts.size
              (sts.push D, idx.insert D n, (⟨n, l, []⟩, ix) :: es))
          (sts, idx, [])
        powExact A fuel budget sts idx (out.push es.reverse)
      else some (sts, out)

/-- Simple cycles through `s` of the component of `s` that use only
states above `s`, as lists of (state, edge position), by depth-first
search; frames are (state, next edge position).  `none` when the fuel
or the number of cycles `cap` runs out; otherwise also the cap left. -/
def cyclesFrom (D : GAut) (C : Array Nat) (s : Nat) :
    Nat → List (Nat × Nat) → List (List (Nat × Nat)) → Nat →
      Option (List (List (Nat × Nat)) × Nat)
  | 0, _, _, _ => none
  | _ + 1, [], acc, cap => some (acc, cap)
  | fuel + 1, (v, i) :: rest, acc, cap =>
      match (D.out v)[i]? with
      | none => cyclesFrom D C s fuel rest acc cap
      | some e =>
          let fr := (v, i + 1) :: rest
          if e.dst == s then
            let cyc := ((v, i) :: rest.map fun (u, j) => (u, j - 1)).reverse
            if cap = 0 then none else cyclesFrom D C s fuel fr (cyc :: acc) (cap - 1)
          else if decide (s < e.dst) && Acc.cls C e.dst == Acc.cls C s &&
              !(fr.any (·.1 == e.dst)) then
            cyclesFrom D C s fuel ((e.dst, 0) :: fr) acc cap
          else cyclesFrom D C s fuel fr acc cap

/-- Whether the product of `A` with the cycle `cyc` of the exact powerset
(`sets`, `ix`: the edges of `A` each powerset edge follows) has a cycle
that visits every set of `A`. -/
def cycleAccepting (A : GAut) (sets : Array (List Nat)) (ix : Array (List (IEdge × List Nat)))
    (cyc : List (Nat × Nat)) : Bool :=
  let cy := cyc.toArray
  let m := cy.size
  -- the product states: (position, state of `A`), numbered by offsets
  let mem : Array (List Nat) := cy.map fun (u, _) => sets.getD u []
  let off : Array Nat := (mem.foldl (fun (acc : Array Nat × Nat) S =>
    (acc.1.push acc.2, acc.2 + S.length)) (#[], 0)).1
  let num := fun (t q : Nat) => off.getD t 0 + (mem.getD t []).idxOf q
  let edges : Array (List IEdge) := (List.range m).toArray.flatMap fun t =>
    let (u, j) := cy.getD t (0, 0)
    let t' := if t + 1 = m then 0 else t + 1
    let es := edgesFrom A (sets.getD u [])
    let follow := (((ix.getD u []).toArray.getD j default).2)
    (mem.getD t []).toArray.map fun q =>
      follow.filterMap fun i =>
        let (q0, e) := es.getD i default
        if q0 == q then some ⟨num t' e.dst, .tt, e.marks ++ A.marksOf q⟩ else none
  let P : GAut := ⟨0, edges, Array.replicate edges.size [], A.numSets, false⟩
  let C := Acc.components P
  (Empty.internalMarks P C).any fun (hasInt, ms) =>
    hasInt && (List.range A.numSets).all (ms.contains ·)

/-- The most cycles examined. -/
def cycleCap : Nat := 4096

/-- The most steps of the search for cycles, from each state. -/
def cycleFuel : Nat := 100000

/-- The exact powerset of `A` with mark 0 (one acceptance set) on the
edges of the cycles that carry an accepting cycle of `A`, when it has at
most `limit` states and at most `cycleCap` simple cycles: two
candidates, with the edges of every accepting cycle marked, and with
those that are also on a rejecting cycle left unmarked, as Spot does. -/
def cycleCand (A : GAut) (limit budget : Nat) : List GAut := Id.run do
  let s := [A.start]
  let some (sets, ix) := powExact A (limit + 1) budget #[s]
    (({} : Std.HashMap (List Nat) Nat).insert s 0) #[] | return []
  let D : GAut := ⟨0, ix.map (·.map (·.1)), Array.replicate ix.size [], 0, false⟩
  let C := Acc.components D
  let some (cycs, _) := (List.range D.numStates).foldlM
    (fun (acc : List (List (Nat × Nat)) × Nat) v =>
      cyclesFrom D C v cycleFuel [(v, 0)] acc.1 acc.2) ([], cycleCap) | return []
  let (acc, rej) := cycs.foldl (fun (acc, rej) cyc =>
    if cycleAccepting A sets ix cyc then (cyc.foldl (·.insert ·) acc, rej)
    else (acc, cyc.foldl (·.insert ·) rej))
    (({} : Std.HashSet (Nat × Nat)), ({} : Std.HashSet (Nat × Nat)))
  let mk := fun (marked : Nat → Nat → Bool) =>
    let edges := (List.range D.numStates).toArray.map fun v =>
      ((D.out v).zip (List.range (D.out v).length)).map fun (e, j) =>
        { e with marks := if marked v j then [0] else [] }
    (⟨0, edges, Array.replicate edges.size [], 1, false⟩ : GAut)
  return [mk fun v j => acc.contains (v, j),
    mk fun v j => acc.contains (v, j) && !rej.contains (v, j)]

end Det
end Ltl2tgba
