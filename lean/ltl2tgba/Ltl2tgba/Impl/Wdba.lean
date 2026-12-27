/-
Module: Implementation — WDBA minimization (candidate construction)

The minimal weak deterministic Büchi automaton of an obligation property
(Dax, Eisinger and Klaedtke 2007; Spot's `minimize_wdba`): the powerset of
the automaton, where a component of the powerset is accepting when the
product of the automaton with the powerset has an accepting component over
it; the components are then coloured by Löding's levels, states of
components that cannot reach an accepting one are dropped, and the result
is minimized like a DFA by partition refinement, with the accepting levels
as final states.

Everything in the namespace `Wdba` is unverified: for a property that is
not an obligation the result has a different language.  The checks after
it (`inclIn`, `disjoint`, proved in `Proof/Wdba.lean`) validate a
candidate `M` against the automaton `A` of the formula and the tableau
automaton of its negation, with the emptiness checker of
`Impl/Empty.lean`:

* `L(A) ⊆ L(M)`: the product of `A` with `flipAcc (complete M)`, which
  accepts every word that `M` rejects, is empty;
* `L(M) ∩ L(¬φ) = ∅`: the product of `M` with the automaton of `¬φ` is
  empty.

Before the second, more expensive check (it translates the negation),
`refuted` tries a few ultimately periodic words that `M` accepts against
`A`; it only saves time.  The effort (powerset states, label-splitting
work, tableau states of the negation) is larger for syntactic obligations
(`isObligation`), for which the construction is known to be correct.
-/

import Std.Data.HashMap
import Ltl2tgba.Impl.Empty

namespace Ltl2tgba
namespace Wdba

/-! ## Syntactic obligations -/

/-- Spot's syntactic classes (`spot/tl/formula.cc`): whether a formula is a
syntactic safety, guarantee and obligation formula, with SERE operators
treated as when their SERE is not finite.  Only used to choose how much
effort to spend: the WDBA of a syntactic obligation is correct, so it is
worth a larger powerset and a larger negation. -/
def oblClass : Nnf → Bool × Bool × Bool
  | .tt | .ff | .lit _ _ => (true, true, true)
  | .and a b | .or a b =>
      let (sa, ga, oa) := oblClass a
      let (sb, gb, ob) := oblClass b
      (sa && sb, ga && gb, oa && ob)
  | .next a => oblClass a
  | .U a b =>
      let (_, ga, oa) := oblClass a
      let (_, gb, _) := oblClass b
      (false, ga && gb, oa && gb)
  | .R a b =>
      let (sa, _, oa) := oblClass a
      let (sb, _, _) := oblClass b
      (sa && sb, false, oa && sb)
  | .econcat _ _ f => let (_, g, _) := oblClass f; (false, g, g)
  | .uconcat _ f => let (s, _, _) := oblClass f; (s, false, s)
  | .closure _ => (true, false, true)
  | .nclosure _ _ => (false, true, true)

/-- A syntactic obligation formula. -/
def isObligation (f : Nnf) : Bool := (oblClass f).2.2

/-- The largest product that the construction and the validation explore. -/
def emptyLimit : Nat := 200000

/-! ## Powerset -/

/-- Insert into a sorted list without duplicates. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSorted x ys

/-- The number of nodes of a label. -/
def bddSize : Bdd → Nat
  | .node _ l h => bddSize l + bddSize h + 1
  | _ => 1

/-- Add a part, merging it with the part of the same destination set. -/
def addPart (l : Bdd) (d : List Nat) : List (Bdd × List Nat) → List (Bdd × List Nat)
  | [] => [(l, d)]
  | (l', d') :: ps => if d' == d then (l'.or l, d) :: ps else (l', d') :: addPart l d ps

/-- Merge the parts with the same destination set (by list for few parts,
by hash map for many). -/
def mergeParts (ps : List (Bdd × List Nat)) : List (Bdd × List Nat) :=
  if ps.length ≤ 16 then ps.foldl (fun acc (l, d) => addPart l d acc) [] else
  let m := ps.foldl (fun (m : Std.HashMap (List Nat) Bdd) (l, d) =>
    m.insert d (match m[d]? with | some l' => l'.or l | none => l)) {}
  m.toList.map fun (d, l) => (l, d)

/-- Partition the letters by the set of destinations reached:
`(label, destinations)` pairs with disjoint labels and distinct
destination sets, refined one edge at a time.  Each refinement costs
the number of parts times the size of the edge label, from `budget`;
`none` when it runs out.  Returns the remaining budget. -/
def split (xs : List (Bdd × Nat)) (budget : Nat) : Option (List (Bdd × List Nat) × Nat) :=
  let r := xs.foldlM (fun (acc : List (Bdd × List Nat) × Nat) (x : Bdd × Nat) =>
    let (parts, b) := acc
    let cost := parts.length * (bddSize x.1 + 1)
    if b ≤ cost then none else
    let parts : List (Bdd × List Nat) := match x.1 with
      | .tt => parts.map fun (p : Bdd × List Nat) => (p.1, insertSorted x.2 p.2)
      | .ff => parts
      | _ => parts.flatMap fun (p : Bdd × List Nat) =>
        match p.1 with
        | .tt => [(x.1, insertSorted x.2 p.2), (x.1.not, p.2)]
        | _ =>
          let a : Bdd := p.1.and x.1
          let c : Bdd := p.1.andNot x.1
          (match a with | .ff => [] | _ => [(a, insertSorted x.2 p.2)]) ++
            (match c with | .ff => [] | _ => [(c, p.2)])
    some (mergeParts parts, b - cost)) ([(Bdd.tt, [])], budget)
  r.map fun (parts, b) => (parts.filter (!·.2.isEmpty), b)

/-- Add an edge to the label of its destination. -/
def addDst (l : Bdd) (d : Nat) : List (Bdd × Nat) → List (Bdd × Nat)
  | [] => [(l, d)]
  | (l', d') :: xs => if d' == d then (l'.or l, d) :: xs else (l', d') :: addDst l d xs

/-- The successors of a set of states, within the budget. -/
def setSuccs (A : GAut) (S : List Nat) (budget : Nat) : Option (List (Bdd × List Nat) × Nat) :=
  -- one label per destination
  split (S.foldl (fun xs q => (A.out q).foldl (fun xs e => addDst e.label e.dst xs) xs) []) budget

/-- Breadth-first exploration of the powerset; `none` after `fuel` states
or when the budget of `split` runs out. -/
def powLoop (A : GAut) : Nat → Nat → Array (List Nat) → Std.HashMap (List Nat) Nat →
    Array (List IEdge) → Option (Array (List Nat) × Array (List IEdge))
  | 0, _, _, _, _ => none
  | fuel + 1, budget, sts, idx, out =>
      if h : out.size < sts.size then
        let S := sts[out.size]
        match setSuccs A S budget with
        | none => none
        | some (succs, budget) =>
        let (sts, idx, es) := succs.foldl (fun (acc : Array (List Nat) ×
            Std.HashMap (List Nat) Nat × List IEdge) (l, D) =>
          let (sts, idx, es) := acc
          match idx[D]? with
          | some n => (sts, idx, ⟨n, l, []⟩ :: es)
          | none =>
              let n := sts.size
              (sts.push D, idx.insert D n, ⟨n, l, []⟩ :: es)) (sts, idx, [])
        powLoop A fuel budget sts idx (out.push es.reverse)
      else some (sts, out)

/-- The powerset automaton (no marks) and the set of each of its states, up
to `limit` states and `budget` units of `split` work. -/
def powerset (A : GAut) (limit budget : Nat) : Option (Array (List Nat) × GAut) := do
  let s := [A.start]
  let (sts, out) ← powLoop A (limit + 1) budget #[s]
    (({} : Std.HashMap (List Nat) Nat).insert s 0) #[]
  return (sts, ⟨0, out, Array.replicate out.size [], 0, false⟩)

/-- No state has two edges whose labels intersect. -/
def isDet (A : GAut) : Bool :=
  A.edges.all fun es =>
    let rec go : List IEdge → Bool
      | [] => true
      | e :: rest => rest.all (fun e' => e.label.and e'.label == .ff) && go rest
    go es

/-! ## Accepting components of the powerset -/

/-- For each component: its successor components and whether it has an
internal edge. -/
def compInfo (D : GAut) (C : Array Nat) : Array (List Nat × Bool) :=
  (List.range D.numStates).foldl (fun acc q =>
    (D.out q).foldl (fun acc e =>
      let c := Acc.cls C q
      let c' := Acc.cls C e.dst
      if c' = c then acc.modify c fun (s, _) => (s, true)
      else acc.modify c fun (s, b) => (if s.contains c' then s else c' :: s, b)) acc)
    (Array.replicate (Acc.numComps C) ([], false))


/-- For each component of `D` (numbered by `CD`), whether a cycle of it
carries an accepting cycle of `A`. -/
def accComps (A D : GAut) (sets : Array (List Nat)) (CD : Array Nat) (limit : Nat) :
    Option (Array Bool) := do
  -- without acceptance sets every cycle of `A` is accepting, and every
  -- cycle of the powerset carries one
  if A.numSets = 0 then
    return (compInfo D CD).map (·.2)
  -- a product state `(q, S)` has `q ∈ S`
  let mem : Array (Std.HashSet Nat) := sets.map fun S => S.foldl (·.insert ·) {}
  let (sts, P) ← Empty.product A D limit fun q S => (mem.getD S {}).contains q
  let C := Acc.components P
  let im := Empty.internalMarks P C
  let accP : Array Bool := im.map fun (hasInt, ms) =>
    hasInt && (List.range A.numSets).all (ms.contains ·)
  return (List.range sts.size).foldl (fun acc i =>
    if accP.getD (C.getD i 0) false then acc.set! (Acc.cls CD (sts.getD i (0, 0)).2) true
    else acc) (Array.replicate (Acc.numComps CD) false)

/-! ## Löding's levels -/

/-- Final (`some true`), non-final (`some false`) or useless (`none`), for
each component, by Löding's levels (components numbered so that
successors come first). -/
def levels (info : Array (List Nat × Bool)) (acc : Array Bool) : Array (Option Bool) :=
  let n := info.size
  let k := (n ||| 1) + 1
  let r := (List.range n).foldl (fun (r : Array Nat × Array Bool) m =>
    let (d, useless) := r
    let (succ, nontriv) := info.getD m ([], false)
    let l := succ.foldl (fun l j => min l (d.getD j 0)) (k + 1)
    let uSucc := succ.all fun j => useless.getD j true
    let (dm, um) :=
      if !nontriv then (l, uSucc)
      else if acc.getD m false then (l - l % 2, false)
      else ((l - 1) ||| 1, uSucc || succ.isEmpty)
    (d.set! m dm, useless.set! m um)) (Array.replicate n 0, Array.replicate n true)
  (List.range n).toArray.map fun m =>
    if r.2.getD m true then none else some (r.1.getD m 0 % 2 == 0)

/-! ## DFA minimization -/

/-- The signature of a state: its class and, for each destination class,
the disjunction of the labels leading there. -/
def signature (D : GAut) (cls : Array (Option Nat)) (q : Nat) : Nat × List (Nat × Bdd) :=
  let m := (D.out q).foldl (fun (m : List (Nat × Bdd)) e =>
    match cls.getD e.dst none with
    | none => m
    | some c =>
        match m.find? (·.1 == c) with
        | some (_, b) => m.map fun x => if x.1 == c then (c, b.or e.label) else x
        | none => (c, e.label) :: m) []
  ((cls.getD q none).getD 0, (m.toArray.qsort (fun a b => a.1 < b.1)).toList)

/-- One refinement round: number the signatures. -/
def refineOnce (D : GAut) (cls : Array (Option Nat)) : Array (Option Nat) × Nat :=
  let r := (List.range D.numStates).foldl (fun (r : Array (Option Nat) ×
      Std.HashMap (Nat × List (Nat × Bdd)) Nat) q =>
    match cls.getD q none with
    | none => (r.1.push none, r.2)
    | some _ =>
        let s := signature D cls q
        match r.2[s]? with
        | some c => (r.1.push (some c), r.2)
        | none => (r.1.push (some r.2.size), r.2.insert s r.2.size)) (#[], {})
  (r.1, r.2.size)

/-- Refine until the number of classes is stable. -/
def refine (D : GAut) : Nat → Array (Option Nat) → Nat → Array (Option Nat)
  | 0, cls, _ => cls
  | fuel + 1, cls, n =>
      let (cls', n') := refineOnce D cls
      if n' = n then cls' else refine D fuel cls' n'

/-- The minimized automaton from the classes (`fin` tells which classes
are final). -/
def quotient (D : GAut) (cls : Array (Option Nat)) (n : Nat) (fin : Array Bool) : GAut :=
  match cls.getD D.start none with
  | none => ⟨0, #[[]], #[[]], 1, true⟩
  | some _ =>
      let reps := (List.range D.numStates).foldl (fun (r : Array (Option Nat)) q =>
        match cls.getD q none with
        | some c => if (r.getD c none).isNone then r.set! c (some q) else r
        | none => r) (Array.replicate n none)
      let edges := reps.map fun
        | none => []
        | some q => ((signature D cls q).2.map fun (c, b) => (⟨c, b, []⟩ : IEdge))
      let marks := (List.range n).toArray.map fun c => if fin.getD c false then [0] else []
      ⟨(cls.getD D.start none).getD 0, edges, marks, 1, true⟩

/-- The WDBA candidate for `A`, with at most `limit` powerset states and
`budget` units of `split` work. -/
def candidate (A : GAut) (limit budget : Nat) : Option GAut := do
  let (sets, D) ← powerset A limit budget
  let CD := Acc.components D
  let acc ← accComps A D sets CD emptyLimit
  let lv := levels (compInfo D CD) acc
  let cls0 : Array (Option Nat) := (List.range D.numStates).toArray.map fun q =>
    (lv.getD (Acc.cls CD q) none).map fun f => if f then 0 else 1
  let fin0 := (List.range D.numStates).toArray.map fun q =>
    (lv.getD (Acc.cls CD q) none).getD false
  let (cls1, n1) := refineOnce D cls0
  let cls := refine D (D.numStates + 1) cls1 n1
  let n := (cls.foldl (fun m c => match c with | some c => max m (c + 1) | none => m) 0)
  -- whether each class is final
  let fin := (List.range D.numStates).foldl (fun (f : Array Bool) q =>
    match cls.getD q none with
    | some c => if fin0.getD q false then f.set! c true else f
    | none => f) (Array.replicate n false)
  return quotient D cls n fin

/-! ## A cheap refutation (unverified, only used to give up early) -/

/-- Breadth-first search from `s`: the predecessor and edge label of each
reached state. -/
def bfs (M : GAut) (s : Nat) : Array (Option (Nat × Bdd)) :=
  let n := M.numStates
  let rec go : Nat → Nat → Array Nat → Array (Option (Nat × Bdd)) → Array (Option (Nat × Bdd))
    | 0, _, _, par => par
    | fuel + 1, i, queue, par =>
        if h : i < queue.size then
          let q := queue[i]
          let (queue, par) := (M.out q).foldl (fun (acc : Array Nat × Array (Option (Nat × Bdd))) e =>
            if e.dst < n && (acc.2.getD e.dst none).isNone then
              (acc.1.push e.dst, acc.2.set! e.dst (some (q, e.label)))
            else acc) (queue, par)
          go fuel (i + 1) queue par
        else par
  go (n + 1) 0 #[s] ((Array.replicate n none).set! s (some (s, .tt)))

/-- The labels along the search tree from its root to `t`. -/
def pathTo (par : Array (Option (Nat × Bdd))) (s t : Nat) : Option (List Bdd) :=
  let rec go : Nat → Nat → List Bdd → Option (List Bdd)
    | 0, _, _ => none
    | fuel + 1, q, acc =>
        if q = s then some acc else
        match par.getD q none with
        | some (p, l) => go fuel p (l :: acc)
        | none => none
  go (par.size + 1) t []

/-- One letter of a label, as a label: a cube of it, with the other
propositions below `nv` set to `dflt`. -/
def letterOf (nv : Nat) (dflt : Bool) (b : Bdd) : Bdd :=
  match b.cubes with
  | c :: _ =>
      (List.range nv).foldl (fun acc p =>
        acc.and (Bdd.lit p (match c.find? (·.1 == p) with | some (_, v) => v | none => dflt))) .tt
  | [] => .ff

/-- The automaton of the word that follows a lasso of labels: `pre` then
`cyc` forever, one letter of each label. -/
def lassoAut (nv : Nat) (dflt : Bool) (pre cyc : List Bdd) : GAut :=
  let L := pre ++ cyc
  let k := L.length
  ⟨0, (List.range k).toArray.map (fun i =>
    [⟨if i + 1 < k then i + 1 else pre.length, letterOf nv dflt (L.getD i .ff), []⟩]),
    Array.replicate k [], 0, false⟩

/-- One more than the largest proposition of the labels of `A`. -/
def numVars (A : GAut) : Nat :=
  A.edges.foldl (fun n es => es.foldl (fun n e => e.label.vars.foldl (fun n v => max n (v + 1)) n) n) 0

/-- Lassos through the accepting state `q` of `M`: the path from the start,
then a cycle through each edge that leads back to `q`. -/
def lassosThrough (M : GAut) (par0 : Array (Option (Nat × Bdd))) (q : Nat) :
    List (List Bdd × List Bdd) :=
  match pathTo par0 M.start q with
  | none => []
  | some pre => (M.out q).filterMap fun e =>
      (pathTo (bfs M e.dst) e.dst q).map fun c => (pre, e.label :: c)

/-- A pseudo-random number from a seed. -/
def mix (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

/-- A pseudo-random letter of a label: one of its cubes, with the other
propositions below `nv` set pseudo-randomly. -/
def randLetter (nv seed : Nat) (b : Bdd) : Bdd :=
  let cs := b.cubes
  match cs[seed % (max cs.length 1)]? with
  | some c =>
      (List.range nv).foldl (fun acc p =>
        let v := match c.find? (·.1 == p) with
          | some (_, v) => v
          | none => (mix (seed + 7919 * (p + 1)) / 65536) % 2 == 1
        acc.and (Bdd.lit p v)) .tt
  | none => .ff

/-- Letters for a list of labels, from a seed. -/
def randLetters (nv seed : Nat) (ls : List Bdd) : List Bdd :=
  (ls.zipIdx.map fun (b, i) => randLetter nv (mix (seed + 104729 * i)) b)

/-- Some ultimately periodic word that `M` accepts, along a lasso through
one of its accepting states, is rejected by `A`: then `M` is not a correct
candidate.  The words follow the lassos with the letters all false, all
true, then pseudo-random, with the cycle repeated up to three times; at
most `maxTests` words are tried. -/
def refuted (A M : GAut) (maxTests : Nat := 48) : Bool :=
  let par0 := bfs M M.start
  let nv := max (numVars A) (numVars M)
  let fins := (List.range M.numStates).filter fun q => !(M.marksOf q).isEmpty
  let lassos := fins.flatMap (lassosThrough M par0)
  let fixed := lassos.flatMap fun (pre, cyc) =>
    [false, true].map fun d => (pre.map (letterOf nv d), cyc.map (letterOf nv d))
  let rand := (List.range maxTests).filterMap fun t =>
    match lassos[t % (max lassos.length 1)]? with
    | some (pre, cyc) =>
        let r := t % 3 + 1
        let cyc := (List.replicate r cyc).flatten
        some (randLetters nv (mix (t + 1)) pre, randLetters nv (mix (t + 31337)) cyc)
    | none => none
  ((fixed ++ rand).take maxTests).any fun (pre, cyc) =>
    Empty.isEmpty A (lassoAut nv false pre cyc) emptyLimit

end Wdba
end Ltl2tgba

namespace Ltl2tgba

/-! ## Validation (checked) -/

/-- Well-formedness, as a test. -/
def GAut.wfb (A : GAut) : Bool :=
  decide (A.start < A.numStates) && A.stateMarks.size == A.numStates &&
  (List.range A.numStates).all (fun q => (A.out q).all fun e =>
    decide (e.dst < A.numStates) && e.marks.all (· < A.numSets) &&
      (!A.stateBased || e.marks.isEmpty)) &&
  (List.range A.numStates).all (fun q => (A.marksOf q).all (· < A.numSets)) &&
  (A.stateBased || (List.range A.numStates).all fun q => (A.marksOf q).isEmpty)

/-- An automaton with one acceptance set whose runs are accepting exactly
when the runs of `M` (with one set) are not: an edge is marked when
neither it nor its source state carries set 0 in `M`. -/
def flipAcc (M : GAut) : GAut where
  start := M.start
  edges := M.edges.mapIdx fun q es =>
    es.map fun e => { e with marks := if e.marks.contains 0 || (M.marksOf q).contains 0 then [] else [0] }
  stateMarks := M.stateMarks.map fun _ => []
  numSets := 1
  stateBased := false

/-- `L(A) ⊆ L(M)`: the product of `A` with the complement of the
completed `M` is empty. -/
def inclIn (A M : GAut) : Bool :=
  M.numSets == 1 && M.wfb && Empty.isEmpty A (flipAcc (complete M)) Wdba.emptyLimit

/-- `L(M) ∩ L(An) = ∅`. -/
def disjoint (M An : GAut) : Bool := Empty.isEmpty M An Wdba.emptyLimit

end Ltl2tgba
