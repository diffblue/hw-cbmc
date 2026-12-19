/-
Module: Implementation — split conjunctions and `G F` automata

Two formula-level constructions of Spot's translator
(`spot/twaalgos/translate.cc`):

* **Splitting** (`ltl-split`).  A conjunction whose conjuncts include
  suspendable `G` formulas (`G F a`, `G (a | F b)`, …) is split into
  obligations, the rest, and the suspendable conjuncts (`plan`).  The
  parts are translated separately and combined by `product`.  A
  suspendable formula holds at every position of a word or at none, so
  the automaton of a suspendable conjunct need only run while the other
  automaton is in an accepting strongly connected component, and can
  restart whenever it enters one (Spot's `product_susp`).  The components
  are those of `Impl/Acc.lean`, computed without proof and checked by
  `Acc.check`; when the check fails, or the right automaton has no
  acceptance set, the plain synchronous product is built.
* **`G F` automata** (`gf-guarantee`, `spot/twaalgos/gfguarantee.cc`).  For
  `G F a` (and `G (F a & F b & …)`, read as `G F (a & F (b & …))`), the
  automaton `A` of `F a` usually ends in a state `t` with a `true`
  self-loop carrying every set.  Redirecting the edges into `t` to the
  start state, with the only Büchi mark, gives an automaton of `G F a`
  (`gfAut`): it accepts when it completes infinitely many runs of `A` to
  `t`.  `gfCheck` checks, again with the components of `Impl/Acc.lean`,
  that every accepting run of `A` reaches `t`: some set occurs, inside a
  component, only on edges leaving `t`.

`Proof/Split.lean` proves both constructions and the formula split.
-/

import Ltl2tgba.Impl.Acc
import Ltl2tgba.Impl.XPush
import Ltl2tgba.Impl.Simplify

namespace Ltl2tgba
namespace Split

/-! ## Product with a suspendable automaton -/

/-- The product of `L` and `R`, where `R` runs only while `L` is in a
target state, and restarts when `L` enters the targets again.  A state is
a state of `L` and, inside the targets, a state of `R`. -/
def prodSAut (L R : GAut) (T : Nat → Bool) : SAut (Nat × Option Nat) where
  init := if T L.start then (L.start, some R.start) else (L.start, none)
  succ s := (L.out s.1).flatMap fun e =>
    if T e.dst then
      (R.out (s.2.getD R.start)).filterMap fun f =>
        let l := e.label.and f.label
        if l = .ff then none
        else some ((e.dst, some f.dst), l, e.marks ++ f.marks.map (· + L.numSets))
    else [((e.dst, none), e.label, e.marks)]
  smarks _ := []
  numSets := L.numSets + R.numSets

/-- The targets: the states of the components flagged accepting, when the
components pass the check of `Impl/Acc.lean`. -/
def targets (L : GAut) : Option (Nat → Bool) :=
  let C := Acc.components L
  let F := Acc.flags L C
  if Acc.check L C F (List.range L.numSets) then some (Acc.accOf F C) else none

/-- The targets used by `product`: every state, unless `susp`, `R` has an
acceptance set and the components were checked. -/
def chooseTargets (susp : Bool) (L R : GAut) : Nat → Bool :=
  if susp && R.numSets != 0 then (targets L).getD (fun _ => true) else fun _ => true

/-- The product of `L` and `R`; with `susp`, `R` must be suspendable. -/
def product (susp : Bool) (L R : GAut) (limit : Nat) : Except String GAut := do
  let (_, P) ← explore (prodSAut L R (chooseTargets susp L R)) limit false
  return P

/-! ## `G F` automata -/

/-- A state with a `true` self-loop carrying every set. -/
def isSink (A : GAut) (t : Nat) : Bool :=
  (A.out t).any fun e => e.dst == t && e.label == .tt &&
    (List.range A.numSets).all (e.marks.contains ·)

/-- Component numbers never increase along an edge, and set `m` is, on
the edges inside components, only on edges leaving `t`. -/
def onlyAt (A : GAut) (C : Array Nat) (t m : Nat) : Bool :=
  (List.range A.numStates).all fun q => (A.out q).all fun e =>
    decide (Acc.cls C e.dst ≤ Acc.cls C q) &&
    (!(e.marks.contains m) || !(Acc.internal C q e) || q == t)

/-- The sink `t` of `A`, when every accepting run of `A` reaches it. -/
def gfCheck (A : GAut) : Option Nat :=
  if A.stateBased then none else
  let C := Acc.components A
  match (List.range A.numStates).find? (isSink A) with
  | none => none
  | some t => if (List.range A.numSets).any (onlyAt A C t) then some t else none

/-- An edge into `t` goes back to `s`, with the Büchi mark. -/
def gfImg (s t : Nat) (e : IEdge) : IEdge :=
  if e.dst = t then ⟨s, e.label, [0]⟩ else ⟨e.dst, e.label, []⟩

/-- Edges into `t` go back to the start with the Büchi mark. -/
def gfAut (A : GAut) (t : Nat) : GAut :=
  { start := A.start
    edges := A.edges.map (·.map (gfImg A.start t))
    stateMarks := A.stateMarks.map fun _ => []
    numSets := 1
    stateBased := false }

/-! ## Formula classes (heuristics only; no proof depends on them) -/

/-- Syntactic safety. -/
def isSafe : Nnf → Bool
  | .tt | .ff | .lit _ _ | .closure _ => true
  | .and a b | .or a b | .R a b => isSafe a && isSafe b
  | .next a => isSafe a
  | .uconcat _ f => isSafe f
  | _ => false

/-- Syntactic guarantee. -/
def isGuar : Nnf → Bool
  | .tt | .ff | .lit _ _ | .nclosure _ _ => true
  | .and a b | .or a b | .U a b => isGuar a && isGuar b
  | .next a => isGuar a
  | .econcat _ _ f => isGuar f
  | _ => false

/-- Syntactic obligation. -/
def isObl : Nnf → Bool
  | .and a b | .or a b => isObl a && isObl b
  | .next a => isObl a
  | .U a b => isObl a && isGuar b
  | .R a b => isObl a && isSafe b
  | .econcat _ _ f => isGuar f
  | .uconcat _ f => isSafe f
  | f => isSafe f || isGuar f

/-- `F a` gives `a`. -/
def unF : Nnf → Option Nnf
  | .U .tt a => some a
  | _ => none

/-- `F a & F b & …` (the operands) as `F (a & F (b & …))`, which is
equivalent under `G`. -/
def nestF : List Nnf → Option Nnf
  | [] => none
  | [f] => (unF f).map fun h => .U .tt h
  | f :: g :: fs => do
      let h ← unF f
      let r ← nestF (g :: fs)
      return .U .tt (.and h r)

/-- `G a`. -/
def isG : Nnf → Bool
  | .R .ff _ => true
  | _ => false

/-- A suspendable `G` conjunct. -/
def isSuspG (c : Nnf) : Bool := Nnf.isSusp c && isG c

/-- `G (q & e & f) = q & G e & G f` for suspendable `q` and eventual `e`
(Spot applies it for generalized Büchi output only). -/
def splitG (b : Nnf) : Nnf :=
  let cs := Nnf.andLeaves b
  let su := cs.filter Nnf.isSusp
  let ev := (cs.filter fun c => !Nnf.isSusp c && Nnf.isEv c).map (Nnf.R .ff)
  let re := cs.filter fun c => !Nnf.isSusp c && !Nnf.isEv c
  Nnf.conj (su ++ ev ++ (if re.isEmpty then [] else [Nnf.R .ff (Nnf.conj re)]))

/-- The formula whose conjuncts are classified. -/
def topOf (buchi : Bool) (ψ : Nnf) : Nnf :=
  match ψ with
  | .R .ff b => if buchi || (Nnf.andLeaves b).length < 2 then ψ else splitG b
  | _ => ψ

/-- The classification of the conjuncts `cs`: obligations, the rest, and
the suspendable `G` conjuncts.  Safety obligations join the rest when
there is a rest; for Büchi output the suspendable conjuncts are kept
apart only when there is no rest. -/
def classify (buchi : Bool) (cs : List Nnf) : List Nnf × List Nnf × List Nnf :=
  let ob := cs.filter isObl
  let su := cs.filter fun c => !isObl c && isSuspG c
  let re := cs.filter fun c => !isObl c && !isSuspG c
  let mv := !re.isEmpty && !ob.isEmpty
  let ob' := if mv then ob.filter (!isSafe ·) else ob
  let re' := if mv then re ++ ob.filter isSafe else re
  if buchi && !su.isEmpty && !re'.isEmpty then (ob', re' ++ su, []) else (ob', re', su)

/-- The split of a formula (Spot's `translate.cc`): the formulas whose
automata are multiplied, and the suspendable ones, when there is one. -/
def plan (buchi : Bool) (ψ : Nnf) : Option (List Nnf × List Nnf) :=
  if isObl ψ then none else
  match topOf buchi ψ with
  | .and a b =>
      if isObl (.and a b) then none else
      let r := classify buchi (Nnf.andLeaves (.and a b))
      if r.2.2.isEmpty then none
      else some ((if r.1.isEmpty then [] else [Nnf.conj r.1]) ++
        (if r.2.1.isEmpty then [] else [Nnf.conj r.2.1]), r.2.2)
  | _ => none

end Split
end Ltl2tgba
