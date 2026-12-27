/-
Module: Implementation — the successors of a tableau state, for any
label representation

`hsuccsRaw` computes what `succsRaw` (the choices of `succs` in
`Impl/Succs.lean`, before their next states are put into canonical form)
computes, step by step, with the labels of the choices in a
representation given by a `LabelAlg` instance, whose operations thread a
state.  `check` lets a representation record that it should not be used
any further.  `Impl/SuccsFast.lean` has two instances: `Bdd` trees with
a size limit (`Impl/BddFuel.lean`), and hash-consed identifiers
(`Impl/Arena.lean`).  `Proof/SuccsG.lean` proves that `hsuccsRaw` equals
`succsRaw` when the representation is faithful and its final state is
good.
-/

import Ltl2tgba.Impl.Succs

namespace Ltl2tgba

/-- Edge labels in some representation, with a state (`S`) that the
operations thread.  `toBdd` gives the tree a label stands for. -/
class LabelAlg (S : Type) (L : outParam Type) where
  tt : L
  ff : L
  isFF : L → Bool
  and : S → L → L → L × S
  or : S → L → L → L × S
  andNot : S → L → L → L × S
  ofBdd : S → Bdd → L × S
  toBdd : S → L → Bdd
  check : S → L → S

/-- A choice whose label is in representation `L`. -/
structure HChoice (L : Type) where
  label : L
  next : Key
  pending : Key

namespace HChoice

/-- `c` needs no more than `d`. -/
def le {L : Type} (c d : HChoice L) : Bool := c.next.sub d.next && c.pending.sub d.pending

/-- A sort key (as `IChoice.weight`). -/
def weight {L : Type} (c : HChoice L) : Nat :=
  c.next.mask + c.pending.mask + c.next.extra.length + c.pending.extra.length

/-- Meet two choices (as `IChoice.conj`). -/
def conj {S L : Type} [LabelAlg S L] (a : S) (c d : HChoice L) : HChoice L × S :=
  let (z, a) := LabelAlg.and a c.label d.label
  let a := LabelAlg.check a z
  (⟨z, c.next.union d.next, c.pending.union d.pending⟩, a)

end HChoice

/-- The conjunctions of `c` with a list, without those whose label is
false (one row of `iproduct`). -/
@[specialize] def hconjRow {S L : Type} [LabelAlg S L]
    (c : HChoice L) : S → List (HChoice L) → List (HChoice L) × S
  | a, [] => ([], a)
  | a, d :: ds =>
      let (e, a) := c.conj a d
      let (r, a) := hconjRow c a ds
      (if LabelAlg.isFF (S := S) e.label then r else e :: r, a)

/-- As `iproduct`. -/
@[specialize] def hiproduct {S L : Type} [LabelAlg S L]
    (l2 : List (HChoice L)) : S → List (HChoice L) → List (HChoice L) × S
  | a, [] => ([], a)
  | a, c :: cs =>
      let (r1, a) := hconjRow c a l2
      let (r2, a) := hiproduct l2 a cs
      (r1 ++ r2, a)

/-- The conjunctions of `c` with a list that read some letter of `ctx`
(one row of `cproduct`). -/
@[specialize] def hcconjRow {S L : Type} [LabelAlg S L]
    (ctx : L) (c : HChoice L) : S → List (HChoice L) → List (HChoice L) × S
  | a, [] => ([], a)
  | a, d :: ds =>
      let (e, a) := c.conj a d
      let (t, a) := LabelAlg.and a e.label ctx
      let (r, a) := hcconjRow ctx c a ds
      (if LabelAlg.isFF (S := S) t then r else e :: r, a)

/-- As `cproduct`. -/
@[specialize] def hcproduct {S L : Type} [LabelAlg S L]
    (ctx : L) (l2 : List (HChoice L)) : S → List (HChoice L) → List (HChoice L) × S
  | a, [] => ([], a)
  | a, c :: cs =>
      let (r1, a) := hcconjRow ctx c a l2
      let (r2, a) := hcproduct ctx l2 a cs
      (r1 ++ r2, a)

/-- As `restrict`. -/
@[specialize] def hrestrict {S L : Type} [LabelAlg S L]
    (ctx : L) : S → List (HChoice L) → List (HChoice L) × S
  | a, [] => ([], a)
  | a, c :: cs =>
      let (t, a) := LabelAlg.and a c.label ctx
      let (r, a) := hrestrict ctx a cs
      (if LabelAlg.isFF (S := S) t then r else c :: r, a)

/-- As `insertKey`. -/
@[specialize] def hinsertKey {S L : Type} [LabelAlg S L]
    (d : HChoice L) : S → List (HChoice L) → List (HChoice L) × S
  | a, [] => ([d], a)
  | a, c :: cs =>
      if c.le d && d.le c then
        let (z, a) := LabelAlg.or a c.label d.label
        (⟨z, c.next, c.pending⟩ :: cs, a)
      else
        let (r, a) := hinsertKey d a cs
        (c :: r, a)

/-- As `narrow`, folded over the kept choices. -/
@[specialize] def hnarrowAll {S L : Type} [LabelAlg S L]
    (d : HChoice L) : S → L → List (HChoice L) → L × S
  | a, lab, [] => (lab, a)
  | a, lab, c :: cs =>
      let (lab', a) :=
        if LabelAlg.isFF (S := S) lab then ((LabelAlg.ff (S := S)), a)
        else if c.le d then LabelAlg.andNot a lab c.label else (lab, a)
      hnarrowAll d a lab' cs

/-- As `subsumeStep`. -/
@[specialize] def hsubsumeStep {S L : Type} [LabelAlg S L]
    (a : S) (kept : List (HChoice L)) (d : HChoice L) : List (HChoice L) × S :=
  let (lab, a) := hnarrowAll d a d.label kept
  let a := LabelAlg.check a lab
  if LabelAlg.isFF (S := S) lab then (kept, a) else hinsertKey ⟨lab, d.next, d.pending⟩ a kept

/-- `hsubsumeStep` over a list. -/
@[specialize] def hsubsumeFold {S L : Type} [LabelAlg S L]
    : S → List (HChoice L) → List (HChoice L) → List (HChoice L) × S
  | a, kept, [] => (kept, a)
  | a, kept, d :: ds =>
      let (kept, a) := hsubsumeStep a kept d
      hsubsumeFold a kept ds

/-- As `subsume`. -/
@[specialize] def hsubsume {S L : Type} [LabelAlg S L]
    (a : S) (l : List (HChoice L)) : List (HChoice L) × S :=
  hsubsumeFold a [] (l.mergeSort fun c d => c.weight ≤ d.weight)

/-- Choices of `IChoice`s with tree labels. -/
@[specialize] def hofIChoices {S L : Type} [LabelAlg S L] : S → List IChoice → List (HChoice L) × S
  | a, [] => ([], a)
  | a, c :: cs =>
      let (z, a) := LabelAlg.ofBdd a c.label
      let (r, a) := hofIChoices a cs
      (⟨z, c.next, c.pending⟩ :: r, a)

/-- As `fexpand`. -/
@[specialize] def hfexpand {S L : Type} [LabelAlg S L]
    (tbl : List Nnf) (live : NSere → Bool) (markAll : Bool) (ctx : L) :
    S → Nnf → List (HChoice L) × S
  | a, .tt => hrestrict ctx a [⟨(LabelAlg.tt (S := S)), Key.empty, Key.empty⟩]
  | a, .ff => ([], a)
  | a, .lit p b =>
      let (z, a) := LabelAlg.ofBdd a (Bdd.lit p b)
      hrestrict ctx a [⟨z, Key.empty, Key.empty⟩]
  | a, .and f g =>
      let (la, a) := hfexpand tbl live markAll ctx a f
      let (lb, a) := hfexpand tbl live markAll ctx a g
      let (r, a) := hcproduct ctx lb a la
      if la.length ≤ 1 || lb.length ≤ 1 then (r, a) else hsubsume a r
  | a, .or f g =>
      let (la, a) := hfexpand tbl live markAll ctx a f
      let (lb, a) := hfexpand tbl live markAll ctx a g
      hsubsume a (la ++ lb)
  | a, .next f => hrestrict ctx a [⟨(LabelAlg.tt (S := S)), Key.empty.add tbl f, Key.empty⟩]
  | a, φ@(.U f g) =>
      let (lb, a) := hfexpand tbl live markAll ctx a g
      let (la, a) := hfexpand tbl live markAll ctx a f
      hsubsume a (lb ++ la.map fun c => ⟨c.label, c.next.add tbl φ, c.pending.add tbl φ⟩)
  | a, φ@(.R f g) =>
      let (lb, a) := hfexpand tbl live markAll ctx a g
      let (la, a) := hfexpand tbl live markAll ctx a f
      let (lr, a) := hrestrict ctx a [⟨(LabelAlg.tt (S := S)), Key.empty.add tbl φ, Key.empty⟩]
      let (r, a) := hcproduct ctx (la ++ lr) a lb
      hsubsume a r
  | a, φ =>
      let (l, a) := hofIChoices a ((expand live markAll φ).map (IChoice.ofChoice tbl))
      let (r, a) := hrestrict ctx a l
      hsubsume a r

/-- As `anyLabel`. -/
@[specialize] def hanyLabel {S L : Type} [LabelAlg S L] : S → L → List (HChoice L) → L × S
  | a, b, [] => (b, a)
  | a, b, c :: cs =>
      let (b, a) := LabelAlg.or a b c.label
      hanyLabel a b cs

/-- As `succStep`. -/
@[specialize] def hsuccStep {S L : Type} [LabelAlg S L]
    (tbl : List Nnf) (live : NSere → Bool) (ma : Bool) (a : S)
    (acc : List (HChoice L)) (ψ : Nnf) : List (HChoice L) × S :=
  let (ctx, a) := hanyLabel a (LabelAlg.ff (S := S)) acc
  let (e, a) := hfexpand tbl live ma ctx a ψ
  let (r, a) := hiproduct e a acc
  if e.length ≤ 1 then (r, a) else hsubsume a r

/-- `hsuccStep` over the obligations. -/
@[specialize] def hsuccFold {S L : Type} [LabelAlg S L]
    (tbl : List Nnf) (live : NSere → Bool) (ma : Bool) :
    S → List (HChoice L) → List Nnf → List (HChoice L) × S
  | a, acc, [] => (acc, a)
  | a, acc, ψ :: ψs =>
      let (acc, a) := hsuccStep tbl live ma a acc ψ
      hsuccFold tbl live ma a acc ψs

/-- The choices of `succs` before their next states are put into
canonical form, with the labels as trees. -/
@[specialize] def hsuccsRaw {S L : Type} [LabelAlg S L] (s0 : S) (live : NSere → Bool)
    (Y : List Nnf) : List IChoice × S :=
  let ma := !(hasMarked Y)
  let tbl := Y.flatMap cands
  let (raw, a) := hsuccFold tbl live ma s0 [⟨(LabelAlg.tt (S := S)), Key.empty, Key.empty⟩] Y
  (raw.map fun c => ⟨LabelAlg.toBdd a c.label, c.next, c.pending⟩, a)

end Ltl2tgba
