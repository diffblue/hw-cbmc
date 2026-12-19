/-
Module: Implementation — the successors of a tableau state

The specification of a step is the product, over the obligations of the
state, of their `expand` choice lists (`Impl/Tableau.lean`).  Multiplied
out, these lists grow exponentially with the number of obligations that
offer a choice, although most of the products need more than another
product on the same letters, or read no letter at all.  `succs` computes
the successors with three changes that keep the lists small:

* *subsumption*: after every product and union, a choice that needs at
  least the next obligations and postponed untils of a choice already
  kept is narrowed to the letters that the kept choice does not read, and
  dropped when no letter is left (the subsumption rule of tableau
  translations).  Choices are processed by increasing obligation sets,
  so the smaller ones are kept first.  Products with a list of at most
  one choice are not subsumed, since they rarely make choices comparable;
* *context*: when an obligation is expanded, choices and partial products
  that read no letter the obligations already multiplied allow are
  dropped inside the expansion;
* *obligation masks*: the next obligations and postponed untils of a
  choice are bit masks over a table of the formulas the state can produce
  (`cands`), so that the subsumption test is a bit operation.  Formulas
  outside the table (those the SERE operators create) are kept in lists.

`Proof/Succs.lean` proves that every computed choice is backed, on each
of its letters, by a product choice that needs no more, and that every
product choice is matched, on each of its letters, by a computed choice
that needs no more.  That is all the tableau proofs use.
-/

import Ltl2tgba.Impl.Tableau

namespace Ltl2tgba

/-- Equality of formulas that first compares pointers, at every level of
the two terms.  Obligations are mostly shared subterms of the input
formula, so equal obligations are usually the same object. -/
def Nnf.fastDecEq (a b : Nnf) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a, b with
    | .and a1 a2, .and b1 b2 =>
        match Nnf.fastDecEq a1 b1, Nnf.fastDecEq a2 b2 with
        | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
        | isFalse h, _ => isFalse fun e => by cases e; exact h rfl
        | _, isFalse h => isFalse fun e => by cases e; exact h rfl
    | .or a1 a2, .or b1 b2 =>
        match Nnf.fastDecEq a1 b1, Nnf.fastDecEq a2 b2 with
        | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
        | isFalse h, _ => isFalse fun e => by cases e; exact h rfl
        | _, isFalse h => isFalse fun e => by cases e; exact h rfl
    | .U a1 a2, .U b1 b2 =>
        match Nnf.fastDecEq a1 b1, Nnf.fastDecEq a2 b2 with
        | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
        | isFalse h, _ => isFalse fun e => by cases e; exact h rfl
        | _, isFalse h => isFalse fun e => by cases e; exact h rfl
    | .R a1 a2, .R b1 b2 =>
        match Nnf.fastDecEq a1 b1, Nnf.fastDecEq a2 b2 with
        | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
        | isFalse h, _ => isFalse fun e => by cases e; exact h rfl
        | _, isFalse h => isFalse fun e => by cases e; exact h rfl
    | .next a1, .next b1 =>
        match Nnf.fastDecEq a1 b1 with
        | isTrue h1 => isTrue (by rw [h1])
        | isFalse h => isFalse fun e => by cases e; exact h rfl
    | a, b => inferInstanceAs (Decidable (a = b))

/-- Equality test with `Nnf.fastDecEq`. -/
def Nnf.feq (a b : Nnf) : Bool := @decide (a = b) (Nnf.fastDecEq a b)

/-- Membership test with `Nnf.feq`. -/
def memF (x : Nnf) (l : List Nnf) : Bool := l.any fun y => x.feq y

/-! ## Obligation masks -/

/-- The formulas that the expansion of `f` can put into a next state or
postpone, apart from those of the SERE operators. -/
def cands : Nnf → List Nnf
  | .and a b | .or a b => cands a ++ cands b
  | .next a => a :: cands a
  | f@(.U a b) | f@(.R a b) => f :: (cands a ++ cands b)
  | _ => []

/-- The position of the first occurrence of `f` in a table. -/
def idxOf (f : Nnf) : List Nnf → Option Nat
  | [] => none
  | g :: gs => if f.feq g then some 0 else (idxOf f gs).map (· + 1)

/-- The formulas of a table selected by a bit mask. -/
def ofMask : List Nnf → Nat → List Nnf
  | [], _ => []
  | f :: fs, m => if m % 2 = 1 then f :: ofMask fs (m / 2) else ofMask fs (m / 2)

/-- A set of formulas: a mask over the table and a list of other
formulas. -/
structure Key where
  mask : Nat
  extra : List Nnf
  deriving Inhabited

/-- The empty set. -/
def Key.empty : Key := ⟨0, []⟩

/-- Add a formula to a set. -/
def Key.add (tbl : List Nnf) (k : Key) (f : Nnf) : Key :=
  match idxOf f tbl with
  | some i => ⟨k.mask ||| 2 ^ i, k.extra⟩
  | none => ⟨k.mask, f :: k.extra⟩

/-- The set of a list of formulas. -/
def Key.ofList (tbl : List Nnf) (l : List Nnf) : Key := l.foldl (Key.add tbl) Key.empty

/-- Union. -/
def Key.union (a b : Key) : Key := ⟨a.mask ||| b.mask, a.extra ++ b.extra⟩

/-- Inclusion test.  It may answer `false` for included sets whose
formulas are stored differently; that only loses reductions. -/
def Key.sub (a b : Key) : Bool :=
  a.mask &&& b.mask == a.mask && a.extra.all (memF · b.extra)

/-- The formulas of a set. -/
def Key.toList (tbl : List Nnf) (k : Key) : List Nnf := ofMask tbl k.mask ++ k.extra

/-- A choice with obligation sets as keys. -/
structure IChoice where
  label : Bdd
  next : Key
  pending : Key
  deriving Inhabited

/-- The choice an `IChoice` stands for. -/
def IChoice.toChoice (tbl : List Nnf) (c : IChoice) : Choice :=
  ⟨c.label, c.next.toList tbl, c.pending.toList tbl⟩

/-- The `IChoice` of a choice. -/
def IChoice.ofChoice (tbl : List Nnf) (c : Choice) : IChoice :=
  ⟨c.label, Key.ofList tbl c.next, Key.ofList tbl c.pending⟩

/-- `c` needs no more than `d`. -/
def IChoice.le (c d : IChoice) : Bool := c.next.sub d.next && c.pending.sub d.pending

/-- Meet two sets of obligations at once. -/
def IChoice.conj (c d : IChoice) : IChoice :=
  ⟨c.label.and d.label, c.next.union d.next, c.pending.union d.pending⟩

/-- A sort key: a choice that needs no more than another comes first. -/
def IChoice.weight (c : IChoice) : Nat :=
  c.next.mask + c.pending.mask + c.next.extra.length + c.pending.extra.length

/-- All pairwise conjunctions whose label is not syntactically false. -/
def iproduct (l1 l2 : List IChoice) : List IChoice :=
  l1.flatMap fun c => (l2.map c.conj).filter fun d => d.label ≠ .ff

/-! ## Subsumption -/

/-- Add a kept choice, merging it into one with the same obligations. -/
def insertKey (d : IChoice) : List IChoice → List IChoice
  | [] => [d]
  | c :: cs =>
      if c.le d && d.le c then ⟨c.label.or d.label, c.next, c.pending⟩ :: cs
      else c :: insertKey d cs

/-- Remove from `lab` the letters of kept choice `c` when `c` needs no
more than `d`. -/
def narrow (d : IChoice) (lab : Bdd) (c : IChoice) : Bdd :=
  if lab = .ff then .ff else if c.le d then lab.andNot c.label else lab

/-- Keep choice `d`, narrowed to the letters on which no kept choice that
needs no more applies. -/
def subsumeStep (kept : List IChoice) (d : IChoice) : List IChoice :=
  let lab := kept.foldl (narrow d) d.label
  if lab = .ff then kept else insertKey ⟨lab, d.next, d.pending⟩ kept

/-- Subsumption over a list, smallest choices first. -/
def subsume (l : List IChoice) : List IChoice :=
  (l.mergeSort fun a b => a.weight ≤ b.weight).foldl subsumeStep []

/-! ## Expansion -/

/-- Drop the choices that read no letter of `ctx`. -/
def restrict (ctx : Bdd) (l : List IChoice) : List IChoice :=
  l.filter fun c => c.label.and ctx ≠ .ff

/-- The pairwise conjunctions that read some letter of `ctx`. -/
def cproduct (ctx : Bdd) (l1 l2 : List IChoice) : List IChoice :=
  l1.flatMap fun c => (l2.map c.conj).filter fun d => d.label.and ctx ≠ .ff

/-- The choices for one obligation (as `expand`), without those that read
no letter of `ctx`, with subsumption.  The SERE operators use `expand`. -/
def fexpand (tbl : List Nnf) (live : NSere → Bool) (markAll : Bool) (ctx : Bdd) :
    Nnf → List IChoice
  | .tt => restrict ctx [⟨.tt, Key.empty, Key.empty⟩]
  | .ff => []
  | .lit p b => restrict ctx [⟨Bdd.lit p b, Key.empty, Key.empty⟩]
  | .and a b =>
      let la := fexpand tbl live markAll ctx a
      let lb := fexpand tbl live markAll ctx b
      if la.length ≤ 1 || lb.length ≤ 1 then cproduct ctx la lb else subsume (cproduct ctx la lb)
  | .or a b => subsume (fexpand tbl live markAll ctx a ++ fexpand tbl live markAll ctx b)
  | .next a => restrict ctx [⟨.tt, Key.empty.add tbl a, Key.empty⟩]
  | f@(.U a b) =>
      subsume (fexpand tbl live markAll ctx b ++ (fexpand tbl live markAll ctx a).map fun c =>
        ⟨c.label, c.next.add tbl f, c.pending.add tbl f⟩)
  | f@(.R a b) =>
      subsume (cproduct ctx (fexpand tbl live markAll ctx b)
        (fexpand tbl live markAll ctx a ++
          restrict ctx [⟨.tt, Key.empty.add tbl f, Key.empty⟩]))
  | f => subsume (restrict ctx ((expand live markAll f).map (IChoice.ofChoice tbl)))

/-- The letters some choice of a list reads. -/
def anyLabel (l : List IChoice) : Bdd := l.foldl (fun (b : Bdd) c => b.or c.label) .ff

/-- Multiply the choices so far with those of one more obligation. -/
def succStep (tbl : List Nnf) (live : NSere → Bool) (ma : Bool) (acc : List IChoice)
    (ψ : Nnf) : List IChoice :=
  let e := fexpand tbl live ma (anyLabel acc) ψ
  if e.length ≤ 1 then iproduct acc e else subsume (iproduct acc e)

/-- The successors of a state: the choices, with next states in canonical
form, merged when they lead to the same state with the same postponed
untils. -/
def succs (live : NSere → Bool) (Y : List Nnf) : List Choice :=
  let ma := !(hasMarked Y)
  let tbl := Y.flatMap cands
  let raw := Y.foldl (succStep tbl live ma) [⟨.tt, Key.empty, Key.empty⟩]
  mergeChoices (raw.map fun c =>
    ⟨c.label, reduceState (c.next.toList tbl), canon (c.pending.toList tbl)⟩)

end Ltl2tgba
