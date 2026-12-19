/-
Module: Implementation — the tableau step

A state of the generalized Büchi automaton is a list of NNF formulas, read
as their conjunction: the obligations the rest of the word must satisfy.
One step expands every obligation into *choices* (Couvreur's FM
construction, `spot/twaalgos/ltl2tgba_fm.cc`, without the BDD encoding of
next states):

* a choice has a label (the letter must satisfy it), the obligations for
  the next position, and the untils it *postpones*;
* `a U b` is fulfilled now (`b`) or postponed (`a`, and `a U b` again
  next); `a R b` needs `b` now and either `a` now or `a R b` again next.

The acceptance set of an until contains the transitions that do not
postpone it.  An accepting run therefore cannot postpone an until forever.

SERE obligations are unrolled with partial derivatives (`Impl/Sere.lean`):
`{r}<>-> f` continues with `{r'}<>-> f`, or ends where a derivative
accepts the empty word and `f` holds; `{r}[]-> f` continues with *every*
derivative; the closures follow the derivatives that some finite word can
still complete (`live`).  For `{r}<>-> f` and `{r}`, `r'` is the
disjunction of the live residuals that share a label (`byLabel`): one
choice per label instead of one per residual, which keeps the number of
choices from multiplying when several such obligations over fused SEREs
(`a[*]:a[*]:…`, with one residual per copy) are active at once.  The two
eventualities, `{r}<>-> f` and `!{r}`, change formula as they are
postponed, so per-formula acceptance sets do not work for them; instead
they use a breakpoint construction, as Spot's `ltl2tgba_fm.cc` does with
its "marked" formulas: at a state without marked formulas every
postponed eventuality becomes marked, marks are inherited by the
derivatives, and one extra acceptance set contains the transitions into
states without marked formulas.

Next-state lists are put in a canonical order, conjunctions are split, and
an obligation that another obligation of the same state imposes anyway
is dropped (e.g. `F a` next to `G F a`, see `Nnf.nowParts`).  Choices with
the same next state and the same postponed untils are merged by `or`-ing
their labels when the two sides of a disjunction are expanded (which
avoids enumerating the disjunctive normal form of Boolean subformulas).

`expand` is the specification of the step.  The successors of a state are
computed by `succs` in `Impl/Succs.lean`, which avoids multiplying out the
choice lists.
-/

import Ltl2tgba.Impl.Nnf
import Ltl2tgba.Impl.Bdd

namespace Ltl2tgba

namespace Nnf

/-- Formula size, used to process larger obligations first. -/
def size : Nnf → Nat
  | .tt | .ff | .lit _ _ => 1
  | .and a b | .or a b | .U a b | .R a b => a.size + b.size + 1
  | .next a => a.size + 1
  | .econcat _ _ f | .uconcat _ f => f.size + 2
  | .closure _ | .nclosure _ _ => 2

/-- A total order on formulas (structural), used only to put state lists
in a canonical order. -/
def cmp : Nnf → Nnf → Ordering
  | .tt, .tt => .eq
  | .tt, _ => .lt
  | _, .tt => .gt
  | .ff, .ff => .eq
  | .ff, _ => .lt
  | _, .ff => .gt
  | .lit p a, .lit q b => (compare p q).then (compare a b)
  | .lit .., _ => .lt
  | _, .lit .. => .gt
  | .next a, .next b => cmp a b
  | .next _, _ => .lt
  | _, .next _ => .gt
  | .and a b, .and c d => (cmp a c).then (cmp b d)
  | .and .., _ => .lt
  | _, .and .. => .gt
  | .or a b, .or c d => (cmp a c).then (cmp b d)
  | .or .., _ => .lt
  | _, .or .. => .gt
  | .U a b, .U c d => (cmp a c).then (cmp b d)
  | .U .., _ => .lt
  | _, .U .. => .gt
  | .R a b, .R c d => (cmp a c).then (cmp b d)
  | .R .., _ => .lt
  | _, .R .. => .gt
  | a, b => compare (hash a) (hash b)

/-- The obligations a formula imposes on the current position whatever
choice is made for it: itself, both sides of `&`, and the right side of
`R` (`a R b` requires `b` now).  A run that meets `g` meets each of
these, which is why a state may drop an obligation listed here for
another of its obligations. -/
def nowParts : Nnf → List Nnf
  | .and a b => .and a b :: (nowParts a ++ nowParts b)
  | .R a b => .R a b :: nowParts b
  | f => [f]

end Nnf

/-- Remove adjacent duplicates. -/
def dedupAdj : List Nnf → List Nnf
  | [] => []
  | [a] => [a]
  | a :: b :: l => if a = b then dedupAdj (b :: l) else a :: dedupAdj (b :: l)

/-- Canonical order without duplicates. -/
def canon (l : List Nnf) : List Nnf :=
  dedupAdj (l.mergeSort fun a b => Nnf.cmp a b != .gt)

/-- Keep, largest first, the obligations that are not already among the
`nowParts` of a kept obligation. -/
def keepUnimplied (l : List Nnf) : List Nnf :=
  l.foldl (fun kept f => if kept.any (fun g => (Nnf.nowParts g).contains f) then kept
    else kept ++ [f]) []

/-- Split top-level conjunctions into separate obligations. -/
def conjuncts : Nnf → List Nnf
  | .and a b => conjuncts a ++ conjuncts b
  | f => [f]

/-- The canonical next state of a list of obligations. -/
def reduceState (l : List Nnf) : List Nnf :=
  canon (keepUnimplied
    ((canon ((l.flatMap conjuncts).filter (· ≠ .tt))).mergeSort fun a b => b.size ≤ a.size))

/-- One way of meeting obligations at the current position. -/
structure Choice where
  label : Bdd
  next : List Nnf
  pending : List Nnf
  deriving Repr, Inhabited, DecidableEq

/-- Meet two sets of obligations at once. -/
def Choice.conj (c d : Choice) : Choice :=
  ⟨c.label.and d.label, c.next ++ d.next, c.pending ++ d.pending⟩

/-- All pairwise conjunctions whose label is not syntactically false. -/
def product (l1 l2 : List Choice) : List Choice :=
  l1.flatMap fun c => (l2.map c.conj).filter fun d => d.label ≠ .ff

/-- Add a choice, merging it with one that has the same next state and
postponed untils. -/
def insertChoice (c : Choice) : List Choice → List Choice
  | [] => [c]
  | d :: ds =>
      if d.next = c.next ∧ d.pending = c.pending then
        ⟨d.label.or c.label, d.next, d.pending⟩ :: ds
      else d :: insertChoice c ds

/-- Merge choices with equal next state and postponed untils. -/
def mergeChoices (l : List Choice) : List Choice :=
  l.foldl (fun acc c => insertChoice c acc) []

/-- Derivatives grouped by label: for each label (in order of first
occurrence), the disjunction of the residuals that carry it.  A word
continues one of the residuals iff it continues the group, so an
obligation over a SERE needs one choice per label instead of one per
residual. -/
def byLabel (ys : List (Bdd × NSere)) : List (Bdd × NSere) :=
  (ys.map Prod.fst).eraseDups.map fun l =>
    (l, NSere.orList (NSere.dedup ((ys.filter fun x => x.1 = l).map Prod.snd)))

/-- The choices for one obligation.  `live` tells which SEREs some finite
word matches; `markAll` is set at states without marked formulas. -/
def expand (live : NSere → Bool) (markAll : Bool) : Nnf → List Choice
  | .tt => [⟨.tt, [], []⟩]
  | .ff => []
  | .lit p b => [⟨Bdd.lit p b, [], []⟩]
  | .and a b => product (expand live markAll a) (expand live markAll b)
  | .or a b => mergeChoices (expand live markAll a ++ expand live markAll b)
  | .next a => [⟨.tt, [a], []⟩]
  | .U a b =>
      expand live markAll b ++ (expand live markAll a).map fun c =>
        ⟨c.label, .U a b :: c.next, .U a b :: c.pending⟩
  | .R a b =>
      product (expand live markAll b) (expand live markAll a ++ [⟨.tt, [.R a b], []⟩])
  | .econcat m r f =>
      (r.pd.flatMap fun x =>
        if x.2.nullable then product [⟨x.1, [], []⟩] (expand live markAll f) else []) ++
      (byLabel (r.pd.filter fun x => live x.2)).map fun y =>
        ⟨y.1, [.econcat (m || markAll) y.2 f], []⟩
  | .uconcat r f =>
      r.pd.foldl (fun acc x => product acc
        (⟨x.1.not, [], []⟩ ::
          product [⟨x.1, if live x.2 then [.uconcat x.2 f] else [], []⟩]
            (if x.2.nullable then expand live markAll f else [⟨.tt, [], []⟩])))
        [⟨.tt, [], []⟩]
  | .closure r =>
      (r.pd.filterMap fun x => if x.2.nullable then some ⟨x.1, [], []⟩ else none) ++
      (byLabel (r.pd.filter fun x => !x.2.nullable && live x.2)).map fun y =>
        ⟨y.1, [.closure y.2], []⟩
  | .nclosure m r =>
      r.pd.foldl (fun acc x => product acc
        (⟨x.1.not, [], []⟩ ::
          (if x.2.nullable then []
           else if live x.2 then [⟨x.1, [.nclosure (m || markAll) x.2], []⟩]
           else [⟨x.1, [], []⟩])))
        [⟨.tt, [], []⟩]

/-- The derivatives whose liveness `expand` may consult for a formula. -/
def queries : Nnf → List NSere
  | .and a b | .or a b | .U a b | .R a b => queries a ++ queries b
  | .econcat _ r f | .uconcat r f => r.pd.map Prod.snd ++ queries f
  | .closure r | .nclosure _ r => r.pd.map Prod.snd
  | _ => []

/-- Whether the formula has eventualities over SEREs. -/
def hasSereEv (ψ : Nnf) : Bool := (Nnf.subs ψ).any Nnf.isSereEv

/-- Whether a state has a marked formula. -/
def hasMarked (Y : List Nnf) : Bool :=
  Y.any fun g => (Nnf.subs g).any Nnf.isMarked

/-- The untils among the subformulas of `φ`: one acceptance set each. -/
def untilsOf (φ : Nnf) : List Nnf :=
  canon ((Nnf.subs φ).filter Nnf.isUntil)

/-- The acceptance marks of a choice: the sets of the untils it does not
postpone. -/
def marksOf (accs : List Nnf) (pending : List Nnf) : List Nat :=
  (List.range accs.length).filter fun j =>
    match accs[j]? with
    | some u => !(pending.contains u)
    | none => false

end Ltl2tgba
