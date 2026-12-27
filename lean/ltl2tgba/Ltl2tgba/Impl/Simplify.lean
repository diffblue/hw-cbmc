/-
Module: Implementation — implication-based formula simplification

A rewriter on NNF formulas that runs between two `xpush` passes, before
the tableau.  It ports two families of rules of Spot's simplifier
(`spot/tl/simplify.cc`), the ones that carry the gain of `ltlfilt -r3`
on our benchmarks (`doc/optimisation.md`):

* *Grouping in conjunctions and disjunctions* (part of Spot's "basics"):
  `G a & G b = G (a & b)`, `F G a & F G b = F G (a & b)`,
  `F a | F b = F (a | b)`, `G F a | G F b = G F (a | b)`,
  `X a & X b = X (a & b)`, `X a | X b = X (a | b)`,
  `(a U b) & (c U b) = (a & c) U b`, `(a R b) & (a R c) = a R (b & c)`,
  `(a U b) | (a U c) = a U (b | c)`, `(a R b) | (c R b) = (a | c) R b`.
  Suspendable conjuncts join a `G` conjunct (`G a & q = G (a & q)`), and in
  a disjunction of `F` formulas and suspendable formulas these join the
  `F` (`F a | q = F (a | q)`).
* *The rules for `F` and `G`* (also "basics"): `F (F a | X u | G (b | v) |
  c) = F (a | u | G b | v | c)`, `F G (a & X b & G c) = F G (a & b & c)`,
  `F G (a & e) = F G a & G e`, `G (G a & X e & F (b & e') & c) =
  G (a & e & F b & e' & c)`, `G F (a | X b | F c) = G F (a | b | c)`,
  `G F (a & e) = G (F a & e)`, `G F (a & u) = G F a & F u`, for eventual
  `e`, `e'` and universal `u`, `v`.
* *Syntactic implication* (Spot's "synt-impl"; Somenzi and Bloem, CAV
  2000): `impl f g` is a sufficient syntactic test for `f ⇒ g`, following
  the table of Spot's `doc/tl/tl.pdf`.  It drops a conjunct implied by
  another one and a disjunct that implies another one, replaces a
  conjunction by `0` when one conjunct implies the negation of another and
  a disjunction by `1` in the dual case, and rewrites `a U b = b` when
  `a ⇒ b`, `a U b = F b` when `¬a ⇒ b` or when `a` is eventual and `b ⇒ a`,
  `a U (c U d) = c U d` when `a ⇒ c`, `a U (c U d) = a U d` when `c ⇒ a`,
  `(c U d) U b = d U b` when `c ⇒ b`, `(c U d) U b = (c U d) | b` when
  `d ⇒ b`, and the dual rules for release.

Spot's `G (a | q) = G a | q` for a suspendable `q` was tried and left out:
it made some automata larger and none smaller on the random formulas.

`impl` makes at most `implBudget` recursive calls per query (the budget is
threaded through the recursion), and is not called on pairs larger than
`implMaxSize` nodes or on lists of more than `implMaxLen` operands, so its
cost stays bounded on large formulas.  One pass (`simpRec`) rewrites every
node once, bottom-up, and treats a nest of conjunctions or disjunctions as
one list; `simplify` repeats passes until nothing changes, at most
`simplifyFuel` times.

`Proof/Simplify.lean` proves that every rule keeps the meaning.  As in
`xpush`, a rule may drop a proposition; the proposition list of
`translate` is computed before the rewrite.
-/

import Ltl2tgba.Impl.XPush

namespace Ltl2tgba
namespace Nnf

/-- The number of nodes of a formula. -/
def sz : Nnf → Nat
  | .and a b | .or a b | .U a b | .R a b => a.sz + b.sz + 1
  | .next a | .econcat _ _ a | .uconcat _ a => a.sz + 1
  | _ => 1

/-- The negation of a formula, in NNF. -/
def neg : Nnf → Nnf
  | .tt => .ff
  | .ff => .tt
  | .lit p b => .lit p (!b)
  | .and a b => .or (neg a) (neg b)
  | .or a b => .and (neg a) (neg b)
  | .next a => .next (neg a)
  | .U a b => .R (neg a) (neg b)
  | .R a b => .U (neg a) (neg b)
  | .econcat _ r f => .uconcat r (neg f)
  | .uconcat r f => .econcat false r (neg f)
  | .closure r => .nclosure false r
  | .nclosure _ r => .closure r

/-! ## Syntactic implication with a call budget -/

/-- A budgeted test: from a budget, a result and the remaining budget. -/
abbrev BTest := Nat → Bool × Nat

/-- `x || y`, with `y` only run when `x` fails. -/
@[inline] def orT (x y : BTest) : BTest := fun n =>
  let r := x n
  if r.1 then r else y r.2

/-- `x && y`, with `y` only run when `x` succeeds. -/
@[inline] def andT (x y : BTest) : BTest := fun n =>
  let r := x n
  if r.1 then y r.2 else r

/-- A constant test. -/
@[inline] def constT (b : Bool) : BTest := fun n => (b, n)

/-- `X a ⇒ X b` when `a ⇒ b`. -/
@[inline] def implNextNext (rec : Nnf → Nnf → BTest) (a : Nnf) : Nnf → BTest
  | .next b => rec a b
  | _ => constT false

/-- `a U b ⇒ c U d` when `a ⇒ c` and `b ⇒ d`; `a U b ⇒ c R d` when
`a ⇒ d`, `b ⇒ c` and `b ⇒ d`. -/
@[inline] def implUntilTemp (rec : Nnf → Nnf → BTest) (a b : Nnf) : Nnf → BTest
  | .U c d => andT (rec a c) (rec b d)
  | .R c d => andT (rec a d) (andT (rec b c) (rec b d))
  | _ => constT false

/-- `a R b ⇒ c R d` when `a ⇒ c` and `b ⇒ d`. -/
@[inline] def implReleaseRelease (rec : Nnf → Nnf → BTest) (a b : Nnf) : Nnf → BTest
  | .R c d => andT (rec a c) (rec b d)
  | _ => constT false

/-- The rules of the implication table that follow the operator of the
left formula. -/
@[inline] def implLeft (rec : Nnf → Nnf → BTest) (f g : Nnf) : BTest :=
  match f with
  | .next a => orT (andT (constT (isEv g)) (rec a g)) (implNextNext rec a g)
  | .U a b =>
      orT (andT (constT (isEv g)) (rec b g))
        (orT (implUntilTemp rec a b g) (andT (rec a g) (rec b g)))
  | .R a b => orT (implReleaseRelease rec a b g) (rec b g)
  | .and a b => orT (rec a g) (rec b g)
  | .or a b => andT (rec a g) (rec b g)
  | _ => constT false

/-- The rules of the implication table that follow the operator of the
right formula. -/
@[inline] def implRight (rec : Nnf → Nnf → BTest) (f g : Nnf) : BTest :=
  match g with
  | .U _ d => rec f d
  | .R c d => orT (andT (rec f c) (rec f d)) (andT (constT (isUn f)) (rec f d))
  | .next c => andT (constT (isUn f)) (rec f c)
  | .and c d => andT (rec f c) (rec f d)
  | .or c d => orT (rec f c) (rec f d)
  | _ => constT false

/-- The rules of the implication table, with `rec` for the recursive
queries. -/
@[inline] def implStep (rec : Nnf → Nnf → BTest) (f g : Nnf) : BTest :=
  orT (implLeft rec f g) (implRight rec f g)

/-- Whether the implication is decided without recursion. -/
def implBase (f g : Nnf) : Option Bool :=
  if f = g then some true
  else match f, g with
    | .ff, _ => some true
    | _, .tt => some true
    | .lit _ _, .lit _ _ => some false
    | _, _ => none

/-- `impl n f g`: a syntactic test for `f ⇒ g` with budget `n`; each
query uses one unit. -/
def implB (n : Nat) (f g : Nnf) : Bool × Nat :=
  match n with
  | 0 => (false, 0)
  | n + 1 =>
    match implBase f g with
    | some b => (b, n)
    | none => implStep (fun a b m => implB (min m n) a b) f g n
termination_by n
decreasing_by omega

/-- The largest pair `impl` is called on. -/
def implMaxSize : Nat := 96

/-- The budget of one implication query. -/
def implBudget : Nat := 256

/-- The syntactic implication test used by the rewriter. -/
def impl (f g : Nnf) : Bool :=
  if f.sz + g.sz ≤ implMaxSize then (implB implBudget f g).1 else f = g

/-! ## Conjunction and disjunction lists -/

/-- The operands of a nest of conjunctions. -/
def andLeaves : Nnf → List Nnf
  | .and a b => andLeaves a ++ andLeaves b
  | f => [f]

/-- The operands of a nest of disjunctions. -/
def orLeaves : Nnf → List Nnf
  | .or a b => orLeaves a ++ orLeaves b
  | f => [f]

/-- The conjunction of a list, nested to the left as the parser nests
`a & b & c`. -/
def conj : List Nnf → Nnf
  | [] => .tt
  | a :: l => l.foldl mkAnd a

/-- The disjunction of a list, nested to the left. -/
def disj : List Nnf → Nnf
  | [] => .ff
  | a :: l => l.foldl mkOr a

/-- The longest list on which the implication rules are tried. -/
def implMaxLen : Nat := 32

/-- Add `x` to a list of conjuncts, unless a kept conjunct implies it;
drop the kept conjuncts that `x` implies. -/
def addConj (kept : List Nnf) (x : Nnf) : List Nnf :=
  if kept.any (fun k => impl k x) then kept
  else kept.filter (fun k => !impl x k) ++ [x]

/-- Add `x` to a list of disjuncts, unless it implies a kept disjunct;
drop the kept disjuncts that imply `x`. -/
def addDisj (kept : List Nnf) (x : Nnf) : List Nnf :=
  if kept.any (fun k => impl x k) then kept
  else kept.filter (fun k => !impl k x) ++ [x]

/-- Some conjunct implies the negation of another. -/
def conjContra (l : List Nnf) : Bool :=
  l.any fun x => l.any fun y => impl x (neg y)

/-- The negation of some disjunct implies another. -/
def disjTaut (l : List Nnf) : Bool :=
  l.any fun x => l.any fun y => impl (neg x) y

/-- The implication rules on a list of conjuncts. -/
def implConj (l : List Nnf) : List Nnf :=
  if l.length ≤ implMaxLen then
    if conjContra l then [.ff] else l.foldl addConj []
  else l

/-- The implication rules on a list of disjuncts. -/
def implDisj (l : List Nnf) : List Nnf :=
  if l.length ≤ implMaxLen then
    if disjTaut l then [.tt] else l.foldl addDisj []
  else l

/-! ## Grouping -/

/-- `G a` gives `a`. -/
def unG : Nnf → Option Nnf
  | .R .ff a => some a
  | _ => none

/-- `F a` gives `a`. -/
def unF : Nnf → Option Nnf
  | .U .tt a => some a
  | _ => none

/-- Two conjuncts as one: `G a & G b = G (a & b)`,
`F G a & F G b = F G (a & b)`, `X a & X b = X (a & b)`,
`(a U b) & (c U b) = (a & c) U b`, `(a R b) & (a R c) = a R (b & c)`. -/
def combAnd : Nnf → Nnf → Option Nnf
  | .R .ff a, .R .ff b => some (mkRelease .ff (mkAnd a b))
  | .U .tt (.R .ff a), .U .tt (.R .ff b) => some (mkUntil .tt (mkRelease .ff (mkAnd a b)))
  | .next a, .next b => some (mkNext (mkAnd a b))
  | .U a b, .U c d => if b = d then some (mkUntil (mkAnd a c) b) else none
  | .R a b, .R c d => if a = c then some (mkRelease a (mkAnd b d)) else none
  | _, _ => none

/-- Two disjuncts as one: `F a | F b = F (a | b)`,
`G F a | G F b = G F (a | b)`, `X a | X b = X (a | b)`,
`(a U b) | (a U c) = a U (b | c)`, `(a R b) | (c R b) = (a | c) R b`. -/
def combOr : Nnf → Nnf → Option Nnf
  | .U .tt a, .U .tt b => some (mkUntil .tt (mkOr a b))
  | .R .ff (.U .tt a), .R .ff (.U .tt b) => some (mkRelease .ff (mkUntil .tt (mkOr a b)))
  | .next a, .next b => some (mkNext (mkOr a b))
  | .U a b, .U c d => if a = c then some (mkUntil a (mkOr b d)) else none
  | .R a b, .R c d => if b = d then some (mkRelease (mkOr a c) b) else none
  | _, _ => none

/-- Add `x` to a list, combined with the first element it combines
with. -/
def insComb (comb : Nnf → Nnf → Option Nnf) : List Nnf → Nnf → List Nnf
  | [], x => [x]
  | y :: l, x =>
    match comb y x with
    | some z => z :: l
    | none => y :: insComb comb l x

/-- Put `q` into the first `G` formula of a list: `G a & q = G (a & q)`. -/
def putG (q : Nnf) : List Nnf → Option (List Nnf)
  | [] => none
  | x :: l =>
    match unG x with
    | some a => some (mkRelease .ff (mkAnd a q) :: l)
    | none => (putG q l).map (x :: ·)

/-- Whether a conjunct joins a `G` conjunct: suspendable and not a `G`
formula itself. -/
def joinsG (x : Nnf) : Bool := isSusp x && (unG x).isNone

/-- Suspendable conjuncts join a `G` conjunct: `G a & q = G (a & q)`. -/
def joinG (l : List Nnf) : List Nnf :=
  let qs := l.filter joinsG
  if qs.isEmpty then l
  else (putG (conj qs) (l.filter fun x => !joinsG x)).getD l

/-- In a disjunction of `F` formulas and suspendable formulas, these join
the `F`: `F a | q = F (a | q)`. -/
def joinF (l : List Nnf) : List Nnf :=
  if l.any (fun x => (unF x).isSome) && l.all (fun x => (unF x).isSome || isSusp x) then
    [mkUntil .tt (disj (l.map fun x => (unF x).getD x))]
  else l

/-! ## The rewriter -/

/-- A conjunction of simplified operands. -/
def sAnd (l : List Nnf) : Nnf :=
  let l := l.flatMap andLeaves
  let l := joinG (l.foldl (insComb combAnd) [])
  conj (implConj (l.flatMap andLeaves))

/-- A disjunction of simplified operands. -/
def sOr (l : List Nnf) : Nnf :=
  let l := l.flatMap orLeaves
  let l := joinF (l.foldl (insComb combOr) [])
  disj (implDisj (l.flatMap orLeaves))

/-- Leading `X` operators removed. -/
def stripX : Nnf → Nnf
  | .next a => stripX a
  | a => a

/-- An operand of a disjunction under `F`: `F (F h | x) = F (h | x)`,
`F (X u | x) = F (u | x)` for a universal `u`. -/
def inF (x : Nnf) : List Nnf :=
  match x with
  | .U .tt h => [h]
  | .next u => if isUn u then [u] else [x]
  | .R .ff g =>
      -- `F (G (a | u) | x) = F (G a | u | x)` for a universal `u`
      let l := orLeaves g
      let us := l.filter isUn
      if us.isEmpty || us.length = l.length then [x]
      else mkRelease .ff (disj (l.filter fun y => !isUn y)) :: us.map stripX
  | _ => [x]

/-- An operand of a conjunction under `G`: `G (G h & x) = G (h & x)`,
`G (X e & x) = G (e & x)` for an eventual `e`. -/
def inG (x : Nnf) : List Nnf :=
  match x with
  | .R .ff h => [h]
  | .next e => if isEv e then [e] else [x]
  | .U .tt g =>
      -- `G (F (a & e) & x) = G (F a & e & x)` for an eventual `e`
      let l := andLeaves g
      let es := l.filter isEv
      if es.isEmpty || es.length = l.length then [x]
      else mkUntil .tt (conj (l.filter fun y => !isEv y)) :: es.map stripX
  | _ => [x]

/-- `X` and `G` stripped from an operand of a conjunction under `F G`. -/
def stripXG : Nnf → Nnf
  | .next a => stripXG a
  | .R a b => if a = .ff then stripXG b else .R a b
  | a => a

/-- `X` and `F` stripped from an operand of a disjunction under `G F`. -/
def stripXF : Nnf → Nnf
  | .next a => stripXF a
  | .U a b => if a = .tt then stripXF b else .U a b
  | a => a

/-- `F c`, with the rules for `F` of Spot's simplifier. -/
def sF (c : Nnf) : Nnf :=
  match c with
  | .or _ _ => mkUntil .tt (disj ((orLeaves c).flatMap inF))
  | .R .ff g =>
      -- `F G (a & X b & G c) = F G (a & b & c)`,
      -- `F G (a & e) = F G a & G e` for an eventual `e`
      let l := (andLeaves g).map stripXG
      let es := l.filter isEv
      if es.isEmpty then mkUntil .tt (mkRelease .ff (conj l))
      else mkAnd (mkUntil .tt (mkRelease .ff (conj (l.filter fun y => !isEv y))))
        (mkRelease .ff (conj es))
  | _ => mkUntil .tt c

/-- `G c`, with the rules for `G` of Spot's simplifier. -/
def sG (c : Nnf) : Nnf :=
  match c with
  | .and _ _ => mkRelease .ff (conj ((andLeaves c).flatMap inG))
  | .U .tt g =>
      -- `G F (a | X b | F c) = G F (a | b | c)`,
      -- `G F (a & u) = G F a & F u` for a universal `u`
      match g with
      | .or _ _ => mkRelease .ff (mkUntil .tt (sOr ((orLeaves g).map stripXF)))
      | _ =>
        let l := andLeaves g
        let es := l.filter isEv
        let us := l.filter isUn
        if !es.isEmpty && es.length < l.length then
          -- `G F (a & e) = G (F a & e)` for an eventual `e`
          mkRelease .ff (mkAnd (mkUntil .tt (conj (l.filter fun y => !isEv y))) (conj es))
        else if us.isEmpty then mkRelease .ff c
        else mkAnd (mkRelease .ff (mkUntil .tt (conj (l.filter fun y => !isUn y))))
          (mkUntil .tt (conj us))
  | _ => mkRelease .ff c

/-- Until with the implication rules. -/
def sUntil (a b : Nnf) : Nnf :=
  if a = .tt then sF b
  else if impl a b then b
  else if impl (neg a) b || (isEv a && impl b a) then mkUntil .tt b
  else match a, b with
    | _, .U c d =>
        if impl a c then b
        else if impl c a then mkUntil a d
        else mkUntil a b
    | .U c d, _ =>
        if impl c b then mkUntil d b
        else if impl d b then mkOr a b
        else mkUntil a b
    | _, _ => mkUntil a b

/-- Release with the implication rules. -/
def sRelease (a b : Nnf) : Nnf :=
  if a = .ff then sG b
  else if impl b a then b
  else if impl b (neg a) || (isUn a && impl a b) then mkRelease .ff b
  else match a, b with
    | _, .R c d =>
        if impl c a then b
        else if impl a c then mkRelease a d
        else mkRelease a b
    | .R c d, _ =>
        if impl b c then mkRelease d b
        else if impl d b then mkRelease (mkAnd c d) b
        else mkRelease a b
    | _, _ => mkRelease a b

/-- One bottom-up pass, with fuel for the depth. -/
def simpRec : Nat → Nnf → Nnf
  | 0, f => f
  | n + 1, .and a b => sAnd ((andLeaves (.and a b)).map (simpRec n))
  | n + 1, .or a b => sOr ((orLeaves (.or a b)).map (simpRec n))
  | n + 1, .next a => mkNext (simpRec n a)
  | n + 1, .U a b => sUntil (simpRec n a) (simpRec n b)
  | n + 1, .R a b => sRelease (simpRec n a) (simpRec n b)
  | n + 1, .econcat m r f => .econcat m r (simpRec n f)
  | n + 1, .uconcat r f => .uconcat r (simpRec n f)
  | _ + 1, f => f

/-- Passes until nothing changes, at most `n` of them. -/
def simpIter : Nat → Nnf → Nnf
  | 0, f => f
  | n + 1, f => let g := simpRec f.sz f; if g = f then f else simpIter n g

end Nnf

/-- The most passes `simplify` makes. -/
def simplifyFuel : Nat := 8

/-- The simplifier: one pass with enough fuel for every node.  The rules
never introduce a marked eventuality of the breakpoint construction; the
result is checked for one anyway, so that this needs no proof. -/
def simplify (f : Nnf) : Nnf :=
  let g := Nnf.simpIter simplifyFuel f
  if (Nnf.subs g).any Nnf.isMarked then f else g

end Ltl2tgba
