/-
Module: Front end — Spot's representation and names of acceptance conditions

Spot names and prints an acceptance condition from its own representation
(`acc_cond::acc_code`, `spot/twa/acc.hh` and `spot/twa/acc.cc` in Spot
2.16.3), and that representation depends on how the condition was built:
Spot merges `Inf(i)&Inf(j)` into one term `Inf({i,j})` and `Fin(i)|Fin(j)`
into `Fin({i,j})`, and flattens nested conjunctions and disjunctions.  So
that our HOA `acc-name:` line and the escapes `%g` and `%[…]g` say what
Spot says on our automata (`autfilt` reading our HOA), this module
rebuilds Spot's representation from the `Acceptance:` text our printer
writes, in the order in which Spot's HOA parser combines the operands,
and ports Spot's printer (`print_code`) and its classification
(`is_generalized_buchi`, `is_rabin`, `is_streett`, `is_generalized_rabin`,
`is_generalized_streett`, `is_parity`, `is_rabin_like`, `is_streett_like`,
`acc_cond::name`).

The code is an array of 32-bit words in reverse Polish order, as in Spot:
a term is a mark word (the bit set) followed by an operator word
(`op + 256 * size`, where `size` counts the words of the subtree below
it).  Spot's checks read words at the positions they expect; they read
them the same way here, so a mark word read as an operator gives the same
answer.  This file is trusted and tested against Spot.
-/

import Ltl2tgba.Spec.Omega

namespace Ltl2tgba
namespace SpotAcc

/-- Spot's `acc_code`: words in reverse Polish order. -/
abbrev Code := Array Nat

/-- Spot's `acc_op` values. -/
def opInf : Nat := 0
def opFin : Nat := 1
def opInfNeg : Nat := 2
def opFinNeg : Nat := 3
def opAnd : Nat := 4
def opOr : Nat := 5

/-- An operator word. -/
def mkOp (op size : Nat) : Nat := op + 256 * size

/-- The operator of word `i` (`sub.op`, 8 bits). -/
def opAt (c : Code) (i : Nat) : Nat := c.getD i 0 % 256

/-- The subtree size of word `i` (`sub.size`, 24 bits). -/
def sizeAt (c : Code) (i : Nat) : Nat := (c.getD i 0 / 256) % 16777216

/-- Word `i` as a mark set. -/
def markAt (c : Code) (i : Nat) : Nat := c.getD i 0

/-- The sets of a mark, in increasing order (Spot has at most 32). -/
def setsOf (m : Nat) : List Nat := (List.range 32).filter m.testBit

/-- The number of sets in a mark. -/
def count (m : Nat) : Nat := (setsOf m).length

/-- `mark_t::max_set()`: the highest set plus one, 0 for none. -/
def maxSet (m : Nat) : Nat := ((setsOf m).getLast?.map (· + 1)).getD 0

/-- `Inf(m)`, `Fin(m)`, `t` (empty), `f` (`Fin({})`). -/
def inf (m : Nat) : Code := #[m, mkOp opInf 1]
def fin (m : Nat) : Code := #[m, mkOp opFin 1]
def tt : Code := #[]
def ff : Code := fin 0

/-- `acc_code::is_t()`: empty, or `Inf({})`. -/
def isT (c : Code) : Bool :=
  c.size == 0 || (opAt c (c.size - 1) == opInf && markAt c (c.size - 2) == 0)

/-- `acc_code::is_f()`: `Fin({})`. -/
def isF (c : Code) : Bool :=
  c.size > 1 && opAt c (c.size - 1) == opFin && markAt c (c.size - 2) == 0

/-- The mark word of the first child with operator `op`, scanning the
children of an operator from position `pos` down to `start` (exclusive),
as `operator&=` and `operator|=` do. -/
def findTerm (c : Code) (op start : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, pos =>
    if pos ≤ start then none
    else if opAt c pos == op then some (pos - 1)
    else if pos < sizeAt c pos + 1 then none
    else findTerm c op start fuel (pos - (sizeAt c pos + 1))

/-- The common part of `operator&=` (`top` is `And`, terms `Inf`) and
`operator|=` (`Or`, `Fin`) when neither side is `t` or `f`: merge two
terms, or flatten both sides under one `top`, merging the last term of
each side. -/
def combine (top term termNeg : Nat) (l r : Code) : Code :=
  let s := l.size - 1
  let rs := r.size - 1
  if (opAt l s == term && opAt r rs == term) || (opAt l s == termNeg && opAt r rs == termNeg) then
    l.set! (s - 1) (markAt l (s - 1) ||| markAt r (rs - 1))
  else
    let (l', li) :=
      if opAt l s == top then (l.pop, findTerm l term (s - sizeAt l s) l.size (s - 1))
      else if opAt l s == term then (l, some (s - 1))
      else (l, none)
    let (rend, ri) :=
      if opAt r rs == top then (rs - 1, findTerm r term 0 r.size (rs - 1))
      else (rs, if opAt r rs == term then some (rs - 1) else none)
    let (l', carry) := match li, ri with
      | some i, some _ => (l'.extract 0 i ++ l'.extract (i + 2) l'.size, markAt l' i)
      | _, _ => (l', 0)
    let sz := l'.size
    let l' := l' ++ r.extract 0 (rend + 1)
    let l' := match ri with
      | some j => if carry != 0 then l'.modify (sz + j) (· ||| carry) else l'
      | none => l'
    l'.push (mkOp top l'.size)

/-- `l &= r`. -/
def andC (l r : Code) : Code :=
  if isT l || isF r then r
  else if isF l || isT r then l
  else combine opAnd opInf opInfNeg l r

/-- `l |= r`. -/
def orC (l r : Code) : Code :=
  if isT l || isF r then l
  else if isF l || isT r then r
  else combine opOr opFin opFinNeg l r

/-- The operands of nested disjunctions. -/
def orItems : AccCond → List AccCond
  | .or a b => orItems a ++ orItems b
  | c => [c]

/-- The operands of nested conjunctions. -/
def andItems : AccCond → List AccCond
  | .and a b => andItems a ++ andItems b
  | c => [c]

/-- The number of nodes of a condition. -/
def nodes : AccCond → Nat
  | .and a b | .or a b => nodes a + nodes b + 1
  | _ => 1

/-- The code Spot's HOA parser builds from `AccCond.toHoa c` (the printer
of `Front/Print.lean`): it parenthesizes only disjunctions below
conjunctions, `&` binds tighter than `|`, both are left associative, and
the parser computes `a op b` as `b op= a`. -/
def ofAccF : Nat → AccCond → Code
  | 0, _ => tt
  | fuel + 1, c =>
    let fac (x : AccCond) : Code := match x with
      | .t => tt
      | .f => ff
      | .inf i => inf (1 <<< i)
      | .fin i => fin (1 <<< i)
      | x => ofAccF fuel x
    let conj (x : AccCond) : Code := match andItems x with
      | [] => tt
      | y :: ys => ys.foldl (fun acc z => andC (fac z) acc) (fac y)
    match orItems c with
    | [] => tt
    | y :: ys => ys.foldl (fun acc z => orC (conj z) acc) (conj y)

/-- Spot's code of our condition. -/
def ofAcc (c : AccCond) : Code := ofAccF (nodes c + 1) c

/-! ## Printing (`print_code<TEXT>`) -/

/-- The positions of the children of an operator, last child first. -/
def kids (c : Code) (sub : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, pos =>
    if sub < pos then (pos - 1) :: kids c sub fuel (pos - 1 - sizeAt c (pos - 1)) else []

/-- `print_code` at position `pos`. -/
def printAt (c : Code) : Nat → Nat → String
  | 0, _ => ""
  | fuel + 1, pos =>
    let top := pos == c.size - 1
    let op := opAt c pos
    if op == opAnd || op == opOr then
      let sep := if op == opAnd then " & " else " | "
      let body := sep.intercalate ((kids c (pos - sizeAt c pos) c.size pos).map (printAt c fuel))
      if top then body else "(" ++ body ++ ")"
    else if op ≤ opFinNeg then
      let a := markAt c (pos - 1)
      let isInf := op == opInf || op == opInfNeg
      let neg := if op == opInfNeg || op == opFinNeg then "!" else ""
      if a == 0 then (if isInf then "t" else "f")
      else
        let top' := top || count a == 1
        let name := if isInf then "Inf(" else "Fin("
        let body := (if isInf then "&" else "|").intercalate
          ((setsOf a).map fun s => name ++ neg ++ toString s ++ ")")
        if top' then body else "(" ++ body ++ ")"
    else ""

/-- `acc_code::to_text`. -/
def toText (c : Code) : String :=
  if c.size == 0 then "t" else printAt c (c.size + 1) (c.size - 1)

/-! ## Classification -/

/-- All `k` sets. -/
def allSets (k : Nat) : Nat := 2 ^ k - 1

def isGenBuchi (k : Nat) (c : Code) : Bool :=
  (c.size == 0 && k == 0) || (c.size == 2 && opAt c 1 == opInf && markAt c 0 == allSets k)

def isGenCoBuchi (k : Nat) (c : Code) : Bool :=
  c.size == 2 && opAt c 1 == opFin && markAt c 0 == allSets k

def isBuchi (k : Nat) (c : Code) : Bool :=
  k == 1 && c.size == 2 && opAt c 1 == opInf && markAt c 0 == allSets k

/-- The loop of `is_rs`. -/
def rsLoop (c : Code) (low all : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, s, sf, si =>
    if s == 0 then sf &&& si == 0 && (sf ||| si) == all
    else if s < 5 || opAt c (s - 1) != low then false
    else
      let (o1, m1, o2, m2) :=
        if opAt c (s - 4) == opFin then (opAt c (s - 4), markAt c (s - 5), opAt c (s - 2), markAt c (s - 3))
        else (opAt c (s - 2), markAt c (s - 3), opAt c (s - 4), markAt c (s - 5))
      if o1 != opFin || o2 != opInf || count m1 != 1 || m2 != m1 <<< 1 then false
      else rsLoop c low all fuel (s - 5) (sf ||| m1) (si ||| m2)

/-- `is_rs`: Rabin (`Or` of `And` pairs) or Streett (`And` of `Or`
pairs) over all sets. -/
def isRs (c : Code) (high low all : Nat) : Bool :=
  let n := c.size
  let s0 := sizeAt c (n - 1)
  let main := opAt c (n - 1)
  let s? : Option Nat :=
    if main == high then (if s0 != n - 1 || s0 % 5 != 0 then none else some s0)
    else if s0 != 4 || main != low then none else some 5
  match s? with
  | none => false
  | some s => rsLoop c low all (s + 1) s 0 0

/-- `is_rabin()`. -/
def isRabin (k : Nat) (c : Code) : Int :=
  if isF c then (if k == 0 then 0 else -1)
  else if k % 2 == 1 || isT c then -1
  else if isRs c opOr opAnd (allSets k) then (k / 2 : Nat) else -1

/-- `is_streett()`. -/
def isStreett (k : Nat) (c : Code) : Int :=
  if isT c then (if k == 0 then 0 else -1)
  else if k % 2 == 1 || isF c then -1
  else if isRs c opAnd opOr (allSets k) then (k / 2 : Nat) else -1

/-- `std::map::emplace(key, v).first->second == v`, and the map after. -/
def emplace (p : List (Nat × Nat)) (key v : Nat) : Bool × List (Nat × Nat) :=
  match p.lookup key with
  | some w => (w == v, p)
  | none => (true, (key, v) :: p)

/-- Whether bits `j`, …, `j+i-1` of `m` are set, below 32. -/
def run (m j i : Nat) : Bool := (List.range i).all fun d => j + d < 32 && m.testBit (j + d)

/-- The loop of `is_generalized_rabin` (`inner` `And`, `outer` term
`Fin`) or `is_generalized_streett` (`Or`, `Inf`); `one`/`many` are the
operators of the single set and of the run of sets of a pair. -/
def grLoop (c : Code) (inner one many : Nat) :
    Nat → Nat → List (Nat × Nat) → Nat → Nat → Option (List (Nat × Nat) × Nat × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, s, p, s1, s2 =>
    if s == 0 then some (p, s1, s2)
    else
      let s := s - 1
      if opAt c s == inner then
        if s < 4 then none else
        let (o1, m1, o2, m2) :=
          if opAt c (s - 3) == one then (opAt c (s - 3), markAt c (s - 4), opAt c (s - 1), markAt c (s - 2))
          else (opAt c (s - 1), markAt c (s - 2), opAt c (s - 3), markAt c (s - 4))
        if o1 != one || o2 != many || count m1 != 1 then none else
        let i := count m2
        let (ok, p) := emplace p (maxSet m1 - 1) i
        if !ok || i == 0 || !run m2 (maxSet m1) i then none
        else grLoop c inner one many fuel (s - 4) p (s1 ||| m1) (s2 ||| m2)
      else if opAt c s == one then
        if s < 1 then none else
        let m1 := markAt c (s - 1)
        let r := (setsOf m1).foldl (fun (acc : Bool × List (Nat × Nat)) x =>
          let (ok, p') := emplace acc.2 x 0
          (acc.1 && ok, p')) (true, p)
        if !r.1 then none else grLoop c inner one many fuel (s - 1) r.2 (s1 ||| m1) s2
      else none

/-- The pairs of `is_generalized_rabin` (`outer` `Or`, `inner` `And`,
single `Fin`, run `Inf`) or `is_generalized_streett` (`And`, `Or`,
`Inf`, `Fin`), when it holds; `base` is the test that holds first
(generalized co-Büchi, generalized Büchi). -/
def genRs (k : Nat) (c : Code) (base : Bool) (outer inner one many : Nat) : Option (List Nat) :=
  if base then some (List.replicate k 0)
  else if isF c || isT c then none
  else
    let n := c.size
    let topop := opAt c (n - 1)
    let s0 := sizeAt c (n - 1)
    let start : Option (Nat × Bool) :=
      if topop == inner then some (s0 + 1, true)
      else if topop == outer then some (s0, false) else none
    match start with
    | none => none
    | some (s, single) =>
      match grLoop c inner one many (s + 1) s [] 0 0 with
      | none => none
      | some (p, s1, s2) =>
        let pairs := ((p.map (·.1)).mergeSort (· ≤ ·)).map fun key => (p.lookup key).getD 0
        if (!single || pairs.length == 1) && s1 &&& s2 == 0 && (s1 ||| s2) == allSets k then
          some pairs
        else none

def genRabin (k : Nat) (c : Code) : Option (List Nat) :=
  genRs k c (isGenCoBuchi k c) opOr opAnd opFin opInf

def genStreett (k : Nat) (c : Code) : Option (List Nat) :=
  genRs k c (isGenBuchi k c) opAnd opOr opInf opFin

/-- `used_inf_fin_sets()`. -/
def usedInfFin (c : Code) : Nat × Nat :=
  if isT c || isF c then (0, 0) else
  let rec go : Nat → Nat → Nat → Nat → Nat × Nat
    | 0, _, ui, uf => (ui, uf)
    | fuel + 1, pos, ui, uf =>
      if pos == 0 then (ui, uf) else
      let op := opAt c pos
      if op == opAnd || op == opOr then go fuel (pos - 1) ui uf
      else if op == opFin || op == opFinNeg then go fuel (pos - 2) ui (uf ||| markAt c (pos - 1))
      else if op == opInf || op == opInfNeg then go fuel (pos - 2) (ui ||| markAt c (pos - 1)) uf
      else (ui, uf)
  go (c.size + 1) (c.size - 1) 0 0

/-- `check_fin_acceptance()`: some `Fin` term other than `f`. -/
def usesFin (c : Code) : Bool :=
  if c.size == 0 then false else
  let rec go : Nat → Nat → Bool
    | 0, _ => false
    | fuel + 1, pos =>
      if pos == 0 then false else
      let op := opAt c (pos - 1)
      if op == opAnd || op == opOr then go fuel (pos - 1)
      else if op == opInf || op == opInfNeg then go fuel (pos - 2)
      else if op == opFin then (if markAt c (pos - 2) == 0 then go fuel (pos - 2) else true)
      else if op == opFinNeg then true
      else go fuel pos
  go (c.size + 1) c.size

/-- `acc_code::operator==`. -/
def codeEq (a b : Code) : Bool :=
  if isT a && isT b then true
  else if a.size != b.size then false
  else
    let rec go : Nat → Nat → Bool
      | 0, _ => true
      | fuel + 1, pos =>
        if pos == 0 then true
        else
          let op := opAt a (pos - 1)
          if op != opAt b (pos - 1) || sizeAt a (pos - 1) != sizeAt b (pos - 1) then false
          else if op == opAnd || op == opOr then go fuel (pos - 1)
          else if op ≤ opFinNeg then
            if pos < 2 || markAt a (pos - 2) != markAt b (pos - 2) then false
            else go fuel (pos - 2)
          else go fuel (pos - 1)
    go (a.size + 1) a.size

/-- `acc_code::parity(max, odd, sets)`. -/
def parityCode (max odd : Bool) (sets : Nat) : Code :=
  let res : Code :=
    if max then (if odd then tt else ff) else (if (sets % 2 == 1) == odd then tt else ff)
  let order := if max then List.range sets else (List.range sets).reverse
  order.foldl (fun res i =>
    if (i % 2 == 1) == odd then orC res (inf (1 <<< i)) else andC res (fin (1 <<< i))) res

/-- `is_parity(max, odd)` (without `equiv`): `(max, odd)` when it holds. -/
def isParity (k : Nat) (c : Code) : Option (Bool × Bool) :=
  if k == 0 then some (true, isT c) else
  let (ui, _) := usedInfFin c
  let odd := !ui.testBit 0
  if (setsOf ui).any fun s => (s % 2 == 1) != odd then none
  else if codeEq (parityCode true odd k) c then some (true, odd)
  else if codeEq (parityCode false odd k) c then some (false, odd)
  else none

/-- The loop of `is_rs_like`: the number of pairs. -/
def rsLikeLoop (c : Code) (low single : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, s, n =>
    if s == 0 then some n else
    let s := s - 1
    let op := opAt c s
    if op == opFin || op == opInf then
      if s < 1 then none else
      let m := markAt c (s - 1)
      if op == single && count m != 1 then none
      else rsLikeLoop c low single fuel (s - 1) (n + count m)
    else if op != low || sizeAt c s != 4 || s < 4 then none
    else
      let (o1, m1, o2, m2) :=
        if opAt c (s - 3) == opFin then (opAt c (s - 3), markAt c (s - 4), opAt c (s - 1), markAt c (s - 2))
        else (opAt c (s - 1), markAt c (s - 2), opAt c (s - 3), markAt c (s - 4))
      if o1 != opFin || o2 != opInf || count m1 != 1 || count m2 != 1 then none
      else rsLikeLoop c low single fuel (s - 4) (n + 1)

/-- `is_rs_like`: the number of pairs when it holds. -/
def rsLike (c : Code) (high low single : Nat) : Option Nat :=
  let n := c.size
  let s0 := sizeAt c (n - 1)
  let main := opAt c (n - 1)
  if main == opFin || main == opInf then
    let m := markAt c 0
    if main == single && count m != 1 then none else some (count m)
  else
    let s? : Option Nat :=
      if main == low then (if s0 != 4 then none else some 5)
      else if main != high then none else some s0
    match s? with
    | none => none
    | some s => rsLikeLoop c low single (s + 1) s 0

def rabinLike (c : Code) : Option Nat :=
  if isF c then some 0 else if isT c then some 1 else rsLike c opOr opAnd opInf

def streettLike (c : Code) : Option Nat :=
  if isT c then some 0 else if isF c then some 1 else rsLike c opAnd opOr opFin

/-! ## Names -/

/-- The options of `acc_cond::name(fmt)`. -/
structure NameOpts where
  accent : Bool := false
  noExtra : Bool := false
  noMain : Bool := false
  noParity : Bool := false
  abbr : Bool := false
  likeNames : Bool := false
  other : Bool := false

/-- Parse the options of `acc_cond::name`; the bad option on error. -/
def nameOpts (fmt : List Char) : Except Char NameOpts :=
  fmt.foldlM (fun o ch => match ch with
    | '0' => .ok { o with noExtra := true, noMain := true, noParity := true }
    | 'a' => .ok { o with accent := true }
    | 'b' => .ok { o with abbr := true }
    | 'd' => .ok { o with accent := true, noExtra := true, abbr := true, likeNames := true }
    | 'g' => .ok { o with noExtra := true }
    | 'l' => .ok { o with likeNames := true }
    | 'm' => .ok { o with noMain := true }
    | 'p' => .ok { o with noParity := true }
    | 'o' => .ok { o with other := true }
    | 's' =>
        .ok { o with other := true, noExtra := true, noMain := true, noParity := true
                     likeNames := true }
    | d => .error d) {}

/-- `acc_cond::name(fmt)` for `k` sets and code `c`. -/
def name (o : NameOpts) (k : Nat) (c : Code) : String :=
  let gen := if o.abbr then "gen. " else "generalized-"
  let sets := if o.noMain then "" else s!" {k}"
  let buchi := if o.accent then "Büchi" else "Buchi"
  let main (n : Nat) := if o.noMain then "" else s!" {n}"
  let res :=
    if isGenBuchi k c then
      if k == 0 && isT c then "all" else if isBuchi k c then buchi else gen ++ buchi ++ sets
    else if isGenCoBuchi k c then
      if k == 0 && isF c then "none" else if k == 1 then "co-" ++ buchi
      else gen ++ "co-" ++ buchi ++ sets
    else
      let r := isRabin k c
      if r > 0 then "Rabin" ++ main r.toNat else
      let r := isStreett k c
      if r > 0 then "Streett" ++ main r.toNat else
      let pairs (kind : String) (ps : List Nat) :=
        gen ++ kind ++ (if o.noMain then "" else
          s!" {ps.length}" ++ (if o.noExtra then "" else String.join (ps.map fun p => s!" {p}")))
      match genRabin k c with
      | some ps => pairs "Rabin" ps
      | none =>
      match genStreett k c with
      | some ps => pairs "Streett" ps
      | none =>
      match isParity k c with
      | some (mx, odd) =>
          "parity" ++ (if o.noParity then "" else
            (if mx then " max" else " min") ++ (if odd then " odd" else " even")) ++ sets
      | none =>
        if !o.likeNames then ""
        else if !usesFin c then "Fin-less" ++ sets
        else
          match rabinLike c, streettLike c with
          | some r, none => "Rabin-like" ++ main r
          | some r, some s => if r ≤ s then "Rabin-like" ++ main r else "Streett-like" ++ main s
          | none, some s => "Streett-like" ++ main s
          | none, none => ""
  if o.other && res.isEmpty then "other" ++ sets else res

/-- The `acc-name:` that Spot's HOA printer writes for `k` sets and code
`c` (`spot/twaalgos/hoa.cc`), if any. -/
def hoaName (k : Nat) (c : Code) : Option String :=
  if isGenBuchi k c then
    some (if k == 0 && isT c then "all" else if isBuchi k c then "Buchi" else s!"generalized-Buchi {k}")
  else if isGenCoBuchi k c then
    some (if k == 0 && isF c then "none" else if k == 1 then "co-Buchi"
      else s!"generalized-co-Buchi {k}")
  else
    let r := isRabin k c
    if r > 0 then some s!"Rabin {r}" else
    let r := isStreett k c
    if r > 0 then some s!"Streett {r}" else
    match genRabin k c with
    | some ps => some (s!"generalized-Rabin {ps.length}" ++ String.join (ps.map fun p => s!" {p}"))
    | none =>
      match isParity k c with
      | some (mx, odd) =>
          some ("parity " ++ (if mx then "max " else "min ") ++ (if odd then "odd " else "even ") ++
            toString k)
      | none => none

end SpotAcc
end Ltl2tgba
