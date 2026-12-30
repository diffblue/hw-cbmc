/-
  Evaluation of compiled sequences and properties (16.7–16.13) over the
  finite trace of sampled values of a concurrent assertion.

  The trace holds, for every clock tick of the assertion, the values of its
  Boolean leaves (sampled in the Preponed region, 16.5.1).  An attempt
  started at tick `i` is evaluated against the trace seen so far; it
  passes, fails, or is still pending, and pending attempts are evaluated
  again at the next tick.  Sequence matches are represented by the tick of
  their last element; an empty match starting at `i` ends at `i - 1`
  (16.9.2.1).

  At the end of simulation the attempts that are still pending are
  evaluated once more on the complete trace (`fin`): there are no more
  clock ticks, so an obligation that needs ticks after the end is
  violated if its operator is strong (`s_nexttime`, `s_always`,
  `s_eventually`, `s_until`, `s_until_with`, `strong`) and holds if it
  is weak (16.12.15); an antecedent has no further matches.
-/
import simulation.State

namespace SV.Sim

/-- Result of a property attempt on a finite trace prefix. -/
inductive PR where
  | pass | fail | pend
  deriving BEq, Inhabited, Repr

def PR.not : PR → PR | .pass => .fail | .fail => .pass | .pend => .pend
def PR.and : PR → PR → PR
  | .fail, _ | _, .fail => .fail
  | .pass, .pass => .pass
  | _, _ => .pend
def PR.or : PR → PR → PR
  | .pass, _ | _, .pass => .pass
  | .fail, .fail => .fail
  | _, _ => .pend

/-- The trace: leaf values per tick. -/
abbrev Trace := Array (Array Bool)

def leafAt (tr : Trace) (k : Nat) (i : Int) : Option Bool :=
  if i < 0 || i ≥ tr.size then none
  else (tr[i.toNat]!)[k]!

def dedup (xs : List Int) : List Int := xs.eraseDups

/-- `[a, a+1, ..., a+n-1]` -/
def irange (a : Int) (n : Nat) : List Int := (List.range n).map fun (k : Nat) => a + (k : Int)

/-- Positions `i+lo`, ..., `i+hi`; for an unbounded range up to the
first position beyond the trace (which makes the result incomplete). -/
def startsIn (tr : Trace) (i : Int) (lo : Nat) (hi : Option Nat) : List Int :=
  match hi with
  | some h => irange (i + lo) (h + 1 - lo)
  | none =>
    let last : Int := max (tr.size : Int) (i + lo)
    irange (i + lo) ((last - (i + lo)).toNat + 1)

/-- The constructors of properties, which `propEval` evaluates; the
others are sequences, which `seqEnds` evaluates. -/
def SP.isProp : SP → Bool
  | .seqProp .. | .pnot _ | .pand .. | .por .. | .impl .. | .followedBy .. | .implies ..
  | .iff .. | .ifElse .. | .nexttime .. | .always .. | .eventually .. | .until .. => true
  | _ => false

/-- A property where a sequence is expected: it matches at `i` if it
holds. -/
def propEnds (r : PR) (i : Int) : List Int × Bool :=
  match r with
  | .pass => ([i], false)
  | .fail => ([], false)
  | .pend => ([], true)

/-- The verdict at the end of simulation of an obligation that needs
clock ticks after the end of the trace: a strong operator fails, a weak
one does not (16.12.15). -/
def PR.atEnd (strong : Bool) : PR := if strong then .fail else .pass

/-- A sequence as a property (16.12.2), from its end ticks: it holds if
it has a (non-empty) match; at the end of simulation (`fin`), a sequence
that may still match is decided by its strength. -/
def seqResult (fin strong : Bool) (r : List Int × Bool) (i : Int) : PR :=
  let (es, inc) := r
  if es.any (· ≥ i) then .pass else if inc then (if fin then PR.atEnd strong else .pend) else .fail

mutual
/-- End ticks of the matches of sequence `s` starting at tick `i`, and
whether more matches may appear when the trace grows. -/
def seqEnds (fin dstr : Bool) (tr : Trace) (s : SP) (i : Int) : List Int × Bool :=
  match h : s with
  | .b k =>
    match leafAt tr k i with
    | none => ([], true)
    | some true => ([i], false)
    | some false => ([], false)
  | .delay none lo hi r =>
    let rs := (startsIn tr i lo hi).map fun p => seqEnds fin dstr tr r p
    (dedup (rs.flatMap (·.1)), rs.any (·.2) || hi.isNone)
  | .delay (some l) lo hi r =>
    let (es, inc) := seqEnds fin dstr tr l i
    let rs := es.flatMap fun e =>
      (startsIn tr e lo hi).filterMap fun p =>
        -- `empty ##0 s` does not match (16.9.2.1)
        if p == e && e < i then none else some (seqEnds fin dstr tr r p)
    (dedup (rs.flatMap (·.1)), inc || rs.any (·.2) || (hi.isNone && !es.isEmpty))
  | .rep x lo hi => Id.run do
    let mut cur : List Int := [i - 1]
    let mut out : List Int := if lo == 0 then [i - 1] else []
    let mut inc := false
    let bound := hi.getD (tr.size + 2)
    for count in [1:bound + 1] do
      let nexts := cur.map fun e => seqEnds fin dstr tr x (e + 1)
      inc := inc || nexts.any (·.2)
      cur := dedup ((nexts.flatMap (·.1)).filter fun e' => cur.any (e' > ·))
      if count ≥ lo then out := out ++ cur
      if cur.isEmpty then break
    return (dedup out, inc)
  | .goto k lo hi => Id.run do
    -- `b[->n]`: ends at the n-th occurrence of b (16.9.2.3)
    let mut count := 0
    let mut out := []
    let mut p := i
    let mut inc := false
    -- `p` advances to the end of the trace, where the leaf is unknown
    for _ in [0:(tr.size - i).toNat + 1] do
      match leafAt tr k p with
      | none => inc := true; break
      | some v =>
        if v then
          count := count + 1
          if count ≥ lo && (hi.all (count ≤ ·)) then out := out ++ [p]
          if hi.any (count ≥ ·) then break
        p := p + 1
    return (out, inc)
  | .noncons k lo hi => Id.run do
    -- `b[=n]`: ends at any tick from the n-th occurrence of b up to the
    -- next occurrence (excluded)
    let mut count := 0
    let mut out := if lo == 0 then [i - 1] else []
    let mut p := i
    let mut inc := false
    -- `p` advances to the end of the trace, where the leaf is unknown
    for _ in [0:(tr.size - i).toNat + 1] do
      match leafAt tr k p with
      | none => inc := true; break
      | some v =>
        if v then count := count + 1
        if hi.any (count > ·) then break
        if count ≥ lo then out := out ++ [p]
        p := p + 1
    return (out, inc)
  | .sand l r =>
    let (a, ia) := seqEnds fin dstr tr l i
    let (b, ib) := seqEnds fin dstr tr r i
    (dedup (a.flatMap fun x => b.map fun y => max x y), ia || ib)
  | .sor l r =>
    let (a, ia) := seqEnds fin dstr tr l i
    let (b, ib) := seqEnds fin dstr tr r i
    (dedup (a ++ b), ia || ib)
  | .intersect l r =>
    let (a, ia) := seqEnds fin dstr tr l i
    let (b, ib) := seqEnds fin dstr tr r i
    (a.filter (b.contains ·), ia && ib)
  | .within l r =>
    let (b, ib) := seqEnds fin dstr tr r i
    let ok (e2 : Int) : Bool :=
      (irange i (e2 - i + 1).toNat).any fun i' =>
        (seqEnds fin dstr tr l i').1.any (· ≤ e2)
    (b.filter ok, ib)
  | .throughout c x =>
    let (es, inc) := seqEnds fin dstr tr x i
    let holds (e : Int) : Bool :=
      (irange i (e - i + 1).toNat).all fun p => leafAt tr c p == some true
    let stillOk := (irange i (tr.size - i).toNat).all fun p =>
      leafAt tr c p == some true
    (es.filter holds, inc && stillOk)
  | .firstMatch x =>
    let (es, inc) := seqEnds fin dstr tr x i
    match es.min? with
    | some m => ([m], false)
    | none => ([], inc)
  -- a property used where a sequence is expected (rejected by elaboration)
  | .seqProp .. => propEnds (propEval fin dstr tr s i) i
  | .pnot _ => propEnds (propEval fin dstr tr s i) i
  | .pand .. => propEnds (propEval fin dstr tr s i) i
  | .por .. => propEnds (propEval fin dstr tr s i) i
  | .impl .. => propEnds (propEval fin dstr tr s i) i
  | .followedBy .. => propEnds (propEval fin dstr tr s i) i
  | .implies .. => propEnds (propEval fin dstr tr s i) i
  | .iff .. => propEnds (propEval fin dstr tr s i) i
  | .ifElse .. => propEnds (propEval fin dstr tr s i) i
  | .nexttime .. => propEnds (propEval fin dstr tr s i) i
  | .always .. => propEnds (propEval fin dstr tr s i) i
  | .eventually .. => propEnds (propEval fin dstr tr s i) i
  | .until .. => propEnds (propEval fin dstr tr s i) i
  -- local variables are handled by `AssertLv.lean`
  | .matchItems .. => ([], false)
  | .locals .. => ([], false)
termination_by (sizeOf s, if s.isProp then 1 else 0)
decreasing_by all_goals (subst_vars; first | (apply Prod.Lex.left; simp <;> omega) | (apply Prod.Lex.right; simp [SP.isProp]))

/-- Evaluate property `p` for the attempt starting at tick `i`.  With
`fin`, the trace is complete (end of simulation): the result is not
`pend`.  `dstr` is the strength of a sequence used as a property without
`strong` or `weak` (16.12.2): weak in `assert` and `assume`, strong in
`cover`. -/
def propEval (fin dstr : Bool) (tr : Trace) (p : SP) (i : Int) : PR :=
  match h : p with
  | .seqProp st s => seqProp fin dstr st tr s i
  | .pnot q => (propEval fin dstr tr q i).not
  | .pand l r => (propEval fin dstr tr l i).and (propEval fin dstr tr r i)
  | .por l r => (propEval fin dstr tr l i).or (propEval fin dstr tr r i)
  | .impl ov l r =>
    let (es, inc) := seqEnds fin dstr tr l i
    let rs := (es.filter (· ≥ i)).map fun e => propEval fin dstr tr r (if ov then e else e + 1)
    -- at the end of simulation, the antecedent has no further matches
    if rs.any (· == .fail) then .fail
    else if (inc && !fin) || rs.any (· == .pend) then .pend else .pass
  | .followedBy ov l r =>
    let (es, inc) := seqEnds fin dstr tr l i
    let rs := (es.filter (· ≥ i)).map fun e => propEval fin dstr tr r (if ov then e else e + 1)
    if rs.any (· == .pass) then .pass
    else if (inc && !fin) || rs.any (· == .pend) then .pend else .fail
  | .implies l r =>
    match propEval fin dstr tr l i, propEval fin dstr tr r i with
    | .fail, _ => .pass
    | .pass, x => x
    | .pend, .pass => .pass
    | _, _ => .pend
  | .iff l r =>
    match propEval fin dstr tr l i, propEval fin dstr tr r i with
    | .pend, _ | _, .pend => .pend
    | a, b => if a == b then .pass else .fail
  | .ifElse c t e =>
    match leafAt tr c i with
    | none => if fin then .pass else .pend
    | some true => propEval fin dstr tr t i
    | some false => match e with
      | some e => propEval fin dstr tr e i
      | none => .pass
  -- at the end of simulation (`fin`), an obligation at a tick after the
  -- end of the trace is decided by the strength of its operator (16.12.15)
  | .nexttime st n q =>
    if fin && i + n ≥ (tr.size : Int) then PR.atEnd st else propEval fin dstr tr q (i + n)
  | .always st lo hi bounded q =>
    if bounded && hi.isSome then
      let rs := (startsIn tr i lo hi).map fun (j : Int) =>
        if fin && j ≥ (tr.size : Int) then PR.atEnd st else propEval fin dstr tr q j
      if rs.any (· == .fail) then .fail else if rs.any (· == .pend) then .pend else .pass
    else
      let js := irange (i + lo) (tr.size - (i + lo)).toNat
      if js.any (fun j => propEval fin dstr tr q j == .fail) then .fail
      else if fin then PR.atEnd st else .pend
  | .eventually st lo hi bounded q =>
    if bounded && hi.isSome then
      let rs := (startsIn tr i lo hi).map fun (j : Int) =>
        if fin && j ≥ (tr.size : Int) then PR.atEnd st else propEval fin dstr tr q j
      if rs.any (· == .pass) then .pass else if rs.any (· == .pend) then .pend else .fail
    else
      let js := irange (i + lo) (tr.size - (i + lo)).toNat
      if js.any (fun j => propEval fin dstr tr q j == .pass) then .pass
      else if fin then PR.atEnd st else .pend
  | .until st ov l r => Id.run do
    let mut j := i
    for _ in [0:(tr.size - i).toNat + 1] do
      if j ≥ tr.size then return (if fin then PR.atEnd st else .pend)
      let rq := propEval fin dstr tr r j
      let rl := propEval fin dstr tr l j
      if ov then
        if rq == .pass then return rl
        if rl == .fail then return .fail
        if rq == .pend || rl == .pend then return .pend
      else
        if rq == .pass then return .pass
        if rl == .fail then return .fail
        if rq == .pend || rl == .pend then return .pend
      j := j + 1
    return .pend
  -- a sequence as a property
  | .b .. => seqResult fin dstr (seqEnds fin dstr tr p i) i
  | .delay .. => seqResult fin dstr (seqEnds fin dstr tr p i) i
  | .rep .. => seqResult fin dstr (seqEnds fin dstr tr p i) i
  | .goto .. => seqResult fin dstr (seqEnds fin dstr tr p i) i
  | .noncons .. => seqResult fin dstr (seqEnds fin dstr tr p i) i
  | .sand .. => seqResult fin dstr (seqEnds fin dstr tr p i) i
  | .sor .. => seqResult fin dstr (seqEnds fin dstr tr p i) i
  | .intersect .. => seqResult fin dstr (seqEnds fin dstr tr p i) i
  | .within .. => seqResult fin dstr (seqEnds fin dstr tr p i) i
  | .throughout .. => seqResult fin dstr (seqEnds fin dstr tr p i) i
  | .firstMatch .. => seqResult fin dstr (seqEnds fin dstr tr p i) i
  | .matchItems .. => .fail
  | .locals .. => .fail
termination_by (sizeOf p, if p.isProp then 0 else 1)
decreasing_by all_goals (subst_vars; first | (apply Prod.Lex.left; simp <;> omega) | (apply Prod.Lex.right; simp [SP.isProp]))

/-- A sequence as a property: it holds if it has a (non-empty) match. -/
def seqProp (fin dstr strong : Bool) (tr : Trace) (s : SP) (i : Int) : PR :=
  seqResult fin strong (seqEnds fin dstr tr s i) i
termination_by (sizeOf s, 2)
decreasing_by apply Prod.Lex.right; split <;> omega
end

end SV.Sim
