/-
  Evaluation of sequences and properties with local variables (16.10,
  16.11) over the finite trace of an assertion.

  The evaluation of `Assert.lean` returns the end ticks of the matches of
  a sequence.  With local variables, a match is a thread: an end tick and
  the values of the local variables at that point (`Mt`), and a sequence
  operator passes the values of its operands on according to 16.10:

  * `##`, repetition, and `|->`/`|=>`: the values flow from the left
    operand (and from one iteration) into the right one;
  * `or`: each operand starts with the same values;
  * `and`, `intersect`, `within`: both operands start with the same
    values; a variable assigned by one operand keeps that value (one
    assigned by both operands must not be read later, 16.10);
  * match items `(s, v = e, ...)` run for each match of `s`, at its end
    tick, with the values sampled at that tick.

  The local variables are signals (`CAssert.slots`) that are set to the
  values of the thread when an expression of the thread is evaluated; the
  parts of such an expression without local variables were rewritten by
  `compileSva` to values sampled at every tick (`$sv#k`).

  Assertions without local variables keep using `Assert.lean`.
-/
import simulation.Exec

namespace SV.Sim

open SV

/-- The values of the local variables of a thread (by slot). -/
abbrev Env := Array Val

/-- A match of a sequence: its end tick and the local variables. -/
structure Mt where
  e   : Int
  env : Env
  deriving Inhabited, BEq

def mtDedup (xs : List Mt) : List Mt := xs.eraseDups

/-- The local variables after two operands that run in parallel: those
assigned by `a` (different from `base`), else those of `b`. -/
def mergeEnv (base a b : Env) : Env :=
  (base.zipIdx).map fun (x, k) => if a[k]! != x then a[k]! else b[k]!

/-- Evaluate leaf `k` (an expression with local variables, or the
initial value of one, or a match item) at tick `j` for the thread `env`;
returns the value and the new values of the local variables, or `none`
if tick `j` is not in the trace. -/
def lvRun (aid : Nat) (ca : CAssert) (item : Bool) (k : Nat) (j : Int) (env : Env) :
    SimM (Option (Val × Env)) := do
  if j < 0 || j ≥ (ca.hist.size : Int) then return none
  let mut vs ← modifyGet fun s => (s.vals, { s with vals := #[] })
  for (id, x) in ca.slots.zip env do vs := vs.set! id x
  modify fun s => { s with vals := vs }
  let saved := (← get).svaCtx
  modify fun s => { s with svaCtx := some (aid, j.toNat) }
  let run : SimM Val := match item, ca.leaves[k]! with
    | true, .sysCall _ n args => do sysTask n args; pure .null
    | _, e => eval e
  let v ← try withReadMode 0 (withCtx ca.scope [] run)
    catch e =>
      modify fun s => { s with svaCtx := saved }
      throw e
  modify fun s => { s with svaCtx := saved }
  let st ← get
  return some (v, ca.slots.map fun id => st.vals[id]!)

/-- The value of Boolean leaf `k` at tick `j`, if it is in the trace. -/
def lvLeafAt (aid : Nat) (ca : CAssert) (k : Nat) (j : Int) (env : Env) : SimM (Option Bool) := do
  if j < 0 || j ≥ (ca.hist.size : Int) then return none
  if !ca.lvLeaf.contains k then return some ((ca.hist[j.toNat]!)[k]!)
  match ← lvRun aid ca false k j env with
  | some (v, _) => return some (isTrue v)
  | none => return none

/-- Run the match items of a match.  A subroutine call is executed only
for a match that ends at the current tick (the attempts are evaluated
again at every tick), so that its effect happens once. -/
def lvItems (aid : Nat) (ca : CAssert) (fin : Bool) (items : Array Nat) (m : Mt) : SimM Env := do
  let mut env := m.env
  if m.e < 0 then return env
  for k in items do
    let call := match ca.leaves[k]! with
      | .call .. | .sysCall .. | .methodCall .. => true
      | _ => false
    if call && (fin || m.e + 1 != (ca.hist.size : Int)) then continue
    if let some (_, env') ← lvRun aid ca true k m.e env then env := env'
  return env

/-- Declare local variables at tick `i`: each takes its initial value,
or the default value of its type. -/
def lvEnter (aid : Nat) (ca : CAssert) (decls : Array (Nat × Option Nat)) (i : Int) (env : Env) :
    SimM (Option Env) := do
  let mut env := env
  for (slot, init) in decls do
    let ty := ((← get).sigs[ca.slots[slot]!]!).ty
    match init with
    | none => env := env.set! slot (defaultVal ty)
    | some k =>
      match ← lvRun aid ca false k i env with
      | none => return none
      | some (v, _) => env := env.set! slot (convert v ca.leaves[k]!.ann.final ty)
  return some env

/-- A sequence as a property (16.12.2), see `seqResult`. -/
def lvSeqResult (fin strong : Bool) (r : List Mt × Bool) (i : Int) : PR :=
  let (es, inc) := r
  if es.any (·.e ≥ i) then .pass
  else if inc then (if fin then PR.atEnd strong else .pend) else .fail

/-- A property where a sequence is expected, see `propEnds`. -/
def lvPropEnds (r : PR) (i : Int) (env : Env) : List Mt × Bool :=
  match r with
  | .pass => ([⟨i, env⟩], false)
  | .fail => ([], false)
  | .pend => ([], true)

mutual
/-- The matches of sequence `s` that starts at tick `i` with the local
variables `env`, and whether more matches may appear when the trace grows;
see `seqEnds`. -/
def lvSeq (aid : Nat) (ca : CAssert) (fin dstr : Bool) (s : SP) (i : Int) (env : Env) :
    SimM (List Mt × Bool) := do
  let tr := ca.hist
  match h : s with
  | .b k =>
    match ← lvLeafAt aid ca k i env with
    | none => return ([], true)
    | some true => return ([⟨i, env⟩], false)
    | some false => return ([], false)
  | .delay none lo hi r =>
    let mut out : List Mt := []
    let mut inc := hi.isNone
    for p in startsIn tr i lo hi do
      let (ms, c) ← lvSeq aid ca fin dstr r p env
      out := out ++ ms
      inc := inc || c
    return (mtDedup out, inc)
  | .delay (some l) lo hi r =>
    let (es, inc0) ← lvSeq aid ca fin dstr l i env
    let mut out : List Mt := []
    let mut inc := inc0 || (hi.isNone && !es.isEmpty)
    for m in es do
      for p in startsIn tr m.e lo hi do
        -- `empty ##0 s` does not match (16.9.2.1)
        if p == m.e && m.e < i then continue
        let (ms, c) ← lvSeq aid ca fin dstr r p m.env
        out := out ++ ms
        inc := inc || c
    return (mtDedup out, inc)
  | .rep x lo hi =>
    let mut cur : List Mt := [⟨i - 1, env⟩]
    let mut out : List Mt := if lo == 0 then [⟨i - 1, env⟩] else []
    let mut inc := false
    let bound := hi.getD (tr.size + 2)
    for count in [1:bound + 1] do
      let mut nexts : List Mt := []
      for m in cur do
        let (ms, c) ← lvSeq aid ca fin dstr x (m.e + 1) m.env
        inc := inc || c
        nexts := nexts ++ ms
      cur := mtDedup (nexts.filter fun m' => cur.any (m'.e > ·.e))
      if count ≥ lo then out := out ++ cur
      if cur.isEmpty then break
    return (mtDedup out, inc)
  | .goto k lo hi =>
    let mut count := 0
    let mut out : List Mt := []
    let mut p := i
    let mut inc := false
    for _ in [0:(tr.size - i).toNat + 1] do
      match ← lvLeafAt aid ca k p env with
      | none => inc := true; break
      | some v =>
        if v then
          count := count + 1
          if count ≥ lo && (hi.all (count ≤ ·)) then out := out ++ [⟨p, env⟩]
          if hi.any (count ≥ ·) then break
        p := p + 1
    return (out, inc)
  | .noncons k lo hi =>
    let mut count := 0
    let mut out : List Mt := if lo == 0 then [⟨i - 1, env⟩] else []
    let mut p := i
    let mut inc := false
    for _ in [0:(tr.size - i).toNat + 1] do
      match ← lvLeafAt aid ca k p env with
      | none => inc := true; break
      | some v =>
        if v then count := count + 1
        if hi.any (count > ·) then break
        if count ≥ lo then out := out ++ [⟨p, env⟩]
        p := p + 1
    return (out, inc)
  | .sand l r =>
    let (a, ia) ← lvSeq aid ca fin dstr l i env
    let (b, ib) ← lvSeq aid ca fin dstr r i env
    return (mtDedup (a.flatMap fun x => b.map fun y => ⟨max x.e y.e, mergeEnv env x.env y.env⟩),
            ia || ib)
  | .sor l r =>
    let (a, ia) ← lvSeq aid ca fin dstr l i env
    let (b, ib) ← lvSeq aid ca fin dstr r i env
    return (mtDedup (a ++ b), ia || ib)
  | .intersect l r =>
    let (a, ia) ← lvSeq aid ca fin dstr l i env
    let (b, ib) ← lvSeq aid ca fin dstr r i env
    return (mtDedup (a.flatMap fun x =>
      (b.filter (·.e == x.e)).map fun y => ⟨x.e, mergeEnv env x.env y.env⟩), ia && ib)
  | .within l r =>
    let (b, ib) ← lvSeq aid ca fin dstr r i env
    -- the matches of `l` from each tick, also before `r` has a match, so
    -- that their subroutine calls run once, at the tick they end; not
    -- after the last match of `r`
    let last := b.foldl (fun m y => max m y.e) (i - 1)
    let now : Int := tr.size - 1
    let hiTick := if ib then now else last
    let fin' := fin || (!ib && last < now)
    let mut a : List Mt := []
    for i' in irange i (hiTick - i + 1).toNat do
      a := a ++ (← lvSeq aid ca fin' dstr l i' env).1
    let mut out : List Mt := []
    for y in b do
      for x in a do
        if x.e ≤ y.e then out := out ++ [⟨y.e, mergeEnv env y.env x.env⟩]
    return (mtDedup out, ib)
  | .throughout c x =>
    -- the condition is evaluated with the local variables at the start
    let (es, inc) ← lvSeq aid ca fin dstr x i env
    let mut out : List Mt := []
    for m in es do
      let mut ok := true
      for p in irange i (m.e - i + 1).toNat do
        if (← lvLeafAt aid ca c p env) != some true then ok := false; break
      if ok then out := out ++ [m]
    let mut stillOk := true
    for p in irange i (tr.size - i).toNat do
      if (← lvLeafAt aid ca c p env) != some true then stillOk := false; break
    return (out, inc && stillOk)
  | .firstMatch x =>
    let (es, inc) ← lvSeq aid ca fin dstr x i env
    match (es.map (·.e)).min? with
    | some m => return (es.filter (·.e == m), false)
    | none => return ([], inc)
  | .matchItems x items =>
    let (es, inc) ← lvSeq aid ca fin dstr x i env
    let mut out : List Mt := []
    for m in es do
      out := out ++ [⟨m.e, ← lvItems aid ca fin items m⟩]
    return (mtDedup out, inc)
  | .locals decls x =>
    match ← lvEnter aid ca decls i env with
    | none => return ([], true)
    | some env' => lvSeq aid ca fin dstr x i env'
  | .seqProp .. => return lvPropEnds (← lvProp aid ca fin dstr s i env) i env
  | .pnot _ => return lvPropEnds (← lvProp aid ca fin dstr s i env) i env
  | .pand .. => return lvPropEnds (← lvProp aid ca fin dstr s i env) i env
  | .por .. => return lvPropEnds (← lvProp aid ca fin dstr s i env) i env
  | .impl .. => return lvPropEnds (← lvProp aid ca fin dstr s i env) i env
  | .followedBy .. => return lvPropEnds (← lvProp aid ca fin dstr s i env) i env
  | .implies .. => return lvPropEnds (← lvProp aid ca fin dstr s i env) i env
  | .iff .. => return lvPropEnds (← lvProp aid ca fin dstr s i env) i env
  | .ifElse .. => return lvPropEnds (← lvProp aid ca fin dstr s i env) i env
  | .nexttime .. => return lvPropEnds (← lvProp aid ca fin dstr s i env) i env
  | .always .. => return lvPropEnds (← lvProp aid ca fin dstr s i env) i env
  | .eventually .. => return lvPropEnds (← lvProp aid ca fin dstr s i env) i env
  | .until .. => return lvPropEnds (← lvProp aid ca fin dstr s i env) i env
termination_by (sizeOf s, if s.isProp then 1 else 0)
decreasing_by all_goals (subst_vars; first | (apply Prod.Lex.left; simp <;> omega) | (apply Prod.Lex.right; simp [SP.isProp]))

/-- Evaluate property `p` for the attempt starting at tick `i` with the
local variables `env`; see `propEval`. -/
def lvProp (aid : Nat) (ca : CAssert) (fin dstr : Bool) (p : SP) (i : Int) (env : Env) :
    SimM PR := do
  let tr := ca.hist
  match h : p with
  | .seqProp st s => lvSeqProp aid ca fin dstr st s i env
  | .pnot q => return (← lvProp aid ca fin dstr q i env).not
  | .pand l r =>
    let a ← lvProp aid ca fin dstr l i env
    let b ← lvProp aid ca fin dstr r i env
    return a.and b
  | .por l r =>
    let a ← lvProp aid ca fin dstr l i env
    let b ← lvProp aid ca fin dstr r i env
    return a.or b
  | .impl ov l r =>
    let (es, inc) ← lvSeq aid ca fin dstr l i env
    let mut rs : List PR := []
    for m in es.filter (·.e ≥ i) do
      rs := rs ++ [← lvProp aid ca fin dstr r (if ov then m.e else m.e + 1) m.env]
    if rs.any (· == .fail) then return .fail
    else if (inc && !fin) || rs.any (· == .pend) then return .pend else return .pass
  | .followedBy ov l r =>
    let (es, inc) ← lvSeq aid ca fin dstr l i env
    let mut rs : List PR := []
    for m in es.filter (·.e ≥ i) do
      rs := rs ++ [← lvProp aid ca fin dstr r (if ov then m.e else m.e + 1) m.env]
    if rs.any (· == .pass) then return .pass
    else if (inc && !fin) || rs.any (· == .pend) then return .pend else return .fail
  | .implies l r =>
    let a ← lvProp aid ca fin dstr l i env
    let b ← lvProp aid ca fin dstr r i env
    match a, b with
    | .fail, _ => return .pass
    | .pass, x => return x
    | .pend, .pass => return .pass
    | _, _ => return .pend
  | .iff l r =>
    let a ← lvProp aid ca fin dstr l i env
    let b ← lvProp aid ca fin dstr r i env
    match a, b with
    | .pend, _ | _, .pend => return .pend
    | a, b => return if a == b then .pass else .fail
  | .ifElse c t e =>
    match ← lvLeafAt aid ca c i env with
    | none => return if fin then .pass else .pend
    | some true => lvProp aid ca fin dstr t i env
    | some false =>
      match e with
      | some e => lvProp aid ca fin dstr e i env
      | none => return .pass
  | .nexttime st n q =>
    if fin && i + n ≥ (tr.size : Int) then return PR.atEnd st
    else lvProp aid ca fin dstr q (i + n) env
  | .always st lo hi bounded q =>
    if bounded && hi.isSome then
      let mut rs : List PR := []
      for j in startsIn tr i lo hi do
        if fin && j ≥ (tr.size : Int) then rs := rs ++ [PR.atEnd st]
        else rs := rs ++ [← lvProp aid ca fin dstr q j env]
      if rs.any (· == .fail) then return .fail
      else if rs.any (· == .pend) then return .pend else return .pass
    else
      for j in irange (i + lo) (tr.size - (i + lo)).toNat do
        if (← lvProp aid ca fin dstr q j env) == .fail then return .fail
      return if fin then PR.atEnd st else .pend
  | .eventually st lo hi bounded q =>
    if bounded && hi.isSome then
      let mut rs : List PR := []
      for j in startsIn tr i lo hi do
        if fin && j ≥ (tr.size : Int) then rs := rs ++ [PR.atEnd st]
        else rs := rs ++ [← lvProp aid ca fin dstr q j env]
      if rs.any (· == .pass) then return .pass
      else if rs.any (· == .pend) then return .pend else return .fail
    else
      for j in irange (i + lo) (tr.size - (i + lo)).toNat do
        if (← lvProp aid ca fin dstr q j env) == .pass then return .pass
      return if fin then PR.atEnd st else .pend
  | .until st ov l r =>
    let mut j := i
    for _ in [0:(tr.size - i).toNat + 1] do
      if j ≥ tr.size then return (if fin then PR.atEnd st else .pend)
      let rq ← lvProp aid ca fin dstr r j env
      let rl ← lvProp aid ca fin dstr l j env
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
  | .locals decls q =>
    match ← lvEnter aid ca decls i env with
    | none => return .pend
    | some env' => lvProp aid ca fin dstr q i env'
  | .b .. => return lvSeqResult fin dstr (← lvSeq aid ca fin dstr p i env) i
  | .delay .. => return lvSeqResult fin dstr (← lvSeq aid ca fin dstr p i env) i
  | .rep .. => return lvSeqResult fin dstr (← lvSeq aid ca fin dstr p i env) i
  | .goto .. => return lvSeqResult fin dstr (← lvSeq aid ca fin dstr p i env) i
  | .noncons .. => return lvSeqResult fin dstr (← lvSeq aid ca fin dstr p i env) i
  | .sand .. => return lvSeqResult fin dstr (← lvSeq aid ca fin dstr p i env) i
  | .sor .. => return lvSeqResult fin dstr (← lvSeq aid ca fin dstr p i env) i
  | .intersect .. => return lvSeqResult fin dstr (← lvSeq aid ca fin dstr p i env) i
  | .within .. => return lvSeqResult fin dstr (← lvSeq aid ca fin dstr p i env) i
  | .throughout .. => return lvSeqResult fin dstr (← lvSeq aid ca fin dstr p i env) i
  | .firstMatch .. => return lvSeqResult fin dstr (← lvSeq aid ca fin dstr p i env) i
  | .matchItems .. => return lvSeqResult fin dstr (← lvSeq aid ca fin dstr p i env) i
termination_by (sizeOf p, if p.isProp then 0 else 1)
decreasing_by all_goals (subst_vars; first | (apply Prod.Lex.left; simp <;> omega) | (apply Prod.Lex.right; simp [SP.isProp]))

/-- A sequence as a property: it holds if it has a (non-empty) match. -/
def lvSeqProp (aid : Nat) (ca : CAssert) (fin dstr strong : Bool) (s : SP) (i : Int) (env : Env) :
    SimM PR := do
  return lvSeqResult fin strong (← lvSeq aid ca fin dstr s i env) i
termination_by (sizeOf s, 2)
decreasing_by apply Prod.Lex.right; split <;> omega
end

/-- The verdict of the attempt starting at tick `i` of assertion `aid`
(`ca` is its current state), on the trace so far (or, with `fin`, on the
complete trace). -/
def evalAttempt (aid : Nat) (ca : CAssert) (fin dstr : Bool) (i : Nat) : SimM PR := do
  if ca.slots.isEmpty && ca.lvLeaf.isEmpty then return propEval fin dstr ca.hist ca.prop i
  let st ← get
  let env0 := ca.slots.map fun id => defaultVal (st.sigs[id]!).ty
  lvProp aid ca fin dstr ca.prop i env0

end SV.Sim
