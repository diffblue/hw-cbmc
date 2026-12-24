/-
Module: Implementation — the translation pipeline

Formula → NNF → `X` moved outwards → simplified (`Impl/Simplify.lean`) →
`X` moved outwards again → tableau → merged parallel edges →
reductions (useless states removed → merged (bi)similar states →
acceptance cleanup → edges pruned by simulation → validated merging by
delayed and fair simulation → rounds of validated merging and pruning by
reverse and direct simulation) →
(Büchi → the same reductions) → (state-based → the same reductions) →
(complete) → (the minimal WDBA instead, when smaller and validated) →
greedy merging of states, checked against the tableau automaton of the
negation (`Impl/Merge.lean`; with `-B` or `-S` also before the Büchi
stage) → (only with `--redirect-sinks`, our extension: an accepting sink
removed by redirecting its edges, checked against the negation and by a
Ramsey-based inclusion certificate, `Impl/Redirect.lean`,
`Impl/RamseyCert.lean`) → (only with `-D`, when the result is not
deterministic: the smallest validated deterministic candidate,
`Impl/Det.lean`) → HOA automaton.  The reductions are not repeated when the Büchi stage
leaves the automaton unchanged.

Before the tableau, a conjunction with suspendable `G` conjuncts is split
(`Impl/Split.lean`, Spot's `ltl-split`): its parts are translated
separately, up to `splitDepth` levels deep, and multiplied.  For
`G F a` the automaton built from that of `F a` (Spot's `gf-guarantee`)
replaces the tableau's when it has fewer states, compared on split parts
before the Büchi stage and on the whole formula after the last stage.
With `-G` (`genericWith`) the result may instead be the dual of the
complete automaton of the negation, when that is deterministic and
smaller (`Proof/Generic.lean`).  With `-P`/`-p` (`parityWith`) the `-G`
stage runs with Büchi parts and its result, or the automaton of the
whole formula, gets a parity condition of the requested kind
(`Impl/Parity.lean`); with `-D` a deterministic one, if need be by a
determinization that is validated (`Impl/Safra.lean`), or else by the
proved one (`Impl/PSafra.lean`).  With `-M`
(`monitorWith`) the generalized Büchi automaton is turned into a monitor
(`Impl/Monitor.lean`).
`Proof/Pipeline.lean` proves
that every result fulfils the Spot contract of `SpotContract/Options.lean`.
-/

import Ltl2tgba.Impl.Post
import Ltl2tgba.Impl.Prune
import Ltl2tgba.Impl.Bisim
import Ltl2tgba.Impl.Sim
import Ltl2tgba.Impl.SimPrune
import Ltl2tgba.Impl.Acc
import Ltl2tgba.Impl.ValRed
import Ltl2tgba.Impl.RevSim
import Ltl2tgba.Impl.RevPrune
import Ltl2tgba.Impl.XPush
import Ltl2tgba.Impl.Simplify
import Ltl2tgba.Impl.Split
import Ltl2tgba.Impl.Wdba
import Ltl2tgba.Impl.Merge
import Ltl2tgba.Impl.Redirect
import Ltl2tgba.Impl.Det
import Ltl2tgba.Impl.Generic
import Ltl2tgba.Impl.Parity
import Ltl2tgba.Impl.Safra
import Ltl2tgba.Impl.PSafra
import Ltl2tgba.Impl.Monitor
import Ltl2tgba.SpotContract.Options

namespace Ltl2tgba

/-- The largest number of states any construction may produce. -/
def stateLimit : Nat := 2000000

/-- Büchi acceptance when requested. -/
def buchiStage (o : Options) (A : GAut) : Except String GAut :=
  if o.buchi then toBuchi A stateLimit else .ok A

/-- State-based acceptance when requested. -/
def stateBasedStage (o : Options) (A : GAut) : Except String GAut :=
  if o.stateBased then toStateBased A stateLimit else .ok A

/-- Completion when requested. -/
def completeStage (o : Options) (A : GAut) : GAut :=
  if o.complete then complete A else A

/-- The liveness test used by the executable: `isLive`, with `false` when
it gives up (`translate` then checks that it never did). -/
def liveExec (r : NSere) : Bool := r.isLive.getD false

/-- The liveness test gave an answer for every query of every state. -/
def livenessDecided (sts : Array (List Nnf)) : Bool :=
  sts.all fun Y => Y.all fun g => (queries g).all fun q => q.isLive.isSome

/-- Fail when the liveness test gave up somewhere. -/
def checkLive (sts : Array (List Nnf)) (A : GAut) : Except String GAut :=
  if livenessDecided sts then .ok A else .error "SERE too large: the liveness test gave up"

/-- The reductions of an explicit automaton.  With `keep` (completion is
requested), reverse pruning takes no letter away from a state of a
complete automaton. -/
def reduce (keep : Bool) (A : GAut) : Except String GAut := do
  let A ← prune A stateLimit
  let A ← bisim A stateLimit
  let A ← simReduce A stateLimit
  let A ← bisim (cleanAcc A) stateLimit
  let A ← prune (simPrune A) stateLimit
  let A ← simReduce A stateLimit
  return simIter stateLimit keep simIterFuel (valRed A)

/-- The largest state-based automaton that gets all the reductions again;
larger ones get only the validated merging, as the other reductions then
cost time and rarely find more. -/
def sbReduceMax : Nat := 100

/-- The reductions again after the switch to state-based acceptance, where
simulation compares the marks of states and finds more. -/
def sbReduceStage (o : Options) (A : GAut) : Except String GAut :=
  if o.stateBased then
    if A.numStates ≤ sbReduceMax then reduce o.complete A
    else .ok (revIter stateLimit revIterFuel (valRed A))
  else .ok A

/-- Whether `buchiStage` changes `A`: Büchi acceptance is requested and
`A` does not have exactly one acceptance set. -/
def buchiChanges (o : Options) (A : GAut) : Bool := o.buchi && A.numSets != 1

/-- The reductions again, on the result `A2` of `buchiStage o A1`.  When
that stage did not change `A1`, which is reduced already, they are
skipped. -/
def reduceAgain (o : Options) (A1 A2 : GAut) : Except String GAut :=
  if buchiChanges o A1 then reduce o.complete A2 else .ok A2

/-- Whether a formula contains no marked eventuality, as the tableau
requires (always the case for the formulas translated here). -/
def noMarks (ψ : Nnf) : Bool := (Nnf.subs ψ).all fun g => !g.isMarked

/-- The reduced tableau automaton of `ψ` (`keep` as in `reduce`) and the
number of tableau states. -/
def coreN (keep : Bool) (ψ : Nnf) : Except String (GAut × Nat) :=
  if noMarks ψ then do
    let (sts, A0) ← explore (tableauSAut liveExec ψ (untilsOf ψ) (hasSereEv ψ)) stateLimit false
    let A0 ← checkLive sts A0
    return (← reduce keep (mergeParallel A0), sts.size)
  else .error "internal error: marked formula"

/-- The reduced tableau automaton of `ψ` (`keep` as in `reduce`). -/
def core (keep : Bool) (ψ : Nnf) : Except String GAut := do
  let (A, _) ← coreN keep ψ
  return A

/-- The automaton of `G F a`, from that of `F a`
(`gf-guarantee`, `Impl/Split.lean`), when `ψ` has that form and the check
succeeds. -/
def gfCand (keep : Bool) (ψ : Nnf) : Except String (Option GAut) :=
  match ψ with
  | .R .ff b =>
      match Split.nestF (Nnf.andLeaves b) with
      | some f => do
          let A ← core keep f
          match Split.gfCheck A with
          | some t => return some (← reduce keep (Split.gfAut A t))
          | none => return none
      | none => .ok none
  | _ => .ok none

/-- The automaton with fewer states, then fewer acceptance sets (the
first on a tie). -/
def fewerStates (A B : GAut) : GAut :=
  if B.numStates < A.numStates || (B.numStates == A.numStates && B.numSets < A.numSets) then B
  else A

/-- The product of the automata that `tr` gives for the formulas of a list
(`none` for the empty list).  With `susp` the formulas are suspendable. -/
def prodList (keep : Bool) (tr : Nnf → Except String GAut) (susp : Bool) :
    List Nnf → Except String (Option GAut)
  | [] => .ok none
  | f :: fs => do
      let A ← tr f
      match ← prodList keep tr susp fs with
      | none => return some A
      | some B => return some (← reduce keep (← Split.product susp A B stateLimit))

/-- How deep formulas are split. -/
def splitDepth : Nat := 2

/-- The generalized Büchi automaton of `ψ`: split (`Split.plan`) into
parts translated separately, and otherwise the tableau, or the `G F`
construction when it is smaller (only with `gf`). -/
def tgbaOf (o : Options) (gf : Bool) : Nat → Nnf → Except String GAut
  | 0, ψ => core o.complete ψ
  | n + 1, ψ =>
    match Split.plan o.buchi ψ with
    | some (ps, su) => do
        let S ← prodList o.complete (tgbaOf o true n) true su
        let P ← prodList o.complete (tgbaOf o true n) false ps
        match S, P with
        | some S, some P => reduce o.complete (← Split.product true P S stateLimit)
        | some S, none => return S
        | none, _ => core o.complete ψ
    | none => do
        let A ← core o.complete ψ
        if gf then
          match ← gfCand o.complete ψ with
          | some B => return fewerStates A B
          | none => return A
        else return A

/-- The stages after the generalized Büchi automaton. -/
def finish (o : Options) (A1 : GAut) : Except String GAut := do
  let A2 ← buchiStage o A1
  let A2 ← reduceAgain o A1 A2
  let A3 ← stateBasedStage o A2
  let A3 ← sbReduceStage o A3
  return completeStage o A3

/-- The result of `finish` on the `G F` automaton, when it is smaller. -/
def withGF (o : Options) (ψ : Nnf) (A : GAut) : Except String GAut := do
  match ← gfCand o.complete ψ with
  | some B => return fewerStates A (← finish o B)
  | none => return A

/-- The tableau automaton of `φ` (`pos`) or of its negation, with at most
`limit` states, its number of states, and whether the formula is a
syntactic obligation. -/
def tableauAut (aps : List String) (φ : LTL) (pos : Bool) (limit : Nat) :
    Except String (GAut × Nat × Bool) := do
  let ψ := xpush (simplify (xpush (toNnf aps pos φ)))
  let (sts, A0) ← explore (tableauSAut liveExec ψ (untilsOf ψ) (hasSereEv ψ)) limit false
  let A0 ← checkLive sts A0
  return (mergeParallel A0, sts.size, Wdba.isObligation ψ)

/-- The generalized Büchi automaton of `ψ` (`tgbaOf`) and a size for the
WDBA effort: the number of tableau states when `ψ` is not split, and
otherwise the states of the automaton. -/
def front (o : Options) (ψ : Nnf) : Except String (GAut × Nat) :=
  match Split.plan o.buchi ψ with
  | some _ => do
      let A ← tgbaOf o false splitDepth ψ
      return (A, A.numStates)
  | none => coreN o.complete ψ

/-- `A` has fewer states than `B`, or as many and fewer edges. -/
def betterAut (A B : GAut) : Bool :=
  A.numStates < B.numStates || (A.numStates == B.numStates && A.numEdges < B.numEdges)

/-- The effort spent on WDBA minimization, for a formula whose tableau has
`n` states and whose reduced automaton has `m`: the largest `m` for which
it is tried, the most powerset states, units of label-splitting work for
the powerset, and tableau states of the negation.  Syntactic obligations
(`ob`) get more.  Unless the candidate has at most half the states of the
result, the negation is only translated when `n ≤ 100`, with at most
`n + 20` states. -/
def wdbaEffort (ob : Bool) (n m : Nat) : Nat × Nat × Nat × Nat :=
  if ob then (1000, 2048 + m, 100000000, 2 * n + 20) else (64, 2 * m + 2, 2000000, n + 20)

/-- The minimal WDBA instead of `R` when it is smaller and validated: its
language contains that of `A1` (the automaton of `φ`, whose tableau has
`n` states, a syntactic obligation when `ob`) and is disjoint from that of
the tableau automaton of `¬φ`.  It is not tried when `R` has one state or
is deterministic (on the random corpora it was never smaller then). -/
def wdbaStage (o : Options) (aps : List String) (φ : LTL) (A1 : GAut) (n : Nat) (ob : Bool)
    (R : GAut) : GAut :=
  let (ml, pl, sb, nl) := wdbaEffort ob n A1.numStates
  match if R.numStates ≤ 1 || A1.numStates > ml || Wdba.isDet R then none
    else Wdba.candidate A1 pl sb with
  | none => R
  | some M =>
      let R2 := completeStage o M
      -- a large gain, or a small formula: the negation is worth translating
      let big := 2 * M.numStates ≤ R.numStates
      if betterAut R2 R && (!o.stateBased || M.stateBased) && (big || n ≤ 100) &&
          !Wdba.refuted A1 M && inclIn A1 M then
        match tableauAut aps φ false (if big then nl else min nl (n + 20)) with
        | .ok (An, _, _) => if disjoint M An then R2 else R
        | .error _ => R
      else R

/-! ## Greedy merging checked against the negation (`Impl/Merge.lean`) -/

/-- The largest automaton whose states are merged. -/
def mergeMaxStates : Nat := 200

/-- The most merges tried per automaton. -/
def mergeCap : Nat := 1000

/-- The search gives up after this many rejected merges in a row. -/
def mergeFails : Nat := 100

/-- The work the search may spend per automaton (`Merge.pairEdges`). -/
def mergeWork : Nat := 500000

/-- The largest tableau of the formula for which the negation is
translated; it then may have `2n + 20` states. -/
def mergeNegMax : Nat := 100

/-- The tableau automaton of `¬φ`, with at most `2n + 20` states. -/
def negAut (aps : List String) (φ : LTL) (n : Nat) : Except String GAut := do
  let (An, _, _) ← tableauAut aps φ false (2 * n + 20)
  return An

/-- The quotient of `R` by the classes `σ` (members `mem`), completed when
requested, instead of `R` when it is smaller (or as large with fewer edges)
and its product with `An` is empty. -/
def mergeWith (o : Options) (R An : GAut) (σ : Array Nat) (mem : Array (List Nat)) : GAut :=
  if Merge.memOk R σ mem then
    match Merge.quotient R σ mem with
    | .ok Q =>
        let Q2 := completeStage o Q
        if betterAut Q2 R && disjoint Q An then Q2 else R
    | .error _ => R
  else R

/-- Whether merging is tried on `R`: more than two states (three with
state-based acceptance; merging never paid below that on the random
corpora) and at most `mergeMaxStates`. -/
def mergeOk (R : GAut) : Bool :=
  decide (2 + (if R.stateBased then 1 else 0) < R.numStates) &&
    decide (R.numStates ≤ mergeMaxStates)

/-- Greedy merging of the states of `R`, checked against the automaton
`An` of `¬φ`. -/
def greedyWith (o : Options) (An R : GAut) : GAut :=
  if mergeOk R then
    let (σ, mem) := Merge.partition R An mergeCap mergeWork mergeFails
    mergeWith o R An σ mem
  else R

/-- The automaton of `¬φ`, when `go` and the tableau of `φ` has `n ≤
mergeNegMax` states. -/
def negFor (aps : List String) (φ : LTL) (n : Nat) (go : Bool) : Option GAut :=
  if go && decide (n ≤ mergeNegMax) then (negAut aps φ n).toOption else none

/-- Greedy merging, when there is an automaton of the negation. -/
def greedyOpt (o : Options) (An : Option GAut) (R : GAut) : GAut :=
  match An with
  | some An => greedyWith o An R
  | none => R

/-! ## Accepting sinks removed by redirection (`Impl/Redirect.lean`) -/

/-- The reduced `C` instead of `R` when `C` is well formed with `R`'s kind
of acceptance and sets, disjoint from `An`, a Ramsey certificate shows
`L(R) ⊆ L(C)` and the result is better than `R`; completed when
requested. -/
def redirectWith (o : Options) (R An C : GAut) : Option (GAut × Nat) :=
  if C.wfb && C.numSets == R.numSets && C.stateBased == R.stateBased && disjoint C An then
    match inclRamseyN R C Redirect.maxLetters Redirect.maxArcs with
    | some n =>
        match reduce o.complete C with
        | .ok D => if betterAut (completeStage o D) R then some (completeStage o D, n) else none
        | .error _ => none
    | none => none
  else none

/-- The largest automaton the stage is tried on. -/
def redirectMaxStates : Nat := 40

/-- Try the sinks of `R` in order; the first whose candidate (the edges
into the sink sent to all other states) passes the unverified test is
searched for redirected targets that can be dropped, and the result, or
else the candidate, validated. -/
def redirectSinks (o : Options) (R An : GAut) : List Nat → GAut
  | [] => R
  | q :: qs =>
      let C0 := Redirect.cand R q []
      match RamseyFast.quick R C0 Redirect.maxLetters Redirect.maxArcs with
      | (true, n) =>
          let d := Redirect.shrink R q (2 * n + 100) Redirect.maxTrials Redirect.shrinkBudget
            (Redirect.chunks R q (Redirect.others R q)) []
          match (if d.isEmpty then none else redirectWith o R An (Redirect.cand R q d)) with
          | some (C, _) => C
          | none =>
              match redirectWith o R An C0 with
              | some (C, _) => C
              | none => redirectSinks o R An qs
      | _ => redirectSinks o R An qs

/-- Remove an accepting sink of `R` by redirecting its edges, checked
against the automaton `An` of `¬φ`; not with state-based acceptance,
where it rarely pays (18 states on rand-ltl `-B -C` for four times the
translation time). -/
def redirectStage (o : Options) (An R : GAut) : GAut :=
  if !o.stateBased && R.numStates ≤ redirectMaxStates then
    redirectSinks o R An ((List.range R.numStates).filter fun q =>
      q != R.start && Redirect.isSink R q)
  else R

/-- The redirection stage, when there is an automaton of the negation. -/
def redirectOpt (o : Options) (An : Option GAut) (R : GAut) : GAut :=
  match An with
  | some An => redirectStage o An R
  | none => R

/-- Implementation choices that do not change the Spot contract: stages
that are off by default and enabled by options of our own. -/
structure Tuning where
  /-- Remove accepting sinks by redirection (`--redirect-sinks`). -/
  redirectSinks : Bool := false
  deriving Repr, Inhabited

/-- The redirection stage when `t` enables it. -/
def redirectIf (t : Tuning) (o : Options) (An : Option GAut) (R : GAut) : GAut :=
  if t.redirectSinks then redirectOpt o An R else R

/-! ## Deterministic candidates (`-D`, `Impl/Det.lean`) -/

/-- With `-D`, the result `R'` of a stage on `R` unless `R` is
deterministic and `R'` is not. -/
def keepDet (o : Options) (R R' : GAut) : GAut :=
  if o.deterministic && Wdba.isDet R && !Wdba.isDet R' then R else R'

/-- A candidate in the shape the options ask for: the Büchi stage, and
the state-based stage unless it has state-based acceptance already;
parallel edges with the same marks merged. -/
def detShape (o : Options) (B : GAut) : List GAut :=
  match buchiStage o B with
  | .ok C =>
      if C.stateBased then [mergeParallel C] else
      match stateBasedStage o C with
      | .ok D => [mergeParallel D]
      | .error _ => []
  | .error _ => []

/-- The most edges of a candidate that is validated. -/
def detEdgeMax : Nat := 2000

/-- The largest automaton of the formula for which deterministic
candidates are tried. -/
def detMax : Nat := 200

/-- The most powerset states of a candidate for an automaton of `m`
states (Spot's `tba_determinize_check` accepts 8 times the size). -/
def detPowMax (m : Nat) : Nat := 8 * m + 16

/-- The units of label-splitting work for the powerset of a candidate. -/
def detSplitBudget : Nat := 2000000

/-- The candidates for the automaton `A1` of `φ` and the automata `bs`
met on the way: those that are deterministic, the minimal WDBA and the
powerset candidates, in shape. -/
def detCands (o : Options) (A1 : GAut) (bs : List GAut) : List GAut :=
  let pl := detPowMax A1.numStates
  let pows := (Wdba.candidate A1 pl detSplitBudget).toList ++
    [false, true].filterMap (fun all => Det.powCand A1 all pl detSplitBudget) ++
    Det.cycleCand A1 pl detSplitBudget
  ((bs ++ pows).flatMap (detShape o)).filter fun C =>
    decide (C.numEdges ≤ detEdgeMax) && Wdba.isDet C

/-- The reductions of the chosen candidate `C`, when they keep it
deterministic and valid and make it smaller; otherwise `C`. -/
def detReduce (o : Options) (A1 An C : GAut) : GAut :=
  match reduce o.complete C with
  | .ok D =>
      if Wdba.isDet D && Det.smaller D C && Det.valid o.buchi o.stateBased A1 An D then D else C
  | .error _ => C

/-- The automaton of `¬φ` for the deterministic stage: the one translated
already, or else the tableau automaton (`negFor`). -/
def detNeg (aps : List String) (φ : LTL) (n : Nat) : Option GAut → Option GAut
  | some B => some B
  | none => negFor aps φ n true

/-- With `-D`, when `R` is not deterministic: the smallest deterministic
candidate that passes the validation against `A1` (the automaton of `φ`,
whose tableau has `n` states) and the automaton of `¬φ` (`An`, or the
tableau automaton when `n ≤ mergeNegMax`), reduced (`detReduce`) and
completed when requested, and otherwise `R`.  Tried when `A1` has at
most `detMax` states. -/
def detStage (o : Options) (aps : List String) (φ : LTL) (A1 : GAut) (n : Nat)
    (bs : List GAut) (An : Option GAut) (R : GAut) : GAut :=
  if !o.deterministic || Wdba.isDet R || decide (detMax < A1.numStates) then R else
  match detNeg aps φ n An with
  | none => R
  | some An =>
      match Det.best o.buchi o.stateBased A1 An (detCands o A1 bs) with
      | some C => completeStage o (detReduce o A1 An C)
      | none => R

/-- The explicit automaton for formula `φ` under options `o` and tuning
`t`, over the propositions `aps` (which must contain those of the
formula).  With
`-B` or `-S` the states of the generalized Büchi automaton are merged
before the Büchi and state-based stages, and in every mode those of the
result; both use one translation of the negation, and so does the removal
of an accepting sink at the end when `t` enables it. -/
def tgbaAps (aps : List String) (t : Tuning) (o : Options) (φ : LTL) : Except String GAut := do
  let φ' := o.input φ
  let ψ := xpush (simplify (xpush (toNnf aps true φ')))
  let (A1, n) ← front o ψ
  let pre := (o.buchi || o.stateBased) && mergeOk A1
  let An0 := negFor aps φ' n pre
  let A1m := greedyOpt {} An0 A1
  let R3 ← finish o A1m
  let R ← withGF o ψ R3
  let R := wdbaStage o aps φ' A1 n (Wdba.isObligation ψ) R
  -- the negation is translated at most once
  let An1 := if mergeOk R && !pre then negFor aps φ' n true else An0
  let G1 := keepDet o R (greedyOpt o An1 R)
  let G := keepDet o G1 (redirectIf t o An1 G1)
  return detStage o aps φ' A1 n [A1, A1m, R3, R] An1 G

/-- `tgbaAps` over the propositions of the formula. -/
def tgbaWith (t : Tuning) (o : Options) (φ : LTL) : Except String GAut :=
  tgbaAps (collectAps [] (o.input φ)) t o φ

/-! ## Generic acceptance (`-G`) -/

/-- The options for a part of a formula translated with `-G`: the part
itself, generalized Büchi (Büchi for `-P`, whose products of Büchi and
co-Büchi parts may have parity conditions), complete when `c`. -/
def partOpts (o : Options) (c : Bool) : Options :=
  { o with negate := false, complete := c, generic := false, buchi := o.parity }

/-- The largest automaton of a formula for which the negation is
translated for its dual (on the random corpora every dual that was
smaller replaced an automaton of at most 6 states). -/
def dualMax : Nat := 16

/-- The largest tableau of the negation for which it is translated for
its dual, for an automaton of `n` states (the dual must be smaller). -/
def dualTableauMax (n : Nat) : Nat := 4 * n + 16

/-- The automaton of `φ` as a whole (complete when `c`): the generalized
Büchi automaton `G`, or the dual of the deterministic complete automaton
of `¬φ` when that has fewer states (or as many and fewer edges). -/
def wholeAut (aps : List String) (t : Tuning) (o : Options) (c : Bool) (φ : LTL) :
    Except String EAut := do
  let G ← tgbaAps aps t (partOpts o c) φ
  let E : EAut := ⟨G, .genBuchi G.numSets⟩
  if G.numStates ≤ 1 || dualMax < G.numStates then return E
  match tableauAut aps φ false (dualTableauMax G.numStates) with
  | .error _ => return E
  | .ok _ =>
    match tgbaAps aps t (partOpts o true) (.not φ) with
    | .ok D => return if betterAut D G && Wdba.isDet D then ⟨D, .genCoBuchi D.numSets⟩ else E
    | .error _ => return E

/-- The connective at the top of a formula and its operands. -/
def boolOp : LTL → Option (Generic.Op × LTL × LTL)
  | .and a b => some (.and, a, b)
  | .or a b => some (.or, a, b)
  | .xor a b => some (.xor, a, b)
  | .equiv a b => some (.equiv, a, b)
  | .implies a b => some (.implies, a, b)
  | _ => none

/-- `B` instead of `A` when it has fewer states, or as many and fewer
edges. -/
def betterE (A B : EAut) : EAut := if betterAut B.aut A.aut then B else A

/-- How deep Boolean combinations are split with `-G`. -/
def genDepth : Nat := 64

/-- Whether splitting the Boolean combination `φ` may pay (a heuristic):
`φ` is not a syntactic obligation (its minimal WDBA is small already),
and an operand, after merging nested uses of the same connective, is
suspendable (`G F a`, `F G a`, …) or such a combination itself. -/
def splitWorthy (aps : List String) : Nat → LTL → Bool
  | 0, _ => false
  | fuel + 1, φ =>
    let susp (f : LTL) : Bool := Nnf.isSusp (toNnf aps true f)
    let ops : List LTL := match φ with
      | .not a => [a]
      | _ => match boolOp φ with
        | some (op, a, b) => flat op fuel a ++ flat op fuel b
        | none => []
    !ops.isEmpty && !Wdba.isObligation (toNnf aps true φ) &&
      ops.any fun f => susp f || splitWorthy aps fuel f
where
  /-- The operands of nested uses of `op`. -/
  flat (op : Generic.Op) : Nat → LTL → List LTL
    | 0, f => [f]
    | n + 1, f => match boolOp f with
      | some (op', a, b) => if op' == op then flat op n a ++ flat op n b else [f]
      | none => [f]

/-- The largest product built for `-G`, counted as the product of the
numbers of states (products that paid on the corpora were much smaller). -/
def genProductMax : Nat := 256

/-- The most edges whose labels `isDetB` compares pairwise. -/
def genDetEdgeMax : Nat := 4096

/-- `Wdba.isDet` on automata with at most `genDetEdgeMax` edges, `false`
on larger ones (the test is quadratic in the edges of a state). -/
def isDetB (A : GAut) : Bool := decide (A.numEdges ≤ genDetEdgeMax) && Wdba.isDet A

/-- Every state has an enabled edge for every letter (a check). -/
def isComplete (A : GAut) : Bool := A.edges.all fun es => missing es = .ff

/-- The product of `A` and `B` for the connective `op`, when they are
deterministic as `op` needs, not too large, and the product is complete
when `c`. -/
def prodCand (op : Generic.Op) (c : Bool) (A B : EAut) : Option EAut :=
  let (_, da, db) := Generic.needs op
  if (!da || isDetB A.aut) && (!db || isDetB B.aut) &&
      A.aut.numStates * B.aut.numStates ≤ genProductMax then
    match Generic.product A.aut B.aut genProductMax with
    | .ok P => if !c || isComplete P then some ⟨P, Generic.combine op A.aut.numSets A.acc B.acc⟩
      else none
    | .error _ => none
  else none

/-- The complement of a complete automaton `A`, when it is deterministic:
the negated condition. -/
def notCand (A : EAut) : Option EAut :=
  if isDetB A.aut then some ⟨A.aut, A.acc.neg⟩ else none

/-- The largest tableau of an operand that is translated as a whole for
a product. -/
def leafTableauMax : Nat := 64

/-- An operand translated as a whole for a product, when its tableau is
not too large. -/
def leafAut (aps : List String) (t : Tuning) (o : Options) (c : Bool) (φ : LTL) :
    Except String EAut :=
  match tableauAut aps φ true leafTableauMax with
  | .ok _ => wholeAut aps t o c φ
  | .error e => .error e

/-- The product candidate for `op` applied to `a` and `b`, whose automata
`rec` gives (complete when `c` or `op` needs it); the right operand is
translated only when the left one will do. -/
def binCand (rec : Bool → LTL → Except String EAut) (op : Generic.Op) (c : Bool) (a b : LTL) :
    Option EAut :=
  let (cc, da, _) := Generic.needs op
  match rec (cc || c) a with
  | .ok A =>
      if da && !isDetB A.aut then none
      else match rec (cc || c) b with
        | .ok B => prodCand op c A B
        | .error _ => none
  | .error _ => none

/-- The negation of a Boolean combination, pushed one level down. -/
def pushNot : LTL → Option LTL
  | .not a => some a
  | .and a b => some (.or (.not a) (.not b))
  | .or a b => some (.and (.not a) (.not b))
  | .implies a b => some (.and a (.not b))
  | .xor a b => some (.equiv a b)
  | .equiv a b => some (.xor a b)
  | _ => none

/-- The candidate from the operands of a Boolean combination, whose
automata `rec` gives. -/
def splitCand (rec : Bool → LTL → Except String EAut) (c : Bool) : LTL → Option EAut
  | .not a =>
      match pushNot a with
      | some b => (rec c b).toOption
      | none =>
        match rec true a with
        | .ok A => notCand A
        | .error _ => none
  | .and a b => binCand rec .and c a b
  | .or a b => binCand rec .or c a b
  | .xor a b => binCand rec .xor c a b
  | .equiv a b => binCand rec .equiv c a b
  | .implies a b => binCand rec .implies c a b
  | _ => none

/-- The automaton of `φ` with any acceptance condition (complete when
`c`).  At the `top`: the automaton of the whole formula, or, for a
Boolean combination worth splitting, the product of the automata of its
operands when that is smaller (or has one state, when the whole formula
is not translated).  Below the top, as in Spot, a formula that is split
is not translated as a whole: a Boolean combination worth splitting gives
the product or nothing, other operands their whole automaton when their
tableau is small.  The operands are translated the same way, `fuel`
levels deep. -/
def genAut (aps : List String) (t : Tuning) (o : Options) (top : Bool) :
    Nat → Bool → LTL → Except String EAut
  | 0, c, φ => if top then wholeAut aps t o c φ else leafAut aps t o c φ
  | fuel + 1, c, φ =>
    if !splitWorthy aps genDepth φ then
      if top then wholeAut aps t o c φ else leafAut aps t o c φ
    else
    match splitCand (genAut aps t o false fuel) c φ with
    | some P =>
        if !top || P.aut.numStates ≤ 1 then .ok P
        else match wholeAut aps t o c φ with
          | .ok W => .ok (betterE W P)
          | .error _ => .ok P
    | none => if top then wholeAut aps t o c φ else .error "no product"

/-- The HOA automaton of an automaton with a condition. -/
def eToAut (aps : List String) (E : EAut) : Aut :=
  { toAut aps E.aut with acc := E.acc }

/-- The automaton with any acceptance condition, for `-G`. -/
def genericWith (t : Tuning) (o : Options) (φ : LTL) : Except String Aut := do
  let aps := collectAps [] (o.input φ)
  let E ← genAut aps t o true genDepth o.complete (o.input φ)
  return eToAut aps E

/-! ## Parity acceptance (`-P`, `-p`, `Impl/Parity.lean`) -/

/-- The automaton of `φ` with a parity condition (complete when `c`):
the result of the `-G` stage when its condition is a parity condition
(with `-P` its parts are Büchi automata, so the products of two parts
have parity conditions), and otherwise the automaton of the whole
formula (Büchi, or the co-Büchi dual of the negation). -/
def parityCand (aps : List String) (t : Tuning) (o : Options) (c : Bool) (φ : LTL) :
    Except String EAut := do
  let E ← genAut aps t o true genDepth c φ
  if (Parity.kindOf E).isSome then return E
  wholeAut aps t o c φ

/-- The largest deterministic parity automaton built by determinization,
and the units of letter splitting it may use. -/
def detParMax : Nat := 20000
def detParBudget : Nat := 20000000

/-- The complete deterministic automaton of `¬φ`, when it is
deterministic, with the dual condition (co-Büchi with `-P`). -/
def dualCand (aps : List String) (t : Tuning) (o : Options) (φ : LTL) : Option EAut :=
  match tgbaAps aps t (partOpts o true) (.not φ) with
  | .ok D => if isDetB D then some ⟨D, .genCoBuchi D.numSets⟩ else none
  | .error _ => none

/-- The determinization of `B` (`Impl/Safra.lean`), minimized, with
state-based acceptance when `sb`; with `neg` the other style, which
complements it. -/
def safraCand (sb neg : Bool) (B : GAut) : Option EAut := do
  let P ← Safra.determinize B detParMax detParBudget
  let P := Safra.minimize P
  let P := if neg then ⟨P.aut, AccCond.parity false false P.aut.numSets⟩ else P
  if sb then Safra.toStateBased P detParMax |>.map Safra.minimize else some P

/-- The smallest of the candidates (the first on a tie). -/
def smallestE : List EAut → Option EAut
  | [] => none
  | E :: Es => match smallestE Es with
    | some F => some (if betterAut F.aut E.aut then F else E)
    | none => some E

/-- The largest automaton the proved determinization (`provedDet`) may
build, as for the checked one (`detParMax`). -/
def provedDetMax : Nat := 20000

/-- The work the proved determinization may do, in units of one edge of
the Büchi automaton followed for one class of letters, so that a formula
whose determinization is too costly fails quickly. -/
def provedDetBudget : Nat := 50000000

/-- The number of classes of letters on which every label of `B` is
constant, which bounds the successors of each tree. -/
def labelClasses (B : GAut) : Nat :=
  (Monitor.split (B.edges.toList.flatMap fun es => es.map fun e => ⟨0, e.label, []⟩)).length

/-- The number of trees the proved determinization of `B` may build: a
tree has at most `labelClasses B` successors, each computed from at most
every edge of `B`, so the work is at most states × classes × edges. -/
def provedDetLimit (B : GAut) : Nat :=
  let edges := B.edges.foldl (fun n es => n + es.length) 0
  min provedDetMax (provedDetBudget / (max 1 (labelClasses B) * max 1 edges))

/-- The proved determinization (`Impl/PSafra.lean`) of the Büchi
automaton of `φ` (not completed), with state-based acceptance when `-S`
asks for it; it needs no validation, and fails only beyond
`provedDetLimit B` states. -/
def provedDet (aps : List String) (t : Tuning) (o : Options) (φ : LTL) : Except String EAut := do
  let B ← tgbaAps aps t { partOpts o false with buchi := true, stateBased := false } φ
  let P ← PSafra.determinize B (provedDetLimit B)
  if o.stateBased then
    let S ← toStateBased P.aut stateLimit
    return ⟨S, P.acc⟩
  else return P

/-- A deterministic parity automaton for `φ` by determinization of its
Büchi automaton or of that of `¬φ` (complemented), the smaller one
that the validation (`Parity.valid`) accepts; when there is none, with
`fb` the proved determinization (`provedDet`), which is larger, and
otherwise an error. -/
def detParity (aps : List String) (t : Tuning) (o : Options) (fb : Bool) (φ : LTL) :
    Except String EAut := do
  let bo : Options := { partOpts o true with buchi := true, stateBased := false }
  let B ← tgbaAps aps t bo φ
  let Bn ← tgbaAps aps t bo (.not φ)
  let cs := [safraCand o.stateBased false B, safraCand o.stateBased true Bn].filterMap id
  match smallestE (cs.filter (Parity.valid B Bn)) with
  | some P => return P
  | none =>
      if fb then provedDet aps t o φ
      else if cs.isEmpty then .error "-D with parity acceptance: the determinization is too large"
      else .error "-D with parity acceptance: the determinization failed its validation"

/-- With `-D`, the determinization is also tried when the smallest
deterministic candidate has more than this many times the states of the
automaton of the whole formula. -/
def detParRatio : Nat := 2

/-- The automaton of the whole formula: `E` unless the formula is split. -/
def wholeIf (aps : List String) (t : Tuning) (o : Options) (c : Bool) (φ : LTL) (E : EAut)
    (split : Bool) : Except String EAut :=
  if split then wholeAut aps t o c φ else .ok E

/-- With `-D`, when `E` (the automaton of `parityCand`) is not
deterministic or the formula is `split`: the smallest deterministic
candidate among `E`, the automaton of the whole formula and the dual of
the negation's, and, when there is none or it is large
(`detParRatio`), the determinizations; the proved one only when there is
no deterministic candidate. -/
def parityDet (aps : List String) (t : Tuning) (o : Options) (c : Bool) (φ : LTL) (E : EAut)
    (split : Bool) : Except String EAut := do
  let W ← wholeIf aps t o c φ E split
  let cs := ([E, W] ++ (dualCand aps t o φ).toList).filter (isDetB ·.aut)
  match smallestE cs with
  | some C =>
      if C.aut.numStates ≤ detParRatio * W.aut.numStates then return C
      else
        match detParity aps t o false φ with
        | .ok D => return (if betterAut D.aut C.aut then D else C)
        | .error _ => return C
  | none => detParity aps t o true φ

/-- The parity automaton of `φ`; with `-D` a deterministic one (complete
when `c`): that of `parityCand` when it is deterministic and the formula
is not split (it is then the automaton of the whole formula), and
otherwise `parityDet`. -/
def parityAut (aps : List String) (t : Tuning) (o : Options) (c : Bool) (φ : LTL) :
    Except String EAut := do
  let E ← parityCand aps t o c φ
  let split := splitWorthy aps genDepth φ
  if !o.deterministic || (isDetB E.aut && (E.aut.numStates ≤ 1 || !split)) then
    return Parity.dropAll E
  return Parity.dropAll (← parityDet aps t o c φ E split)

/-- Every edge (or state) of the printed automaton has exactly one
acceptance set (a check, `Parity.coloredB_spec`). -/
def Aut.coloredB (A : Aut) : Bool :=
  (List.range A.numStates).all fun q =>
    if A.stateBased then Parity.single (A.marksOf q) else (A.out q).all fun e => Parity.single e.marks

/-- The automaton `E` (printed as `A`) has the shape the options ask for:
a parity condition of the kind and style asked for, well formed,
complete, state-based, colored and deterministic when asked for. -/
def parityShapeOk (o : Options) (E : EAut) (A : Aut) : Bool :=
  (Parity.kinds.any fun (mx, od) => o.parityMax.all (· == mx) && o.parityOdd.all (· == od) &&
      E.acc == AccCond.parity mx od E.aut.numSets) && E.aut.wfb &&
    (!o.complete || isComplete E.aut) && (!o.stateBased || E.aut.stateBased) &&
    (!o.colored || A.coloredB) && (!o.deterministic || A.isDetB)

/-- The automaton with parity acceptance, for `-P` and `-p`: of the kind
and style asked for, colored with `-p`; the shape the options ask for is
checked. -/
def parityWith (t : Tuning) (o : Options) (φ : LTL) : Except String Aut := do
  let aps := collectAps [] (o.input φ)
  let E ← parityAut aps t o o.complete (o.input φ)
  let E := Parity.toKind o.parityMax o.parityOdd (if o.colored then Parity.colorize E else E)
  if parityShapeOk o E (eToAut aps E) then return eToAut aps E
  else .error "internal error: the parity automaton does not have the requested shape"

/-! ## Monitors (`-M`, `Impl/Monitor.lean`) -/

/-- The options for the generalized Büchi automaton a monitor is built
from. -/
def monOpts (o : Options) : Options :=
  { o with buchi := false, stateBased := false, complete := false, deterministic := false,
           generic := false, monitor := false }

/-- The most powerset states tried for a monitor of `n` states without
`-D`. -/
def detMonMax (n : Nat) : Nat := 8 * n + 16

/-- The monitor of `φ` (before completion): the reduced monitor of its
generalized Büchi automaton; with `-D` the minimal deterministic monitor;
without, that one when it has at most as many states and a powerset of at
most `detMonMax` states, as Spot's `-M` does. -/
def monitorG (aps : List String) (t : Tuning) (o : Options) (φ : LTL) : Except String GAut := do
  let G ← tgbaAps aps t (monOpts o) φ
  let M ← Monitor.monitorOf aps G stateLimit
  let R ← reduce false M
  -- the reductions never add acceptance sets; `Proof/Pipeline.lean` only needs this test
  let R := if R.numSets = 0 then R else M
  if o.deterministic then Monitor.detMonitor R stateLimit
  else match Monitor.detMonitor R (detMonMax R.numStates) with
    | .ok D => return if D.numStates ≤ R.numStates && Wdba.isDet D then D else R
    | .error _ => return R

/-- The monitor for `-M`, completed with `-C`; with `-D` it must pass the
determinism test. -/
def monitorWith (t : Tuning) (o : Options) (φ : LTL) : Except String Aut :=
  if o.buchi || o.generic then .error "internal error: -M with another acceptance type"
  else do
    let aps := collectAps [] (o.input φ)
    let R ← monitorG aps t o φ
    let A := toAut aps (completeStage o R)
    if o.deterministic && !A.isDetB then
      .error "internal error: the deterministic monitor is not deterministic"
    else return A

/-- The automaton for formula `φ` under options `o` and tuning `t`: the
generalized Büchi automaton, with `generic` (and not `buchi`) any
acceptance condition, with `monitor` a monitor, or with `parity` (and
none of these) a parity condition. -/
def translateWith (t : Tuning) (o : Options) (φ : LTL) : Except String Aut :=
  if o.monitor then monitorWith t o φ
  else if o.parityOut then parityWith t o φ
  else if o.generic && !o.buchi then genericWith t o φ
  else do
    let G ← tgbaWith t o φ
    return toAut (collectAps [] (o.input φ)) G

/-- The automaton for formula `φ` under options `o`, with the default
tuning (no sink redirection). -/
def translate (o : Options) (φ : LTL) : Except String Aut :=
  translateWith {} o φ

end Ltl2tgba
