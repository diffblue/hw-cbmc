/-
Module: Implementation — the translation pipeline

Formula → NNF → `X` moved outwards → tableau → merged parallel edges →
reductions (useless states removed → merged (bi)similar states →
acceptance cleanup → edges pruned by simulation → validated merging) →
(Büchi → the same reductions) → (state-based, validated merging) →
(complete) → HOA automaton.  The reductions are not repeated when the
Büchi stage leaves the automaton unchanged.  `Proof/Pipeline.lean` proves
that every result fulfils the Spot contract of `SpotContract/Options.lean`.
-/

import Ltl2tgba.Impl.Post
import Ltl2tgba.Impl.Prune
import Ltl2tgba.Impl.Bisim
import Ltl2tgba.Impl.Sim
import Ltl2tgba.Impl.SimPrune
import Ltl2tgba.Impl.Acc
import Ltl2tgba.Impl.ValRed
import Ltl2tgba.Impl.XPush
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

/-- The validated reduction again after the switch to state-based
acceptance, where delayed simulation finds more. -/
def valRedStage (o : Options) (A : GAut) : GAut :=
  if o.stateBased then valRed A else A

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

/-- The reductions of an explicit automaton. -/
def reduce (A : GAut) : Except String GAut := do
  let A ← prune A stateLimit
  let A ← bisim A stateLimit
  let A ← simReduce A stateLimit
  let A ← bisim (cleanAcc A) stateLimit
  let A ← prune (simPrune A) stateLimit
  let A ← simReduce A stateLimit
  return valRed A

/-- Whether `buchiStage` changes `A`: Büchi acceptance is requested and
`A` does not have exactly one acceptance set. -/
def buchiChanges (o : Options) (A : GAut) : Bool := o.buchi && A.numSets != 1

/-- The reductions again, on the result `A2` of `buchiStage o A1`.  When
that stage did not change `A1`, which is reduced already, they are
skipped. -/
def reduceAgain (o : Options) (A1 A2 : GAut) : Except String GAut :=
  if buchiChanges o A1 then reduce A2 else .ok A2

/-- The automaton for formula `φ` under options `o`. -/
def translate (o : Options) (φ : LTL) : Except String Aut := do
  let φ' := o.input φ
  let aps := collectAps [] φ'
  let ψ := xpush (toNnf aps true φ')
  let (sts, A0) ← explore (tableauSAut liveExec ψ (untilsOf ψ) (hasSereEv ψ)) stateLimit false
  let A0 ← checkLive sts A0
  let A1 ← reduce (mergeParallel A0)
  let A2 ← buchiStage o A1
  let A2 ← reduceAgain o A1 A2
  let A3 ← stateBasedStage o A2
  let A3 := valRedStage o A3
  return toAut aps (completeStage o A3)

end Ltl2tgba
