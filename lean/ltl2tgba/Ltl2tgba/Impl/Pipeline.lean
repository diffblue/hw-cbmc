/-
Module: Implementation — the translation pipeline

Formula → NNF → `X` moved outwards → tableau → merged parallel edges →
useless states removed → merged (bi)similar states → acceptance cleanup →
edges pruned by simulation → validated merging → (Büchi) → the same reductions →
(state-based, validated merging) → (complete) →
HOA automaton.  `Proof/Pipeline.lean` proves that every
result fulfils the Spot contract of `SpotContract/Options.lean`.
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

/-- The automaton for formula `φ` under options `o`. -/
def translate (o : Options) (φ : LTL) : Except String Aut := do
  let φ' := o.input φ
  let aps := collectAps [] φ'
  let ψ := xpush (toNnf aps true φ')
  let (sts, A0) ← explore (tableauSAut liveExec ψ (untilsOf ψ) (hasSereEv ψ)) stateLimit false
  let A0 ← checkLive sts A0
  let A1 ← prune (mergeParallel A0) stateLimit
  let A1 ← bisim A1 stateLimit
  let A1 ← simReduce A1 stateLimit
  let A1 ← bisim (cleanAcc A1) stateLimit
  let A1 ← prune (simPrune A1) stateLimit
  let A1 ← simReduce A1 stateLimit
  let A1 := valRed A1
  let A2 ← buchiStage o A1
  let A2 ← prune A2 stateLimit
  let A2 ← bisim A2 stateLimit
  let A2 ← simReduce A2 stateLimit
  let A2 ← bisim (cleanAcc A2) stateLimit
  let A2 ← prune (simPrune A2) stateLimit
  let A2 ← simReduce A2 stateLimit
  let A2 := valRed A2
  let A3 ← stateBasedStage o A2
  let A3 := valRedStage o A3
  return toAut aps (completeStage o A3)

end Ltl2tgba
