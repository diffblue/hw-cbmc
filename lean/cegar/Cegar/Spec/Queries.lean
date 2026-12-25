/-
Module: Specification — what the solver queries of `bmc_cegart::verify`
establish

`verify` keeps two incremental solver instances, and adds one timeframe to
each per bound `k`:

* the *base* instance has the initial-state constraint in timeframe 0, and
  the constraint that the visible states in timeframes `1, ..., k` are
  pairwise different (`add_simple_path_constraint(..., 1, k)`).  It is asked
  whether there is any such path (`NoSimplePath`), and whether there is one
  that violates the property in timeframe `k` (`NoSimpleCex`);
* the *step* instance has no initial-state constraint, the property in
  timeframes `0, ..., k-1`, and the constraint that the visible states in
  timeframes `0, ..., k` are pairwise different.  It is asked whether the
  property can fail in timeframe `k` (`NoStepCex`).

An answer of "unsatisfiable" is the statement below.  When there are no
visible latches, `add_simple_path_constraint` returns false instead of
adding an empty clause; the statements below hold trivially in that case.
-/

import Cegar.Spec.Design

namespace Cegar

variable {L ι : Type}

/-- The base query with the property: no counterexample with length `k`
whose visible states in timeframes `1, ..., k` are pairwise different. -/
def NoSimpleCex (D : Design L ι) (V : L → Prop) (k : Nat) : Prop :=
  ¬ ∃ σ χ, IsCex D V σ χ k ∧ Simple V σ 1 k

/-- The base query without the property: no run from an initial state with
length `k` whose visible states in timeframes `1, ..., k` are pairwise
different. -/
def NoSimplePath (D : Design L ι) (V : L → Prop) (k : Nat) : Prop :=
  ¬ ∃ σ χ, IsInitRun D V σ χ k ∧ Simple V σ 1 k

/-- The step query: no run with length `k`, from any state, whose visible
states are pairwise different, that satisfies the property in timeframes
`0, ..., k-1` and violates it in timeframe `k`. -/
def NoStepCex (D : Design L ι) (V : L → Prop) (k : Nat) : Prop :=
  ¬ ∃ σ χ, IsRun D V σ χ k ∧ Simple V σ 0 k ∧
    (∀ t, t < k → D.prop (σ t) (χ t)) ∧ ¬ D.prop (σ k) (χ k)

/-- `dep l l'`: the next-state function of `l` reads the latch `l'` at most
if `dep l l'`. -/
def NextReads (D : Design L ι) (dep : L → L → Prop) : Prop :=
  ∀ l s s' x, (∀ l', dep l l' → s l' = s' l') →
    D.next l s x = D.next l s' x

/-- The property and the constraints read only the latches in `S`. -/
def PropConsReads (D : Design L ι) (S : L → Prop) : Prop :=
  ∀ s s' x, (∀ l, S l → s l = s' l) →
    (D.prop s x ↔ D.prop s' x) ∧ (D.cons s x ↔ D.cons s' x)

/-- The visible latches contain `S` and are closed under `dep`. -/
def Closed (dep : L → L → Prop) (S V : L → Prop) : Prop :=
  (∀ l, S l → V l) ∧ (∀ l l', V l → dep l l' → V l')

end Cegar
