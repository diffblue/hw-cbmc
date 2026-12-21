/-
Module: What the abort operators mean

Author: generated for diffblue/hw-cbmc, src/temporal-logic/rewrite_abort.cpp

The two definitions below are the yardstick the rewrite is measured against.
They are stated with the truncated path of `Truncated.lean` and the ordinary
temporal clauses, so that nothing about the rewrite leaks into them.

**The reading of the standard.**  1800-2017 16.12.11 checks the abort condition
at every cycle of the evaluation of the operand, the first and the last
included, and 16.12.14 makes `reject_on (b) φ` the negation of
`accept_on (b) ¬φ`.  F.5.3 evaluates the aborted attempt on the truncated path,
in the weak view for `accept_on` -- an obligation that falls after the abort is
discharged -- and in the strong view for `reject_on`, where it is not.  This
is where `accept_on` "accepts only while the operand is undecided on the
prefix before `b`" (F.5.3.1) comes from: an operand already refuted on that
prefix fails in the weak view too, and so the abort cannot rescue it.

The two definitions are therefore a *reading* of the standard, and the step
from the English text to them is not machine-checked.  They are the assumption
on which the theorems in `Correctness.lean` rest; `Sanity.lean` exercises them
on the designs of the regression tests, which is the evidence that the reading
is the intended one.
-/

import RewriteAbort.Truncated

namespace RewriteAbort

variable {S : Type}

/-- `AcceptOn b φ π i` : the attempt at `accept_on (b) φ` that starts at
position `i` of `π` succeeds.

The attempt is evaluated on `π` truncated at the first cycle at or after `i` in
which `b` holds, in the weak view. -/
noncomputable def AcceptOn (b : S → Prop) (φ : Formula S) (π : Path S)
    (i : Nat) : Prop :=
  satT True (trunc b π i) φ i

/-- `RejectOn b φ π i` : the attempt at `reject_on (b) φ` that starts at
position `i` of `π` succeeds.

Same truncated path, strong view. -/
noncomputable def RejectOn (b : S → Prop) (φ : Formula S) (π : Path S)
    (i : Nat) : Prop :=
  satT False (trunc b π i) φ i

/-- An attempt that is never aborted is the unaborted property.  This is the
sanity check that `trunc` truncates nothing when there is nothing to truncate;
it also says `accept_on` and `reject_on` agree there. -/
theorem acceptOn_of_no_abort {b : S → Prop} {π : Path S} {i : Nat}
    (φ : Formula S) (h : ∀ k, i ≤ k → ¬ b (π k)) :
    (AcceptOn b φ π i ↔ sat π φ i) ∧ (RejectOn b φ π i ↔ sat π φ i) := by
  have htrunc : trunc b π i = fun k => some (π k) := by
    funext k
    exact trunc_eq_some (fun j hij _ => h j hij)
  unfold AcceptOn RejectOn
  rw [htrunc]
  exact ⟨satT_of_total _ _ _ _, satT_of_total _ _ _ _⟩

end RewriteAbort
