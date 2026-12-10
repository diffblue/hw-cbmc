/-
Module: Implementation — fixed-point iteration

Models `bdd_model_checkert::fixedpoint`:

    mini_bddt bdd_model_checkert::fixedpoint(
      std::function<mini_bddt(mini_bddt)> tau, mini_bddt x)
    {
      while(true)
      {
        mini_bddt image = tau(x);
        if((image == x).is_true())
          return x;
        x = image;
      }
    }

The C++ function is partial: whether it terminates depends on the `tau`
supplied by the caller.  All four callers (EF, EG, EU, AU) pass a `tau` that
is either inflationary (`x ⊆ tau x`) or deflationary (`tau x ⊆ x`), and that
is what makes the loop terminate on a finite state space.  We therefore
provide two total Lean functions, `lfpFrom` (inflationary callers: EF, EU, AU)
and `gfpFrom` (deflationary caller: EG).  Lean accepts them only with a proof
that the cardinality measure of `Basic.Cardinality` decreases, which is the
termination proof.
-/

import BddEngine.Basic.Cardinality
import BddEngine.Basic.Lemmas

namespace BddEngine

-- The loop's test `(image == x).is_true()` is decided by the BDD package;
-- in the model it is an arbitrary proposition, decided classically.
attribute [local instance] Classical.propDecidable

-- The `h` bound by `if h : ...` below is used by the termination proof, not
-- by the branches.
set_option linter.unusedVariables false

variable {S : Type}

/-- The engine's `fixedpoint` loop, for an inflationary `τ`.  The number of
states *not* in `x` strictly decreases with every iteration that does not
return. -/
noncomputable def lfpFrom [Enumerated S]
    (τ : StateSet S → StateSet S) (hτ : Inflationary τ) (x : StateSet S) :
    StateSet S :=
  if h : τ x = x then x else lfpFrom τ hτ (τ x)
termination_by card x.compl
decreasing_by
  have hsub : (τ x).compl ⊆ x.compl := StateSet.compl_subset_compl (hτ x)
  obtain ⟨s, hs, hns⟩ := StateSet.exists_mem_diff (hτ x) h
  exact card_lt_card hsub hns (fun hc => hc hs)

/-- The engine's `fixedpoint` loop, for a deflationary `τ` (the `EG` caller).
The number of states in `x` strictly decreases with every iteration that does
not return. -/
noncomputable def gfpFrom [Enumerated S]
    (τ : StateSet S → StateSet S) (hτ : Deflationary τ) (x : StateSet S) :
    StateSet S :=
  if h : τ x = x then x else gfpFrom τ hτ (τ x)
termination_by card x
decreasing_by
  obtain ⟨s, hs, hns⟩ := StateSet.exists_mem_diff (hτ x) (fun he => h he.symm)
  exact card_lt_card (hτ x) hs hns

end BddEngine
