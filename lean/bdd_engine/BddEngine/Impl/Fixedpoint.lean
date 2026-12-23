/-
Module: Implementation — fixed-point iteration

Models `bdd_model_checkert::fixedpoint`:

    hw_bddt bdd_model_checkert::fixedpoint(
      std::function<hw_bddt(hw_bddt)> tau,
      hw_bddt x)
    {
      while(true)
      {
        hw_bddt image = tau(x);

        if(image.e == x.e)
          return x;

        x = image;
      }
    }

The C++ function is partial: whether it terminates depends on the `tau`
supplied by the caller.  Three of its four callers (`backward_lfp` with
`options.frontier` off, on behalf of EF and EU; EG; AU) pass a `tau` that is
either inflationary (`x ⊆ tau x`) or deflationary (`tau x ⊆ x`); the fourth,
the Emerson-Lei step of `EG_fair`, is deflationary only on the sets the loop
actually visits (see `gfpPost` below). That is what makes each loop
terminate on a finite state space.  We therefore provide three total Lean
functions: `lfpFrom` (inflationary callers: `backward_lfp`, AU), `gfpFrom`
(deflationary caller: EG) and `gfpPost` (the `EG_fair` caller).  The
frontier loop of `backward_lfp` is `Impl.Frontier.frontierLoop`.  Lean accepts them only with a proof that the cardinality measure
of `Basic.Cardinality` decreases, which is the termination proof.
-/

import BddEngine.Basic.Cardinality
import BddEngine.Basic.Lemmas

namespace BddEngine

-- The loop's test `image.e == x.e` is decided by the BDD package;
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

/-- The engine's `fixedpoint` loop for a `τ` that is monotone and whose first
step from `x` stays inside `x` (`τ x ⊆ x`).  This is the shape of the
Emerson-Lei step of `bdd_model_checkert::EG_fair`, which is not deflationary
on every set, only on the sets the loop visits: `τ f ⊆ f` for the starting
point `f`, and then `τ (τ x) ⊆ τ x` follows from monotonicity.

The loop recurses only when `τ x ⊆ x` holds, and then the number of states in
`x` strictly decreases.  The branch for `¬ τ x ⊆ x` returns `x`; it is never
taken by the loop that the C++ runs (`Proof.Fixedpoint.gfpPost_isFixed` needs
`Monotone τ` and `τ x ⊆ x` for the starting point, and shows that the
recursive calls keep them), and exists so that Lean accepts the definition
without a termination argument that depends on `τ`. -/
noncomputable def gfpPost [Enumerated S]
    (τ : StateSet S → StateSet S) (x : StateSet S) : StateSet S :=
  if h : τ x ⊆ x then
    (if h' : τ x = x then x else gfpPost τ (τ x))
  else x
termination_by card x
decreasing_by
  obtain ⟨s, hs, hns⟩ := StateSet.exists_mem_diff h (fun he => h' he.symm)
  exact card_lt_card h hs hns

end BddEngine
