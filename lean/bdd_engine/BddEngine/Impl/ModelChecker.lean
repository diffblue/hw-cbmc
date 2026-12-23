/-
Module: Implementation — the symbolic CTL operators

Models `bdd_model_checkert` (src/ebmc/bdd_model_checker.cpp and .h):

    hw_bddt EG(hw_bddt f)
    { return fixedpoint([this](hw_bddt x) { return x & EX(x); }, f); }

    hw_bddt AU(hw_bddt f1, hw_bddt f2)
    { return fixedpoint(
        [this, f1, f2](hw_bddt x) { return x | f2 | (f1 & AX(x)); }, f2); }

    hw_bddt AX(hw_bddt f) { return !EX(!f); }
    hw_bddt AF(hw_bddt f) { return !EG(!f); }
    hw_bddt AG(hw_bddt f) { return !EF(!f); }
    hw_bddt ER(hw_bddt f1, hw_bddt f2) { return !AU(!f1, !f2); }
    hw_bddt AR(hw_bddt f1, hw_bddt f2) { return !EU(!f1, !f2); }

    // the earlier version of EG_fair; see below
    hw_bddt EG_fair(hw_bddt f, const std::vector<hw_bddt> &fairness)
    {
      if(fairness.empty())
        return EG(f);

      return fixedpoint(
        [this, f, &fairness](hw_bddt z)
        {
          hw_bddt result = f;
          for(const auto &fair : fairness)
            result = result & EX(EU(f, z & fair));
          return result;
        },
        f);
    }

`EF` and `EU` now call `backward_lfp`, the frontier fixed point modelled by
`Impl.Frontier` (`EFcode`, `EUcode`), which depends on the options and on
`restrict_care`.  `EFsym` and `EUsym` below are the least fixed points that
the old code computed,

    hw_bddt EF(hw_bddt f)
    { return fixedpoint([this](hw_bddt x) { return x | EX(x); }, f); }

    hw_bddt EU(hw_bddt f1, hw_bddt f2)
    { return fixedpoint(
        [this, f1, f2](hw_bddt x) { return x | f2 | (f1 & EX(x)); }, f2); }

and `Proof.Frontier.EFcode_eq_EFsym` and `EUcode_eq_EUsym` show that the new
code computes the same functions, for every setting of the options and
every `restrict_care`.  The rest of the development (`eval`, `EGfairsym`,
...) is stated with `EFsym` and `EUsym`, and so covers the new code.

`EG_fair` is now `Impl.Liveness.EGfairCode`, which follows the design
relation `designR` (it uses `EX_with_inputs` when a set depends on the
inputs), has the option `fair_until_within_iterate`, fairness on
transitions, and an early exit.  `EGfairsym` below is the earlier version
quoted above; it remains the reference for `FGsym` and `engineFG`, and is
what the new code computes in its input-free mode with `within = f`
(`Proof.LivenessEngine.FGcode_eq_FGsym`).

`EX` itself is `pre R`; `Proof.EX.EX_eq_pre` shows that the model of the
C++ `EX` in `Impl.EX` computes exactly that for `R = netlistR`.

The lemmas `tau*_infl`/`tauEG_defl` are part of the implementation because
`lfpFrom`/`gfpFrom` take them as arguments: they are the termination
obligations of the four call sites.
-/

import BddEngine.Impl.Fixedpoint
import BddEngine.Spec.TransitionSystem

namespace BddEngine

variable {S : Type}

/-- `AX` as the engine computes it, `!EX(!f)`. -/
def AXsym (R : S → S → Prop) (p : StateSet S) : StateSet S :=
  (pre R p.compl).compl

/-! ### The step functions passed to `fixedpoint` -/

/-- `x | EX(x)` -/
def tauEF (R : S → S → Prop) : StateSet S → StateSet S := fun x => x ∪ pre R x

/-- `x & EX(x)` -/
def tauEG (R : S → S → Prop) : StateSet S → StateSet S := fun x => x ∩ pre R x

/-- `x | f2 | (f1 & EX(x))` -/
def tauEU (R : S → S → Prop) (f1 f2 : StateSet S) :
    StateSet S → StateSet S := fun x => (x ∪ f2) ∪ (f1 ∩ pre R x)

/-- `x | f2 | (f1 & AX(x))` -/
def tauAU (R : S → S → Prop) (f1 f2 : StateSet S) :
    StateSet S → StateSet S := fun x => (x ∪ f2) ∪ (f1 ∩ AXsym R x)

theorem tauEF_infl (R : S → S → Prop) : Inflationary (tauEF R) :=
  fun _ _ h => Or.inl h

theorem tauEG_defl (R : S → S → Prop) : Deflationary (tauEG R) :=
  fun _ _ h => h.1

theorem tauEU_infl (R : S → S → Prop) (f1 f2 : StateSet S) :
    Inflationary (tauEU R f1 f2) := fun _ _ h => Or.inl (Or.inl h)

theorem tauAU_infl (R : S → S → Prop) (f1 f2 : StateSet S) :
    Inflationary (tauAU R f1 f2) := fun _ _ h => Or.inl (Or.inl h)

/-! ### The operators -/

section Operators

variable [Enumerated S] (R : S → S → Prop)

noncomputable def EFsym (f : StateSet S) : StateSet S :=
  lfpFrom (tauEF R) (tauEF_infl R) f

noncomputable def EGsym (f : StateSet S) : StateSet S :=
  gfpFrom (tauEG R) (tauEG_defl R) f

noncomputable def EUsym (f1 f2 : StateSet S) : StateSet S :=
  lfpFrom (tauEU R f1 f2) (tauEU_infl R f1 f2) f2

noncomputable def AUsym (f1 f2 : StateSet S) : StateSet S :=
  lfpFrom (tauAU R f1 f2) (tauAU_infl R f1 f2) f2

noncomputable def AFsym (f : StateSet S) : StateSet S := (EGsym R f.compl).compl
noncomputable def AGsym (f : StateSet S) : StateSet S := (EFsym R f.compl).compl

noncomputable def ERsym (f1 f2 : StateSet S) : StateSet S :=
  (AUsym R f1.compl f2.compl).compl

noncomputable def ARsym (f1 f2 : StateSet S) : StateSet S :=
  (EUsym R f1.compl f2.compl).compl

/-- The step of `EG_fair`, for the Emerson-Lei greatest fixed point
`Z = f & AND_i EX E[f U (Z & fair_i)]`:

    hw_bddt result = f;
    for(const auto &fair : fairness)
      result = result & EX(EU(f, z & fair));
-/
noncomputable def tauEGfair (f : StateSet S) (fair : List (StateSet S))
    (z : StateSet S) : StateSet S :=
  fair.foldl (fun result F => result ∩ pre R (EUsym R f (z ∩ F))) f

/-- `bdd_model_checkert::EG_fair`.  The fixed-point loop is `gfpPost`: the
step is not deflationary on every set, but `tauEGfair f fair f ⊆ f`, and the
step is monotone, which is what `gfpPost` needs. -/
noncomputable def EGfairsym (f : StateSet S) (fair : List (StateSet S)) :
    StateSet S :=
  match fair with
  | [] => EGsym R f
  | _ :: _ => gfpPost (tauEGfair R f fair) f

end Operators

end BddEngine
