/-
Module: Implementation — the symbolic CTL operators

Models `bdd_model_checkert` (src/ebmc/bdd_model_checker.cpp and .h):

    mini_bddt EF(mini_bddt f)
    { return fixedpoint([this](mini_bddt x) { return x | EX(x); }, f); }

    mini_bddt EG(mini_bddt f)
    { return fixedpoint([this](mini_bddt x) { return x & EX(x); }, f); }

    mini_bddt EU(mini_bddt f1, mini_bddt f2)
    { return fixedpoint(
        [this, f1, f2](mini_bddt x) { return x | f2 | (f1 & EX(x)); }, f2); }

    mini_bddt AU(mini_bddt f1, mini_bddt f2)
    { return fixedpoint(
        [this, f1, f2](mini_bddt x) { return x | f2 | (f1 & AX(x)); }, f2); }

    mini_bddt AX(mini_bddt f) { return !EX(!f); }
    mini_bddt AF(mini_bddt f) { return !EG(!f); }
    mini_bddt AG(mini_bddt f) { return !EF(!f); }
    mini_bddt ER(mini_bddt f1, mini_bddt f2) { return !AU(!f1, !f2); }
    mini_bddt AR(mini_bddt f1, mini_bddt f2) { return !EU(!f1, !f2); }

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

end Operators

end BddEngine
