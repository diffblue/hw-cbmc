/-
Module: Proof — the abstract model over-approximates the concrete one

Making fewer latches visible only drops constraints: every run of the
model with visible latches `V` is a run of the model with any subset of
`V` visible.  In particular, every concrete counterexample is an abstract
one, and the property holds in the concrete model when it holds in the
abstract one.
-/

import Cegar.Spec.Design

namespace Cegar

variable {L ι : Type} {D : Design L ι}

theorem IsRun.mono {V V' : L → Prop} (hV : ∀ l, V' l → V l)
    {σ : Nat → State L} {χ : Nat → ι} {k : Nat} (h : IsRun D V σ χ k) :
    IsRun D V' σ χ k :=
  ⟨h.1, fun t ht l hl => h.2 t ht l (hV l hl)⟩

theorem IsCex.mono {V V' : L → Prop} (hV : ∀ l, V' l → V l)
    {σ : Nat → State L} {χ : Nat → ι} {k : Nat} (h : IsCex D V σ χ k) :
    IsCex D V' σ χ k :=
  ⟨⟨h.1.1, h.1.2.mono hV⟩, h.2⟩

/-- A run with length `k` has a prefix with length `j ≤ k`. -/
theorem IsRun.prefix {V : L → Prop} {σ : Nat → State L} {χ : Nat → ι}
    {k j : Nat} (h : IsRun D V σ χ k) (hj : j ≤ k) : IsRun D V σ χ j :=
  ⟨fun t ht => h.1 t (Nat.le_trans ht hj),
   fun t ht l hl => h.2 t (Nat.lt_of_lt_of_le ht hj) l hl⟩

theorem IsInitRun.prefix {V : L → Prop} {σ : Nat → State L} {χ : Nat → ι}
    {k j : Nat} (h : IsInitRun D V σ χ k) (hj : j ≤ k) :
    IsInitRun D V σ χ j :=
  ⟨h.1, h.2.prefix hj⟩

/-- Soundness of the localization abstraction. -/
theorem abstraction_sound {V : L → Prop} (h : Holds D V) : HoldsConcrete D :=
  fun σ χ k hcex => h σ χ k (hcex.mono (fun _ _ => trivial))

end Cegar
