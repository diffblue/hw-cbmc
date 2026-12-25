/-
Module: Proof — an abstraction that is closed under dependency is precise

When the visible latches contain the latches that the property and the
constraints read, and the latches that the next-state functions of the
visible latches read, then every abstract counterexample can be replayed
on the concrete model: start from the same initial state, and use the same
inputs.  The visible latches then have the same values as in the abstract
counterexample, by induction over the timeframes.
-/

import Cegar.Spec.Queries

namespace Cegar

variable {L ι : Type}

/-- the concrete run from `s0` with the inputs `χ` -/
def replay (D : Design L ι) (s0 : State L) (χ : Nat → ι) : Nat → State L
  | 0 => s0
  | t + 1 => fun l => D.next l (replay D s0 χ t) (χ t)

theorem replay_agrees {D : Design L ι} {dep : L → L → Prop} {S V : L → Prop}
    (hnext : NextReads D dep) (hclosed : Closed dep S V)
    {σ : Nat → State L} {χ : Nat → ι} {k : Nat} (hrun : IsRun D V σ χ k) :
    ∀ t, t ≤ k → SameVisible V (replay D (σ 0) χ t) (σ t) := by
  intro t
  induction t with
  | zero => intro _ l _; rfl
  | succ t ih =>
    intro ht l hl
    have ih' := ih (by omega)
    show D.next l (replay D (σ 0) χ t) (χ t) = σ (t + 1) l
    rw [hrun.2 t (by omega) l hl]
    exact hnext l _ _ (χ t) (fun l' hdep => ih' l' (hclosed.2 l l' hl hdep))

/-- The abstract counterexample is concrete. -/
theorem precise_of_closed {D : Design L ι} {dep : L → L → Prop}
    {S V : L → Prop} (hnext : NextReads D dep) (hreads : PropConsReads D S)
    (hclosed : Closed dep S V) {σ : Nat → State L} {χ : Nat → ι} {k : Nat}
    (hcex : IsCex D V σ χ k) : IsCex D allLatches (replay D (σ 0) χ) χ k := by
  obtain ⟨⟨hinit, hrun⟩, hprop⟩ := hcex
  have hagree := replay_agrees hnext hclosed hrun
  have hS : ∀ t, t ≤ k → ∀ l, S l → replay D (σ 0) χ t l = σ t l :=
    fun t ht l hl => hagree t ht l (hclosed.1 l hl)
  refine ⟨⟨hinit, ?_, ?_⟩, ?_⟩
  · intro t ht
    exact ((hreads _ _ (χ t) (hS t ht)).2).2 (hrun.1 t ht)
  · intro t _ l _
    rfl
  · intro hp
    exact hprop (((hreads _ _ (χ k) (hS k (Nat.le_refl k))).1).1 hp)

end Cegar
