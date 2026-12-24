/-
Module: Proofs — anti-vacuity checks for the bridge theorem

The hypotheses of `ebmc_buechi_correct` can all hold together, and then
its conclusions say something: for the formula `true` (the property
`false`, negated) the instrumented condition fails on some product path,
and for the formula `false` (the property `true`) it holds on all of
them.  The automata are the one-state outputs of `ltl2tgba -B -C` for
`true` and `false`; the model is a one-state system with a self-loop.
Nothing in the correctness theorems depends on this module.
-/

import Ltl2tgbaBuechi.Proof.Bridge

namespace Ltl2tgbaBuechi
namespace Sanity

open Ltl2tgba (Aut LTL Models Fulfils)
open Buechi (TransitionSystem Path IsPath Valid product)

/-- One state with a `t` self-loop; accepting when `acc`. -/
def loopAut (acc : Bool) : Aut where
  aps := []
  start := 0
  edges := [[{ dst := 0, label := .tt, marks := [] }]]
  stateMarks := [if acc then [0] else []]
  numSets := 1
  stateBased := true
  acc := .genBuchi 1

/-- `loopAut acc` is well-formed. -/
theorem loopAut_wellFormed (acc : Bool) : (loopAut acc).WellFormed := by
  refine ⟨by simp [Aut.numStates, loopAut], rfl, ?_, ?_, ?_, ?_⟩
  · intro q hq e he
    have hq0 : q = 0 := by simp [Aut.numStates, loopAut] at hq; omega
    subst hq0
    simp [Aut.out, loopAut] at he
    subst he
    simp [Aut.numStates, loopAut]
  · intro q hq m hm
    have hq0 : q = 0 := by simp [Aut.numStates, loopAut] at hq; omega
    subst hq0
    cases acc <;> simp_all [Aut.marksOf, loopAut]
  · intro h; cases h
  · intro i hi
    have : i = 0 := by simpa [loopAut, Ltl2tgba.AccCond.genBuchi, Ltl2tgba.AccCond.conj,
      Ltl2tgba.AccCond.sets] using hi
    simp [this, loopAut]

/-- `loopAut acc` is complete. -/
theorem loopAut_complete (acc : Bool) : (loopAut acc).Complete := by
  intro q hq v
  have hq0 : q = 0 := by simp [Aut.numStates, loopAut] at hq; omega
  subst hq0
  exact ⟨{ dst := 0, label := .tt, marks := [] }, by simp [Aut.out, loopAut], rfl⟩

/-- `loopAut acc` accepts every word when `acc`, and none otherwise. -/
theorem loopAut_accepts (acc : Bool) (w : Ltl2tgba.Word) :
    (loopAut acc).Accepts w ↔ acc = true := by
  have hrun : (loopAut acc).IsRun w (fun _ => 0)
      (fun _ => { dst := 0, label := .tt, marks := [] }) :=
    ⟨rfl, fun _ => ⟨by simp [Aut.out, loopAut], rfl, rfl⟩⟩
  have hg : Ltl2tgba.AccCond.genBuchi 1 = .inf 0 := rfl
  constructor
  · rintro ⟨q, e, ⟨h0, hstep⟩, hacc⟩
    have hq : ∀ i, q i = 0 := by
      intro i
      induction i with
      | zero => exact h0
      | succ i ih =>
        have := hstep i
        rw [ih] at this
        simp [Aut.out, loopAut] at this
        rw [← this.2.1, this.1]
    simp only [Aut.AcceptingRun, loopAut, hg, Ltl2tgba.AccCond.Holds] at hacc
    obtain ⟨m, -, hm⟩ := hacc 0
    have he : e m = { dst := 0, label := .tt, marks := [] } := by
      have := (hstep m).1
      rw [hq m] at this
      simpa [Aut.out, loopAut] using this
    rw [he, hq m] at hm
    cases acc <;> simp_all [Aut.marksOf]
  · intro h
    subst h
    refine ⟨_, _, hrun, ?_⟩
    simp only [Aut.AcceptingRun, loopAut, hg, Ltl2tgba.AccCond.Holds]
    intro n
    exact ⟨n, Nat.le_refl n, by simp [Aut.marksOf]⟩

/-- `loopAut true` is a correct output for `true`, `loopAut false` for
`false`, with ebmc's options. -/
theorem loopAut_fulfils (acc : Bool) :
    Fulfils ebmcOptions (if acc then .tt else .ff) (loopAut acc) := by
  have hp : ebmcOptions.parityOut = false := rfl
  have hm : ebmcOptions.monitor = false := rfl
  refine ⟨loopAut_wellFormed acc, fun _ w => ?_, fun _ => rfl, fun _ => rfl,
    fun _ => loopAut_complete acc, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  rotate_left
  · intro h; rw [hp] at h; cases h
  · intro h; rw [hp] at h; cases h
  · intro h; rw [hp] at h; cases h
  · intro h; rw [hm] at h; cases h
  rw [loopAut_accepts]
  cases acc <;> simp [Ltl2tgba.Options.input, ebmcOptions, Models, Ltl2tgba.Sat]

/-- A one-state system with a self-loop. -/
def unitSystem : TransitionSystem Unit where
  init _ := True
  step _ _ := True

/-- The hypotheses hold together, and the conclusion is not vacuous: for
the property `false` (formula `true`) the encoded condition fails on some
product path. -/
theorem property_false_refuted :
    ¬ ∀ path, IsPath (product unitSystem
        (Buechi.Hoa.toAutomaton (Buechi.Hoa.cleanup (toHoa (loopAut true)))
          (atomOf (loopAut true).aps fun _ => fun _ => false))) path →
      Buechi.Hoa.EncodedPath (Buechi.Hoa.cleanup (toHoa (loopAut true)))
        (atomOf (loopAut true).aps fun _ => fun _ => false) path := by
  have h := (ebmc_buechi_correct unitSystem (fun _ => False) (fun _ => fun _ => false)
    .tt (loopAut true) _ (loopAut_fulfils true) rfl
    (fun _ _ => by simp [Models, Ltl2tgba.Sat])).1
  rw [← h]
  intro hv
  exact hv (fun _ => ()) ⟨trivial, fun _ => trivial⟩

/-- For the property `true` (formula `false`) the encoded condition holds
on every product path. -/
theorem property_true_proved :
    ∀ path, IsPath (product unitSystem
        (Buechi.Hoa.toAutomaton (Buechi.Hoa.cleanup (toHoa (loopAut false)))
          (atomOf (loopAut false).aps fun _ => fun _ => false))) path →
      Buechi.Hoa.EncodedPath (Buechi.Hoa.cleanup (toHoa (loopAut false)))
        (atomOf (loopAut false).aps fun _ => fun _ => false) path := by
  have h := (ebmc_buechi_correct unitSystem (fun _ => True) (fun _ => fun _ => false)
    .ff (loopAut false) _ (loopAut_fulfils false) rfl
    (fun _ _ => by simp [Models, Ltl2tgba.Sat])).1
  rw [← h]
  intro _ _
  trivial

end Sanity
end Ltl2tgbaBuechi
