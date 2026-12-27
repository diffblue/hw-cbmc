/-
Module: Proofs — deterministic candidates (`-D`)

* `Det.valid_sound`: a candidate that passes `Det.valid` is well formed,
  has the acceptance asked for, accepts every word of `A1`
  (`DetCompl.incl_of_empty`) and no word of `An` (`Empty.isEmpty_sound`).
  Determinism is tested but not needed for this.
* `Det.best_valid`: `Det.best` returns only valid candidates.
* `Aut.isDetB_spec`: the test behind the HOA `deterministic` property is
  sound: `Label.toBdd` computes the label (`Label.eval_toBdd`), so two
  edges whose conjunction is `ff` read no common letter.
-/

import Ltl2tgba.Impl.Det
import Ltl2tgba.Proof.DetCompl
import Ltl2tgba.Proof.Wdba

namespace Ltl2tgba
namespace Det

/-- What `valid` guarantees. -/
theorem valid_sound (buchi sb : Bool) (A1 An C : GAut) (h : valid buchi sb A1 An C = true) :
    C.WF ∧ (buchi = true → C.numSets = 1) ∧ (sb = true → C.stateBased = true) ∧
      (∀ w, A1.Accepts w → C.Accepts w) ∧ (∀ w, C.Accepts w → An.Accepts w → False) := by
  unfold valid at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hw, hb⟩, hs⟩, _⟩, hc⟩, he⟩, hd⟩ := h
  refine ⟨wfb_spec C hw, fun h1 => ?_, fun h1 => ?_, fun w ha =>
    DetCompl.incl_of_empty A1 C emptyLimit hc he w ha, Empty.isEmpty_sound C An emptyLimit hd⟩
  · rcases hb with hb | hb
    · rw [h1] at hb; cases hb
    · exact hb
  · rcases hs with hs | hs
    · rw [h1] at hs; cases hs
    · exact hs

/-- `best` returns a valid candidate. -/
theorem best_valid (buchi sb : Bool) (A1 An : GAut) (cs : List GAut) (C : GAut)
    (h : best buchi sb A1 An cs = some C) : valid buchi sb A1 An C = true := by
  unfold best at h
  exact List.find?_some h

end Det

/-- `Label.toBdd` computes the label, with proposition `i` read from the
`i`-th name of `aps`. -/
theorem Label.eval_toBdd (aps : List String) (v : Valuation) :
    ∀ l : Label, l.toBdd.eval (fun i => match aps[i]? with
      | some p => v p
      | none => false) = l.eval aps v
  | .tt => rfl
  | .ff => rfl
  | .ap i => by
      simp only [Label.toBdd, Bdd.eval_lit, Label.eval]
      cases aps[i]? <;> simp
  | .not a => by
      simp only [Label.toBdd, Bdd.eval_not, Label.eval, Label.eval_toBdd aps v a]
  | .and a b => by
      simp only [Label.toBdd, Bdd.eval_and, Label.eval, Label.eval_toBdd aps v a,
        Label.eval_toBdd aps v b]
  | .or a b => by
      simp only [Label.toBdd, Bdd.eval_or, Label.eval, Label.eval_toBdd aps v a,
        Label.eval_toBdd aps v b]

theorem pairwiseDisj_spec (aps : List String) : ∀ es : List Edge, pairwiseDisj es = true →
    es.Pairwise fun e e' => ∀ v, ¬ (e.label.eval aps v = true ∧ e'.label.eval aps v = true)
  | [], _ => List.Pairwise.nil
  | e :: rest, h => by
      unfold pairwiseDisj at h
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
      refine List.Pairwise.cons (fun e' he' v ⟨h1, h2⟩ => ?_) (pairwiseDisj_spec aps rest h.2)
      have := Bdd.eval_and (fun i => match aps[i]? with
        | some p => v p
        | none => false) e.label.toBdd e'.label.toBdd
      rw [h.1 e' he', Label.eval_toBdd, Label.eval_toBdd, h1, h2] at this
      simp [Bdd.eval] at this

/-- The test behind the HOA `deterministic` property is sound. -/
theorem Aut.isDetB_spec (A : Aut) (h : A.isDetB = true) : A.Deterministic := by
  intro q
  unfold Aut.isDetB at h
  rw [List.all_eq_true] at h
  unfold Aut.out
  rw [List.getD_eq_getElem?_getD]
  cases hq : A.edges[q]? with
  | none => exact List.Pairwise.nil
  | some es => exact pairwiseDisj_spec A.aps _ (h _ (List.mem_of_getElem? hq))

end Ltl2tgba
