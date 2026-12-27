/-
Module: Proofs — CTL

Properties of the specification `Spec.CTL`.
-/

import BddEngine.Spec.CTL

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type}

/-! ### The universal operators are the duals of the existential ones

These four lemmas justify the one-line definitions in
`bdd_model_checkert` (bdd_model_checker.h):

    mini_bddt AF(mini_bddt f)             { return !EG(!f); }
    mini_bddt AG(mini_bddt f)             { return !EF(!f); }
    mini_bddt ER(mini_bddt f1, mini_bddt f2) { return !AU(!f1, !f2); }
    mini_bddt AR(mini_bddt f1, mini_bddt f2) { return !EU(!f1, !f2); }

They are classical tautologies about the path quantifiers and need no
assumption on `R`. -/

private theorem not_imp' {a b : Prop} (h : ¬(a → b)) : a ∧ ¬ b :=
  ⟨Classical.byContradiction fun ha => h fun x => absurd x ha, fun hb => h fun _ => hb⟩

theorem satAG_eq (R : S → S → Prop) (p : StateSet S) :
    satAG R p = (satEF R p.compl).compl := by
  apply StateSet.ext
  intro s
  constructor
  · intro h ⟨π, hp, h0, n, hnp⟩
    exact hnp (h π hp h0 n)
  · intro h π hp h0 n
    exact Classical.byContradiction fun hnp => h ⟨π, hp, h0, n, hnp⟩

theorem satAF_eq (R : S → S → Prop) (p : StateSet S) :
    satAF R p = (satEG R p.compl).compl := by
  apply StateSet.ext
  intro s
  constructor
  · intro h ⟨π, hp, h0, hall⟩
    obtain ⟨n, hpn⟩ := h π hp h0
    exact hall n hpn
  · intro h π hp h0
    exact Classical.byContradiction fun hn =>
      h ⟨π, hp, h0, fun n hpn => hn ⟨n, hpn⟩⟩

theorem satAR_eq (R : S → S → Prop) (p q : StateSet S) :
    satAR R p q = (satEU R p.compl q.compl).compl := by
  apply StateSet.ext
  intro s
  constructor
  · intro h ⟨π, hp, h0, n, hnq, hbefore⟩
    rcases h π hp h0 n with hq | ⟨i, hlt, hpi⟩
    · exact hnq hq
    · exact hbefore i hlt hpi
  · intro h π hp h0 n
    by_cases hq : q (π n)
    · exact Or.inl hq
    · refine Or.inr ?_
      apply Classical.byContradiction
      intro hno
      refine h ⟨π, hp, h0, n, hq, ?_⟩
      intro i hlt hpi
      exact hno ⟨i, hlt, hpi⟩

theorem satER_eq (R : S → S → Prop) (p q : StateSet S) :
    satER R p q = (satAU R p.compl q.compl).compl := by
  apply StateSet.ext
  intro s
  constructor
  · intro ⟨π, hp, h0, hall⟩ hAU
    obtain ⟨n, hnq, hbefore⟩ := hAU π hp h0
    rcases hall n with hq | ⟨i, hlt, hpi⟩
    · exact hnq hq
    · exact hbefore i hlt hpi
  · intro h
    -- extract a path on which the `AU` requirement fails
    obtain ⟨π, hπ⟩ := Classical.not_forall.1 h
    obtain ⟨hp, hπ'⟩ := not_imp' hπ
    obtain ⟨h0, hno⟩ := not_imp' hπ'
    refine ⟨π, hp, h0, ?_⟩
    intro n
    by_cases hq : q (π n)
    · exact Or.inl hq
    · refine Or.inr ?_
      apply Classical.byContradiction
      intro hnex
      exact hno ⟨n, hq, fun i hlt hpi => hnex ⟨i, hlt, hpi⟩⟩

end BddEngine
