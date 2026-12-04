/-
Module: Sanity checks and anti-vacuity obligations

Author: generated for diffblue/hw-cbmc, src/temporal-logic/nnf.cpp

Equivalences are easy to state vacuously — a semantics in which every formula
denoted the same set of paths would make all of them true.  This module is the
guard:

* the weak and the strong operators are shown to *differ*, which is what the
  four `until` rewrites are about;
* the operand swap in those rewrites is shown to be necessary, by a path on
  which the un-swapped version gives the opposite answer;
* the conjunct that `not_untilWith` drops is shown to matter in general, so
  that its absence there is specific to `until_with`'s overlap;
* `property_nnf` is evaluated on the formulas of `unit/temporal-logic/nnf.cpp`,
  including two that it once left short of negation normal form.

The states are pairs, so that the two atoms are *independent*.  With a single
boolean state and `q = ¬p` all of these distinctions collapse, and every
check below would pass for the wrong reason.

Nothing else in the development may depend on this module.
-/

import TemporalLogic.Proof.NNF

namespace TemporalLogic
namespace Sanity

/-- Two independent atoms over a state of two bits. -/
def p : Formula (Bool × Bool) := .atom (fun s => s.1 = true)

/-- The second atom. -/
def q : Formula (Bool × Bool) := .atom (fun s => s.2 = true)

/-! ## Weak and strong really differ

If `W` and `U` denoted the same thing, the four rewrites would be
interchangeable and the development would be saying nothing.
-/

/-- `p` forever, `q` never. -/
def pForever : Path (Bool × Bool) := fun _ => (true, false)

/-- On `pForever` the weak until holds and the strong one does not. -/
theorem weak_ne_strong : sat pForever (.W p q) 0 ∧ ¬ sat pForever (.U p q) 0 := by
  refine ⟨Or.inr fun _ _ => rfl, ?_⟩
  intro ⟨k, _, hq, _⟩
  exact Bool.noConfusion hq

theorem W_not_equiv_U : ¬ Equiv (.W p q) (.U p q) := fun h =>
  weak_ne_strong.2 ((h pForever 0).1 weak_ne_strong.1)

theorem untilWith_not_equiv_sUntilWith :
    ¬ Equiv (.untilWith p q) (.sUntilWith p q) := by
  intro h
  have := (h pForever 0).1 (Or.inr fun _ _ => rfl)
  obtain ⟨k, _, ⟨_, hq⟩, _⟩ := this
  exact Bool.noConfusion hq

/-! ## The operand swap is necessary

`negate_property_node` writes `¬(φ weakU ψ)` as `(¬ψ s_until_with ¬φ)`, with
the operands exchanged.  Here is a path on which keeping them in place gives
the opposite answer.
-/

/-- `p ∧ ¬q` at position 0, then neither atom ever again. -/
def pThenNothing : Path (Bool × Bool) := fun i => if i = 0 then (true, false) else (false, false)

/-- `p weakU q` fails on this path: `q` never holds, and `p` does not hold
forever.  So its negation is true. -/
theorem not_W_holds : sat pThenNothing (.not (.W p q)) 0 := by
  intro h
  rcases h with ⟨k, _, hq, _⟩ | hforever
  · -- `q` never holds.
    cases hk : k with
    | zero => subst hk; exact absurd hq (by simp [sat, q, pThenNothing])
    | succ n => subst hk; exact absurd hq (by simp [sat, q, pThenNothing])
  · -- `p` fails at position 1.
    exact absurd (hforever 1 (by omega)) (by simp [sat, p, pThenNothing])

/-- The swapped right-hand side, which `negate_property_node` produces, holds
on the same path: position 1 is the first where `p` fails, and `q` has not
held before it. -/
theorem swapped_holds : sat pThenNothing (.sUntilWith (.not q) (.not p)) 0 := by
  refine ⟨1, by omega, ⟨?_, ?_⟩, ?_⟩
  · exact fun hq => absurd hq (by simp [sat, q, pThenNothing])
  · exact fun hp => absurd hp (by simp [sat, p, pThenNothing])
  · intro j _ hj hq
    have hj0 : j = 0 := by omega
    subst hj0
    exact absurd hq (by simp [sat, q, pThenNothing])

/-- The un-swapped right-hand side does *not* hold: at the only position
where `¬p ∧ ¬q`, the prefix condition `¬p` fails at position 0. -/
theorem unswapped_fails : ¬ sat pThenNothing (.sUntilWith (.not p) (.not q)) 0 := by
  intro ⟨k, _, ⟨hnp, _⟩, hbefore⟩
  cases hk : k with
  | zero =>
    subst hk
    exact hnp (by simp [sat, p, pThenNothing])
  | succ n =>
    subst hk
    exact hbefore 0 (Nat.le_refl 0) (by omega) (by simp [sat, p, pThenNothing])

/-- Hence the rewrite is wrong without the swap, and right with it. -/
theorem unswapped_rewrite_is_wrong :
    ¬ Equiv (.not (.W p q)) (.sUntilWith (.not p) (.not q)) := fun h =>
  unswapped_fails ((h pThenNothing 0).1 not_W_holds)

theorem swapped_rewrite_is_right : Equiv (.not (.W p q)) (.sUntilWith (.not q) (.not p)) :=
  not_W p q

/-! ## The dropped conjunct

`¬(φ until_with ψ)` becomes `(¬ψ strongU ¬φ)` with no conjunct, while
`¬(φ strongU ψ)` keeps one — `(¬ψ until_with ¬φ)` unfolds to
`W (¬ψ) (¬ψ ∧ ¬φ)`.  The two right-hand side shapes are not interchangeable,
so the sharper form is specific to `until_with`'s overlap.
-/

/-- `p ∧ ¬q` at position 0, then `q ∧ ¬p` ever after. -/
def pThenQ : Path (Bool × Bool) := fun i => if i = 0 then (true, false) else (false, true)

/-- On this path `(¬q) U (¬p)` holds, while adding the conjunct makes it
fail: position 1 is where `¬p` first holds, and `q` holds there too. -/
theorem conjunct_matters :
    sat pThenQ (.U (.not q) (.not p)) 0 ∧
    ¬ sat pThenQ (.U (.not q) (.and (.not q) (.not p))) 0 := by
  constructor
  · refine ⟨1, by omega, ?_, ?_⟩
    · exact fun hp => absurd hp (by simp [sat, p, pThenQ])
    · intro j _ hj hq
      have hj0 : j = 0 := by omega
      subst hj0
      exact absurd hq (by simp [sat, q, pThenQ])
  · intro ⟨k, _, ⟨hnq, hnp⟩, _⟩
    cases hk : k with
    | zero => subst hk; exact hnp (by simp [sat, p, pThenQ])
    | succ n => subst hk; exact hnq (by simp [sat, q, pThenQ])

/-! ## `property_nnf` on the unit tests

The model gives the results that `unit/temporal-logic/nnf.cpp` requires of
the C++.  The driver used to recurse only into the operands of what
`negate_property_node` returned, not into the result itself.  That preserves
the meaning, so `propertyNnf_sound` does not exclude it, but it left `¬G p`
and `p → q` in the second and third example; `propertyNnf_isNNF` does.
-/

theorem nnf_not_G : propertyNnf (.not (.G p)) = .F (.not p) := by
  simp [propertyNnf, negateNode, p]

theorem nnf_triple_negation :
    propertyNnf (.not (.not (.not (.G p)))) = .F (.not p) := by
  simp [propertyNnf, negateNode, p]

theorem nnf_double_negated_implication :
    propertyNnf (.not (.not (.implies p q))) = .or (.not p) q := by
  simp [propertyNnf, negateNode, p, q]

/-- `IsNNF` is not trivially true: it rejects what the old driver returned. -/
theorem not_isNNF : ¬ IsNNF (.not (.G p)) ∧ ¬ IsNNF (.implies p q) :=
  ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

end Sanity
end TemporalLogic
