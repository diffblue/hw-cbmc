/-
Module: Specification — words and recurrence

Infinite words over valuations of named atomic propositions, and the
"infinitely often" predicate used by every acceptance condition.  Nothing
here models code.
-/

namespace Ltl2tgba

/-- A valuation gives a truth value to every atomic proposition, named by
its string. -/
abbrev Valuation := String → Bool

/-- An infinite word: one valuation per position. -/
abbrev Word := Nat → Valuation

/-- A predicate on positions holds infinitely often. -/
def InfinitelyOften (p : Nat → Prop) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ p m

/-- The least position satisfying a predicate, as a lemma: whenever `p n`
holds there is an `m` with `p m` and no smaller position satisfies `p`. -/
theorem exists_least (p : Nat → Prop) (n : Nat) (hn : p n) :
    ∃ m, p m ∧ ∀ k, k < m → ¬ p k := by
  by_cases h : ∃ k, k < n ∧ p k
  · obtain ⟨k, hkn, hk⟩ := h
    exact exists_least p k hk
  · exact ⟨n, hn, fun k hk hpk => h ⟨k, hk, hpk⟩⟩
termination_by n
decreasing_by exact hkn

end Ltl2tgba
