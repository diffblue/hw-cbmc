/-
Module: Proofs — Emerson-Lei acceptance conditions

Facts about the acceptance conditions of `Spec/Omega.lean`:

* `holds_genBuchi`: `Inf(0) & … & Inf(k-1)` holds exactly when every set
  below `k` is visited infinitely often, so for automata with this
  condition `Aut.AcceptingRun` means what it meant before acceptance
  conditions were added (`Aut.acceptingRun_genBuchi`);
* `holds_genCoBuchi`: `Fin(0) | … | Fin(k-1)` holds exactly when some set
  below `k` is not visited infinitely often;
* the sets both conditions name are below `k`.
-/

import Ltl2tgba.Spec.Omega

namespace Ltl2tgba
namespace AccCond

theorem holds_conj (P : Nat → Prop) :
    ∀ l : List AccCond, (conj l).Holds P ↔ ∀ a, a ∈ l → a.Holds P
  | [] => by simp [conj, Holds]
  | [a] => by simp [conj]
  | a :: b :: l => by
      have ih := holds_conj P (b :: l)
      simp only [conj, Holds] at ih ⊢
      rw [ih]
      simp

theorem holds_disj (P : Nat → Prop) :
    ∀ l : List AccCond, (disj l).Holds P ↔ ∃ a, a ∈ l ∧ a.Holds P
  | [] => by simp [disj, Holds]
  | [a] => by simp [disj]
  | a :: b :: l => by
      have ih := holds_disj P (b :: l)
      simp only [disj, Holds] at ih ⊢
      rw [ih]
      simp

theorem holds_genBuchi (P : Nat → Prop) (k : Nat) :
    (genBuchi k).Holds P ↔ ∀ j, j < k → P j := by
  simp [genBuchi, holds_conj, Holds]

theorem holds_genCoBuchi (P : Nat → Prop) (k : Nat) :
    (genCoBuchi k).Holds P ↔ ∃ j, j < k ∧ ¬ P j := by
  simp only [genCoBuchi, holds_disj, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩; exact ⟨j, hj, h⟩
  · rintro ⟨j, hj, h⟩; exact ⟨_, ⟨j, hj, rfl⟩, h⟩

theorem sets_conj : ∀ (l : List AccCond) (i : Nat), i ∈ (conj l).sets → ∃ a, a ∈ l ∧ i ∈ a.sets
  | [], _, h => by simp [conj, sets] at h
  | [a], _, h => ⟨a, by simp, by simpa [conj] using h⟩
  | a :: b :: l, i, h => by
      simp only [conj, sets, List.mem_append] at h
      rcases h with h | h
      · exact ⟨a, by simp, h⟩
      · obtain ⟨c, hc, hi⟩ := sets_conj (b :: l) i h
        exact ⟨c, List.mem_cons_of_mem _ hc, hi⟩

theorem sets_disj : ∀ (l : List AccCond) (i : Nat), i ∈ (disj l).sets → ∃ a, a ∈ l ∧ i ∈ a.sets
  | [], _, h => by simp [disj, sets] at h
  | [a], _, h => ⟨a, by simp, by simpa [disj] using h⟩
  | a :: b :: l, i, h => by
      simp only [disj, sets, List.mem_append] at h
      rcases h with h | h
      · exact ⟨a, by simp, h⟩
      · obtain ⟨c, hc, hi⟩ := sets_disj (b :: l) i h
        exact ⟨c, List.mem_cons_of_mem _ hc, hi⟩

theorem sets_genBuchi (k i : Nat) (h : i ∈ (genBuchi k).sets) : i < k := by
  obtain ⟨a, ha, hi⟩ := sets_conj _ i h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  simp only [sets, List.mem_singleton] at hi
  subst hi; exact List.mem_range.mp hj

theorem sets_genCoBuchi (k i : Nat) (h : i ∈ (genCoBuchi k).sets) : i < k := by
  obtain ⟨a, ha, hi⟩ := sets_disj _ i h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  simp only [sets, List.mem_singleton] at hi
  subst hi; exact List.mem_range.mp hj

end AccCond

/-- For an automaton with generalized Büchi acceptance, an accepting run
is one that visits every acceptance set infinitely often: the meaning of
`Aut.AcceptingRun` before Emerson-Lei conditions were added. -/
theorem Aut.acceptingRun_genBuchi (A : Aut) (h : A.acc = AccCond.genBuchi A.numSets)
    (q : Nat → Nat) (e : Nat → Edge) :
    A.AcceptingRun q e ↔
      ∀ j, j < A.numSets →
        InfinitelyOften (fun i => j ∈ (e i).marks ∨ j ∈ A.marksOf (q i)) := by
  unfold Aut.AcceptingRun
  rw [h, AccCond.holds_genBuchi]

end Ltl2tgba
