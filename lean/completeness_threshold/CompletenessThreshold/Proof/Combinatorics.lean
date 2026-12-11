/-
Module: Proof, short paths in a small state space

If the state space has `n` states, a path that reaches a bad letter reaches a
bad letter within `n - 1` transitions, and a path that stays in `¬q` forever
closes a loop within `n` letters.  Both come from the pigeonhole principle on
the first `n + 1` states of a path, and from cutting out, or closing, the
segment between two visits of one state.
-/

import CompletenessThreshold.Spec.System

namespace CompletenessThreshold

/-- Pigeonhole: `n + 1` values below `n` repeat. -/
theorem pigeonhole (n : Nat) :
    ∀ g : Nat → Nat, (∀ u, u ≤ n → g u < n) →
      ∃ a b, a < b ∧ b ≤ n ∧ g a = g b := by
  induction n with
  | zero =>
    intro g hg
    have := hg 0 (Nat.le_refl 0)
    omega
  | succ n ih =>
    intro g hg
    apply Classical.byContradiction
    intro hno
    have hinj : ∀ a b, a < b → b ≤ n + 1 → g a ≠ g b := by
      intro a b hab hb heq
      exact hno ⟨a, b, hab, hb, heq⟩
    by_cases hm : ∃ m, m ≤ n + 1 ∧ g m = n
    · obtain ⟨m, hm1, hm2⟩ := hm
      -- every other value is below `n`: move the value of `n + 1` to `m`
      let g' : Nat → Nat := fun u => if u = m then g (n + 1) else g u
      have hne : ∀ u, u ≤ n + 1 → u ≠ m → g u ≠ n := by
        intro u hu hum heq
        rcases Nat.lt_or_gt_of_ne hum with h | h
        · exact hinj u m h hm1 (by omega)
        · exact hinj m u h hu (by omega)
      have hg' : ∀ u, u ≤ n → g' u < n := by
        intro u hu
        by_cases hum : u = m
        · have h1 := hg (n + 1) (Nat.le_refl _)
          have h2 : n + 1 ≠ m ∨ m = n + 1 := by omega
          have h3 : g (n + 1) ≠ n := by
            rcases h2 with h2 | h2
            · exact hne (n + 1) (Nat.le_refl _) h2
            · -- then `u = m = n + 1` contradicts `u ≤ n`
              omega
          simp only [g', hum, ite_true]
          omega
        · have h1 := hg u (by omega)
          have h3 := hne u (by omega) hum
          simp only [g', hum, ite_false]
          omega
      obtain ⟨a, b, hab, hb, heq⟩ := ih g' hg'
      by_cases ha : a = m
      · have hbm : b ≠ m := by omega
        simp only [g', ha, hbm, ite_true, ite_false] at heq
        exact hinj b (n + 1) (by omega) (Nat.le_refl _) heq.symm
      · by_cases hbm : b = m
        · simp only [g', ha, hbm, ite_true, ite_false] at heq
          exact hinj a (n + 1) (by omega) (Nat.le_refl _) heq
        · simp only [g', ha, hbm, ite_false] at heq
          exact hinj a b hab (by omega) heq
    · have hlt : ∀ u, u ≤ n → g u < n := by
        intro u hu
        have h1 := hg u (by omega)
        have h2 : g u ≠ n := fun h => hm ⟨u, by omega, h⟩
        omega
      obtain ⟨a, b, hab, hb, heq⟩ := ih g hlt
      exact hinj a b hab (by omega) heq

variable {S I : Type}

/-- In a state space of `n` states, the first `n + 1` letters of a path visit
one state twice. -/
theorem exists_repeat {n : Nat} (hn : StateBound S n) (π : Word (S × I)) :
    ∃ a b, a < b ∧ b ≤ n ∧ (π a).1 = (π b).1 := by
  obtain ⟨f, hinj, hlt⟩ := hn
  obtain ⟨a, b, hab, hb, heq⟩ := pigeonhole n (fun u => f (π u).1)
    (fun u _ => hlt _)
  exact ⟨a, b, hab, hb, hinj _ _ heq⟩

/-! ### Cutting a loop out of a path -/

/-- `π` without the segment `a .. a + p - 1`. -/
def cut {A : Type} (π : Word A) (a p : Nat) : Word A :=
  fun u => if u < a then π u else π (u + p)

theorem cut_isPath {sys : System S I} {π : Word (S × I)} (hπ : IsPath sys π)
    {a p : Nat} (h : (π a).1 = (π (a + p)).1) : IsPath sys (cut π a p) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases ha : 0 < a
    · simp only [cut, ha, ite_true]
      exact hπ.init
    · have ha0 : a = 0 := by omega
      subst ha0
      simp only [cut, Nat.lt_irrefl, ite_false, Nat.zero_add] at *
      rw [← h]
      exact hπ.init
  · intro u
    simp only [cut]
    split
    · exact hπ.valid u
    · exact hπ.valid (u + p)
  · intro u
    by_cases h1 : u + 1 < a
    · have h2 : u < a := by omega
      simp only [cut, h1, h2, ite_true]
      exact hπ.trans u
    · by_cases h2 : u < a
      · have h3 : u + 1 = a := by omega
        simp only [cut, h1, h2, ite_true, ite_false]
        have := hπ.trans u
        rw [h3] at this
        rw [show u + 1 + p = a + p by omega, ← h]
        exact this
      · have h3 : ¬ u < a := h2
        simp only [cut, h1, h3, ite_false]
        have := hπ.trans (u + p)
        rw [show u + 1 + p = u + p + 1 by omega]
        exact this

/-- A bad letter is reached within `n - 1` transitions. -/
theorem reach_short {n : Nat} (hn : StateBound S n) {sys : System S I}
    (q : S × I → Prop) :
    ∀ t (π : Word (S × I)), IsPath sys π → ¬ q (π t) →
      ∃ π' m, IsPath sys π' ∧ m < n ∧ ¬ q (π' m) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro π hπ hq
    by_cases ht : t < n
    · exact ⟨π, t, hπ, ht, hq⟩
    · obtain ⟨a, b, hab, hb, heq⟩ := exists_repeat hn π
      have heq' : (π a).1 = (π (a + (b - a))).1 := by
        rw [show a + (b - a) = b by omega]
        exact heq
      have hc := cut_isPath hπ heq'
      have hcut : cut π a (b - a) (t - (b - a)) = π t := by
        simp only [cut]
        have h1 : ¬ t - (b - a) < a := by omega
        simp only [h1, ite_false]
        congr 1
        omega
      exact ih (t - (b - a)) (by omega) _ hc (by rw [hcut]; exact hq)

/-! ### Closing a loop -/

/-- The path `π` up to position `a + p`, then repeated with period `p`. -/
def unroll {A : Type} (π : Word A) (a p : Nat) (hp : 0 < p) (u : Nat) : A :=
  if u < a + p then π u else unroll π a p hp (u - p)
termination_by u
decreasing_by omega

theorem unroll_lt {A : Type} (π : Word A) {a p : Nat} (hp : 0 < p) {u : Nat}
    (h : u < a + p) : unroll π a p hp u = π u := by
  rw [unroll]
  simp [h]

theorem unroll_ge {A : Type} (π : Word A) {a p : Nat} (hp : 0 < p) {u : Nat}
    (h : a + p ≤ u) : unroll π a p hp u = unroll π a p hp (u - p) := by
  rw [unroll]
  simp [Nat.not_lt.mpr h]

theorem unroll_periodic {A : Type} (π : Word A) {a p : Nat} (hp : 0 < p)
    {u : Nat} (h : a ≤ u) :
    unroll π a p hp (u + p) = unroll π a p hp u := by
  rw [unroll_ge π hp (by omega), Nat.add_sub_cancel]

theorem unroll_range {A : Type} (π : Word A) {a p : Nat} (hp : 0 < p) :
    ∀ u, ∃ v, unroll π a p hp u = π v := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
    by_cases h : u < a + p
    · exact ⟨u, unroll_lt π hp h⟩
    · obtain ⟨v, hv⟩ := ih (u - p) (by omega)
      exact ⟨v, by rw [unroll_ge π hp (by omega), hv]⟩

theorem unroll_isPath {sys : System S I} {π : Word (S × I)}
    (hπ : IsPath sys π) {a p : Nat} (hp : 0 < p)
    (h : (π a).1 = (π (a + p)).1) : IsPath sys (unroll π a p hp) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [unroll_lt π hp (by omega)]
    exact hπ.init
  · intro u
    induction u using Nat.strongRecOn with
    | _ u ih =>
      by_cases hu : u < a + p
      · rw [unroll_lt π hp hu]
        exact hπ.valid u
      · rw [unroll_ge π hp (by omega)]
        exact ih (u - p) (by omega)
  · intro u
    induction u using Nat.strongRecOn with
    | _ u ih =>
      by_cases h1 : u + 1 < a + p
      · rw [unroll_lt π hp (by omega), unroll_lt π hp h1]
        exact hπ.trans u
      · by_cases h2 : u + 1 = a + p
        · rw [unroll_lt π hp (by omega), unroll_ge π hp (by omega)]
          rw [show u + 1 - p = a by omega, unroll_lt π hp (by omega)]
          have := hπ.trans u
          rw [h2, ← h] at this
          exact this
        · rw [unroll_ge π hp (by omega),
            unroll_ge π hp (u := u + 1) (by omega)]
          rw [show u + 1 - p = u - p + 1 by omega]
          exact ih (u - p) (by omega)

/-- A path that never has `q` closes a loop within `n` letters, using only
letters of the original path. -/
theorem lasso_short {n : Nat} (hn : StateBound S n) {sys : System S I}
    (q : S × I → Prop) {π : Word (S × I)} (hπ : IsPath sys π)
    (hq : ∀ t, ¬ q (π t)) :
    ∃ π' l p, IsPath sys π' ∧ 0 < p ∧ l + p ≤ n ∧
      (∀ u, l ≤ u → π' (u + p) = π' u) ∧ ∀ t, ¬ q (π' t) := by
  obtain ⟨a, b, hab, hb, heq⟩ := exists_repeat hn π
  have hp : 0 < b - a := by omega
  have heq' : (π a).1 = (π (a + (b - a))).1 := by
    rw [show a + (b - a) = b by omega]
    exact heq
  refine ⟨unroll π a (b - a) hp, a, b - a, unroll_isPath hπ hp heq', hp,
    by omega, fun u hu => unroll_periodic π hp hu, ?_⟩
  intro t
  obtain ⟨v, hv⟩ := unroll_range π (a := a) hp t
  rw [hv]
  exact hq v

end CompletenessThreshold
