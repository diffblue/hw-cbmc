/-
Module: Proofs — lasso counterexamples to `F G p`

* The finite pigeonhole principle for the list-based `Enumerated`: among
  `|S| + 1` states two are equal.
* A lasso denotes an infinite path of `R` with `!p` infinitely often
  (`lassoPath_isPath`, `lassoPath_infinitely_often`), so it refutes `A F G p`
  (`not_satAFG_of_lasso`).
* Conversely, if `A F G p` fails at `s`, there is a lasso from `s`
  (`lasso_of_not_satAFG`).  The proof takes the first `|S| + 1` positions of
  the path at which `!p` holds; two of them are at the same state.  No
  infinite pigeonhole principle is needed.
* The engine: if `check_FGp_conjunction` refutes a conjunction of `F G p`
  properties, a constrained initial state has a lasso for one of them
  (`engineFG_refuted_lasso`), over `netlistR` for a netlist
  (`netlist_engineFG_refuted_lasso`).

This proves that a lasso counterexample exists.  It does not say that the
C++ computes one: it does not (README.md, "Counterexamples").
-/

import BddEngine.Spec.Lasso
import BddEngine.Proof.FGEngine

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type} {A : Type}

/-! ### Finite pigeonhole -/

/-- Among the states `g 0, …, g n` with `|S| ≤ n`, two at different positions
are equal. -/
theorem exists_repeat [Enumerated S] (g : Nat → S) :
    ∃ a b, a < b ∧ b ≤ (Enumerated.elems (S := S)).length ∧ g a = g b := by
  refine Classical.byContradiction fun hne => ?_
  have hdist : ∀ a b, a < b → b ≤ (Enumerated.elems (S := S)).length → g a ≠ g b :=
    fun a b hab hb heq => hne ⟨a, b, hab, hb, heq⟩
  have hnodup : ((List.range ((Enumerated.elems (S := S)).length + 1)).map g).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro a b ha hb hab
    have hb' := List.mem_range.1 hb
    exact hdist a b hab (by omega)
  have hsub : (List.range ((Enumerated.elems (S := S)).length + 1)).map g ⊆
      (Enumerated.elems (S := S)) :=
    fun x _ => Enumerated.complete x
  have := hnodup.length_le_of_subset hsub
  simp at this
  omega

/-! ### A lasso is an infinite path -/

theorem lassoPath_of_lt {i j : Nat} {π : Nat → S} {n : Nat} (h : n < j) :
    lassoPath i j π n = π n := by
  simp [lassoPath, h]

theorem lassoPath_of_ge {i j : Nat} {π : Nat → S} {n : Nat} (h : j ≤ n) :
    lassoPath i j π n = π (i + (n - j) % (j - i)) := by
  have : ¬ n < j := by omega
  simp [lassoPath, this]

/-- Stepping the position in a loop of length `d` either moves one on, or
wraps around to the start. -/
private theorem succ_mod_cases (t d : Nat) (hd : 0 < d) :
    ((t + 1) % d = t % d + 1 ∧ t % d + 1 < d) ∨
      ((t + 1) % d = 0 ∧ t % d + 1 = d) := by
  have hlt : t % d < d := Nat.mod_lt t hd
  have h : (t + 1) % d = (t % d + 1) % d := (Nat.mod_add_mod t d 1).symm
  by_cases hc : t % d + 1 < d
  · exact Or.inl ⟨by rw [h, Nat.mod_eq_of_lt hc], hc⟩
  · have heq : t % d + 1 = d := by omega
    refine Or.inr ⟨?_, heq⟩
    rw [h, heq, Nat.mod_self]

/-- The infinite path of a lasso is a path of `R`. -/
theorem lassoPath_isPath {R : S → S → Prop} {p : StateSet S} {s : S}
    {i j : Nat} {π : Nat → S} (h : IsLassoFG R p s i j π) :
    IsPath R (lassoPath i j π) := by
  intro n
  have hij := h.loop_nonempty
  by_cases hn : n + 1 < j
  · rw [lassoPath_of_lt (by omega : n < j), lassoPath_of_lt hn]
    exact h.step n (by omega)
  · by_cases hn1 : n + 1 = j
    · rw [lassoPath_of_lt (by omega : n < j), lassoPath_of_ge (by omega : j ≤ n + 1)]
      have h0 : n + 1 - j = 0 := by omega
      rw [h0, Nat.zero_mod, Nat.add_zero, h.closes]
      have := h.step n (by omega)
      rwa [hn1] at this
    · rw [lassoPath_of_ge (by omega : j ≤ n), lassoPath_of_ge (by omega : j ≤ n + 1)]
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub]
      rcases succ_mod_cases (n - j) (j - i) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, ← Nat.add_assoc]
        exact h.step _ (by omega)
      · rw [h1, Nat.add_zero, h.closes]
        have := h.step (i + (n - j) % (j - i)) (by omega)
        have hidx : i + (n - j) % (j - i) + 1 = j := by omega
        rwa [hidx] at this

/-- `!p` holds infinitely often on the infinite path of a lasso. -/
theorem lassoPath_infinitely_often {R : S → S → Prop} {p : StateSet S} {s : S}
    {i j : Nat} {π : Nat → S} (h : IsLassoFG R p s i j π) :
    ∀ N, ∃ n, N ≤ n ∧ ¬ p (lassoPath i j π n) := by
  intro N
  obtain ⟨k, hik, hkj, hk⟩ := h.violates
  have hij := h.loop_nonempty
  refine ⟨j + (k - i) + (j - i) * N, ?_, ?_⟩
  · have : N ≤ (j - i) * N := Nat.le_mul_of_pos_left N (by omega)
    omega
  · rw [lassoPath_of_ge (by omega)]
    have hsub : j + (k - i) + (j - i) * N - j = (k - i) + (j - i) * N := by omega
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : k - i < j - i)]
    have : i + (k - i) = k := by omega
    rwa [this]

/-- The infinite path of a lasso starts at `s`. -/
theorem lassoPath_zero {R : S → S → Prop} {p : StateSet S} {s : S}
    {i j : Nat} {π : Nat → S} (h : IsLassoFG R p s i j π) :
    lassoPath i j π 0 = s := by
  rw [lassoPath_of_lt (by have := h.loop_nonempty; omega)]
  exact h.start

/-- **A lasso refutes `A F G p`.** -/
theorem not_satAFG_of_lasso {R : S → S → Prop} {p : StateSet S} {s : S}
    {i j : Nat} {π : Nat → S} (h : IsLassoFG R p s i j π) :
    ¬ satAFG R p s := by
  intro hall
  obtain ⟨N, hN⟩ := hall (lassoPath i j π) (lassoPath_isPath h) (lassoPath_zero h)
  obtain ⟨n, hn, hnp⟩ := lassoPath_infinitely_often h N
  exact hnp (hN n hn)

/-! ### A refuted `A F G p` has a lasso -/

/-- **A refutation of `A F G p` has a lasso counterexample**, by the finite
pigeonhole principle on the first `|S| + 1` positions at which `!p` holds. -/
theorem lasso_of_not_satAFG [Enumerated S] {R : S → S → Prop} {p : StateSet S}
    {s : S} (h : ¬ satAFG R p s) : ∃ i j π, IsLassoFG R p s i j π := by
  have hinf : ∃ π, IsPath R π ∧ π 0 = s ∧ ∀ N, ∃ n, N ≤ n ∧ ¬ p (π n) := by
    refine Classical.byContradiction fun hno => h ?_
    intro π hπ h0
    refine Classical.byContradiction fun hnN => hno ⟨π, hπ, h0, ?_⟩
    intro N
    refine Classical.byContradiction fun hnn => hnN ⟨N, ?_⟩
    intro n hn
    exact Classical.byContradiction fun hp => hnn ⟨n, hn, hp⟩
  obtain ⟨π, hπ, h0, hπinf⟩ := hinf
  -- the next position at which `!p` holds, from `N` on
  let nxt : Nat → Nat := fun N => Classical.choose (hπinf N)
  have hnxt : ∀ N, N ≤ nxt N ∧ ¬ p (π (nxt N)) :=
    fun N => Classical.choose_spec (hπinf N)
  let pos : Nat → Nat := fun k => Nat.rec (nxt 0) (fun _ q => nxt (q + 1)) k
  have hpos_succ : ∀ k, pos (k + 1) = nxt (pos k + 1) := fun _ => rfl
  have hpos_viol : ∀ k, ¬ p (π (pos k)) := by
    intro k
    cases k with
    | zero => exact (hnxt 0).2
    | succ k => rw [hpos_succ]; exact (hnxt _).2
  have hpos_lt : ∀ k, pos k < pos (k + 1) := by
    intro k
    rw [hpos_succ]
    have := (hnxt (pos k + 1)).1
    omega
  have hpos_mono : ∀ a b, a < b → pos a < pos b := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases hab' : a < b
      · exact Nat.lt_trans (ih hab') (hpos_lt b)
      · have : a = b := by omega
        subst this
        exact hpos_lt a
  obtain ⟨a, b, hab, _, heq⟩ := exists_repeat (fun k => π (pos k))
  have hlt : pos a < pos b := hpos_mono a b hab
  refine ⟨pos a, pos b, π, ⟨h0, fun k _ => hπ k, hlt, heq, pos a, Nat.le_refl _, hlt, hpos_viol a⟩⟩

/-! ### The engine -/

section Engine

variable [Enumerated S] (R : S → S → Prop) (L : A → StateSet S)
  (initial constraints : List (StateSet S)) (valid : StateSet S)
  (items : List (FGItem A))

/-- **A refuted conjunction of `F G p` properties has a lasso.** If every
conjunct is `F G p` for a state predicate `p`, and `check_FGp_conjunction`
reports `refuted`, then some constrained initial state `s` and some conjunct
`F G p` have a lasso counterexample over `R` from `s` for the semantics `sat R
L p` of `p`.

This is existence only: the engine does not compute the lasso. -/
theorem engineFG_refuted_lasso
    (hvalid : ∀ s, StateSet.allOf (initial ++ constraints) s → valid s)
    (hsucc : ∀ s s', R s s' → valid s')
    (hall : ∀ it ∈ items, ∃ p, it = FGItem.fg p ∧ temporalFree p = true)
    (hrefuted : engineFG R L initial constraints valid items = Verdict.refuted) :
    ∃ s, StateSet.allOf (initial ++ constraints) s ∧ ∃ p,
      FGItem.fg p ∈ items ∧
        ∃ i j π, IsLassoFG R (sat R L p) s i j π := by
  have hok : ∀ it ∈ items, it.WellFormed := by
    intro it hit
    obtain ⟨p, rfl, hp⟩ := hall it hit
    exact hp
  have hv := engineFG_ne_failure_of_fg R L initial constraints valid items hall
  have hnot := (engineFG_refuted_iff R L initial constraints valid items hvalid
    hsucc hok hv).1 hrefuted
  have hex : ∃ s, StateSet.allOf (initial ++ constraints) s ∧
      ∃ it ∈ items, ¬ it.sat R L s := by
    refine Classical.byContradiction fun hno => hnot ?_
    intro s hs it hit
    exact Classical.byContradiction fun hn => hno ⟨s, hs, it, hit, hn⟩
  obtain ⟨s, hs, it, hit, hn⟩ := hex
  obtain ⟨p, rfl, _⟩ := hall it hit
  exact ⟨s, hs, p, hit, lasso_of_not_satAFG hn⟩

end Engine

section NetlistEngine

variable [Enumerated S] (N : NetlistSystem S) (L : A → StateSet S)
  (initial constraints : List (StateSet S))
  (hC : ∀ s, StateSet.allOf constraints s → N.constraint s)
  (items : List (FGItem A))

include hC

/-- **The same for a netlist.** The lasso is a path of `netlistR N`, the
relation the engine's fixed points use (assumption M7), not of `designR N`. -/
theorem netlist_engineFG_refuted_lasso
    (hall : ∀ it ∈ items, ∃ p, it = FGItem.fg p ∧ temporalFree p = true)
    (hrefuted : engineFG (netlistR N) L initial constraints (validCode N) items =
      Verdict.refuted) :
    ∃ s, StateSet.allOf (initial ++ constraints) s ∧ ∃ p,
      FGItem.fg p ∈ items ∧
        ∃ i j π, IsLassoFG (netlistR N) (sat (netlistR N) L p) s i j π :=
  engineFG_refuted_lasso (netlistR N) L initial constraints (validCode N) items
    (validCode_init N initial constraints hC) (validCode_succ N) hall hrefuted

end NetlistEngine

end BddEngine
