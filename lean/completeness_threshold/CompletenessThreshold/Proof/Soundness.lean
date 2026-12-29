/-
Module: Proof — the bound of `compute_ct` is a completeness threshold
-/

import CompletenessThreshold.Proof.Pigeonhole
import CompletenessThreshold.Proof.Shortcut

namespace CompletenessThreshold

variable {S ι β : Type}

/-- A CT is good for BMC: an invariant that holds in the states that are
reachable with at most `ct` transitions holds in all reachable states. -/
theorem IsCT.invariant {M : System S} {ct : Nat} (hct : IsCT M ct)
    (p : S → Prop) (hp : ∀ m s, m ≤ ct → PathTo M m s → p s) :
    ∀ s, Reachable M s → p s := by
  intro s ⟨n, hn⟩
  obtain ⟨m, hm, hpath⟩ := hct n s hn
  exact hp m s hm hpath

/-- The values of the latches of a computed SCC in a reachable state are
found by the breadth-first search. -/
theorem sccReach_sound (N : Netlist S ι β) (computed : Nat → Bool)
    (initC : Nat → β → Prop)
    (hinit : ∀ s, N.init s → ∀ i, i < N.k → computed i = true →
      initC i (N.proj i s))
    {n : Nat} {σ : Nat → S} (h0 : N.system.init (σ 0))
    (ht : ∀ j, j < n → N.system.trans (σ j) (σ (j + 1))) :
    ∀ m, m ≤ n → ∀ i, i < N.k → computed i = true →
      SccReach N computed initC i (N.proj i (σ m)) := by
  intro m
  induction m with
  | zero =>
    intro _ i hi hc
    exact SccReach.init (hinit _ h0 i hi hc)
  | succ m ih =>
    intro hm i hi hc
    obtain ⟨x, _, hx⟩ := ht m (by omega)
    rw [hx, N.proj_step i _ x hi]
    exact SccReach.step _ x (ih (by omega) i hi hc)
      (fun j hj hcj => ih (by omega) j (by omega) hcj)

/-- **`compute_ct` is sound**: the product of the numbers of values counted
for the SCCs, minus one, is a completeness threshold. -/
theorem compute_ct_sound (N : Netlist S ι β) (computed : Nat → Bool)
    (initC : Nat → β → Prop) (states : Nat → List β)
    (hinit : ∀ s, N.init s → ∀ i, i < N.k → computed i = true →
      initC i (N.proj i s))
    (hcomputed : ∀ i, i < N.k → computed i = true →
      ∀ b, SccReach N computed initC i b → b ∈ states i)
    (hall : ∀ i, i < N.k → computed i = false → ∀ s, N.proj i s ∈ states i) :
    IsCT N.system (ctBound N states) := by
  classical
  let tuple : S → List β := fun s => (List.range N.k).map (fun i => N.proj i s)
  let L := cart ((List.range N.k).map states)
  have hlen : L.length = product ((List.range N.k).map (fun i => (states i).length)) := by
    simp only [L, length_cart, List.map_map]
    rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro s ⟨σ, h0, ht, hn⟩
    by_cases hdup : ∃ i j, i < j ∧ j ≤ n ∧ σ i = σ j
    · obtain ⟨i, j, hij, hj, heq⟩ := hdup
      obtain ⟨m, hm, hpath⟩ :=
        ih (n - (j - i)) (by omega) s (shortcut h0 ht hn hij hj heq)
      exact ⟨m, hm, hpath⟩
    · refine ⟨n, ?_, σ, h0, ht, hn⟩
      have hsound := sccReach_sound N computed initC hinit h0 ht
      have hmem : ∀ m, m < n + 1 → tuple (σ m) ∈ L := by
        intro m hm
        apply mem_cart
        intro i hi
        have hi : i < N.k := List.mem_range.1 hi
        cases hc : computed i
        · exact hall i hi hc _
        · exact hcomputed i hi hc _ (hsound m (by omega) i hi hc)
      have hne : ∀ i j, i < j → j < n + 1 → tuple (σ i) ≠ tuple (σ j) := by
        intro i j hij hj htuple
        apply hdup
        refine ⟨i, j, hij, by omega, N.ext _ _ (fun l hl => ?_)⟩
        exact map_eq_map _ htuple l (List.mem_range.2 hl)
      have := pigeonhole (fun m => tuple (σ m)) (n + 1) L hmem hne
      unfold ctBound
      omega

end CompletenessThreshold
