/-
Module: Proof — the completeness criteria of `bmc_cegart::verify`

The key lemma is `shortcut`: when the visible states of a counterexample
agree in timeframes `i` and `j`, with `1 ≤ i < j`, then the timeframes
`i, ..., j-1` can be cut out.  The new timeframe `i` is the old timeframe
`j`; it is reached from the old timeframe `i-1`, since the visible
latches are the same, and the latches that are not visible are free.
Timeframe 0 must not be cut out, as the initial-state constraint also
restricts the latches that are not visible, and only in timeframe 0.

Hence, a shortest counterexample has pairwise different visible states in
timeframes `1, 2, ...` (`shortest_simple`), and satisfies the property
before its last timeframe (`shortest_prop`).  This gives the soundness of
the simple-path criterion (`simple_path_sound`), of the k-induction
criterion (`k_induction_sound`), and of the bounded result
(`bounded_sound`).
-/

import Cegar.Spec.Queries
import Cegar.Proof.Minimal
import Cegar.Proof.Abstraction

namespace Cegar

variable {L ι : Type} {D : Design L ι}

/-- the sequence `f` with the elements `i, ..., i+d-1` removed -/
def skip {α : Type} (f : Nat → α) (i d : Nat) : Nat → α :=
  fun t => if t < i then f t else f (t + d)

theorem shortcut {V : L → Prop} {σ : Nat → State L} {χ : Nat → ι}
    {m i j : Nat} (hcex : IsCex D V σ χ m) (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ m) (hsame : SameVisible V (σ i) (σ j)) :
    IsCex D V (skip σ i (j - i)) (skip χ i (j - i)) (m - (j - i)) := by
  obtain ⟨⟨hinit, hcons, hjoin⟩, hprop⟩ := hcex
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have : 0 < i := hi
    simp only [skip, this, ite_true]
    exact hinit
  · intro t ht
    simp only [skip]
    split
    · exact hcons t (by omega)
    · exact hcons (t + (j - i)) (by omega)
  · intro t ht l hl
    simp only [skip]
    by_cases h1 : t + 1 < i
    · have h2 : t < i := by omega
      simp only [h1, h2, ite_true]
      exact hjoin t (by omega) l hl
    · by_cases h2 : t < i
      · -- t + 1 = i: the new timeframe i is the old timeframe j
        simp only [h1, h2, ite_true, ite_false]
        have ht' : t + 1 + (j - i) = j := by omega
        rw [ht', ← hsame l hl]
        have hti : t + 1 = i := by omega
        rw [← hti]
        exact hjoin t (by omega) l hl
      · simp only [h1, h2, ite_false]
        have ht' : t + 1 + (j - i) = t + (j - i) + 1 := by omega
        rw [ht']
        exact hjoin (t + (j - i)) (by omega) l hl
  · simp only [skip]
    have h1 : ¬ (m - (j - i) < i) := by omega
    have h2 : m - (j - i) + (j - i) = m := by omega
    simp only [h1, ite_false, h2]
    exact hprop

/-- A counterexample with length `m`, when there is none that is shorter. -/
def ShortestCex (D : Design L ι) (V : L → Prop) (σ : Nat → State L)
    (χ : Nat → ι) (m : Nat) : Prop :=
  IsCex D V σ χ m ∧ ∀ j, j < m → ∀ σ' χ', ¬ IsCex D V σ' χ' j

theorem exists_shortest {V : L → Prop} {σ : Nat → State L} {χ : Nat → ι}
    {k : Nat} (h : IsCex D V σ χ k) :
    ∃ σ' χ' m, ShortestCex D V σ' χ' m := by
  obtain ⟨m, ⟨σ', χ', hm⟩, hmin⟩ :=
    exists_min (fun n => ∃ σ χ, IsCex D V σ χ n) ⟨k, σ, χ, h⟩
  exact ⟨σ', χ', m, hm, fun j hj σ'' χ'' hc => hmin j hj ⟨σ'', χ'', hc⟩⟩

theorem shortest_simple {V : L → Prop} {σ : Nat → State L} {χ : Nat → ι}
    {m : Nat} (h : ShortestCex D V σ χ m) : Simple V σ 1 m := by
  intro i j hi hij hj hsame
  exact h.2 (m - (j - i)) (by omega) _ _ (shortcut h.1 hi hij hj hsame)

theorem shortest_prop {V : L → Prop} {σ : Nat → State L} {χ : Nat → ι}
    {m : Nat} (h : ShortestCex D V σ χ m) :
    ∀ t, t < m → D.prop (σ t) (χ t) := by
  intro t ht
  apply Classical.byContradiction
  intro hp
  exact h.2 t ht σ χ ⟨h.1.1.prefix (Nat.le_of_lt ht), hp⟩

/-- Soundness of the simple-path criterion: no counterexample with length
less than `k`, and no run with length `k` with pairwise different visible
states in timeframes `1, ..., k`. -/
theorem simple_path_sound {V : L → Prop} {k : Nat}
    (hbase : ∀ j, j < k → NoSimpleCex D V j) (hpath : NoSimplePath D V k) :
    Holds D V := by
  intro σ χ n hcex
  obtain ⟨σ', χ', m, hm⟩ := exists_shortest hcex
  have hs := shortest_simple hm
  by_cases hmk : m < k
  · exact hbase m hmk ⟨σ', χ', hm.1, hs⟩
  · apply hpath
    refine ⟨σ', χ', hm.1.1.prefix (by omega), ?_⟩
    intro i j hi hij hj
    exact hs i j hi hij (by omega)

/-- the window `σ d, σ (d+1), ...` -/
def shift {α : Type} (f : Nat → α) (d : Nat) : Nat → α := fun t => f (t + d)

/-- Soundness of the k-induction criterion with simple-path constraints:
no counterexample with length at most `k`, and the property is
`k`-inductive. -/
theorem k_induction_sound {V : L → Prop} {k : Nat}
    (hbase : ∀ j, j ≤ k → NoSimpleCex D V j) (hstep : NoStepCex D V k) :
    Holds D V := by
  intro σ χ n hcex
  obtain ⟨σ', χ', m, hm⟩ := exists_shortest hcex
  have hs := shortest_simple hm
  have hp := shortest_prop hm
  by_cases hmk : m ≤ k
  · exact hbase m hmk ⟨σ', χ', hm.1, hs⟩
  · apply hstep
    obtain ⟨⟨_, hcons, hjoin⟩, hprop⟩ := hm.1
    refine ⟨shift σ' (m - k), shift χ' (m - k), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro t ht
      exact hcons (t + (m - k)) (by omega)
    · intro t ht l hl
      simp only [shift]
      have ht' : t + 1 + (m - k) = t + (m - k) + 1 := by omega
      rw [ht']
      exact hjoin (t + (m - k)) (by omega) l hl
    · intro i j hi hij hj
      exact hs (i + (m - k)) (j + (m - k)) (by omega) (by omega) (by omega)
    · intro t ht
      exact hp (t + (m - k)) (by omega)
    · simp only [shift]
      have : k + (m - k) = m := by omega
      rw [this]
      exact hprop

/-- Soundness of the bounded result: no counterexample with length at most
`k` in the abstract model, and hence, none in the concrete model. -/
theorem bounded_sound {V : L → Prop} {k : Nat}
    (hbase : ∀ j, j ≤ k → NoSimpleCex D V j) : HoldsUpTo D k := by
  intro σ χ j hj hcex
  obtain ⟨σ', χ', m, hm⟩ :=
    exists_shortest (hcex.mono (V' := V) (fun _ _ => trivial))
  have hmj : m ≤ j := by
    apply Classical.byContradiction
    intro hc
    exact hm.2 j (by omega) σ χ (hcex.mono (fun _ _ => trivial))
  exact hbase m (by omega) ⟨σ', χ', hm.1, shortest_simple hm⟩

end Cegar
