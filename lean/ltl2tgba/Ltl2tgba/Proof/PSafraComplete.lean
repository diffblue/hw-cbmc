/-
Module: Proofs — the determinization accepts every word of the Büchi automaton

Given an accepting run of the Büchi automaton, follow the path of its
state in the run of trees (`runPath`).  If the least colour seen
infinitely often were even, `2b` (brace `b` red infinitely often), or
none, then from some point on no colour below `2b` would be emitted and
the braces below `b` would stay; the path up to its first brace `≥ b`
(`pre b`) would then never get worse, so it would be eventually constant
(`stab`, the paths have bounded length), and it would get better at every
red step of `b` while the path has a brace `≥ b`, and at every accepting
edge while it has none (`step_pre`): a contradiction (`measure_contra`).
This is argued from the point on where the run stays in one component
(the component numbers never increase along an edge), which has accepting
edges.  `complete_red` and `complete_none` are the two cases.
-/

import Ltl2tgba.Proof.PSafraSound

namespace Ltl2tgba
namespace PSafra

theorem sorted_step (B : GAut) (K : Comps) (T : Tree) (its : List (Nat × List Nat × IEdge))
    (sel : List Nat) : Sorted (step B K T its sel).1 := by
  unfold step
  simp only [List.map_map]
  have hs := (build_spec (cands B K (topOf T) its sel)).1
  unfold Sorted at hs ⊢
  rw [List.pairwise_map]
  exact hs.imp fun h => h

theorem drun_sorted (B : GAut) (K : Comps) (w : IWord) (T : Nat → Tree) (col : Nat → Option Nat)
    (hr : DRun B K w T col) (t : Nat) : Sorted (T t) := by
  cases t with
  | zero => rw [hr.1]; exact List.pairwise_singleton _ _
  | succ t =>
      obtain ⟨sel, -, hs⟩ := hr.2 t
      have := sorted_step B K (T t) (items B (T t)) sel
      rw [hs] at this; exact this

section Run

variable (B : GAut) (K : Comps) (w : IWord) (T : Nat → Tree) (col : Nat → Option Nat)
  (qs : Nat → Nat) (es : Nat → IEdge)

theorem runPath_exists (hr : DRun B K w T col) (hrun : B.IsRun w qs es) :
    ∀ t, ∃ π, (qs t, π) ∈ T t
  | 0 => ⟨_, by rw [hr.1, hrun.1]; exact List.mem_singleton_self _⟩
  | t + 1 => by
      obtain ⟨π, hπ⟩ := runPath_exists hr hrun t
      obtain ⟨sel, hE, hs⟩ := hr.2 t
      obtain ⟨he, hd, hv⟩ := hrun.2 t
      obtain ⟨π', hm⟩ := step_exists (K := K) hE rfl _ π _ hπ he hv
      rw [hs, hd] at hm
      exact ⟨π', hm⟩

/-- The path of the state of the run in the run of trees. -/
noncomputable def runPath (hr : DRun B K w T col) (hrun : B.IsRun w qs es) (t : Nat) : List Nat :=
  Classical.choose (runPath_exists B K w T col qs es hr hrun t)

theorem runPath_mem (hr : DRun B K w T col) (hrun : B.IsRun w qs es) (t : Nat) :
    (qs t, runPath B K w T col qs es hr hrun t) ∈ T t :=
  Classical.choose_spec (runPath_exists B K w T col qs es hr hrun t)

/-- The measure: `pre b` of the path never gets worse while no colour
below `2b` is emitted, `b ≤ top` and the run stays in its component; it
gets better at accepting edges (in a component with accepting edges)
while the path has no brace `≥ b`, and at red steps of `b` while it has
one. -/
theorem runPath_step (hr : DRun B K w T col) (hrun : B.IsRun w qs es) (b t : Nat)
    (hcol : ColGe (col t) (2 * b)) (hbt : b ≤ topOf (T t))
    (hsame : K.of (qs t) = K.of (qs (t + 1))) :
    let π := runPath B K w T col qs es hr hrun
    better (pre b (π t)) (pre b (π (t + 1))) = false ∧
      (Safra.accEdge B (qs t) (es t) = true → K.accOf (K.of (qs t)) = true →
        (∀ x, x ∈ π t → x < b) → better (pre b (π (t + 1))) (pre b (π t)) = true) ∧
      (col t = some (2 * b) → (∃ x, x ∈ π t ∧ b ≤ x) →
        better (pre b (π (t + 1))) (pre b (π t)) = true) := by
  intro π
  obtain ⟨sel, hE, hs⟩ := hr.2 t
  obtain ⟨he, hd, hv⟩ := hrun.2 t
  have hcol' : ColGe (step B K (T t) (items B (T t)) sel).2 (2 * b) := by rw [hs]; exact hcol
  obtain ⟨π', hm, h1, h2, h3⟩ :=
    step_pre hE rfl b hcol' hbt _ (π t) _ (runPath_mem B K w T col qs es hr hrun t) he hv
      (by rw [hd]; exact hsame)
  rw [hs, hd] at hm
  rw [hs] at h3
  have heq : π' = π (t + 1) :=
    sorted_unique (drun_sorted B K w T col hr (t + 1)) hm
      (runPath_mem B K w T col qs es hr hrun (t + 1))
  subst heq
  exact ⟨h1, h2, h3⟩

/-- The contradiction: from `t1` on no colour below `2b`, `b ≤ top`, the
run in one component whose accepting edges open braces, infinitely many
accepting edges, and either `b` red infinitely often or no brace `≥ b`
on the path. -/
theorem measure_contra (hr : DRun B K w T col) (hrun : B.IsRun w qs es)
    (hacc : InfinitelyOften fun t => Safra.accEdge B (qs t) (es t) = true) (L b t1 : Nat)
    (hL : ∀ t, (runPath B K w T col qs es hr hrun t).length ≤ L)
    (hcol : ∀ t, t1 ≤ t → ColGe (col t) (2 * b)) (hbt : ∀ t, t1 ≤ t → b ≤ topOf (T t))
    (hsame : ∀ t, t1 ≤ t → K.of (qs t) = K.of (qs (t + 1)))
    (hopen : ∀ t, t1 ≤ t → Safra.accEdge B (qs t) (es t) = true → K.accOf (K.of (qs t)) = true)
    (hcase : (∀ n, ∃ t, n ≤ t ∧ col t = some (2 * b)) ∨
      (∀ t, t1 ≤ t → ∀ x, x ∈ runPath B K w T col qs es hr hrun t → x < b)) : False := by
  let π := runPath B K w T col qs es hr hrun
  have hst := fun t (ht : t1 ≤ t) =>
    runPath_step B K w T col qs es hr hrun b t (hcol t ht) (hbt t ht) (hsame t ht)
  obtain ⟨t2, h12, hconst⟩ := stab L (fun t => pre b (π t)) t1
    (fun t => Nat.le_trans (pre_length b _) (hL t)) (fun t ht => (hst t ht).1)
  have hsame' : ∀ t, t2 ≤ t → pre b (π (t + 1)) = pre b (π t) := fun t ht => by
    rw [hconst t ht, hconst (t + 1) (by omega)]
  by_cases H : ∃ x, x ∈ pre b (π t2) ∧ b ≤ x
  · have hH : ∀ t, t2 ≤ t → ∃ x, x ∈ π t ∧ b ≤ x := fun t ht => by
      rw [← exists_ge_pre b, hconst t ht]; exact H
    rcases hcase with hred | hlow
    · obtain ⟨t, ht, hc⟩ := hred t2
      have := (hst t (by omega)).2.2 hc (hH t ht)
      rw [hsame' t ht, better_irrefl] at this; cases this
    · obtain ⟨x, hx, hbx⟩ := hH t2 (Nat.le_refl _)
      have := hlow t2 h12 x hx; omega
  · obtain ⟨t, ht, ha⟩ := hacc t2
    have hlt : ∀ x, x ∈ π t → x < b := fun x hx => by
      rcases Nat.lt_or_ge x b with h | h
      · exact h
      · exact absurd (by rw [← hconst t ht]; exact (exists_ge_pre b (π t)).mpr ⟨x, hx, h⟩) H
    have := (hst t (by omega)).2.1 ha (hopen t (by omega) ha) hlt
    rw [hsame' t ht, better_irrefl] at this; cases this

/-- The run eventually stays in one component, and its accepting edges
there open braces. -/
theorem run_settles (hrun : B.IsRun w qs es)
    (hmono : ∀ q e, e ∈ B.out q → K.of e.dst ≤ K.of q)
    (hinner : ∀ q e, e ∈ B.out q → K.of e.dst = K.of q → Safra.accEdge B q e = true →
      K.accOf (K.of q) = true) :
    ∃ tc, (∀ t, tc ≤ t → K.of (qs t) = K.of (qs (t + 1))) ∧
      ∀ t, tc ≤ t → Safra.accEdge B (qs t) (es t) = true → K.accOf (K.of (qs t)) = true := by
  have hdown : ∀ t, K.of (qs (t + 1)) ≤ K.of (qs t) := fun t => by
    rw [← (hrun.2 t).2.1]; exact hmono _ _ (hrun.2 t).1
  obtain ⟨tc, -, hc⟩ := nat_stab (fun t => K.of (qs t)) 0 (fun t _ => hdown t)
  have hs : ∀ t, tc ≤ t → K.of (qs t) = K.of (qs (t + 1)) := fun t ht => by
    have a := hc t ht; have b := hc (t + 1) (by omega); omega
  refine ⟨tc, hs, fun t ht ha => hinner _ _ (hrun.2 t).1 ?_ ha⟩
  rw [(hrun.2 t).2.1]; exact (hs t ht).symm

/-- The case of an even least colour `2b` seen infinitely often. -/
theorem complete_red (hr : DRun B K w T col) (hrun : B.IsRun w qs es)
    (hacc : InfinitelyOften fun t => Safra.accEdge B (qs t) (es t) = true)
    (hmono : ∀ q e, e ∈ B.out q → K.of e.dst ≤ K.of q)
    (hinner : ∀ q e, e ∈ B.out q → K.of e.dst = K.of q → Safra.accEdge B q e = true →
      K.accOf (K.of q) = true) (L : Nat)
    (hL : ∀ t q π, (q, π) ∈ T t → π.length ≤ L) (b t0 : Nat)
    (hge : ∀ t, t0 ≤ t → ColGe (col t) (2 * b)) (hred : ∀ n, ∃ t, n ≤ t ∧ col t = some (2 * b)) :
    False := by
  obtain ⟨tc, hsame, hopen⟩ := run_settles B K w qs es hrun hmono hinner
  obtain ⟨t1, h01, hc1⟩ := hred (max t0 tc)
  have hbt1 : b < topOf (T t1) := by
    obtain ⟨sel, -, hs⟩ := hr.2 t1
    have := colour_even _ _ _ b (by rw [← step_snd, hs]; exact hc1)
    exact this.1
  have hbt : ∀ n, b ≤ topOf (T (t1 + n)) := by
    intro n
    induction n with
    | zero => exact Nat.le_of_lt hbt1
    | succ n ih =>
        obtain ⟨sel, -, hs⟩ := hr.2 (t1 + n)
        have := step_top (B := B) (K := K) (T := T (t1 + n)) (its := items B (T (t1 + n)))
          (sel := sel) b (by rw [hs]; exact hge _ (by omega)) ih
        rw [hs] at this; exact this
  exact measure_contra B K w T col qs es hr hrun hacc L b t1
    (fun t => hL t _ _ (runPath_mem B K w T col qs es hr hrun t))
    (fun t ht => hge t (by omega))
    (fun t ht => by have := hbt (t - t1); rwa [Nat.add_sub_cancel' ht] at this)
    (fun t ht => hsame t (by omega)) (fun t ht => hopen t (by omega))
    (Or.inl hred)

/-- The case of no colour from some point on. -/
theorem complete_none (hr : DRun B K w T col) (hrun : B.IsRun w qs es)
    (hacc : InfinitelyOften fun t => Safra.accEdge B (qs t) (es t) = true)
    (hmono : ∀ q e, e ∈ B.out q → K.of e.dst ≤ K.of q)
    (hinner : ∀ q e, e ∈ B.out q → K.of e.dst = K.of q → Safra.accEdge B q e = true →
      K.accOf (K.of q) = true) (L M : Nat)
    (hL : ∀ t q π, (q, π) ∈ T t → π.length ≤ L) (hM : ∀ t, topOf (T t) ≤ M) (t0 : Nat)
    (hnone : ∀ t, t0 ≤ t → col t = none) : False := by
  obtain ⟨tc, hsame, hopen⟩ := run_settles B K w qs es hrun hmono hinner
  -- `top` never decreases, so it stabilizes
  have hup : ∀ t, t0 ≤ t → topOf (T t) ≤ topOf (T (t + 1)) := by
    intro t ht
    obtain ⟨sel, -, hs⟩ := hr.2 t
    have := step_top (B := B) (K := K) (T := T t) (its := items B (T t)) (sel := sel) (topOf (T t))
      (by rw [hs, hnone t ht]; intro c hc; cases hc) (Nat.le_refl _)
    rw [hs] at this; exact this
  obtain ⟨t1, h01, hconst⟩ := nat_stab (fun t => M - topOf (T t)) (max t0 tc)
    (fun t ht => by have := hup t (by omega); have := hM (t + 1); have := hM t; omega)
  have hK : ∀ t, t1 ≤ t → topOf (T t) = topOf (T t1) := by
    intro t ht
    have e := hconst t ht
    have hmono' : ∀ n, topOf (T t1) ≤ topOf (T (t1 + n)) := by
      intro n
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih => exact Nat.le_trans ih (hup (t1 + n) (by omega))
    have := hmono' (t - t1)
    rw [Nat.add_sub_cancel' ht] at this
    have := hM t; have := hM t1
    omega
  exact measure_contra B K w T col qs es hr hrun hacc L (topOf (T t1)) t1
    (fun t => hL t _ _ (runPath_mem B K w T col qs es hr hrun t))
    (fun t ht => by rw [hnone t (by omega)]; intro c hc; cases hc)
    (fun t ht => by rw [hK t ht]; exact Nat.le_refl _)
    (fun t ht => hsame t (by omega)) (fun t ht => hopen t (by omega))
    (Or.inr fun t ht x hx => by
      rw [← hK t ht]; exact lt_topOf _ _ _ (runPath_mem B K w T col qs es hr hrun t) x hx)

end Run

end PSafra
end Ltl2tgba
