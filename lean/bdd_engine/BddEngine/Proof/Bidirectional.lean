/-
Module: Proofs — the bidirectional reachability loop of `check_AGp`

`agpLoop` searches for a path from the initial states `I` to the bad states
`T`, forwards from `I` and backwards from `T`, choosing the direction of
each step by an arbitrary oracle, which may also abandon any number of
iterations (a step that exceeds its work budget) before completing a step.  For every oracle and every
`restrict_care`:

* it reports `saturated` iff there is no path from `I` to `T`
  (`agpStart_saturated_iff`);
* if it reports `found k`, then `k ≥ 1`, there is a path from `I` to `T`
  with exactly `k - 1` steps, and none shorter (`agpStart_found`).

The invariant (`AGpInv`): after `fs` forward and `bs` backward steps,
`forward` is the set of states reachable from `I` in at most `fs` steps and
`forward_frontier` the states whose shortest path from `I` has exactly
`fs` steps (`SideInv`), likewise backwards from `T`, and the two reached
sets are disjoint.  Disjointness says that no path has at most `fs + bs`
steps (`meet_iff`), so the first intersection gives a shortest path.

The two sides are the same argument, for `R` and for the reversed relation
`flipR R`: the backward image `pre R` is the forward image of `flipR R`.
-/

import BddEngine.Impl.Engine
import BddEngine.Proof.Frontier
import BddEngine.Proof.TransitionSystem

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type}

/-! ### One side of the search -/

section Side

variable (Q : S → S → Prop) (P : StateSet S)

/-- `t` is reachable from `P` in exactly `k` steps. -/
def Dist (k : Nat) : StateSet S := fun t => ∃ s, P s ∧ PathN Q k s t

/-- `t` is reachable from `P` in at most `n` steps. -/
def Within (n : Nat) : StateSet S := fun t => ∃ k, k ≤ n ∧ Dist Q P k t

/-- The shortest path from `P` to `t` has exactly `n` steps. -/
def Exact (n : Nat) : StateSet S := fun t => Dist Q P n t ∧ ∀ k, k < n → ¬ Dist Q P k t

/-- The invariant of one side: `X` is `Within n`, and the frontier `Xf` is
`Exact n`. -/
structure SideInv (n : Nat) (X Xf : StateSet S) : Prop where
  reached : ∀ t, X t ↔ Within Q P n t
  frontier : ∀ t, Xf t ↔ Exact Q P n t

theorem sideInv_zero : SideInv Q P 0 P P := by
  have h0 : ∀ t, Dist Q P 0 t ↔ P t := fun t =>
    ⟨fun ⟨s, hs, hp⟩ => hp.zero_eq ▸ hs, fun h => ⟨t, h, PathN.refl t⟩⟩
  refine ⟨fun t => ⟨fun h => ⟨0, Nat.le_refl 0, (h0 t).2 h⟩, ?_⟩,
    fun t => ⟨fun h => ⟨(h0 t).2 h, fun k hk => absurd hk (Nat.not_lt_zero k)⟩,
      fun h => (h0 t).1 h.1⟩⟩
  intro ⟨k, hk, hd⟩
  rw [Nat.le_zero.1 hk] at hd
  exact (h0 t).1 hd

theorem SideInv.frontier_sub {n : Nat} {X Xf : StateSet S} (h : SideInv Q P n X Xf) :
    Xf ⊆ X := fun t ht =>
  (h.reached t).2 ⟨n, Nat.le_refl n, ((h.frontier t).1 ht).1⟩

theorem Dist.succ {k : Nat} {u t : S} (hu : Dist Q P k u) (hQ : Q u t) :
    Dist Q P (k + 1) t := by
  obtain ⟨s, hs, hp⟩ := hu
  exact ⟨s, hs, hp.snoc hQ⟩

/-- **One image step of one side.**  Any `from` between the frontier and the
reached set has the same image outside the reached set: the new frontier is
the set of states at distance exactly `n + 1`. -/
theorem sideInv_step {n : Nat} {X Xf frm : StateSet S} (h : SideInv Q P n X Xf)
    (h₁ : Xf ⊆ frm) (h₂ : frm ⊆ X) :
    SideInv Q P (n + 1) (X ∪ (post Q frm ∩ X.compl)) (post Q frm ∩ X.compl) := by
  have hfr : ∀ t, (post Q frm ∩ X.compl) t ↔ Exact Q P (n + 1) t := by
    intro t
    constructor
    · intro ⟨⟨u, hu, hQ⟩, hnX⟩
      obtain ⟨k, hk, hd⟩ := (h.reached u).1 (h₂ u hu)
      have hnot : ∀ j, j ≤ n → ¬ Dist Q P j t :=
        fun j hj hd' => hnX ((h.reached t).2 ⟨j, hj, hd'⟩)
      have hkn : k = n := by
        apply Classical.byContradiction
        intro hne
        exact hnot (k + 1) (by omega) (hd.succ Q P hQ)
      subst hkn
      exact ⟨hd.succ Q P hQ, fun j hj => hnot j (by omega)⟩
    · intro ⟨⟨s, hs, hp⟩, hmin⟩
      obtain ⟨u, hu, hQ⟩ := hp.unsnoc
      have hex : Exact Q P n u := by
        refine ⟨⟨s, hs, hu⟩, fun j hj hd => ?_⟩
        exact hmin (j + 1) (by omega) (hd.succ Q P hQ)
      refine ⟨⟨u, h₁ u ((h.frontier u).2 hex), hQ⟩, fun hX => ?_⟩
      obtain ⟨j, hj, hd⟩ := (h.reached t).1 hX
      exact hmin j (by omega) hd
  refine ⟨fun t => ?_, hfr⟩
  constructor
  · intro ht
    rcases ht with ht | ht
    · obtain ⟨k, hk, hd⟩ := (h.reached t).1 ht
      exact ⟨k, Nat.le_succ_of_le hk, hd⟩
    · exact ⟨n + 1, Nat.le_refl _, ((hfr t).1 ht).1⟩
  · intro ⟨k, hk, hd⟩
    by_cases hw : Within Q P n t
    · exact Or.inl ((h.reached t).2 hw)
    · refine Or.inr ((hfr t).2 ⟨?_, fun j hj hd' => hw ⟨j, by omega, hd'⟩⟩)
      have : k = n + 1 := by
        apply Classical.byContradiction
        intro hne
        exact hw ⟨k, by omega, hd⟩
      rw [← this]
      exact hd

/-- If one more step adds nothing, every state reachable from `P` at all is
reachable within `n` steps. -/
theorem within_closed {n : Nat} (h : ∀ t, Within Q P (n + 1) t → Within Q P n t) :
    ∀ k t, Dist Q P k t → Within Q P n t := by
  intro k
  induction k with
  | zero => intro t hd; exact ⟨0, Nat.zero_le n, hd⟩
  | succ k ih =>
    intro t ⟨s, hs, hp⟩
    obtain ⟨u, hu, hQ⟩ := hp.unsnoc
    obtain ⟨j, hj, hd⟩ := ih u ⟨s, hs, hu⟩
    exact h t ⟨j + 1, by omega, hd.succ Q P hQ⟩

/-- **Saturation of one side.**  If the new frontier is empty, the reached set
contains every state reachable from `P`. -/
theorem sideInv_saturated {n : Nat} {X Xf frm : StateSet S} (h : SideInv Q P n X Xf)
    (h₁ : Xf ⊆ frm) (h₂ : frm ⊆ X) (hempty : post Q frm ∩ X.compl = StateSet.empty) :
    ∀ k t, Dist Q P k t → X t := by
  have h' := sideInv_step Q P h h₁ h₂
  rw [hempty] at h'
  intro k t hd
  refine (h.reached t).2 (within_closed Q P ?_ k t hd)
  intro t' hw
  rcases (h'.reached t').2 hw with hX | hf
  · exact (h.reached t').1 hX
  · exact hf.elim

end Side

/-! ### The two sides together -/

section Meet

variable (R : S → S → Prop) (I T : StateSet S)

/-- **The two sides meet iff a path is short enough**: some state is reachable
from `I` in at most `a` steps and reaches `T` in at most `b` steps iff some
path from `I` to `T` has at most `a + b` steps. -/
theorem meet_iff (a b : Nat) :
    (∃ u, Within R I a u ∧ Within (flipR R) T b u) ↔
      ∃ n, n ≤ a + b ∧ PathOfLength R I T n := by
  constructor
  · intro ⟨u, ⟨k, hk, s, hs, hp⟩, ⟨j, hj, t, ht, hq⟩⟩
    exact ⟨k + j, by omega, s, t, hs, ht, hp.append hq.of_flip⟩
  · intro ⟨n, hn, s, t, hs, ht, hp⟩
    obtain ⟨u, hu, hut⟩ := hp.split (min n a) (Nat.min_le_left n a)
    refine ⟨u, ⟨min n a, Nat.min_le_right n a, s, hs, hu⟩,
      ⟨n - min n a, ?_, t, ht, hut.flip⟩⟩
    omega

/-- The invariant of `agpLoop`. -/
structure AGpInv (F Ff B Bf : StateSet S) (fs bs : Nat) : Prop where
  fwd : SideInv R I fs F Ff
  bwd : SideInv (flipR R) T bs B Bf
  disjoint : ∀ u, ¬ (F u ∧ B u)

/-- What the result of the search means. -/
def AGpSpec (r : AGpResult) : Prop :=
  (r = AGpResult.saturated → ∀ n, ¬ PathOfLength R I T n) ∧
    ∀ k, r = AGpResult.found k → 1 ≤ k ∧ ShortestPath R I T (k - 1)

/-- No path has at most `fs + bs` steps while the reached sets are disjoint. -/
theorem AGpInv.no_short {F Ff B Bf : StateSet S} {fs bs : Nat}
    (h : AGpInv R I T F Ff B Bf fs bs) :
    ∀ n, n ≤ fs + bs → ¬ PathOfLength R I T n := by
  intro n hn hp
  obtain ⟨u, hu₁, hu₂⟩ := (meet_iff R I T fs bs).2 ⟨n, hn, hp⟩
  exact h.disjoint u ⟨(h.fwd.reached u).2 hu₁, (h.bwd.reached u).2 hu₂⟩

/-- The reached sets meeting after a step gives a shortest path. -/
theorem found_shortest {F B : StateSet S} {a b : Nat}
    (hF : ∀ t, F t ↔ Within R I a t) (hB : ∀ t, B t ↔ Within (flipR R) T b t)
    {u : S} (hu : F u ∧ B u) (hshort : ∀ n, n + 1 ≤ a + b → ¬ PathOfLength R I T n) :
    ShortestPath R I T (a + b) := by
  obtain ⟨n, hn, hp⟩ := (meet_iff R I T a b).1 ⟨u, (hF u).1 hu.1, (hB u).1 hu.2⟩
  have : n = a + b := by
    apply Classical.byContradiction
    intro hne
    exact hshort n (by omega) hp
  subst this
  exact ⟨hp, fun m hm => hshort m (by omega)⟩

section Loop

variable [Enumerated S] (ch : AGpChoices S)

/-- An abandoned iteration (`budget_exceededt`) is a no-op: the loop goes on
with the same sets, frontiers and step counts. -/
theorem agpLoop_abandon (F Ff B Bf : StateSet S) (fs bs a : Nat) :
    agpLoop R ch F Ff B Bf fs bs (a + 1) = agpLoop R ch F Ff B Bf fs bs a := by
  rw [agpLoop.eq_def]

/-- **The loop is correct**, for every oracle (directions and abandoned
iterations) and every `restrict_care`. -/
theorem agpLoop_spec :
    ∀ m (F Ff B Bf : StateSet S) (fs bs a : Nat),
      card F.compl + card B.compl < m → AGpInv R I T F Ff B Bf fs bs →
      AGpSpec R I T (agpLoop R ch F Ff B Bf fs bs a) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro F Ff B Bf fs bs a hlt hinv
    induction a with
    | succ a iha =>
      rw [agpLoop_abandon]
      exact iha
    | zero =>
    rw [agpLoop.eq_def]
    dsimp only
    by_cases hdir : ch.forward (fs + bs) = true
    · rw [ite_yes hdir]
      obtain ⟨hff, hfF⟩ := fromSet_between ch.restrict ch.rc (hinv.fwd.frontier_sub R I)
      have hstep := sideInv_step R I hinv.fwd hff hfF
      by_cases he : agpFrontier (post R) ch.restrict ch.rc Ff F = StateSet.empty
      · rw [dite_pos he]
        refine ⟨fun _ n ⟨s, t, hs, ht, hp⟩ => ?_, fun k hk => absurd hk (by simp)⟩
        have hFt := sideInv_saturated R I hinv.fwd hff hfF he n t ⟨s, hs, hp⟩
        have hBt : B t := (hinv.bwd.reached t).2 ⟨0, Nat.zero_le _, t, ht, PathN.refl t⟩
        exact hinv.disjoint t ⟨hFt, hBt⟩
      · rw [dite_neg he]
        by_cases hm : agpFrontier (post R) ch.restrict ch.rc Ff F ∩ B ≠ StateSet.empty
        · rw [ite_yes hm]
          refine ⟨fun h => absurd h (by simp), fun k hk => ?_⟩
          cases hk
          obtain ⟨u, hu⟩ := StateSet.ne_empty_iff.1 hm
          refine ⟨by omega, ?_⟩
          rw [show fs + 1 + bs + 1 - 1 = (fs + 1) + bs by omega]
          exact found_shortest R I T hstep.reached hinv.bwd.reached
            ⟨Or.inr hu.1, hu.2⟩ (fun n hn => hinv.no_short R I T n (by omega))
        · rw [ite_no hm]
          refine ih _ _ _ _ _ _ _ ?_ ⟨hstep, hinv.bwd, ?_⟩
          · obtain ⟨s, hs⟩ := StateSet.ne_empty_iff.1 he
            have := card_compl_union_lt (x := F) hs hs.2
            omega
          · intro u ⟨hu, hB⟩
            rcases hu with hu | hu
            · exact hinv.disjoint u ⟨hu, hB⟩
            · exact hm (StateSet.ne_empty_iff.2 ⟨u, hu, hB⟩)
    · rw [ite_no hdir]
      obtain ⟨hff, hfB⟩ := fromSet_between ch.restrict ch.rc
        (hinv.bwd.frontier_sub (flipR R) T)
      have hstep := sideInv_step (flipR R) T hinv.bwd hff hfB
      rw [← pre_eq_post_flipR] at hstep
      by_cases he : agpFrontier (pre R) ch.restrict ch.rc Bf B = StateSet.empty
      · rw [dite_pos he]
        refine ⟨fun _ n ⟨s, t, hs, ht, hp⟩ => ?_, fun k hk => absurd hk (by simp)⟩
        have he' : post (flipR R) (fromSet ch.restrict ch.rc Bf B) ∩ B.compl =
            StateSet.empty := by
          rw [← pre_eq_post_flipR]; exact he
        have hBs := sideInv_saturated (flipR R) T hinv.bwd hff hfB he' n s ⟨t, ht, hp.flip⟩
        have hFs : F s := (hinv.fwd.reached s).2 ⟨0, Nat.zero_le _, s, hs, PathN.refl s⟩
        exact hinv.disjoint s ⟨hFs, hBs⟩
      · rw [dite_neg he]
        by_cases hm : agpFrontier (pre R) ch.restrict ch.rc Bf B ∩ F ≠ StateSet.empty
        · rw [ite_yes hm]
          refine ⟨fun h => absurd h (by simp), fun k hk => ?_⟩
          cases hk
          obtain ⟨u, hu⟩ := StateSet.ne_empty_iff.1 hm
          refine ⟨by omega, ?_⟩
          rw [show fs + (bs + 1) + 1 - 1 = fs + (bs + 1) by omega]
          exact found_shortest R I T hinv.fwd.reached hstep.reached
            ⟨hu.2, Or.inr hu.1⟩ (fun n hn => hinv.no_short R I T n (by omega))
        · rw [ite_no hm]
          refine ih _ _ _ _ _ _ _ ?_ ⟨hinv.fwd, hstep, ?_⟩
          · obtain ⟨s, hs⟩ := StateSet.ne_empty_iff.1 he
            have := card_compl_union_lt (x := B) hs hs.2
            omega
          · intro u ⟨hF, hu⟩
            rcases hu with hu | hu
            · exact hinv.disjoint u ⟨hF, hu⟩
            · exact hm (StateSet.ne_empty_iff.2 ⟨u, hu, hF⟩)

/-- The start of `check_AGp`: the test `initial & bad`, then the loop. -/
noncomputable def agpStart (I T : StateSet S) : AGpResult :=
  if I ∩ T ≠ StateSet.empty then AGpResult.found 1
  else agpLoop R ch I I T T 0 0 (ch.abandons 0)

theorem agpStart_spec : AGpSpec R I T (agpStart R ch I T) := by
  unfold agpStart
  by_cases h : I ∩ T ≠ StateSet.empty
  · rw [ite_yes h]
    refine ⟨fun h => absurd h (by simp), fun k hk => ?_⟩
    cases hk
    obtain ⟨u, hu⟩ := StateSet.ne_empty_iff.1 h
    exact ⟨Nat.le_refl 1, ⟨u, u, hu.1, hu.2, PathN.refl u⟩,
      fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  · rw [ite_no h]
    refine agpLoop_spec R I T ch _ I I T T 0 0 _ (Nat.lt_succ_self _)
      ⟨sideInv_zero R I, sideInv_zero (flipR R) T, fun u hu => h ?_⟩
    exact StateSet.ne_empty_iff.2 ⟨u, hu⟩

/-- **`check_AGp` saturates iff there is no path from `I` to `T`.** -/
theorem agpStart_saturated_iff :
    agpStart R ch I T = AGpResult.saturated ↔ ∀ s, I s → ¬ Reach R T s := by
  have hspec := agpStart_spec R I T ch
  constructor
  · intro h s hs hr
    obtain ⟨n, hn⟩ := (exists_reach_iff_pathOfLength R I T).1 ⟨s, hs, hr⟩
    exact hspec.1 h n hn
  · intro hno
    match h : agpStart R ch I T with
    | AGpResult.saturated => rfl
    | AGpResult.found k =>
      obtain ⟨_, hp, _⟩ := hspec.2 k h
      obtain ⟨s, hs, hr⟩ := (exists_reach_iff_pathOfLength R I T).2 ⟨k - 1, hp⟩
      exact absurd hr (hno s hs)

/-- **The counterexample length.**  If `check_AGp` reports `found(k)`, the
shortest path from `I` to `T` has exactly `k - 1` steps, i.e. the shortest
counterexample has `k` states, which is what `compute_counterexample` is
asked for. -/
theorem agpStart_found {k : Nat} (h : agpStart R ch I T = AGpResult.found k) :
    1 ≤ k ∧ ShortestPath R I T (k - 1) :=
  (agpStart_spec R I T ch).2 k h

end Loop

end Meet

end BddEngine
