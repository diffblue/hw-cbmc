/-
Module: Proofs — the translator does not fail on formulas within a bound

`translate_total`: for the automata with acceptance on transitions and a
generalized Büchi or (`-b`) Büchi condition, with any of `-C`, `-D`,
`--negate` (not `-S`/`-B`, `-G` without `-b`, `-P`/`-p`, `-M`), when the
formula passes `totalFits`, `translateWith` returns an automaton; with
`translateWith_correct` it fulfils the Spot contract
(`translate_total_correct`).

`totalFits` computes, from the formula that the tableau translates (the
input in negation normal form, `X` moved outwards, simplified), bounds on
the number of states of every construction that can fail, and checks
that they are below `stateLimit`, and that the liveness search answers:

* a tableau of `ψ` has at most `tabBound ψ` states
  (`Proof/TableauSorted.lean`, `Proof/TableauFinite.lean`) and
  `tabSets ψ` acceptance sets, and the liveness search answers for every
  SERE `r` of `ψ` with `dcSize r < 200000` (`Proof/SereFinite.lean`);
* exploration then succeeds (`explore_ok`, `Proof/ExploreTotal.lean`);
* the reductions add neither states nor acceptance sets, and do not fail
  on an automaton of fewer than `stateLimit` states (`reduce_ok`);
* the product of a split of automata of `n` and `m` states has at most
  `n * (m + 1)` states (`product_ok`), which `tgbaBound` follows through
  the split;
* degeneralization (`-b`) multiplies the states by the number of
  acceptance sets (`toBuchi_ok`);
* the later stages (merging, WDBA minimization, the deterministic
  candidates, completion) fall back to their input when they fail.

The options left out have constructions that can fail on their own
limits: state-based acceptance (`-S`, `-B`) multiplies the states by the
distinct marks of edges, which these bounds do not follow; the generic
(`-G`), parity (`-P`, `-p`) and monitor (`-M`) constructions have
determinizations and checks that may return errors.
-/

import Ltl2tgba.Proof.Pipeline
import Ltl2tgba.Proof.ExploreTotal
import Ltl2tgba.Proof.TableauSorted

namespace Ltl2tgba

/-! ## Binds that succeed -/

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} (hx : ∃ a, x = .ok a)
    (hf : ∀ a, x = .ok a → ∃ b, f a = .ok b) : ∃ b, (x >>= f) = .ok b := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hf a ha
  exact ⟨b, by rw [ha]; exact hb⟩

/-! ## The reductions -/

theorem mergeParallel_numStates (A : GAut) : (mergeParallel A).numStates = A.numStates := by
  simp [mergeParallel, GAut.numStates]

theorem prune_ok (A : GAut) (limit : Nat) (hwf : A.WF) (h : A.numStates < limit) :
    ∃ B, prune A limit = .ok B ∧ B.numStates ≤ A.numStates := by
  have hcl : ∀ s x, x ∈ (Prune.restrictSAut A (Prune.useful A)).succ s →
      ∃ q, q < A.numStates ∧ x.1 = id q := by
    intro s x hx
    simp only [Prune.restrictSAut, List.mem_map, List.mem_filter] at hx
    obtain ⟨e, ⟨he, _⟩, rfl⟩ := hx
    exact ⟨e.dst, (hwf.edges s e he).1, rfl⟩
  obtain ⟨sts, G, he, hG⟩ := explore_ok_nat _ A.numStates limit A.stateBased id
    ⟨A.start, hwf.start, rfl⟩ hcl h
  exact ⟨G, by simp [prune, he, bind, Except.bind, pure, Except.pure], hG⟩

theorem bisim_ok (A : GAut) (limit : Nat) (hwf : A.WF) (h : A.numStates < limit) :
    ∃ B, bisim A limit = .ok B ∧ B.numStates ≤ A.numStates := by
  unfold bisim
  simp only
  split
  · have hcl : ∀ s x, x ∈ (Bisim.quotientSAut A (Bisim.partition A)
        (Bisim.reps A (Bisim.partition A))).succ s →
        ∃ q, q < A.numStates ∧ x.1 = Bisim.cls (Bisim.partition A) q := by
      intro s x hx
      simp only [Bisim.quotientSAut, List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      exact ⟨e.dst, (hwf.edges _ e he).1, rfl⟩
    obtain ⟨sts, G, he, hG⟩ := explore_ok_nat _ A.numStates limit A.stateBased _
      ⟨A.start, hwf.start, rfl⟩ hcl h
    exact ⟨mergeParallel G, by simp [he, bind, Except.bind, pure, Except.pure],
      by rw [mergeParallel_numStates]; exact hG⟩
  · exact ⟨A, rfl, Nat.le_refl _⟩

theorem simReduce_ok (A : GAut) (limit : Nat) (hwf : A.WF) (h : A.numStates < limit) :
    ∃ B, simReduce A limit = .ok B ∧ B.numStates ≤ A.numStates := by
  unfold simReduce
  split
  · simp only
    split
    · have hcl : ∀ s x, x ∈ (Sim.quotientSAut A (Sim.relation A)).succ s →
          ∃ q, q < A.numStates ∧ x.1 = Sim.rep A (Sim.relation A) q := by
        intro s x hx
        simp only [Sim.quotientSAut, List.mem_map] at hx
        obtain ⟨e, he, rfl⟩ := hx
        exact ⟨e.dst, (hwf.edges _ e he).1, rfl⟩
      obtain ⟨sts, G, he, hG⟩ := explore_ok_nat _ A.numStates limit A.stateBased _
        ⟨A.start, hwf.start, rfl⟩ hcl h
      exact ⟨mergeParallel G, by simp [he, bind, Except.bind, pure, Except.pure],
        by rw [mergeParallel_numStates]; exact hG⟩
    · exact ⟨A, rfl, Nat.le_refl _⟩
  · exact ⟨A, rfl, Nat.le_refl _⟩

theorem cleanAcc_numStates (A : GAut) : (cleanAcc A).numStates ≤ A.numStates := by
  unfold cleanAcc
  simp only
  split
  · rw [mergeParallel_numStates]; simp [Acc.relabel, GAut.numStates]
  · exact Nat.le_refl _

theorem simPrune_numStates (A : GAut) : (simPrune A).numStates ≤ A.numStates := by
  unfold simPrune
  split
  · simp only
    split
    · simp [GAut.numStates]
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem valRed_accept_lt {A B : GAut} (h : ValRed.accept A B = true) :
    B.numStates < A.numStates := by
  unfold ValRed.accept at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem pick_numStates (A B1 : GAut) (r2 : Array Nat) :
    (ValRed.pick A B1 r2).numStates ≤ A.numStates := by
  unfold ValRed.pick
  dsimp only
  by_cases h1 : ValRed.accept A (ValRed.quotD B1 r2) = true
  · simp only [h1, ite_true]; exact Nat.le_of_lt (valRed_accept_lt h1)
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : (!ValRed.isId r2 && ValRed.accept A B1) = true
    · simp only [h2, ite_true]
      simp only [Bool.and_eq_true] at h2
      exact Nat.le_of_lt (valRed_accept_lt h2.2)
    · simp only [h2, Bool.false_eq_true, ite_false]; exact Nat.le_refl _

theorem valRed_numStates (A : GAut) : (valRed A).numStates ≤ A.numStates := by
  unfold valRed
  split
  · simp only
    split
    · exact Nat.le_refl _
    · exact pick_numStates _ _ _
  · exact Nat.le_refl _

theorem simIter_numStates (limit : Nat) (keep : Bool) :
    ∀ (k : Nat) (A : GAut), (simIter limit keep k A).numStates ≤ A.numStates
  | 0, _ => Nat.le_refl _
  | k + 1, A => by
      unfold simIter
      split
      · rename_i B _
        split
        · rename_i hs
          have hle : B.numStates ≤ A.numStates := by
            unfold smaller at hs
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
            omega
          exact Nat.le_trans (simIter_numStates limit keep k B) hle
        · exact Nat.le_refl _
      · exact Nat.le_refl _

theorem cleanAcc_numSets (A : GAut) : (cleanAcc A).numSets ≤ A.numSets := by
  unfold cleanAcc
  simp only
  split
  · simp only [mergeParallel, Acc.relabel]
    unfold Acc.keep
    simp only
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.length_singleton]; omega
    · exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  · exact Nat.le_refl _

/-- The reductions succeed on a well-formed automaton with fewer than
`stateLimit` states, and add neither states nor acceptance sets. -/
theorem reduce_ok (keep : Bool) (A : GAut) (hwf : A.WF) (h : A.numStates < stateLimit) :
    ∃ B, reduce keep A = .ok B ∧ B.numStates ≤ A.numStates ∧ B.WF ∧
      B.numSets ≤ A.numSets := by
  obtain ⟨A1, h1, n1⟩ := prune_ok A stateLimit hwf h
  have w1 := (prune_spec A stateLimit A1 hwf h1).2.1
  have k1 := (prune_spec A stateLimit A1 hwf h1).2.2.1
  obtain ⟨A2, h2, n2⟩ := bisim_ok A1 stateLimit w1 (by omega)
  have w2 := (bisim_spec A1 stateLimit A2 w1 h2).2.1
  have k2 := (bisim_spec A1 stateLimit A2 w1 h2).2.2.1
  obtain ⟨A3, h3, n3⟩ := simReduce_ok A2 stateLimit w2 (by omega)
  have w3 := (simReduce_spec A2 stateLimit A3 w2 h3).2.1
  have k3 := (simReduce_spec A2 stateLimit A3 w2 h3).2.2.1
  have k3' := cleanAcc_numSets A3
  have w3' := (cleanAcc_spec A3 w3).2.1
  have n3' := cleanAcc_numStates A3
  obtain ⟨A4, h4, n4⟩ := bisim_ok (cleanAcc A3) stateLimit w3' (by omega)
  have w4 := (bisim_spec _ stateLimit A4 w3' h4).2.1
  have k4 := (bisim_spec _ stateLimit A4 w3' h4).2.2.1
  have k4' := (simPrune_spec A4 w4).2.2.1
  have w4' := (simPrune_spec A4 w4).2.1
  have n4' := simPrune_numStates A4
  obtain ⟨A5, h5, n5⟩ := prune_ok (simPrune A4) stateLimit w4' (by omega)
  have w5 := (prune_spec _ stateLimit A5 w4' h5).2.1
  have k5 := (prune_spec _ stateLimit A5 w4' h5).2.2.1
  obtain ⟨A6, h6, n6⟩ := simReduce_ok A5 stateLimit w5 (by omega)
  have w6 := (simReduce_spec A5 stateLimit A6 w5 h6).2.1
  have k6 := (simReduce_spec A5 stateLimit A6 w5 h6).2.2.1
  have w7 := (valRed_spec A6 w6).2.1
  have k7 := (valRed_spec A6 w6).2.2.1
  have k8 := (simIter_spec stateLimit keep simIterFuel _ w7).2.2.1
  refine ⟨simIter stateLimit keep simIterFuel (valRed A6), ?_, ?_,
    (simIter_spec stateLimit keep simIterFuel _ w7).2.1, by omega⟩
  · simp only [reduce, h1, h2, h3, h4, h5, h6, bind, Except.bind, pure, Except.pure]
  · have := simIter_numStates stateLimit keep simIterFuel (valRed A6)
    have := valRed_numStates A6
    omega

/-! ## The product of a split -/

/-- The states of a product of automata of `n` and `m` states. -/
def prodStates (n m : Nat) : List (Nat × Option Nat) :=
  (List.range n).flatMap fun q => (q, none) :: (List.range m).map fun r => (q, some r)

theorem length_prodStates (n m : Nat) : (prodStates n m).length = n * (m + 1) := by
  unfold prodStates
  rw [length_flatMap_const _ (m + 1) _ fun _ _ => by simp, List.length_range]

theorem mem_prodStates_none {n m q : Nat} (hq : q < n) : (q, none) ∈ prodStates n m :=
  List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq, List.mem_cons_self ..⟩

theorem mem_prodStates_some {n m q r : Nat} (hq : q < n) (hr : r < m) :
    (q, some r) ∈ prodStates n m :=
  List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq,
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)⟩

theorem product_ok (susp : Bool) (L R : GAut) (limit : Nat) (hL : L.WF) (hR : R.WF)
    (h : L.numStates * (R.numStates + 1) < limit) :
    ∃ P, Split.product susp L R limit = .ok P ∧ P.numStates ≤ L.numStates * (R.numStates + 1) ∧
      P.WF ∧ P.numSets = L.numSets + R.numSets ∧ P.stateBased = false := by
  have hcl : ∀ s, s ∈ prodStates L.numStates R.numStates → ∀ x,
      x ∈ (Split.prodSAut L R (Split.chooseTargets susp L R)).succ s →
      x.1 ∈ prodStates L.numStates R.numStates := by
    intro s _ x hx
    obtain ⟨e, he, ⟨_, f, hf, _, rfl⟩ | ⟨_, rfl⟩⟩ := (Split.mem_prod_succ _ _ _ s x).mp hx
    · exact mem_prodStates_some (hL.edges _ e he).1 (hR.edges _ f hf).1
    · exact mem_prodStates_none (hL.edges _ e he).1
  have hinit : (Split.prodSAut L R (Split.chooseTargets susp L R)).init ∈
      prodStates L.numStates R.numStates := by
    simp only [Split.prodSAut]
    split
    · exact mem_prodStates_some hL.start hR.start
    · exact mem_prodStates_none hL.start
  obtain ⟨sts, P, he, hP, _⟩ := explore_ok _ _ limit false hinit hcl
    (by rw [length_prodStates]; exact h)
  obtain ⟨hf, hsb⟩ := explore_facts _ _ _ _ _ he
  refine ⟨P, by simp [Split.product, he, bind, Except.bind, pure, Except.pure], by
    rw [length_prodStates] at hP; exact hP, ?_, hf.numSets, hsb⟩
  refine explore_wf _ _ _ _ _ he ?_ (fun _ _ hm => absurd hm List.not_mem_nil)
    (fun hb => absurd hb (by simp)) (fun _ _ => rfl)
  intro s x hx m hm
  obtain ⟨e, he, ⟨_, f, hf, _, rfl⟩ | ⟨_, rfl⟩⟩ := (Split.mem_prod_succ _ _ _ s x).mp hx
  · simp only [Split.prodSAut, List.mem_append, List.mem_map] at hm ⊢
    rcases hm with hm | ⟨a, ha, rfl⟩
    · have := Split.marks_lt_of_wf hL he hm; omega
    · have := Split.marks_lt_of_wf hR hf ha; omega
  · simp only [Split.prodSAut]
    have := Split.marks_lt_of_wf hL he hm; omega

/-! ## The tableau -/

/-- The bound on the states of the tableau of `ψ`: without SEREs, the
sorted sublists of `stateCands ψ` (`Proof/TableauSorted.lean`), and
otherwise the lists without duplicates over the closure
(`Proof/TableauFinite.lean`). -/
def tabBound (ψ : Nnf) : Nat :=
  if ψ.noSere then 2 ^ (stateCands ψ).length else arrCount (stateCands ψ).length

/-- A list of `tabBound ψ` lists of obligations of the closure contains
the start of the tableau of `ψ` and the successors of its members. -/
theorem tableau_space (live : NSere → Bool) (ψ : Nnf) (accs : List Nnf) (bp : Bool)
    (hok : SeresOk ψ) :
    ∃ S : List (List Nnf), (tableauSAut live ψ accs bp).init ∈ S ∧
      (∀ Y, Y ∈ S → ∀ x, x ∈ (tableauSAut live ψ accs bp).succ Y → x.1 ∈ S) ∧
      S.length = tabBound ψ ∧ ∀ Y, Y ∈ S → ∀ g, g ∈ Y → g ∈ tabCl ψ := by
  by_cases hψ : ψ.noSere = true
  · obtain ⟨hi, hc⟩ := tableau_closed_sorted live ψ accs bp hψ
    exact ⟨sortedStates ψ, hi, hc, by simp [tabBound, hψ, length_sortedStates],
      fun Y hY => mem_sortedStates hY⟩
  · obtain ⟨hi, hc⟩ := tableau_closed live ψ accs bp hok
    refine ⟨nodupLists (stateCands ψ), hi, hc, by simp [tabBound, hψ, length_nodupLists], ?_⟩
    intro Y hY g hg
    exact (mem_stateCands.mp (sub_of_mem_nodupLists hY g hg)).1

/-- The largest `dcSize` of a SERE that `coreFits` accepts.  The liveness
search needs `dcSize r < 200000` (`isLive_isSome_of_dc`); the smaller
bound keeps the closure cheap to compute, so that `coreFits` can be
evaluated. -/
def sereMax : Nat := 1000

/-- The tableau of `ψ` can be built: no marked eventualities (always the
case for the formulas translated), the liveness search answers for the
SEREs of `ψ` (`dcSize r ≤ sereMax`), their groups are closed (`extOk`),
and `tabBound ψ < stateLimit`. -/
def coreFits (ψ : Nnf) : Bool :=
  noMarks ψ && (seres ψ).all (fun r => decide (NSere.dcSize r ≤ sereMax) && extOk r) &&
    decide (tabBound ψ < stateLimit)

/-- An automaton within bounds: at most `m` states and `k` acceptance
sets, well formed, with acceptance on transitions. -/
structure Fit (A : GAut) (m k : Nat) : Prop where
  states : A.numStates ≤ m
  sets : A.numSets ≤ k
  wf : A.WF
  tr : A.stateBased = false

theorem Fit.mono {A : GAut} {m k m' k' : Nat} (h : Fit A m k) (hm : m ≤ m') (hk : k ≤ k') :
    Fit A m' k' :=
  ⟨Nat.le_trans h.states hm, Nat.le_trans h.sets hk, h.wf, h.tr⟩

/-- The acceptance sets of the tableau of `ψ`. -/
def tabSets (ψ : Nnf) : Nat := (untilsOf ψ).length + (if hasSereEv ψ then 1 else 0)

theorem coreN_ok (keep : Bool) (ψ : Nnf) (h : coreFits ψ = true) :
    ∃ A n, coreN keep ψ = .ok (A, n) ∧ Fit A (tabBound ψ) (tabSets ψ) := by
  unfold coreFits at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hm, hs'⟩, hlim⟩ := h
  have hs : ∀ r, r ∈ seres ψ → NSere.dcSize r < 200000 := fun r hr =>
    Nat.lt_of_le_of_lt (hs' r hr).1 (by decide)
  have hok : SeresOk ψ := fun r hr => (hs' r hr).2
  have hψm : NoMark ψ := noMark_mk fun g hg => by
    have := List.all_eq_true.mp hm g hg
    simpa using this
  obtain ⟨S, hinit, hcl, hlen, hSc⟩ := tableau_space liveExec ψ (untilsOf ψ) (hasSereEv ψ) hok
  obtain ⟨sts, A0, he, hA0, hsts⟩ := explore_ok _ S stateLimit false hinit hcl
    (by rw [hlen]; exact hlim)
  rw [hlen] at hA0
  have hlive : livenessDecided sts = true := by
    unfold livenessDecided
    refine Array.all_eq_true_iff_forall_mem.mpr fun Y hY => List.all_eq_true.mpr fun g hg =>
      List.all_eq_true.mpr fun q hq => ?_
    obtain ⟨r, hr, hq⟩ := tabCl_queries ψ g (hSc Y (hsts Y (Array.mem_toList_iff.mpr hY)) g hg) q hq
    exact isLive_isSome_of_dc r q hq (hs r hr)
  obtain ⟨s0, sb0⟩ := tableau_stage ψ hψm sts A0 stateLimit he hlive
  have hk0 : A0.numSets = tabSets ψ := (explore_facts _ _ _ _ _ he).1.numSets
  obtain ⟨B, hB, hBn, hBw, hBk⟩ := reduce_ok keep (mergeParallel A0) (mergeParallel_wf A0 s0.wf)
    (by rw [mergeParallel_numStates]; exact Nat.lt_of_le_of_lt hA0 hlim)
  have hBsb := (reduce_spec keep _ B (mergeParallel_wf A0 s0.wf) hB).2.2.2
  refine ⟨B, sts.size, ?_, ?_, ?_, hBw, ?_⟩
  · simp [coreN, hm, he, checkLive, hlive, hB, bind, Except.bind, pure, Except.pure]
  · rw [mergeParallel_numStates] at hBn; omega
  · have : (mergeParallel A0).numSets = A0.numSets := rfl
    omega
  · rw [hBsb]; exact sb0

theorem coreFits_lt {ψ : Nnf} (h : coreFits ψ = true) : tabBound ψ < stateLimit := by
  unfold coreFits at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem core_ok (keep : Bool) (ψ : Nnf) (h : coreFits ψ = true) :
    ∃ A, core keep ψ = .ok A ∧ Fit A (tabBound ψ) (tabSets ψ) := by
  obtain ⟨A, n, hA, hn⟩ := coreN_ok keep ψ h
  exact ⟨A, by simp [core, hA, bind, Except.bind, pure, Except.pure], hn⟩

/-! ## The `G F` candidate -/

/-- The tableau of the candidate for `G F a` can be built. -/
def gfFits (ψ : Nnf) : Bool :=
  match ψ with
  | .R .ff b =>
      match Split.nestF (Nnf.andLeaves b) with
      | some f => coreFits f
      | none => true
  | _ => true

theorem gfAut_numStates (A : GAut) (t : Nat) : (Split.gfAut A t).numStates = A.numStates := by
  simp [Split.gfAut, GAut.numStates]

/-- The candidate for `G F a` is built without failure; it has one
acceptance set and fewer than `stateLimit` states. -/
theorem gfCand_ok (keep : Bool) (ψ : Nnf) (h : gfFits ψ = true) :
    ∃ r, gfCand keep ψ = .ok r ∧ ∀ B, r = some B → Fit B (stateLimit - 1) 1 := by
  unfold gfCand
  split
  · rename_i b
    split
    · rename_i f hf
      have hc : coreFits f = true := by simpa [gfFits, hf] using h
      obtain ⟨A, hA, hAf⟩ := core_ok keep f hc
      have hlt := coreFits_lt hc
      simp only [hA, bind, Except.bind]
      split
      · rename_i t _
        have hw := Split.gfAut_wf A t hAf.wf
        obtain ⟨B, hB, hBn, hBw, -⟩ := reduce_ok keep (Split.gfAut A t) hw
          (by rw [gfAut_numStates]; have := hAf.states; omega)
        obtain ⟨-, -, hB1, hBsb⟩ := reduce_spec keep _ B hw hB
        refine ⟨some B, by simp [hB, pure, Except.pure], fun B' hB' => ?_⟩
        cases hB'
        refine ⟨?_, Nat.le_of_eq (hB1 rfl), hBw, by rw [hBsb]; rfl⟩
        rw [gfAut_numStates] at hBn; have := hAf.states; omega
      · exact ⟨none, rfl, fun _ h => by cases h⟩
    · exact ⟨none, rfl, fun _ h => by cases h⟩
  · exact ⟨none, rfl, fun _ h => by cases h⟩

/-! ## The generalized Büchi automaton -/

/-- The bounds of `tgbaOf`'s tableaux: states and acceptance sets. -/
def coreBound (ψ : Nnf) : Option (Nat × Nat) :=
  if coreFits ψ then some (tabBound ψ, tabSets ψ) else none

/-- Bounds for `prodList`: `none` when some construction may fail,
`some none` for the empty list, `some (some (m, k))` when the product
has at most `m` states and `k` acceptance sets. -/
def prodBound (b : Nnf → Option (Nat × Nat)) : List Nnf → Option (Option (Nat × Nat))
  | [] => some none
  | f :: fs =>
      match b f, prodBound b fs with
      | some a, some none => some (some a)
      | some (a, ka), some (some (m, km)) =>
          if a * (m + 1) < stateLimit then some (some (a * (m + 1), ka + km)) else none
      | _, _ => none

/-- `some (m, k)` when no construction of `tgbaOf o gf n ψ` fails, with
`m` and `k` bounds on the states and acceptance sets of the result;
`none` otherwise.  It follows the split of `tgbaOf`. -/
def tgbaBound (o : Options) (gf : Bool) : Nat → Nnf → Option (Nat × Nat)
  | 0, ψ => coreBound ψ
  | n + 1, ψ =>
    match Split.plan o.buchi ψ with
    | some (ps, su) =>
        match prodBound (tgbaBound o true n) su, prodBound (tgbaBound o true n) ps with
        | some (some (s, ks)), some (some (p, kp)) =>
            if p * (s + 1) < stateLimit then some (p * (s + 1), kp + ks) else none
        | some (some s), some none => some s
        | some none, some _ => coreBound ψ
        | _, _ => none
    | none => if !gf || gfFits ψ then (coreBound ψ).map fun b => (b.1, max b.2 1) else none

/-- An automaton within a bound (`prodBound`). -/
def OptFits : Option (Nat × Nat) → Option GAut → Prop
  | none, none => True
  | some b, some A => Fit A b.1 b.2
  | _, _ => False

theorem coreBound_ok (keep : Bool) (ψ : Nnf) (b : Nat × Nat) (h : coreBound ψ = some b) :
    ∃ A, core keep ψ = .ok A ∧ Fit A b.1 b.2 := by
  unfold coreBound at h
  split at h
  · rename_i hc
    cases h
    exact core_ok keep ψ hc
  · cases h

/-- The product of two automata within bounds, reduced. -/
theorem prodReduce_ok (keep susp : Bool) (A B : GAut) (a ka m km : Nat) (hA : Fit A a ka)
    (hB : Fit B m km) (hlt : a * (m + 1) < stateLimit) :
    ∃ C, (do let P ← Split.product susp A B stateLimit; reduce keep P) = .ok C ∧
      Fit C (a * (m + 1)) (ka + km) := by
  have hle : A.numStates * (B.numStates + 1) ≤ a * (m + 1) :=
    Nat.mul_le_mul hA.states (Nat.add_le_add_right hB.states 1)
  obtain ⟨P, hP, hPn, hPw, hPk, hPsb⟩ := product_ok susp A B stateLimit hA.wf hB.wf (by omega)
  obtain ⟨C, hC, hCn, hCw, hCk⟩ := reduce_ok keep P hPw (by omega)
  have hCsb := (reduce_spec keep P C hPw hC).2.2.2
  refine ⟨C, by simp [hP, hC, bind, Except.bind], by omega, ?_, hCw, by rw [hCsb, hPsb]⟩
  have := hA.sets; have := hB.sets; omega

theorem prodList_ok (keep : Bool) (tr : Nnf → Except String GAut) (susp : Bool)
    (b : Nnf → Option (Nat × Nat))
    (htr : ∀ f c, b f = some c → ∃ A, tr f = .ok A ∧ Fit A c.1 c.2) :
    ∀ (l : List Nnf) (r : Option (Nat × Nat)), prodBound b l = some r →
      ∃ R, prodList keep tr susp l = .ok R ∧ OptFits r R
  | [], r, h => by
      simp only [prodBound, Option.some.injEq] at h
      subst h
      exact ⟨none, rfl, trivial⟩
  | f :: fs, r, h => by
      simp only [prodBound] at h
      cases hb : b f with
      | none => simp [hb] at h
      | some a =>
        cases hp : prodBound b fs with
        | none => simp [hb, hp] at h
        | some r' =>
          obtain ⟨A, hA, hAf⟩ := htr f a hb
          obtain ⟨R', hR', hR'f⟩ := prodList_ok keep tr susp b htr fs r' hp
          simp only [prodList, hA, hR', bind, Except.bind]
          cases r' with
          | none =>
            cases R' with
            | none =>
              simp only [hb, hp, Option.some.injEq] at h
              subst h
              exact ⟨some A, rfl, hAf⟩
            | some _ => exact absurd hR'f id
          | some mk =>
            cases R' with
            | none => exact absurd hR'f id
            | some B =>
              obtain ⟨a1, a2⟩ := a
              obtain ⟨m, km⟩ := mk
              simp only [hb, hp] at h
              split at h
              · rename_i hlt
                simp only [Option.some.injEq] at h
                subst h
                obtain ⟨C, hC, hCf⟩ := prodReduce_ok keep susp A B a1 a2 m km hAf hR'f hlt
                refine ⟨some C, ?_, hCf⟩
                simp only [bind, Except.bind] at hC
                split at hC
                · cases hC
                · rename_i P hP
                  simp [hP, hC, pure, Except.pure]
              · cases h

theorem fewerStates_le (A B : GAut) : (fewerStates A B).numStates ≤ A.numStates := by
  unfold fewerStates
  split
  · rename_i h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    omega
  · exact Nat.le_refl _

theorem tgbaOf_ok (o : Options) : ∀ (n : Nat) (gf : Bool) (ψ : Nnf) (b : Nat × Nat),
    tgbaBound o gf n ψ = some b → ∃ A, tgbaOf o gf n ψ = .ok A ∧ Fit A b.1 b.2
  | 0, gf, ψ, b, h => coreBound_ok o.complete ψ b h
  | n + 1, gf, ψ, b, h => by
      have ih : ∀ f c, tgbaBound o true n f = some c →
          ∃ A, tgbaOf o true n f = .ok A ∧ Fit A c.1 c.2 :=
        fun f c hf => tgbaOf_ok o n true f c hf
      simp only [tgbaBound] at h
      simp only [tgbaOf]
      split at h
      · rename_i ps su hplan
        rw [hplan]
        simp only
        cases hs : prodBound (tgbaBound o true n) su with
        | none => simp [hs] at h
        | some rs =>
          cases hp : prodBound (tgbaBound o true n) ps with
          | none => simp [hs, hp] at h
          | some rp =>
            obtain ⟨S, hS, hSf⟩ := prodList_ok o.complete _ true _ ih su rs hs
            obtain ⟨P, hP, hPf⟩ := prodList_ok o.complete _ false _ ih ps rp hp
            simp only [hS, hP, bind, Except.bind]
            cases rs with
            | none =>
              cases S with
              | none =>
                simp only [hs, hp] at h
                exact coreBound_ok o.complete ψ b h
              | some _ => exact absurd hSf id
            | some sk =>
              cases S with
              | none => exact absurd hSf id
              | some S' =>
                cases rp with
                | none =>
                  cases P with
                  | none =>
                    simp only [hs, hp, Option.some.injEq] at h
                    subst h
                    exact ⟨S', rfl, hSf⟩
                  | some _ => exact absurd hPf id
                | some pk =>
                  cases P with
                  | none => exact absurd hPf id
                  | some P' =>
                    obtain ⟨s, ks⟩ := sk
                    obtain ⟨p, kp⟩ := pk
                    simp only [hs, hp] at h
                    split at h
                    · rename_i hlt
                      simp only [Option.some.injEq] at h
                      subst h
                      obtain ⟨C, hC, hCf⟩ :=
                        prodReduce_ok o.complete true P' S' p kp s ks hPf hSf hlt
                      exact ⟨C, hC, hCf⟩
                    · cases h
      · rename_i hplan
        rw [hplan]
        simp only
        split at h
        · rename_i hg
          cases hc : coreBound ψ with
          | none => simp [hc] at h
          | some c =>
            simp only [hc, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨A, hA, hAf⟩ := coreBound_ok o.complete ψ c hc
            have hAf' : Fit A c.1 (max c.2 1) := hAf.mono (Nat.le_refl _) (Nat.le_max_left _ _)
            simp only [hA, bind, Except.bind]
            cases gf with
            | false => exact ⟨A, rfl, hAf'⟩
            | true =>
              have hgf : gfFits ψ = true := by simpa using hg
              obtain ⟨r, hr, hrf⟩ := gfCand_ok o.complete ψ hgf
              simp only [hr, ite_true]
              cases r with
              | none => exact ⟨A, rfl, hAf'⟩
              | some B =>
                refine ⟨fewerStates A B, rfl, ?_⟩
                rcases fewerStates_cases A B with he | he
                · rw [he]; exact hAf'
                · have hBf := hrf B rfl
                  have hle := fewerStates_le A B
                  rw [he] at hle ⊢
                  exact ⟨Nat.le_trans hle hAf.states, Nat.le_trans hBf.sets (Nat.le_max_right _ _),
                    hBf.wf, hBf.tr⟩
        · cases h

/-- The bounds of `front`. -/
def frontBound (o : Options) (ψ : Nnf) : Option (Nat × Nat) :=
  match Split.plan o.buchi ψ with
  | some _ => tgbaBound o false splitDepth ψ
  | none => coreBound ψ

theorem front_ok (o : Options) (ψ : Nnf) (b : Nat × Nat) (h : frontBound o ψ = some b) :
    ∃ A n, front o ψ = .ok (A, n) ∧ Fit A b.1 b.2 := by
  unfold frontBound at h
  unfold front
  split at h
  · rename_i hplan
    rw [hplan]
    simp only
    obtain ⟨A, hA, hAf⟩ := tgbaOf_ok o splitDepth false ψ b h
    exact ⟨A, A.numStates, by simp [hA, bind, Except.bind, pure, Except.pure], hAf⟩
  · rename_i hplan
    rw [hplan]
    unfold coreBound at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨A, n, hA, hAf⟩ := coreN_ok o.complete ψ hc
      exact ⟨A, n, hA, hAf⟩
    · cases h

/-! ## Merging before the Büchi stage -/

theorem greedyOpt_fit (An : Option GAut) (R : GAut) (m k : Nat) (h : Fit R m k) :
    Fit (greedyOpt {} An R) m k := by
  unfold greedyOpt
  split
  · rename_i An
    unfold greedyWith
    split
    · simp only
      unfold mergeWith
      split
      · rename_i hm
        split
        · rename_i Q hQ
          obtain ⟨_, qw, qn, qsb⟩ := Merge.quotient_spec R _ _ Q h.wf hm hQ
          have hc : completeStage {} Q = Q := rfl
          simp only [hc]
          split
          · rename_i hb
            simp only [Bool.and_eq_true] at hb
            have hle : Q.numStates ≤ R.numStates := by
              have := hb.1
              unfold betterAut at this
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
              omega
            exact ⟨Nat.le_trans hle h.states, by rw [qn]; exact h.sets, qw, by rw [qsb]; exact h.tr⟩
          · exact h
        · exact h
      · exact h
    · exact h
  · exact h

/-! ## The Büchi stage -/

/-- The states of a degeneralization of an automaton of `n` states along
an order of `k` sets. -/
def degenStates (n k : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun q => (List.range k).map fun l => (q, l)

theorem mem_degenStates {n k q l : Nat} (hq : q < n) (hl : l < k) : (q, l) ∈ degenStates n k :=
  List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq, List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩⟩

theorem length_degenStates (n k : Nat) : (degenStates n k).length = n * k := by
  unfold degenStates
  rw [length_flatMap_const _ k _ fun _ _ => by simp, List.length_range]

theorem degen_ok (A : GAut) (ord : List Nat) (limit : Nat) (hwf : A.WF) (hk : 0 < ord.length)
    (h : A.numStates * ord.length < limit) :
    ∃ sts B, explore (degenSAut A ord) limit false = .ok (sts, B) ∧
      B.numStates ≤ A.numStates * ord.length := by
  have hcl : ∀ s, s ∈ degenStates A.numStates ord.length → ∀ x,
      x ∈ (degenSAut A ord).succ s → x.1 ∈ degenStates A.numStates ord.length := by
    intro s hs x hx
    obtain ⟨q, hq, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
    simp only [degenSAut, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    have hd := (hwf.edges q e he).1
    have hle := advance_le ord (e.marks ++ A.marksOf q) l (Nat.le_of_lt (List.mem_range.mp hl))
    split
    · exact mem_degenStates hd hk
    · rename_i hne; exact mem_degenStates hd (by omega)
  obtain ⟨sts, B, he, hB, _⟩ := explore_ok _ _ limit false (mem_degenStates hwf.start hk) hcl
    (by rw [length_degenStates]; exact h)
  exact ⟨sts, B, he, by rw [length_degenStates] at hB; exact hB⟩

theorem degenSmaller_cases (G H : GAut) : degenSmaller G H = G ∨ degenSmaller G H = H := by
  unfold degenSmaller
  simp only
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem toBuchi_ok (A : GAut) (limit : Nat) (hwf : A.WF)
    (h : A.numStates * max A.numSets 1 < limit) :
    ∃ B, toBuchi A limit = .ok B ∧ B.numStates ≤ A.numStates * max A.numSets 1 := by
  have hle : A.numStates ≤ A.numStates * max A.numSets 1 :=
    Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_right _ _))
  unfold toBuchi
  split
  · exact ⟨_, rfl, by simp only [GAut.numStates, Array.size_map]; exact hle⟩
  · split
    · exact ⟨A, rfl, hle⟩
    · rename_i h0 h1
      have hk : max A.numSets 1 = (List.range A.numSets).length := by
        rw [List.length_range]; omega
      obtain ⟨sts, B, he, hB⟩ := degen_ok A (List.range A.numSets) limit hwf
        (by rw [List.length_range]; omega) (by rw [← hk]; exact h)
      rw [← hk] at hB
      -- the other order
      have hrev : ((List.range A.numSets).reverse).length = max A.numSets 1 := by
        rw [List.length_reverse, ← hk]
      obtain ⟨sts', B', he', hB'⟩ := degen_ok A (List.range A.numSets).reverse limit hwf
        (by rw [hrev]; omega) (by rw [hrev]; exact h)
      rw [hrev] at hB'
      have hT : ∃ C, degenTry A limit B = .ok C ∧ C.numStates ≤ A.numStates * max A.numSets 1 := by
        unfold degenTry
        split
        · simp only [degenOrders, degenBest]
          split
          · simp only [he', bind, Except.bind]
            refine ⟨_, rfl, ?_⟩
            rcases degenSmaller_cases B B' with e | e <;> rw [e]
            · exact hB
            · exact hB'
          · exact ⟨B, rfl, hB⟩
        · exact ⟨B, rfl, hB⟩
      obtain ⟨C, hC, hCn⟩ := hT
      refine ⟨mergeParallel C, ?_, by rw [mergeParallel_numStates]; exact hCn⟩
      simp [he, hC, bind, Except.bind, pure, Except.pure]

/-! ## The whole translation -/

theorem finish_ok (o : Options) (hs : o.stateBased = false) (A : GAut) (hwf : A.WF)
    (htr : A.stateBased = false)
    (h : o.buchi = true → A.numStates * max A.numSets 1 < stateLimit) :
    ∃ R, finish o A = .ok R := by
  unfold finish
  cases hb : o.buchi with
  | false =>
    exact ⟨completeStage o A, by
      simp [buchiStage, hb, reduceAgain, buchiChanges, stateBasedStage, hs, sbReduceStage,
        bind, Except.bind, pure, Except.pure]⟩
  | true =>
    obtain ⟨B, hB, hBn⟩ := toBuchi_ok A stateLimit hwf (h hb)
    have hBw := (toBuchi_spec A stateLimit B hwf htr hB).2.2.1
    have hB' : buchiStage o A = .ok B := by simp [buchiStage, hb, hB]
    refine bind_ok ⟨B, hB'⟩ fun B2 hB2 => ?_
    rw [hB'] at hB2; cases hB2
    have hA2 : ∃ C, reduceAgain o A B = .ok C := by
      unfold reduceAgain
      split
      · obtain ⟨C, hC, -⟩ := reduce_ok o.complete B hBw (Nat.lt_of_le_of_lt hBn (h hb))
        exact ⟨C, hC⟩
      · exact ⟨B, rfl⟩
    refine bind_ok hA2 fun C _ => ?_
    exact ⟨completeStage o C, by
      simp [stateBasedStage, hs, sbReduceStage, bind, Except.bind, pure, Except.pure]⟩

theorem withGF_ok (o : Options) (hs : o.stateBased = false) (ψ : Nnf)
    (h : gfFits ψ = true) (A : GAut) : ∃ R, withGF o ψ A = .ok R := by
  obtain ⟨r, hr, hrf⟩ := gfCand_ok o.complete ψ h
  unfold withGF
  simp only [hr, bind, Except.bind]
  cases r with
  | none => exact ⟨A, rfl⟩
  | some B =>
    have hBf := hrf B rfl
    obtain ⟨R, hR⟩ := finish_ok o hs B hBf.wf hBf.tr fun _ => by
      have h1 : max B.numSets 1 = 1 := by have := hBf.sets; omega
      rw [h1, Nat.mul_one]; have := hBf.states; have : 0 < stateLimit := by decide
      omega
    exact ⟨fewerStates A R, by simp [hR, pure, Except.pure]⟩

/-- The formula the tableau translates. -/
def tabInput (o : Options) (φ : LTL) : Nnf :=
  xpush (simplify (xpush (toNnf (collectAps [] (o.input φ)) true (o.input φ))))

/-- The bounds under which the translation of `φ` with options `o` does
not fail: the tableaux of the formula, of the parts of its split and of
the `G F` candidate can be built, the products of the split stay below
`stateLimit`, and with `-b` so does the degeneralization. -/
def totalFits (o : Options) (φ : LTL) : Bool :=
  match frontBound o (tabInput o φ) with
  | some (m, k) => (!o.buchi || decide (m * max k 1 < stateLimit)) && gfFits (tabInput o φ)
  | none => false

theorem tgbaWith_ok (t : Tuning) (o : Options) (φ : LTL) (hs : o.stateBased = false)
    (h : totalFits o φ = true) : ∃ G, tgbaWith t o φ = .ok G := by
  unfold totalFits at h
  split at h
  · rename_i m k hfb
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨hbk, hg⟩ := h
    unfold tabInput at hfb hg
    unfold tgbaWith tgbaAps
    simp only
    obtain ⟨A1, n, h1, hA1⟩ := front_ok o _ (m, k) hfb
    refine bind_ok ⟨(A1, n), h1⟩ fun r hr => ?_
    rw [h1] at hr; cases hr
    simp only
    have hA1m := greedyOpt_fit (negFor (collectAps [] (o.input φ)) (o.input φ) n
      ((o.buchi || o.stateBased) && mergeOk A1)) A1 m k hA1
    obtain ⟨R3, hR3⟩ := finish_ok o hs _ hA1m.wf hA1m.tr fun hb => by
      rcases hbk with hbk | hbk
      · rw [hb] at hbk; cases hbk
      · have hs1 := hA1m.sets
        have hmax : max _ 1 ≤ max k 1 := Nat.max_le.mpr ⟨Nat.le_trans hs1 (Nat.le_max_left _ _),
          Nat.le_max_right _ _⟩
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hA1m.states hmax) hbk
    refine bind_ok ⟨R3, hR3⟩ fun R3 _ => ?_
    refine bind_ok (withGF_ok o hs _ hg R3) fun R _ => ?_
    exact ⟨_, rfl⟩
  · cases h

/-- **Totality.**  For the generalized Büchi or Büchi automaton with
acceptance on transitions (the generic, parity, monitor and state-based
constructions excluded; any of `-C`, `-D`, `--negate`), `translateWith`
returns an automaton for every formula that passes `totalFits`. -/
theorem translate_total (t : Tuning) (o : Options) (φ : LTL) (hm : o.monitor = false)
    (hp : o.parityOut = false) (hg : (o.generic && !o.buchi) = false)
    (hs : o.stateBased = false) (h : totalFits o φ = true) : ∃ A, translateWith t o φ = .ok A := by
  unfold translateWith
  simp only [hm, hp, hg, Bool.false_eq_true, ite_false]
  exact bind_ok (tgbaWith_ok t o φ hs h) fun _ _ => ⟨_, rfl⟩

/-- For such formulas the translator always produces an automaton that
fulfils the Spot contract. -/
theorem translate_total_correct (t : Tuning) (o : Options) (φ : LTL) (hm : o.monitor = false)
    (hp : o.parityOut = false) (hg : (o.generic && !o.buchi) = false)
    (hs : o.stateBased = false) (h : totalFits o φ = true) :
    ∃ A, translateWith t o φ = .ok A ∧ Fulfils o φ A := by
  obtain ⟨A, hA⟩ := translate_total t o φ hm hp hg hs h
  exact ⟨A, hA, translateWith_correct t o φ A hA⟩

end Ltl2tgba
