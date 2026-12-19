/-
Module: Proofs — complement of a candidate, for inclusion checks

* `complD_rejected`: `complD C` accepts every word that `C` rejects, for
  any `C` that is `closed`.  A run of `C` that is not accepting misses
  some set `j` from some position `N` on (`complD_of_run`); the run of
  `complD C` follows it in copy 0 up to `N`, then in copy `j + 1`, where
  every edge carries mark 0.  A word without any run of `C` has a greedy
  path that gets stuck at a first position (`complD_of_norun`); the run
  follows the path in copy 0 and then enters the sink, whose loop is
  marked.
* `incl_of_empty`: when the product of `A` with `complD C` is empty,
  every word of `A` is a word of `C`.

Determinism of `C` is not needed for soundness; it only makes the check
complete (not proved, not needed).
-/

import Ltl2tgba.Impl.DetCompl
import Ltl2tgba.Proof.Empty

namespace Ltl2tgba
namespace DetCompl


theorem width_pos (C : GAut) : 0 < width C := by unfold width; omega

theorem enc_div (C : GAut) (q j : Nat) (h : j < width C) : enc C q j / width C = q := by
  unfold enc
  rw [Nat.add_mul_div_right _ _ (width_pos C), Nat.div_eq_of_lt h, Nat.zero_add]

theorem enc_mod (C : GAut) (q j : Nat) (h : j < width C) : enc C q j % width C = j := by
  unfold enc
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem enc_lt (C : GAut) (q j : Nat) (hq : q < C.numStates) (hj : j < width C) :
    enc C q j < C.numStates * width C := by
  unfold enc
  have : (q + 1) * width C ≤ C.numStates * width C := Nat.mul_le_mul_right _ hq
  rw [Nat.succ_mul] at this
  omega

theorem out_complD (C : GAut) (s : Nat) (h : s < C.numStates * width C) :
    (complD C).out s = outD C s := by
  simp [complD, GAut.out, Array.getD, h]

theorem marksOf_complD (C : GAut) (s : Nat) : (complD C).marksOf s = [] := by
  simp [complD, GAut.marksOf, Array.getD]

theorem eval_anyLabel (v : Nat → Bool) :
    ∀ es : List IEdge, (anyLabel es).eval v = true ↔ ∃ e, e ∈ es ∧ e.label.eval v = true
  | [] => by simp [anyLabel, Bdd.eval]
  | e :: es => by
      have ih := eval_anyLabel v es
      simp only [anyLabel, List.foldr_cons] at ih ⊢
      rw [Bdd.eval_or, Bool.or_eq_true, ih]
      simp

theorem closed_dst (C : GAut) (h : closed C = true) (q : Nat) (hq : q < C.numStates)
    (e : IEdge) (he : e ∈ C.out q) : e.dst < C.numStates := by
  unfold closed at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h.2 q hq e he

theorem closed_start (C : GAut) (h : closed C = true) : C.start < C.numStates := by
  unfold closed at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem mem_out_lt (C : GAut) (q : Nat) (e : IEdge) (he : e ∈ C.out q) : q < C.numStates := by
  unfold GAut.out Array.getD at he
  split at he
  · assumption
  · simp at he

/-- The states of a run of a closed automaton exist. -/
theorem run_lt (C : GAut) (w : IWord) (q : Nat → Nat) (e : Nat → IEdge) (hr : C.IsRun w q e)
    (i : Nat) : q i < C.numStates :=
  mem_out_lt C (q i) (e i) (hr.2 i).1

/-- Copy-0 edge that follows `e`. -/
theorem mem_outD0_follow (C : GAut) (q : Nat) (e : IEdge) (he : e ∈ C.out q) :
    (⟨enc C e.dst 0, e.label, []⟩ : IEdge) ∈ outD C (enc C q 0) := by
  have hw : 0 < width C := width_pos C
  unfold outD
  rw [enc_div C q 0 hw, enc_mod C q 0 hw]
  simp only [ite_true]
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, List.mem_cons_self ..⟩)

/-- Copy-0 edge that follows `e` into copy `i + 1`. -/
theorem mem_outD0_jump (C : GAut) (q : Nat) (e : IEdge) (he : e ∈ C.out q) (i : Nat)
    (hi : i < C.numSets) (hm : misses C i q e = true) :
    (⟨enc C e.dst (i + 1), e.label, [0]⟩ : IEdge) ∈ outD C (enc C q 0) := by
  have hw : 0 < width C := width_pos C
  unfold outD
  rw [enc_div C q 0 hw, enc_mod C q 0 hw]
  simp only [ite_true]
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, List.mem_cons_of_mem _ ?_⟩)
  exact List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 hi, hm⟩, rfl⟩

/-- Copy-0 edge into the sink. -/
theorem mem_outD0_sink (C : GAut) (q : Nat) :
    (⟨enc C 0 (C.numSets + 1), (anyLabel (C.out q)).not, [0]⟩ : IEdge) ∈ outD C (enc C q 0) := by
  have hw : 0 < width C := width_pos C
  unfold outD
  rw [enc_div C q 0 hw, enc_mod C q 0 hw]
  simp only [ite_true]
  exact List.mem_append_right _ (List.mem_singleton.2 rfl)

/-- Edge of copy `i + 1`. -/
theorem mem_outD_copy (C : GAut) (q : Nat) (e : IEdge) (he : e ∈ C.out q) (i : Nat)
    (hi : i < C.numSets) (hm : misses C i q e = true) :
    (⟨enc C e.dst (i + 1), e.label, [0]⟩ : IEdge) ∈ outD C (enc C q (i + 1)) := by
  have hw : i + 1 < width C := by unfold width; omega
  unfold outD
  rw [enc_div C q _ hw, enc_mod C q _ hw]
  have h1 : (i + 1 = 0) = False := by simp
  have h2 : i + 1 ≤ C.numSets := hi
  simp only [h1, ite_false, h2, ite_true, Nat.add_sub_cancel]
  exact List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, hm⟩, rfl⟩

/-- The sink loop. -/
theorem mem_outD_sink (C : GAut) :
    (⟨enc C 0 (C.numSets + 1), .tt, [0]⟩ : IEdge) ∈ outD C (enc C 0 (C.numSets + 1)) := by
  have hw : C.numSets + 1 < width C := by unfold width; omega
  unfold outD
  rw [enc_div C 0 _ hw, enc_mod C 0 _ hw]
  have h1 : (C.numSets + 1 = 0) = False := by simp
  have h2 : ¬ (C.numSets + 1 ≤ C.numSets) := by omega
  simp only [h1, ite_false, h2]
  exact List.mem_singleton.2 rfl

/-- A run of `complD C` with mark 0 from position `N` on is accepting. -/
theorem accepting_of (C : GAut) (s : Nat → Nat) (ed : Nat → IEdge) (N : Nat)
    (h : ∀ i, N ≤ i → (ed i).marks = [0]) : (complD C).AcceptingRun s ed := by
  intro j hj
  have hj0 : j = 0 := by simp [complD] at hj; omega
  subst hj0
  intro n
  refine ⟨max n N, Nat.le_max_left _ _, Or.inl ?_⟩
  rw [h _ (Nat.le_max_right _ _)]
  exact List.mem_singleton.2 rfl

/-- A non-accepting run of `C` gives an accepting run of `complD C`. -/
theorem complD_of_run (C : GAut) (w : IWord) (q : Nat → Nat)
    (e : Nat → IEdge) (hr : C.IsRun w q e) (hna : ¬ C.AcceptingRun q e) :
    (complD C).Accepts w := by
  have hq := run_lt C w q e hr
  -- a set missed from some position on
  have : ∃ j, j < C.numSets ∧ ∃ N, ∀ i, N ≤ i → misses C j (q i) (e i) = true := by
    apply Classical.byContradiction
    intro hno
    apply hna
    intro j hj n
    apply Classical.byContradiction
    intro hn
    apply hno
    refine ⟨j, hj, n, fun i hi => ?_⟩
    have hni : ¬ (j ∈ (e i).marks ∨ j ∈ C.marksOf (q i)) := fun hm => hn ⟨i, hi, hm⟩
    have h1 : j ∉ (e i).marks := fun hm => hni (Or.inl hm)
    have h2 : j ∉ C.marksOf (q i) := fun hm => hni (Or.inr hm)
    simp [misses, h1, h2]
  obtain ⟨j, hj, N, hN⟩ := this
  let s : Nat → Nat := fun i => if i ≤ N then enc C (q i) 0 else enc C (q i) (j + 1)
  let ed : Nat → IEdge := fun i =>
    if i < N then ⟨enc C (e i).dst 0, (e i).label, []⟩ else ⟨enc C (e i).dst (j + 1), (e i).label, [0]⟩
  have hw0 : 0 < width C := width_pos C
  have hwj : j + 1 < width C := by unfold width; omega
  refine ⟨s, ed, ⟨?_, fun i => ?_⟩, accepting_of C s ed N (fun i hi => ?_)⟩
  · simp only [s, Nat.zero_le, ite_true, complD, hr.1]
  · obtain ⟨hei, hdst, hlab⟩ := hr.2 i
    have hsl : s i < C.numStates * width C := by
      simp only [s]; split
      · exact enc_lt C _ _ (hq i) hw0
      · exact enc_lt C _ _ (hq i) hwj
    rw [out_complD C _ hsl]
    by_cases hiN : i < N
    · have h1 : i ≤ N := Nat.le_of_lt hiN
      have h2 : i + 1 ≤ N := hiN
      simp only [s, ed, h1, h2, hiN, ite_true]
      exact ⟨mem_outD0_follow C _ _ hei, by rw [hdst], hlab⟩
    · by_cases hie : i = N
      · subst hie
        have h2 : ¬ (i + 1 ≤ i) := by omega
        simp only [s, ed, Nat.le_refl, ite_true, h2, hiN, ite_false]
        exact ⟨mem_outD0_jump C _ _ hei j hj (hN i (Nat.le_refl _)), by rw [hdst], hlab⟩
      · have h1 : ¬ i ≤ N := by omega
        have h2 : ¬ (i + 1 ≤ N) := by omega
        simp only [s, ed, h1, h2, hiN, ite_false]
        exact ⟨mem_outD_copy C _ _ hei j hj (hN i (by omega)), by rw [hdst], hlab⟩
  · have : ¬ i < N := by omega
    simp only [ed, this, ite_false]

/-- The edge picked from `q` for letter `v`, if any. -/
noncomputable def pick (C : GAut) (q : Nat) (v : Nat → Bool) : Option IEdge :=
  if h : ∃ e, e ∈ C.out q ∧ e.label.eval v = true then some (Classical.choose h) else none

theorem pick_some (C : GAut) (q : Nat) (v : Nat → Bool) (e : IEdge) (h : pick C q v = some e) :
    e ∈ C.out q ∧ e.label.eval v = true := by
  unfold pick at h
  split at h
  · rename_i hx
    cases h
    exact Classical.choose_spec hx
  · cases h

theorem pick_none (C : GAut) (q : Nat) (v : Nat → Bool) (h : pick C q v = none) :
    ∀ e, e ∈ C.out q → e.label.eval v = false := by
  unfold pick at h
  split at h
  · cases h
  · rename_i hx
    intro e he
    cases hv : e.label.eval v
    · rfl
    · exact absurd ⟨e, he, hv⟩ hx

/-- A greedy path: the state reached after `i` letters (staying put once
stuck). -/
noncomputable def path (C : GAut) (w : IWord) : Nat → Nat
  | 0 => C.start
  | i + 1 => match pick C (path C w i) (w i) with
    | some e => e.dst
    | none => path C w i

theorem path_succ (C : GAut) (w : IWord) (i : Nat) (e : IEdge)
    (h : pick C (path C w i) (w i) = some e) : path C w (i + 1) = e.dst := by
  simp only [path]
  rw [h]

/-- A word without a run of `C` is accepted by `complD C`. -/
theorem complD_of_norun (C : GAut) (hc : closed C = true) (w : IWord)
    (hno : ¬ ∃ q e, C.IsRun w q e) : (complD C).Accepts w := by
  let f := path C w
  have hstuck : ∃ i, pick C (f i) (w i) = none := by
    apply Classical.byContradiction
    intro hall
    have hs : ∀ i, ∃ e, pick C (f i) (w i) = some e := by
      intro i
      cases hp : pick C (f i) (w i)
      · exact absurd ⟨i, hp⟩ hall
      · exact ⟨_, rfl⟩
    let g : Nat → IEdge := fun i => Classical.choose (hs i)
    have hg : ∀ i, pick C (f i) (w i) = some (g i) := fun i => Classical.choose_spec (hs i)
    apply hno
    refine ⟨f, g, rfl, fun i => ?_⟩
    have := pick_some C _ _ _ (hg i)
    refine ⟨this.1, ?_, this.2⟩
    show (g i).dst = path C w (i + 1)
    simp only [path]
    rw [show path C w i = f i from rfl, hg i]
  obtain ⟨i1, hi1⟩ := hstuck
  obtain ⟨i0, hi0, hmin⟩ := exists_least (fun i => pick C (f i) (w i) = none) i1 hi1
  have hs : ∀ i, i < i0 → ∃ e, pick C (f i) (w i) = some e := by
    intro i hi
    cases hp : pick C (f i) (w i)
    · exact absurd hp (hmin i hi)
    · exact ⟨_, rfl⟩
  have hfl : ∀ i, i ≤ i0 → f i < C.numStates := by
    intro i
    induction i with
    | zero => intro _; exact closed_start C hc
    | succ i ih =>
        intro hi
        obtain ⟨e, he⟩ := hs i (by omega)
        have hlt := ih (by omega)
        show path C w (i + 1) < C.numStates
        simp only [path]
        rw [show path C w i = f i from rfl, he]
        exact closed_dst C hc _ hlt e (pick_some C _ _ _ he).1
  let edge : Nat → IEdge := fun i =>
    if h : i < i0 then ⟨enc C (Classical.choose (hs i h)).dst 0, (Classical.choose (hs i h)).label, []⟩
    else if i = i0 then ⟨enc C 0 (C.numSets + 1), (anyLabel (C.out (f i0))).not, [0]⟩
    else ⟨enc C 0 (C.numSets + 1), .tt, [0]⟩
  let s : Nat → Nat := fun i => if i ≤ i0 then enc C (f i) 0 else enc C 0 (C.numSets + 1)
  have hw0 : 0 < width C := width_pos C
  have hwk : C.numSets + 1 < width C := by unfold width; omega
  have hn0 : 0 < C.numStates := Nat.lt_of_le_of_lt (Nat.zero_le _) (closed_start C hc)
  refine ⟨s, edge, ⟨?_, fun i => ?_⟩, accepting_of C s edge i0 (fun i hi => ?_)⟩
  · simp only [s, Nat.zero_le, ite_true, complD]
    rfl
  · have hsl : s i < C.numStates * width C := by
      simp only [s]; split
      · exact enc_lt C _ _ (hfl i (by assumption)) hw0
      · exact enc_lt C _ _ hn0 hwk
    rw [out_complD C _ hsl]
    by_cases hlt : i < i0
    · have hpe := Classical.choose_spec (hs i hlt)
      have h1 : i ≤ i0 := Nat.le_of_lt hlt
      have h2 : i + 1 ≤ i0 := hlt
      simp only [s, edge, h1, h2, hlt, ite_true, dite_true]
      refine ⟨mem_outD0_follow C _ _ (pick_some C _ _ _ hpe).1, ?_, (pick_some C _ _ _ hpe).2⟩
      show enc C (Classical.choose (hs i hlt)).dst 0 = enc C (path C w (i + 1)) 0
      rw [path_succ C w i _ hpe]
    · by_cases hie : i = i0
      · subst hie
        have h2 : ¬ (i + 1 ≤ i) := by omega
        simp only [s, edge, Nat.le_refl, ite_true, h2, hlt, ite_false, dite_false]
        refine ⟨mem_outD0_sink C _, trivial, ?_⟩
        rw [Bdd.eval_not, Bool.not_eq_true']
        cases hv : (anyLabel (C.out (f i))).eval (w i)
        · rfl
        · obtain ⟨e, he, hev⟩ := (eval_anyLabel (w i) _).1 hv
          rw [pick_none C _ _ hi0 e he] at hev
          cases hev
      · have h1 : ¬ i ≤ i0 := by omega
        have h2 : ¬ (i + 1 ≤ i0) := by omega
        simp only [s, edge, h1, h2, hlt, hie, ite_false, dite_false]
        exact ⟨mem_outD_sink C, trivial, rfl⟩
  · by_cases hlt : i < i0
    · omega
    · simp only [edge, hlt, dite_false]
      split <;> rfl

/-- `complD C` accepts every word that `C` rejects. -/
theorem complD_rejected (C : GAut) (hc : closed C = true) (w : IWord) (h : ¬ C.Accepts w) :
    (complD C).Accepts w := by
  by_cases hr : ∃ q e, C.IsRun w q e
  · obtain ⟨q, e, hr⟩ := hr
    exact complD_of_run C w q e hr (fun ha => h ⟨q, e, hr, ha⟩)
  · exact complD_of_norun C hc w hr

/-- Inclusion by emptiness: when the product of `A` with `complD C` is
empty, every word of `A` is a word of `C`. -/
theorem incl_of_empty (A C : GAut) (limit : Nat) (hc : closed C = true)
    (h : Empty.isEmpty A (complD C) limit = true) (w : IWord) (ha : A.Accepts w) :
    C.Accepts w :=
  Classical.byContradiction fun hn =>
    Empty.isEmpty_sound A (complD C) limit h w ha (complD_rejected C hc w hn)

end DetCompl
end Ltl2tgba
