/-
Module: Proof — `rewrite_sva_sequence` keeps the matches

`admitsEmpty` decides whether there is an empty match, `nonEmptyMatches`
has exactly the non-empty matches, and `rewrite` the same matches as the
given sequence.  In the result, no operand of a cycle delay has an empty
match (`Ready`), as `matchesRec` expects.
-/

import SvaToLtl.Spec.WellFormed
import SvaToLtl.Impl.Rewrite

namespace SvaToLtl

theorem iter_zero_length {T : Nat → Nat → Prop} (h : ∀ i, T i 0) :
    ∀ k i, Iter T k i 0
  | 0, _ => rfl
  | k + 1, i => ⟨0, 0, rfl, h i, iter_zero_length h k _⟩

theorem iter_mono {T T' : Nat → Nat → Prop} (h : ∀ i n, T i n → T' i n) :
    ∀ {k i n}, Iter T k i n → Iter T' k i n
  | 0, _, _, hi => hi
  | _ + 1, _, _, ⟨a, b, hn, ha, hb⟩ => ⟨a, b, hn, h _ _ ha, iter_mono h hb⟩

/-- Add empty repetitions. -/
theorem iter_pad {T : Nat → Nat → Prop} (h : ∀ i, T i 0) {k i n : Nat}
    (hi : Iter T k i n) : ∀ j, Iter T (j + k) i n
  | 0 => by rwa [Nat.zero_add]
  | j + 1 => by
    rw [show j + 1 + k = j + k + 1 by omega]
    exact ⟨0, n, by omega, h i, iter_pad h hi j⟩

/-- Drop the empty repetitions. -/
theorem iter_compress {T : Nat → Nat → Prop} : ∀ {k i n}, Iter T k i n →
    ∃ k', k' ≤ k ∧ ((∀ i, ¬ T i 0) → k' = k) ∧
      Iter (fun i n => T i n ∧ 1 ≤ n) k' i n
  | 0, _, _, h => ⟨0, Nat.le_refl _, fun _ => rfl, h⟩
  | k + 1, i, n, ⟨a, b, hn, ha, hb⟩ => by
    obtain ⟨k', h1, h2, h3⟩ := iter_compress hb
    by_cases h0 : a = 0
    · subst h0
      exact ⟨k', by omega, fun h => absurd ha (h i), by
        rwa [show n = b by omega, show i = i + 0 from rfl]⟩
    · exact ⟨k' + 1, by omega, fun h => by rw [h2 h],
        a, b, hn, ⟨ha, by omega⟩, h3⟩

theorem hasOne_iff {r : Range} : r.hasOne = true ↔ r.Mem 1 := by
  cases r with
  | single n => simp only [Range.hasOne, Range.Mem, beq_iff_eq]; omega
  | bounded lo hi => simp [Range.hasOne, Range.Mem]
  | unbounded lo => simp [Range.hasOne, Range.Mem]

theorem range_nonempty {r : Range} (h : r.WellFormed) : ∃ k, r.Mem k := by
  cases r with
  | single n => exact ⟨n, rfl⟩
  | bounded lo hi => exact ⟨lo, Nat.le_refl _, h⟩
  | unbounded lo => exact ⟨lo, Nat.le_refl _⟩

/-- `admits_empty` decides whether there is an empty match (F.4.3). -/
theorem admitsEmpty_iff {s : Seq S} (hs : s.WellFormed) (u : XWord S)
    (i : Nat) : Tight u s i 0 ↔ admitsEmpty s = true := by
  induction s generalizing i with
  | bool c => simp [Tight, admitsEmpty]
  | delay1 r b ih =>
    simp only [Tight, admitsEmpty, Bool.false_eq_true, iff_false]
    rintro ⟨d, nb, _, h0, hn, _⟩
    have := h0 (by omega)
    omega
  | delay a r b iha ihb =>
    simp only [Tight, admitsEmpty, Bool.and_eq_true, hasOne_iff]
    constructor
    · rintro ⟨d, na, nb, hd, h0, hn, ha, hb⟩
      have hd1 : d = 1 := by
        by_cases hd0 : d = 0
        · have := h0 hd0; omega
        · omega
      obtain rfl : na = 0 := by omega
      obtain rfl : nb = 0 := by omega
      subst hd1
      exact ⟨hd, (iha hs.2.1 _).1 ha, (ihb hs.2.2 _).1 hb⟩
    · rintro ⟨hd, ha, hb⟩
      exact ⟨1, 0, 0, hd, by omega, rfl, (iha hs.2.1 _).2 ha,
        (ihb hs.2.2 _).2 hb⟩
  | rep s r ih =>
    have ih := fun i => ih hs.2 i
    have key : Tight u (.rep s r) i 0 ↔ r.Mem 0 ∨ admitsEmpty s = true := by
      constructor
      · rintro ⟨k, hk, h⟩
        cases k with
        | zero => exact .inl hk
        | succ k =>
          obtain ⟨a, b, hn, ha, _⟩ := h
          obtain rfl : a = 0 := by omega
          exact .inr ((ih _).1 ha)
      · rintro (h | h)
        · exact ⟨0, h, rfl⟩
        · obtain ⟨k, hk⟩ := range_nonempty hs.1
          exact ⟨k, hk, iter_zero_length (fun i => (ih i).2 h) _ _⟩
    rw [key]
    have := hs.1
    cases r with
    | single n =>
      simp only [admitsEmpty, Range.Mem, Bool.or_eq_true, beq_iff_eq]
      exact or_congr ⟨fun h => h.symm, fun h => h.symm⟩ Iff.rfl
    | bounded lo hi => simp [admitsEmpty, Range.Mem]
    | unbounded lo => simp [admitsEmpty, Range.Mem]
  | or a b iha ihb =>
    simp only [Tight, admitsEmpty, Bool.or_eq_true, iha hs.1, ihb hs.2]
  | and a b iha ihb =>
    simp only [Tight, admitsEmpty, Bool.and_eq_true]
    constructor
    · rintro ⟨na, nb, hn, ha, hb⟩
      obtain rfl : na = 0 := by omega
      obtain rfl : nb = 0 := by omega
      exact ⟨(iha hs.1 _).1 ha, (ihb hs.2 _).1 hb⟩
    · rintro ⟨ha, hb⟩
      exact ⟨0, 0, rfl, (iha hs.1 _).2 ha, (ihb hs.2 _).2 hb⟩
  | throughout c s ih =>
    simp only [Tight, admitsEmpty, ih hs]
    exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => (by omega)⟩⟩

/-- `shift_delay` subtracts `k` from the delays that are at least `k`. -/
theorem shiftDelay_mem {k : Nat} {r : Range} (d : Nat) :
    (∃ r', shiftDelay k r = some r' ∧ r'.Mem d) ↔ r.Mem (d + k) := by
  cases r with
  | single n =>
    simp only [shiftDelay]
    split
    · simp only [Range.Mem]; constructor
      · rintro ⟨_, h, _⟩; simp at h
      · intro h; omega
    · simp only [Option.some.injEq, exists_eq_left', Range.Mem]; omega
  | bounded lo hi =>
    simp only [shiftDelay]
    split
    · simp only [Range.Mem]; constructor
      · rintro ⟨_, h, _⟩; simp at h
      · intro h; omega
    · simp only [Option.some.injEq, exists_eq_left', Range.Mem]
      split <;> omega
  | unbounded lo =>
    simp only [shiftDelay, Option.some.injEq, exists_eq_left', Range.Mem]
    split <;> omega

/-- The ranges of a rewritten repetition: only the number of non-empty
repetitions counts. -/
theorem rewriteReps_mem {e : Bool} {r : Range} (hr : r.WellFormed)
    (hz : r.isZero = false) (k : Nat) : (rewriteReps e r).Mem k ↔
      1 ≤ k ∧ if e then ∃ m, r.Mem m ∧ k ≤ m else r.Mem k := by
  cases r with
  | single n =>
    simp only [Range.isZero, beq_eq_false_iff_ne] at hz
    cases e with
    | false => simp only [rewriteReps, Bool.false_and, Bool.false_eq_true,
        ite_false, Range.Mem]; omega
    | true =>
      by_cases h1 : n = 1
      · subst h1; simp [rewriteReps, Range.Mem]; omega
      · simp [rewriteReps, Range.Mem, h1]
  | bounded lo hi =>
    simp only [Range.isZero, beq_eq_false_iff_ne] at hz
    simp only [Range.WellFormed] at hr
    cases e with
    | false =>
      by_cases h0 : lo = 0
      · subst h0; simp [rewriteReps, Range.Mem]
      · simp [rewriteReps, Range.Mem, h0]; omega
    | true =>
      simp only [rewriteReps, Bool.or_true, ite_true, Range.Mem]
      exact ⟨fun h => ⟨h.1, hi, ⟨hr, Nat.le_refl _⟩, h.2⟩,
        fun ⟨h, m, h1, h2⟩ => ⟨h, by omega⟩⟩
  | unbounded lo =>
    cases e with
    | false =>
      by_cases h0 : lo = 0
      · subst h0; simp [rewriteReps, Range.Mem]
      · simp [rewriteReps, Range.Mem, h0]; omega
    | true =>
      simp only [rewriteReps, Bool.or_true, ite_true, Range.Mem]
      exact ⟨fun h => ⟨h, max lo k, by omega, by omega⟩, fun h => h.1⟩

/-- `[*0]` and `[*0:0]` have no non-empty match. -/
theorem isZero_mem {r : Range} (h : r.isZero = true) {k : Nat}
    (hk : r.Mem k) : k = 0 := by
  cases r with
  | single n => simp [Range.isZero] at h; subst h; exact hk
  | bounded lo hi => simp [Range.isZero] at h; subst h; have := hk.2; omega
  | unbounded => simp [Range.isZero] at h

/-- The matches of an optional sequence; `none` has none. -/
def TightO (u : XWord S) (s : Option (Seq S)) (i n : Nat) : Prop :=
  ∃ t, s = some t ∧ Tight u t i n

theorem tight_foldl_or {u : XWord S} {i n : Nat} (ss : List (Seq S))
    (s : Seq S) : Tight u (ss.foldl .or s) i n ↔
      Tight u s i n ∨ ∃ t, t ∈ ss ∧ Tight u t i n := by
  induction ss generalizing s with
  | nil => simp
  | cons x ss ih => simp [ih, Tight, or_assoc]

/-- `sequence_union` is the union. -/
theorem tight_sequenceUnion {u : XWord S} {i n : Nat} (ss : List (Seq S)) :
    TightO u (sequenceUnion ss) i n ↔ ∃ t, t ∈ ss ∧ Tight u t i n := by
  cases ss with
  | nil => simp [TightO, sequenceUnion]
  | cons s ss => simp [TightO, sequenceUnion, tight_foldl_or]

theorem mem_alternative {c : Bool} {s : Option (Seq S)} {t : Seq S} :
    t ∈ alternative c s ↔ c = true ∧ s = some t := by
  cases c <;> simp [alternative]

theorem tight_union_append {u : XWord S} {i n : Nat} (xs ys : List (Seq S)) :
    (∃ t, t ∈ xs ++ ys ∧ Tight u t i n) ↔
      (∃ t, t ∈ xs ∧ Tight u t i n) ∨ ∃ t, t ∈ ys ∧ Tight u t i n := by
  simp only [List.mem_append, or_and_right, exists_or]

theorem tight_alternative {u : XWord S} {i n : Nat} {c : Bool}
    {s : Option (Seq S)} : (∃ t, t ∈ alternative c s ∧ Tight u t i n) ↔
      c = true ∧ TightO u s i n := by
  simp only [mem_alternative, TightO, and_assoc, exists_and_left]

theorem tightO_map {u : XWord S} {i n : Nat} {α : Type} {x : Option α}
    {f : α → Seq S} : TightO u (x.map f) i n ↔
      ∃ a, x = some a ∧ Tight u (f a) i n := by
  cases x <;> simp [TightO]

theorem tightO_bind {u : XWord S} {i n : Nat} {α : Type} {x : Option α}
    {f : α → Option (Seq S)} : TightO u (x.bind f) i n ↔
      ∃ a, x = some a ∧ TightO u (f a) i n := by
  cases x <;> simp [TightO]

/-- **`non_empty_matches` returns the non-empty matches.** -/
theorem tight_nonEmptyMatches {s : Seq S} (hs : s.WellFormed) (u : XWord S)
    (i n : Nat) :
    TightO u (nonEmptyMatches s) i n ↔ Tight u s i n ∧ 1 ≤ n := by
  induction s generalizing i n with
  | bool c =>
    simp only [nonEmptyMatches, TightO, Option.some.injEq, exists_eq_left',
      Tight]
    exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩
  | delay1 r b ih =>
    have ih := fun i n => ih hs.2 i n
    have eb := admitsEmpty_iff hs.2 u
    simp only [nonEmptyMatches, tight_sequenceUnion, tight_union_append,
      tight_alternative, tightO_map, true_and]
    constructor
    · rintro (⟨hb, r', hr', d, nb, hd, _, hn, h1, _⟩ |
        ⟨b', hb', d, nb, hd, _, hn, h⟩)
      · have hd := (shiftDelay_mem d).1 ⟨r', hr', hd⟩
        exact ⟨⟨d + 1, 0, hd, by omega, by omega, (eb _).2 hb⟩, by omega⟩
      · have := (ih _ _).1 ⟨b', hb', h⟩
        exact ⟨⟨d, nb, hd, fun _ => this.2, hn, this.1⟩, by omega⟩
    · rintro ⟨⟨d, nb, hd, h0, hn, h⟩, h1⟩
      by_cases hnb : nb = 0
      · subst hnb
        obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        obtain ⟨r', hr', hd'⟩ := (shiftDelay_mem d).2 hd
        exact .inl ⟨(eb _).1 h, r', hr', d, 1, hd', by omega, by omega, rfl,
          trivial⟩
      · obtain ⟨b', hb', h⟩ := (ih _ _).2 ⟨h, by omega⟩
        exact .inr ⟨b', hb', d, nb, hd, by omega, hn, h⟩
  | delay a r b iha ihb =>
    have iha := fun i n => iha hs.2.1 i n
    have ihb := fun i n => ihb hs.2.2 i n
    have ea := admitsEmpty_iff hs.2.1 u
    have eb := admitsEmpty_iff hs.2.2 u
    simp only [nonEmptyMatches, tight_sequenceUnion, tight_union_append,
      tight_alternative, tightO_map, tightO_bind, true_and, Bool.and_eq_true]
    constructor
    · rintro (((⟨hb, a', ha', r', hr', d, na, nb, hd, _, hn, h, h1, _⟩ |
        ⟨ha, b', hb', r', hr', d, nb, hd, _, hn, h⟩) |
        ⟨⟨ha, hb⟩, r', hr', d, nb, hd, _, hn, h1, _⟩) |
        ⟨a', ha', b', hb', d, na, nb, hd, _, hn, h, h'⟩)
      · have hd := (shiftDelay_mem d).1 ⟨r', hr', hd⟩
        have := (iha _ _).1 ⟨a', ha', h⟩
        exact ⟨⟨d + 1, na, 0, hd, by omega, by omega, this.1, (eb _).2 hb⟩,
          by omega⟩
      · have hd := (shiftDelay_mem d).1 ⟨r', hr', hd⟩
        have := (ihb _ _).1 ⟨b', hb', h⟩
        exact ⟨⟨d + 1, 0, nb, hd, by omega, by omega, (ea _).2 ha, this.1⟩,
          by omega⟩
      · have hd := (shiftDelay_mem d).1 ⟨r', hr', hd⟩
        exact ⟨⟨d + 2, 0, 0, hd, by omega, by omega, (ea _).2 ha,
          (eb _).2 hb⟩, by omega⟩
      · have h1 := (iha _ _).1 ⟨a', ha', h⟩
        have h2 := (ihb _ _).1 ⟨b', hb', h'⟩
        exact ⟨⟨d, na, nb, hd, fun _ => ⟨h1.2, h2.2⟩, hn, h1.1, h2.1⟩,
          by omega⟩
    · rintro ⟨⟨d, na, nb, hd, h0, hn, ha, hb⟩, h1⟩
      by_cases hna : na = 0
      · subst hna
        by_cases hnb : nb = 0
        · subst hnb
          obtain ⟨d, rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
          obtain ⟨r', hr', hd'⟩ := (shiftDelay_mem d).2 hd
          exact .inl (.inr ⟨⟨(ea _).1 ha, (eb _).1 hb⟩, r', hr', d, 1, hd',
            by omega, by omega, rfl, trivial⟩)
        · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          obtain ⟨r', hr', hd'⟩ := (shiftDelay_mem d).2 hd
          rw [show i + 0 + (d + 1) - 1 = i + d by omega] at hb
          obtain ⟨b', hb', h⟩ := (ihb _ _).2 ⟨hb, by omega⟩
          exact .inl (.inl (.inr ⟨(ea _).1 ha, b', hb', r', hr', d, nb, hd',
            by omega, by omega, h⟩))
      · obtain ⟨a', ha', h⟩ := (iha _ _).2 ⟨ha, by omega⟩
        by_cases hnb : nb = 0
        · subst hnb
          obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          obtain ⟨r', hr', hd'⟩ := (shiftDelay_mem d).2 hd
          exact .inl (.inl (.inl ⟨(eb _).1 hb, a', ha', r', hr', d, na, 1, hd',
            by omega, by omega, h, rfl, trivial⟩))
        · obtain ⟨b', hb', h'⟩ := (ihb _ _).2 ⟨hb, by omega⟩
          exact .inr ⟨a', ha', b', hb', d, na, nb, hd, by omega, hn, h, h'⟩
  | rep s r ih =>
    have ih := fun i n => ih hs.2 i n
    have es := admitsEmpty_iff hs.2 u
    simp only [nonEmptyMatches]
    split
    · next hz =>
      refine ⟨fun ⟨_, h, _⟩ => by simp at h, ?_⟩
      rintro ⟨⟨k, hk, h⟩, hn⟩
      obtain rfl := isZero_mem hz hk
      have : n = 0 := h
      omega
    · next hz =>
      have hmem := rewriteReps_mem (e := admitsEmpty s) hs.1 (by simpa using hz)
      rw [tightO_map]
      constructor
      · rintro ⟨t, ht, k, hk, h⟩
        have hk := (hmem k).1 hk
        have h' : Iter (fun i n => Tight u s i n ∧ 1 ≤ n) k i n :=
          iter_mono (fun i n h => (ih i n).1 ⟨t, ht, h⟩) h
        have hn : 1 ≤ n := by
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          obtain ⟨a, b, rfl, ha, _⟩ := h'
          omega
        have h' := iter_mono (T' := Tight u s) (fun _ _ h => h.1) h'
        refine ⟨?_, hn⟩
        have hk2 := hk.2
        split at hk2
        · next he =>
          obtain ⟨m, hm, hkm⟩ := hk2
          have := iter_pad (fun i => (es i).2 he) h' (m - k)
          rw [show m - k + k = m by omega] at this
          exact ⟨m, hm, this⟩
        · exact ⟨k, hk2, h'⟩
      · rintro ⟨⟨k, hk, h⟩, hn⟩
        obtain ⟨k', h1, h2, h3⟩ := iter_compress h
        have hk' : 1 ≤ k' := by
          cases k' with
          | zero => have : n = 0 := h3; omega
          | succ => omega
        obtain ⟨t, ht⟩ : ∃ t, nonEmptyMatches s = some t := by
          obtain ⟨k', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
          obtain ⟨a, b, _, ha, _⟩ := h3
          obtain ⟨t, ht, _⟩ := (ih _ _).2 ha
          exact ⟨t, ht⟩
        refine ⟨t, ht, k', (hmem k').2 ⟨hk', ?_⟩,
          iter_mono (fun i n h => ?_) h3⟩
        · split
          · exact ⟨k, hk, h1⟩
          · next he =>
            rw [h2 fun i h => he ((es i).1 h)]; exact hk
        · obtain ⟨t', ht', h⟩ := (ih i n).2 h
          rw [ht] at ht'; cases ht'; exact h
  | or a b iha ihb =>
    simp only [nonEmptyMatches, tight_sequenceUnion, tight_union_append,
      tight_alternative, true_and, iha hs.1, ihb hs.2, Tight, or_and_right]
  | and a b iha ihb =>
    have iha := fun i n => iha hs.1 i n
    have ihb := fun i n => ihb hs.2 i n
    have ea := admitsEmpty_iff hs.1 u i
    have eb := admitsEmpty_iff hs.2 u i
    simp only [nonEmptyMatches, tight_sequenceUnion, tight_union_append,
      tight_alternative, tightO_map, tightO_bind, true_and, iha, ihb]
    constructor
    · rintro ((⟨ha, hb⟩ | ⟨hb, ha⟩) | ⟨a', ha', b', hb', na, nb, hn, h, h'⟩)
      · exact ⟨⟨0, n, by omega, ea.2 ha, hb.1⟩, hb.2⟩
      · exact ⟨⟨n, 0, by omega, ha.1, eb.2 hb⟩, ha.2⟩
      · have h1 := (iha _ _).1 ⟨a', ha', h⟩
        have h2 := (ihb _ _).1 ⟨b', hb', h'⟩
        exact ⟨⟨na, nb, hn, h1.1, h2.1⟩, by omega⟩
    · rintro ⟨⟨na, nb, hn, ha, hb⟩, h1⟩
      by_cases hna : na = 0
      · subst hna
        obtain rfl : n = nb := by omega
        exact .inl (.inl ⟨ea.1 ha, hb, h1⟩)
      · by_cases hnb : nb = 0
        · subst hnb
          obtain rfl : n = na := by omega
          exact .inl (.inr ⟨eb.1 hb, ha, h1⟩)
        · obtain ⟨a', ha', h⟩ := (iha _ _).2 ⟨ha, by omega⟩
          obtain ⟨b', hb', h'⟩ := (ihb _ _).2 ⟨hb, by omega⟩
          exact .inr ⟨a', ha', b', hb', na, nb, hn, h, h'⟩
  | throughout c s ih =>
    simp only [nonEmptyMatches, tightO_map, Tight]
    constructor
    · rintro ⟨t, ht, h, hc⟩
      have := (ih hs _ _).1 ⟨t, ht, h⟩
      exact ⟨⟨this.1, hc⟩, this.2⟩
    · rintro ⟨⟨h, hc⟩, hn⟩
      obtain ⟨t, ht, h⟩ := (ih hs _ _).2 ⟨h, hn⟩
      exact ⟨t, ht, h, hc⟩

/-- No match of `s` is empty. -/
def NoEmptyMatch (s : Seq S) : Prop := ∀ u i, ¬ Tight u s i 0

/-- The operands of the cycle delays have no empty matches. -/
def Ready : Seq S → Prop
  | .bool _ => True
  | .delay1 _ b => NoEmptyMatch b ∧ Ready b
  | .delay a _ b => NoEmptyMatch a ∧ NoEmptyMatch b ∧ Ready a ∧ Ready b
  | .rep s _ => Ready s
  | .or a b | .and a b => Ready a ∧ Ready b
  | .throughout _ s => Ready s

theorem ready_foldl_or (ss : List (Seq S)) (s : Seq S) (hs : Ready s)
    (h : ∀ t, t ∈ ss → Ready t) : Ready (ss.foldl .or s) := by
  induction ss generalizing s with
  | nil => exact hs
  | cons x ss ih =>
    exact ih _ ⟨hs, h x (by simp)⟩ fun t ht => h t (List.mem_cons_of_mem _ ht)

theorem ready_sequenceUnion {ss : List (Seq S)} (h : ∀ t, t ∈ ss → Ready t)
    {t : Seq S} (ht : sequenceUnion ss = some t) : Ready t := by
  cases ss with
  | nil => simp [sequenceUnion] at ht
  | cons s ss =>
    simp only [sequenceUnion, Option.some.injEq] at ht
    subst ht
    exact ready_foldl_or _ _ (h s (by simp)) fun t ht =>
      h t (List.mem_cons_of_mem _ ht)

theorem nonEmptyMatches_noEmpty {s t : Seq S} (hs : s.WellFormed)
    (ht : nonEmptyMatches s = some t) : NoEmptyMatch t := fun u i h => by
  have := (tight_nonEmptyMatches hs u i 0).1 ⟨t, ht, h⟩
  omega

theorem noEmptyMatch_bool (c : Cond S) : NoEmptyMatch (.bool c) :=
  fun _ _ h => by have := h.1; omega

theorem nonEmptyMatches_ready {s : Seq S} (hs : s.WellFormed) :
    ∀ t, nonEmptyMatches s = some t → Ready t := by
  induction s with
  | bool c => intro t ht; cases ht; trivial
  | delay1 r b ih =>
    refine fun t => ready_sequenceUnion fun t ht => ?_
    simp only [List.mem_append, mem_alternative, Option.map_eq_some_iff,
      true_and] at ht
    rcases ht with ⟨_, r', _, rfl⟩ | ⟨b', hb', rfl⟩
    · exact ⟨noEmptyMatch_bool _, trivial⟩
    · exact ⟨nonEmptyMatches_noEmpty hs.2 hb', ih hs.2 _ hb'⟩
  | delay a r b iha ihb =>
    refine fun t => ready_sequenceUnion fun t ht => ?_
    simp only [List.mem_append, mem_alternative, Option.map_eq_some_iff,
      Option.bind_eq_some_iff, true_and] at ht
    rcases ht with ((⟨_, a', ha', r', _, rfl⟩ | ⟨_, b', hb', r', _, rfl⟩) |
      ⟨_, r', _, rfl⟩) | ⟨a', ha', b', hb', rfl⟩
    · exact ⟨nonEmptyMatches_noEmpty hs.2.1 ha', noEmptyMatch_bool _,
        iha hs.2.1 _ ha', trivial⟩
    · exact ⟨nonEmptyMatches_noEmpty hs.2.2 hb', ihb hs.2.2 _ hb'⟩
    · exact ⟨noEmptyMatch_bool _, trivial⟩
    · exact ⟨nonEmptyMatches_noEmpty hs.2.1 ha',
        nonEmptyMatches_noEmpty hs.2.2 hb', iha hs.2.1 _ ha', ihb hs.2.2 _ hb'⟩
  | rep s r ih =>
    intro t ht
    simp only [nonEmptyMatches] at ht
    split at ht
    · simp at ht
    · obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 ht
      have := ih hs.2 _ hs'
      exact this
  | or a b iha ihb =>
    refine fun t => ready_sequenceUnion fun t ht => ?_
    simp only [List.mem_append, mem_alternative, true_and] at ht
    exact ht.elim (iha hs.1 t) (ihb hs.2 t)
  | and a b iha ihb =>
    refine fun t => ready_sequenceUnion fun t ht => ?_
    simp only [List.mem_append, mem_alternative, Option.map_eq_some_iff,
      Option.bind_eq_some_iff, true_and] at ht
    rcases ht with (⟨_, h⟩ | ⟨_, h⟩) | ⟨a', ha', b', hb', rfl⟩
    · exact ihb hs.2 _ h
    · exact iha hs.1 _ h
    · exact ⟨iha hs.1 _ ha', ihb hs.2 _ hb'⟩
  | throughout c s ih =>
    intro t ht
    obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 ht
    have := ih hs _ hs'
    exact this

theorem rewrite_ready {s : Seq S} (hs : s.WellFormed) : Ready (rewrite s) := by
  unfold rewrite
  cases h : sequenceUnion (alternative (admitsEmpty s) (some emptySequence) ++
    alternative true (nonEmptyMatches s)) with
  | none => trivial
  | some t =>
    refine ready_sequenceUnion (fun t ht => ?_) h
    simp only [List.mem_append, mem_alternative, Option.some.injEq,
      true_and] at ht
    rcases ht with ⟨_, rfl⟩ | ht
    · trivial
    · exact nonEmptyMatches_ready hs t ht

theorem tight_rewrite_union {s : Seq S} (hs : s.WellFormed) (u : XWord S)
    (i n : Nat) : TightO u (sequenceUnion
      (alternative (admitsEmpty s) (some emptySequence) ++
        alternative true (nonEmptyMatches s))) i n ↔ Tight u s i n := by
  simp only [tight_sequenceUnion, tight_union_append, tight_alternative,
    true_and, tight_nonEmptyMatches hs]
  constructor
  · rintro (⟨he, t, ht, h⟩ | h)
    · cases ht
      obtain ⟨k, hk, h⟩ := h
      obtain rfl : k = 0 := hk
      obtain rfl : n = 0 := h
      exact (admitsEmpty_iff hs _ _).2 he
    · exact h.1
  · intro h
    by_cases hn : n = 0
    · subst hn
      exact .inl ⟨(admitsEmpty_iff hs _ _).1 h, _, rfl, 0, rfl, rfl⟩
    · exact .inr ⟨h, by omega⟩

/-- `rewrite` keeps the matches, or there are none and the result is
`false`. -/
theorem rewrite_cases {s : Seq S} (hs : s.WellFormed) :
    (∀ u i n, Tight u (rewrite s) i n ↔ Tight u s i n) ∨
      (rewrite s = .bool .ff ∧ ∀ u i n, ¬ Tight u s i n) := by
  have hu := tight_rewrite_union hs
  unfold rewrite
  generalize sequenceUnion _ = x at hu
  cases x with
  | none =>
    exact .inr ⟨rfl, fun u i n h => by simpa [TightO] using (hu u i n).2 h⟩
  | some t => exact .inl fun u i n => by rw [← hu u i n]; simp [TightO]

/-- **`rewrite_sva_sequence` keeps the matches**, including the empty one.
This is for words without `⊤`: a sequence that has no match at all is
replaced by `false`, which `⊤` satisfies. -/
theorem tight_rewrite {s : Seq S} (hs : s.WellFormed) (w : Word S)
    (i n : Nat) : Tight (lift w) (rewrite s) i n ↔ Tight (lift w) s i n := by
  rcases rewrite_cases hs with h | ⟨h1, h2⟩
  · exact h _ _ _
  · rw [h1]
    exact ⟨fun h => (h.2 _ rfl).elim, fun h => (h2 _ _ _ h).elim⟩

end SvaToLtl
