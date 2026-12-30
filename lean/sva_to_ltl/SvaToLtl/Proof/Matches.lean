/-
Module: Proof — `sequenceMatches` gives the matches

A list of matches denotes a set of pairs of a position and a length
(`Denotes`).  If the computation succeeds, then the result denotes exactly
the matches of the sequence.
-/

import SvaToLtl.Impl.Matches
import SvaToLtl.Proof.Rewrite

namespace SvaToLtl

/-- The letters of `u` from position `i` satisfy the conditions of `m`. -/
def Holds (u : XWord S) : Match S → Nat → Prop
  | [], _ => True
  | c :: m, i => c.Sat (u i) ∧ Holds u m (i + 1)

theorem holds_append {u : XWord S} {a b : Match S} {i : Nat} :
    Holds u (a ++ b) i ↔ Holds u a i ∧ Holds u b (i + a.length) := by
  induction a generalizing i with
  | nil => simp [Holds]
  | cons c a ih =>
    simp only [List.cons_append, Holds, ih, List.length_cons, and_assoc]
    rw [show i + 1 + a.length = i + (a.length + 1) by omega]

theorem holds_true {u : XWord S} {n i : Nat} : Holds u (trueMatch n) i := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih => exact ⟨trivial, ih⟩

theorem isTrue_sat {c : Cond S} (h : c.isTrue = true) (x : Option S) :
    c.Sat x := by
  cases c with
  | tt => trivial
  | _ => simp [Cond.isTrue] at h

theorem overlappingConcat_length {a b : Match S} (ha : a ≠ []) (hb : b ≠ []) :
    (overlappingConcat a b).length + 1 = a.length + b.length := by
  induction a with
  | nil => exact absurd rfl ha
  | cons x a ih =>
    cases b with
    | nil => exact absurd rfl hb
    | cons y b =>
      cases a with
      | nil => simp [overlappingConcat]; omega
      | cons x' a =>
        have := ih (by simp)
        simp only [overlappingConcat, List.length_cons] at *; omega

theorem holds_overlappingConcat {u : XWord S} {a b : Match S} {i : Nat}
    (ha : a ≠ []) (hb : b ≠ []) :
    Holds u (overlappingConcat a b) i ↔
      Holds u a i ∧ Holds u b (i + a.length - 1) := by
  induction a generalizing i with
  | nil => exact absurd rfl ha
  | cons x a ih =>
    cases b with
    | nil => exact absurd rfl hb
    | cons y b =>
      cases a with
      | nil =>
        simp only [overlappingConcat, Holds, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.add_sub_cancel, and_true]
        split
        · next h => simp [isTrue_sat h]
        · simp [Cond.Sat, and_assoc]
      | cons x' a =>
        have ih := ih (i := i + 1) (by simp)
        simp only [overlappingConcat, Holds, List.length_cons, and_assoc] at *
        rw [ih, show i + 1 + (a.length + 1) - 1 = i + (a.length + 1 + 1) - 1
          by omega]

theorem zipAnd_length (a b : Match S) :
    (zipAnd a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [zipAnd]
  | cons x a ih =>
    cases b with
    | nil => simp [zipAnd]
    | cons y b => simp only [zipAnd, List.length_cons, ih]; omega

theorem holds_zipAnd {u : XWord S} {a b : Match S} {i : Nat} :
    Holds u (zipAnd a b) i ↔ Holds u a i ∧ Holds u b i := by
  induction a generalizing b i with
  | nil => simp [zipAnd, Holds]
  | cons x a ih =>
    cases b with
    | nil => simp [zipAnd, Holds]
    | cons y b =>
      simp only [zipAnd, Holds, Cond.Sat, ih]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, h3⟩, h2, h4⟩
      · rintro ⟨⟨h1, h3⟩, h2, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩

theorem holds_throughout {u : XWord S} {c : Cond S} {m : Match S} {i : Nat} :
    Holds u (m.map (Cond.and c)) i ↔
      Holds u m i ∧ ∀ j, j < m.length → c.Sat (u (i + j)) := by
  induction m generalizing i with
  | nil => simp [Holds]
  | cons x m ih =>
    simp only [List.map_cons, Holds, Cond.Sat, ih, List.length_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨h2, h3⟩, fun j hj => ?_⟩
      cases j with
      | zero => exact h1
      | succ j =>
        have := h4 j (by omega)
        rwa [show i + 1 + j = i + (j + 1) by omega] at this
    · rintro ⟨⟨h2, h3⟩, h4⟩
      refine ⟨⟨h4 0 (by omega), h2⟩, h3, fun j hj => ?_⟩
      have := h4 (j + 1) (by omega)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this

/-- `ms` describes the matches in `T`. -/
def Denotes (u : XWord S) (ms : List (Match S)) (T : Nat → Nat → Prop) : Prop :=
  ∀ i n, T i n ↔ ∃ m, m ∈ ms ∧ m.length = n ∧ Holds u m i

theorem denotes_append {u : XWord S} {xs ys : List (Match S)}
    {T T' : Nat → Nat → Prop} (h : Denotes u xs T) (h' : Denotes u ys T') :
    Denotes u (xs ++ ys) (fun i n => T i n ∨ T' i n) := by
  intro i n
  simp only [h i n, h' i n, List.mem_append, or_and_right, exists_or]

/-- `Iter` with the last repetition split off, as the code computes it. -/
theorem iter_snoc {T : Nat → Nat → Prop} {k i n : Nat} : Iter T (k + 1) i n ↔
    ∃ a b, n = a + b ∧ Iter T k i a ∧ T (i + a) b := by
  induction k generalizing i n with
  | zero =>
    constructor
    · rintro ⟨a, b, rfl, h, rfl⟩
      exact ⟨0, a, by omega, rfl, h⟩
    · rintro ⟨a, b, rfl, rfl, h⟩
      exact ⟨b, 0, by omega, h, rfl⟩
  | succ k ih =>
    constructor
    · rintro ⟨a, b, rfl, h, h'⟩
      obtain ⟨c, d, rfl, h1, h2⟩ := ih.1 h'
      exact ⟨a + c, d, by omega, ⟨a, c, rfl, h, h1⟩, by rwa [← Nat.add_assoc]⟩
    · rintro ⟨_, d, rfl, ⟨a, c, rfl, h, h1⟩, h2⟩
      exact ⟨a, c + d, by omega, h, ih.2 ⟨c, d, rfl, h1, by
        rwa [Nat.add_assoc]⟩⟩

/-- After `k` steps, `power` has the matches of `k` repetitions. -/
theorem denotes_power {u : XWord S} {limit : Nat} {ms : List (Match S)}
    {T : Nat → Nat → Prop} (h : Denotes u ms T) {k : Nat}
    {p : List (Match S)} (hp : power limit ms k = some p) :
    Denotes u p (Iter T k) := by
  induction k generalizing p with
  | zero =>
    cases hp
    intro i n
    simp only [Iter, List.mem_singleton]
    exact ⟨fun h => ⟨[], rfl, h.symm, trivial⟩,
      fun ⟨_, h1, h2, _⟩ => by subst h1; exact h2.symm⟩
  | succ k ih =>
    simp only [power] at hp
    split at hp
    · simp at hp
    · next q hq =>
      split at hp
      · simp at hp
      · cases hp
        have ih := ih hq
        intro i n
        simp only [iter_snoc, ih i _, h _ _, List.mem_flatMap, List.mem_map]
        constructor
        · rintro ⟨_, _, rfl, ⟨a, ha, rfl, h1⟩, b, hb, rfl, h2⟩
          exact ⟨_, ⟨a, ha, b, hb, rfl⟩, by simp, holds_append.2 ⟨h1, h2⟩⟩
        · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl, h3⟩
          have h3 := holds_append.1 h3
          exact ⟨_, _, by simp, ⟨a, ha, rfl, h3.1⟩, b, hb, rfl, h3.2⟩

theorem denotes_repeatMatches {u : XWord S} {limit : Nat}
    {ms : List (Match S)} {T : Nat → Nat → Prop} (h : Denotes u ms T)
    {lo hi : Nat} {r : List (Match S)}
    (hr : repeatMatches limit ms lo hi = some r) :
    Denotes u r (fun i n => ∃ k, (lo ≤ k ∧ k ≤ hi) ∧ Iter T k i n) := by
  induction hi generalizing r with
  | zero =>
    cases hr
    intro i n
    split
    · next h0 =>
      subst h0
      rw [← denotes_power (limit := limit) h (k := 0) rfl i n]
      constructor
      · rintro ⟨k, hk, h⟩
        obtain rfl : k = 0 := by omega
        exact h
      · intro h; exact ⟨0, by omega, h⟩
    · constructor
      · rintro ⟨k, hk, _⟩; omega
      · rintro ⟨_, h, _⟩; simp at h
  | succ hi ih =>
    simp only [repeatMatches] at hr
    split at hr
    · next r' p hr' hp =>
      cases hr
      intro i n
      have ih := ih hr'
      split
      · next hlo =>
        rw [← denotes_append ih (denotes_power h hp) i n]
        constructor
        · rintro ⟨k, hk, h⟩
          by_cases hk' : k = hi + 1
          · subst hk'; exact .inr h
          · exact .inl ⟨k, by omega, h⟩
        · rintro (⟨k, hk, h⟩ | h)
          · exact ⟨k, by omega, h⟩
          · exact ⟨hi + 1, by omega, h⟩
      · rw [← ih i n]
        constructor <;> (rintro ⟨k, hk, h⟩; exact ⟨k, by omega, h⟩)
    · simp at hr

theorem mem_interval {lo hi k : Nat} :
    k ∈ interval lo hi ↔ lo ≤ k ∧ k ≤ hi := by
  simp only [interval, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨k - lo, by omega, by omega⟩

/-- The loop over a delay range visits its elements. -/
theorem values_mem {r : Range} {ds : List Nat} (h : r.values = some ds)
    (d : Nat) : d ∈ ds ↔ r.Mem d := by
  cases r with
  | single n => cases h; simp [Range.Mem]
  | bounded lo hi => cases h; exact mem_interval
  | unbounded => simp [Range.values] at h

theorem mem_cross {as bs : List (Match S)} {ds : List Nat} {m : Match S} :
    m ∈ cross as ds bs ↔ ∃ a, a ∈ as ∧ ∃ d, d ∈ ds ∧ ∃ b, b ∈ bs ∧
      a ≠ [] ∧ b ≠ [] ∧ m = overlappingConcat a (trueMatch d ++ b) := by
  simp only [cross, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, d, hd, b, hb, hm⟩
    split at hm
    · simp at hm
    · next h =>
      simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at h
      exact ⟨a, ha, d, hd, b, hb, h.1, h.2, by simpa using hm⟩
  · rintro ⟨a, ha, d, hd, b, hb, h1, h2, rfl⟩
    refine ⟨a, ha, d, hd, b, hb, ?_⟩
    simp [h1, h2]

/-- The length and the meaning of a match of `a ##d b`. -/
theorem holds_cross {u : XWord S} {a b : Match S} {d i : Nat} (ha : a ≠ [])
    (hb : b ≠ []) :
    (overlappingConcat a (trueMatch d ++ b)).length + 1 =
      a.length + d + b.length ∧
    (Holds u (overlappingConcat a (trueMatch d ++ b)) i ↔
      Holds u a i ∧ Holds u b (i + a.length + d - 1)) := by
  have hne : trueMatch d ++ b ≠ [] := by simp [hb]
  have hpos : 1 ≤ a.length := List.length_pos_iff.2 ha
  refine ⟨?_, ?_⟩
  · rw [overlappingConcat_length ha hne]; simp [trueMatch]; omega
  · rw [holds_overlappingConcat ha hne, holds_append]
    simp only [holds_true, true_and]
    rw [show i + a.length - 1 + (trueMatch (S := S) d).length =
      i + a.length + d - 1 by simp [trueMatch]; omega]

/-- A sequence without empty matches has no empty vectors. -/
theorem ne_nil_of_noEmpty {s : Seq S} {ms : List (Match S)} {u : XWord S}
    (h : NoEmptyMatch s) (hd : Denotes u ms (Tight u s)) {m : Match S}
    (hm : m ∈ ms) : m ≠ [] := by
  rintro rfl
  exact h u 0 ((hd 0 0).2 ⟨[], hm, rfl, trivial⟩)

/-- If `sva_sequence_matches_rec` succeeds, then the result is exact. -/
theorem denotes_matchesRec {limit : Nat} {s : Seq S} (hs : Ready s)
    {ms : List (Match S)} (h : matchesRec limit s = some ms) (u : XWord S) :
    Denotes u ms (Tight u s) := by
  induction s generalizing ms with
  | bool c =>
    cases h
    intro i n
    simp only [Tight, List.mem_singleton]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨_, rfl, rfl, h, trivial⟩
    · rintro ⟨_, rfl, rfl, h, _⟩; exact ⟨rfl, h⟩
  | delay1 r b ih =>
    simp only [matchesRec] at h
    split at h
    · next ds bs hds hbs =>
      cases h
      have cb := ih hs.2 hbs
      have hdm := values_mem hds
      intro i n
      simp only [Tight, cb _ _, mem_cross]
      constructor
      · rintro ⟨d, _, hd, _, rfl, b, hb, rfl, h⟩
        have hbne := ne_nil_of_noEmpty hs.1 cb hb
        have hc := holds_cross (u := u) (a := trueMatch 1) (d := d) (i := i)
          (by simp [trueMatch]) hbne
        simp only [trueMatch, List.length_replicate] at hc
        refine ⟨_, ⟨_, List.mem_singleton.2 rfl, d, (hdm d).2 hd, b, hb,
          by simp [trueMatch], hbne, rfl⟩, by simp only [trueMatch]; omega,
          hc.2.2 ⟨holds_true (n := 1), ?_⟩⟩
        rwa [show i + 1 + d - 1 = i + d by omega]
      · rintro ⟨_, ⟨_, ha, d, hd, b, hb, hane, hbne, rfl⟩, rfl, h⟩
        obtain rfl := List.mem_singleton.1 ha
        have hc := holds_cross (u := u) (a := trueMatch 1) (d := d) (i := i)
          hane hbne
        have h := (hc.2.1 h).2
        have hl := hc.1
        have := List.length_pos_iff.2 hbne
        simp only [trueMatch, List.length_replicate] at h hl
        rw [show i + 1 + d - 1 = i + d by omega] at h
        exact ⟨d, b.length, (hdm d).1 hd, fun _ => this,
          by simp only [trueMatch]; omega, b, hb, rfl, h⟩
    · simp at h
  | delay a r b iha ihb =>
    simp only [matchesRec] at h
    split at h
    · next as ds bs has hds hbs =>
      cases h
      have ca := iha hs.2.2.1 has
      have cb := ihb hs.2.2.2 hbs
      have hdm := values_mem hds
      intro i n
      simp only [Tight, ca _ _, cb _ _, mem_cross]
      constructor
      · rintro ⟨d, _, _, hd, _, hn, ⟨a, ha, rfl, h1⟩, b, hb, rfl, h2⟩
        have hane := ne_nil_of_noEmpty hs.1 ca ha
        have hbne := ne_nil_of_noEmpty hs.2.1 cb hb
        have hc := holds_cross (u := u) (d := d) (i := i) hane hbne
        exact ⟨_, ⟨a, ha, d, (hdm d).2 hd, b, hb, hane, hbne, rfl⟩, by omega,
          hc.2.2 ⟨h1, h2⟩⟩
      · rintro ⟨_, ⟨a, ha, d, hd, b, hb, hane, hbne, rfl⟩, rfl, h⟩
        have hc := holds_cross (u := u) (d := d) (i := i) hane hbne
        have h := hc.2.1 h
        exact ⟨d, a.length, b.length, (hdm d).1 hd,
          fun _ => ⟨List.length_pos_iff.2 hane, List.length_pos_iff.2 hbne⟩,
          hc.1, ⟨a, ha, rfl, h.1⟩, b, hb, rfl, h.2⟩
    · simp at h
  | rep s r ih =>
    simp only [matchesRec] at h
    split at h
    · next ms' k hms =>
      intro i n
      rw [← denotes_repeatMatches (ih hs hms) h i n]
      simp only [Tight, Range.Mem]
      exact exists_congr fun k => and_congr (by omega) Iff.rfl
    · next ms' lo hi hms => exact denotes_repeatMatches (ih hs hms) h
    · simp at h
  | or a b iha ihb =>
    simp only [matchesRec] at h
    split at h
    · next as bs has hbs =>
      split at h
      · simp at h
      · cases h
        exact denotes_append (iha hs.1 has) (ihb hs.2 hbs)
    · simp at h
  | and a b iha ihb =>
    simp only [matchesRec] at h
    split at h
    · next as bs has hbs =>
      cases h
      have ca := iha hs.1 has
      have cb := ihb hs.2 hbs
      intro i n
      simp only [Tight, ca _ _, cb _ _, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨_, _, rfl, ⟨x, hx, rfl, h1⟩, y, hy, rfl, h2⟩
        exact ⟨_, ⟨x, hx, y, hy, rfl⟩, zipAnd_length x y,
          holds_zipAnd.2 ⟨h1, h2⟩⟩
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl, h⟩
        have h := holds_zipAnd.1 h
        exact ⟨_, _, zipAnd_length x y, ⟨x, hx, rfl, h.1⟩, y, hy, rfl, h.2⟩
    · simp at h
  | throughout c s ih =>
    simp only [matchesRec] at h
    split at h
    · next ms' hms =>
      cases h
      have cs := ih hs hms
      intro i n
      simp only [Tight, cs _ _, List.mem_map]
      constructor
      · rintro ⟨⟨m, hm, rfl, h⟩, hc⟩
        exact ⟨_, ⟨m, hm, rfl⟩, by simp, holds_throughout.2 ⟨h, hc⟩⟩
      · rintro ⟨_, ⟨m, hm, rfl⟩, rfl, h⟩
        have h := holds_throughout.1 h
        exact ⟨⟨m, hm, by simp, h.1⟩, by simpa using h.2⟩
    · simp at h

/-- **`LTL_sequence_matches` is exact**: if it succeeds, then its result
describes the matches of the sequence, including the empty one. -/
theorem sequenceMatches_exact {limit : Nat} {s : Seq S} (hs : s.WellFormed)
    {ms : List (Match S)} (h : sequenceMatches limit s = some ms)
    (w : Word S) : Denotes (lift w) ms (Tight (lift w) s) := fun i n =>
  (tight_rewrite hs w i n).symm.trans
    (denotes_matchesRec (rewrite_ready hs) h (lift w) i n)

end SvaToLtl
