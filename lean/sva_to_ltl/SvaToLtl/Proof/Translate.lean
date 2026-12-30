/-
Module: Proof — `SVA_to_LTL` gives an equivalent formula

The headline theorem: if a property is translated, then the result is
equivalent to the property on every infinite word, at every position.
-/

import SvaToLtl.Impl.Translate
import SvaToLtl.Proof.Matches

namespace SvaToLtl

theorem sat_nX {w : Word S} {n : Nat} {p : Ltl S} {i : Nat} :
    (nX n p).Sat w i ↔ p.Sat w (i + n) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [nX, ih, Ltl.Sat]
    rw [show i + n + 1 = i + (n + 1) by omega]

theorem sat_conjunction {w : Word S} {ps : List (Ltl S)} {i : Nat} :
    (conjunction ps).Sat w i ↔ ∀ p, p ∈ ps → p.Sat w i := by
  induction ps with
  | nil => simp [conjunction, Ltl.Sat, Cond.Sat]
  | cons p ps ih =>
    cases ps with
    | nil => simp [conjunction]
    | cons q ps => simp only [conjunction, Ltl.Sat, ih, List.forall_mem_cons]

theorem sat_disjunction {w : Word S} {ps : List (Ltl S)} {i : Nat} :
    (disjunction ps).Sat w i ↔ ∃ p, p ∈ ps ∧ p.Sat w i := by
  induction ps with
  | nil => simp [disjunction, Ltl.Sat]
  | cons p ps ih =>
    cases ps with
    | nil => simp [disjunction]
    | cons q ps =>
      simp only [disjunction, Ltl.Sat, ih, List.mem_cons (a := _) (b := p),
        or_and_right, exists_or, exists_eq_left]

theorem sat_matchConjuncts {w : Word S} {m : Match S} {k i : Nat} :
    (∀ p, p ∈ matchConjuncts k m → p.Sat w i) ↔ Holds (lift w) m (i + k) := by
  induction m generalizing k with
  | nil => simp [matchConjuncts, Holds]
  | cons c m ih =>
    simp only [matchConjuncts, Holds]
    split
    · next h =>
      rw [ih]
      exact ⟨fun hm => ⟨isTrue_sat h _, hm⟩, fun hm => hm.2⟩
    · simp only [List.forall_mem_cons, ih, sat_nX]
      exact Iff.rfl

/-- `ltl(match)` says that the match is there. -/
theorem sat_matchLtl {w : Word S} {m : Match S} {i : Nat} :
    (matchLtl m).Sat w i ↔ Holds (lift w) m i := by
  rw [matchLtl, sat_conjunction]; exact sat_matchConjuncts

theorem sat_rangedConjunction {w : Word S} {lo hi : Nat} {p : Ltl S} {i : Nat}
    (h : lo ≤ hi) : (rangedConjunction lo hi p).Sat w i ↔
      ∀ k, lo ≤ k → k ≤ hi → p.Sat w (i + k) := by
  simp only [rangedConjunction, sat_nX, sat_conjunction, List.forall_mem_map,
    List.mem_range]
  constructor
  · intro hj k h1 h2
    have := hj (k - lo) (by omega)
    rwa [show i + lo + (k - lo) = i + k by omega] at this
  · intro hk j hj
    have := hk (lo + j) (by omega) (by omega)
    rwa [← Nat.add_assoc] at this

/-- An expression without temporal operators may be returned as it is. -/
theorem asLtl_equivalent {p : Sva S} (h : hasTemporal p = false) :
    Equivalent (asLtl p) p := by
  intro w i
  induction p with
  | state c => rfl
  | not p ih | sNot p ih => exact not_congr (ih h)
  | and p q ihp ihq =>
    simp only [hasTemporal, Bool.or_eq_false_iff] at h
    exact and_congr (ihp h.1) (ihq h.2)
  | or p q ihp ihq =>
    simp only [hasTemporal, Bool.or_eq_false_iff] at h
    exact or_congr (ihp h.1) (ihq h.2)
  | implies p q ihp ihq | sImplies p q ihp ihq =>
    simp only [hasTemporal, Bool.or_eq_false_iff] at h
    exact imp_congr (ihp h.1) (ihq h.2)
  | iff p q ihp ihq | sIff p q ihp ihq =>
    simp only [hasTemporal, Bool.or_eq_false_iff] at h
    exact iff_congr (ihp h.1) (ihq h.2)
  | _ => simp [hasTemporal] at h

/-- Only the letters of the match matter. -/
theorem holds_trunc {w : Word S} {k : Nat} {m : Match S} {i : Nat}
    (h : i + m.length ≤ k) : Holds (trunc w k) m i ↔ Holds (lift w) m i := by
  induction m generalizing i with
  | nil => rfl
  | cons c m ih =>
    simp only [List.length_cons] at h
    simp only [Holds]
    rw [ih (by omega), show trunc w k i = lift w i by
      simp [trunc, lift, show i < k by omega]]

theorem exists_length_bound (ms : List (Match S)) :
    ∃ N, ∀ m, m ∈ ms → m.length ≤ N := by
  induction ms with
  | nil => exact ⟨0, by simp⟩
  | cons m ms ih =>
    obtain ⟨N, h⟩ := ih
    refine ⟨m.length + N, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := h x hx; omega

theorem strongSat_iff {s : Seq S} {ms : List (Match S)} {u : XWord S}
    (h : Denotes u ms (Tight u s)) {i : Nat} :
    StrongSat u s i ↔ ∃ m, m ∈ ms ∧ m ≠ [] ∧ Holds u m i := by
  constructor
  · rintro ⟨n, hn, ht⟩
    obtain ⟨m, hm, rfl, hh⟩ := (h i n).1 ht
    exact ⟨m, hm, List.length_pos_iff.1 hn, hh⟩
  · rintro ⟨m, hm, hne, hh⟩
    exact ⟨m.length, List.length_pos_iff.2 hne, (h i _).2 ⟨m, hm, rfl, hh⟩⟩

/-- `⊤` satisfies every condition. -/
theorem holds_trunc_of_lift {w : Word S} {k : Nat} {m : Match S} {i : Nat}
    (h : Holds (lift w) m i) : Holds (trunc w k) m i := by
  induction m generalizing i with
  | nil => trivial
  | cons c m ih =>
    refine ⟨?_, ih h.2⟩
    by_cases hk : i < k
    · simpa [trunc, hk, lift] using h.1
    · simp only [trunc, hk, ite_false]
      clear h ih
      induction c with
      | tt => trivial
      | pred p => intro s hs; cases hs
      | and c d ihc ihd => exact ⟨ihc, ihd⟩

/-- Weak and strong sequences are the same on infinite words, if the matches
are bounded in length.  The code relies on this: it has one case for `weak`
and `strong`. -/
theorem weak_iff_strong {limit : Nat} {s : Seq S} (hs : s.WellFormed)
    {ms : List (Match S)} (h : sequenceMatches limit s = some ms) (w : Word S)
    (i : Nat) : (Sva.weak s).Sat w i ↔ (Sva.strong s).Sat w i := by
  simp only [Sva.Sat]
  rcases rewrite_cases hs with hr | ⟨_, hno⟩
  · have hd (u : XWord S) : Denotes u ms (Tight u s) := fun i n =>
      (hr u i n).symm.trans (denotes_matchesRec (rewrite_ready hs) h u i n)
    obtain ⟨N, hN⟩ := exists_length_bound ms
    simp only [strongSat_iff (hd _)]
    constructor
    · intro h
      obtain ⟨m, hm, hne, hh⟩ := h (i + N)
      exact ⟨m, hm, hne, (holds_trunc (by have := hN m hm; omega)).1 hh⟩
    · rintro ⟨m, hm, hne, hh⟩ k
      exact ⟨m, hm, hne, holds_trunc_of_lift hh⟩
  · exact ⟨fun h => let ⟨_, _, ht⟩ := h 0; (hno _ _ _ ht).elim,
      fun ⟨_, _, ht⟩ => (hno _ _ _ ht).elim⟩

theorem mem_considered {o : Bool} {ms : List (Match S)} {m : Match S} :
    m ∈ considered o ms ↔ m ∈ ms ∧ Counts o m.length := by
  cases o <;> cases m <;> simp [considered, Counts]

/-- The property is delayed to the position that `After` says. -/
theorem after_iff {o : Bool} {m : Match S} {i : Nat} {P : Nat → Prop}
    (h : Counts o m.length) :
    After o i m.length P ↔ P (i + matchDelay o m) := by
  cases o with
  | true =>
    have := h rfl
    simp only [After, matchDelay, ite_true]
    rw [show i + m.length - 1 = i + (m.length + 0 - 1) by omega]
  | false => simp [After, matchDelay]

/-- **`SVA_to_LTL` is correct**: if it does not throw, then the LTL formula
is equivalent to the SVA property. -/
theorem svaToLtl_sound {limit : Nat} {p : Sva S} {φ : Ltl S}
    (h : p.WellFormed) (hφ : svaToLtl limit p = some φ) : Equivalent φ p := by
  induction p generalizing φ with
  | state c => cases hφ; exact fun _ _ => Iff.rfl
  | not p ih =>
    simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨φ', h1, rfl⟩ := hφ
    have h2 := ih h h1
    exact fun w i => not_congr (h2 w i)
  | and p q ihp ihq =>
    simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨φ', h1, ψ, h3, rfl⟩ := hφ
    have h2 := ihp h.1 h1
    have h4 := ihq h.2 h3
    exact fun w i => and_congr (h2 w i) (h4 w i)
  | or p q ihp ihq =>
    simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨φ', h1, ψ, h3, rfl⟩ := hφ
    have h2 := ihp h.1 h1
    have h4 := ihq h.2 h3
    exact fun w i => or_congr (h2 w i) (h4 w i)
  | implies p q ihp ihq =>
    simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨φ', h1, ψ, h3, rfl⟩ := hφ
    have h2 := ihp h.1 h1
    have h4 := ihq h.2 h3
    exact fun w i => imp_congr (h2 w i) (h4 w i)
  | iff p q ihp ihq =>
    simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨φ', h1, ψ, h3, rfl⟩ := hφ
    have h2 := ihp h.1 h1
    have h4 := ihq h.2 h3
    exact fun w i => iff_congr (h2 w i) (h4 w i)
  | sNot p =>
    simp only [svaToLtl] at hφ
    split at hφ
    · next hp =>
      cases hφ
      exact fun w i => not_congr (asLtl_equivalent (by simpa using hp) w i)
    · simp at hφ
  | sImplies p q ihp ihq =>
    simp only [svaToLtl] at hφ
    split at hφ
    · next hp =>
      cases hφ
      exact asLtl_equivalent (by simpa using hp)
    · simp only [bind, pure, Option.bind_eq_some_iff,
        Option.some.injEq] at hφ
      obtain ⟨φ', h1, ψ, h3, rfl⟩ := hφ
      have h2 := ihp h.1 h1
      have h4 := ihq h.2 h3
      exact fun w i => imp_congr (h2 w i) (h4 w i)
  | sIff p q ihp ihq =>
    simp only [svaToLtl] at hφ
    split at hφ
    · next hp =>
      cases hφ
      exact asLtl_equivalent (by simpa using hp)
    · simp only [bind, pure, Option.bind_eq_some_iff,
        Option.some.injEq] at hφ
      obtain ⟨φ', h1, ψ, h3, rfl⟩ := hφ
      have h2 := ihp h.1 h1
      have h4 := ihq h.2 h3
      exact fun w i => (iff_congr (h4 w i) (h2 w i)).trans iff_comm
  | sAnd p q ihp ihq =>
    simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨φ', h1, ψ, h3, rfl⟩ := hφ
    have h2 := ihp h.1 h1
    have h4 := ihq h.2 h3
    exact fun w i => (and_congr (h4 w i) (h2 w i)).trans and_comm
  | sOr p q ihp ihq =>
    simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨φ', h1, ψ, h3, rfl⟩ := hφ
    have h2 := ihp h.1 h1
    have h4 := ihq h.2 h3
    exact fun w i => (or_congr (h4 w i) (h2 w i)).trans or_comm
  | always p ih =>
    simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨φ', h1, rfl⟩ := hφ
    have h2 := ih h h1
    exact fun w i => forall_congr' fun j => imp_congr Iff.rfl (h2 w j)
  | rangedAlways lo hi p ih =>
    cases hi with
    | some hi =>
      simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff] at hφ
      obtain ⟨φ', h1, hφ⟩ := hφ
      split at hφ
      · next hle =>
        cases hφ
        have h2 := ih h h1
        intro w i
        rw [sat_rangedConjunction hle]
        simp [Sva.Sat, h2 w _]
      · simp at hφ
    | none =>
      simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff,
        Option.some.injEq] at hφ
      obtain ⟨φ', h1, rfl⟩ := hφ
      have h2 := ih h h1
      intro w i
      simp only [sat_nX, Ltl.Sat, Sva.Sat, h2 w _]
      constructor
      · intro hj k hk _; exact hj _ (by omega)
      · intro hk j hj
        have := hk (j - i) (by omega) (by simp)
        rwa [show i + (j - i) = j by omega] at this
  | sAlways lo hi p ih =>
    simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff] at hφ
    obtain ⟨φ', h1, hφ⟩ := hφ
    split at hφ
    · next hle =>
      cases hφ
      have h2 := ih h h1
      intro w i
      rw [sat_rangedConjunction hle]
      simp [Sva.Sat, h2 w _]
    · simp at hφ
  | sEventually p ih =>
    simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨φ', h1, rfl⟩ := hφ
    have h2 := ih h h1
    exact fun w i => exists_congr fun j => and_congr Iff.rfl (h2 w j)
  | nexttime p ih | sNexttime p ih =>
    simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨φ', h1, rfl⟩ := hφ
    have h2 := ih h h1
    exact fun w i => h2 w (i + 1)
  | sUntil p q ihp ihq =>
    simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨φ', h1, ψ, h3, rfl⟩ := hφ
    have h2 := ihp h.1 h1
    have h4 := ihq h.2 h3
    exact fun w i => by simp only [Ltl.Sat, Sva.Sat, h2 w _, h4 w _]
  | sUntilWith p q ihp ihq =>
    simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨φ', h1, ψ, h3, rfl⟩ := hφ
    have h2 := ihp h.1 h1
    have h4 := ihq h.2 h3
    exact fun w i => by simp only [Ltl.Sat, Sva.Sat, h2 w _, h4 w _]
  | implication o s p ih =>
    simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨ms, hms, φ', h1, rfl⟩ := hφ
    have h2 := ih h.2 h1
    intro w i
    have hd := sequenceMatches_exact h.1 hms w i
    simp only [sat_conjunction, List.forall_mem_map, Ltl.Sat, sat_matchLtl,
      sat_nX, h2 w _, Sva.Sat, mem_considered]
    constructor
    · intro hm n hn ht
      obtain ⟨m, hmem, rfl, hh⟩ := (hd n).1 ht
      exact (after_iff hn).2 (hm m ⟨hmem, hn⟩ hh)
    · intro hn m ⟨hmem, hc⟩ hh
      exact (after_iff hc).1 (hn _ hc ((hd _).2 ⟨m, hmem, rfl, hh⟩))
  | followedBy o s p ih =>
    simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨ms, hms, φ', h1, rfl⟩ := hφ
    have h2 := ih h.2 h1
    intro w i
    have hd := sequenceMatches_exact h.1 hms w i
    simp only [sat_disjunction, List.mem_map, Sva.Sat, mem_considered]
    constructor
    · rintro ⟨_, ⟨m, ⟨hmem, hc⟩, rfl⟩, hm⟩
      simp only [Ltl.Sat, sat_matchLtl, sat_nX, h2 w _] at hm
      exact ⟨_, hc, (hd _).2 ⟨m, hmem, rfl, hm.1⟩, (after_iff hc).2 hm.2⟩
    · rintro ⟨n, hn, ht, ha⟩
      obtain ⟨m, hmem, rfl, hh⟩ := (hd n).1 ht
      refine ⟨_, ⟨m, ⟨hmem, hn⟩, rfl⟩, ?_⟩
      simp only [Ltl.Sat, sat_matchLtl, sat_nX, h2 w _]
      exact ⟨hh, (after_iff hn).1 ha⟩
  | strong s | weak s =>
    simp only [svaToLtl, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨ms, hms, rfl⟩ := hφ
    intro w i
    try rw [weak_iff_strong h hms]
    simp only [Sva.Sat, strongSat_iff (sequenceMatches_exact h hms w),
      sat_disjunction, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨_, ⟨m, ⟨hm, hne⟩, rfl⟩, h⟩
      exact ⟨m, hm, by simpa using hne, sat_matchLtl.1 h⟩
    · rintro ⟨m, hm, hne, h⟩
      exact ⟨_, ⟨m, ⟨hm, by simpa using hne⟩, rfl⟩, sat_matchLtl.2 h⟩

end SvaToLtl
