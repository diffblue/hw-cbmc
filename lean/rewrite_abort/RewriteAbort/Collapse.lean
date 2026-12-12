/-
Module: What the rewritten window says

Author: generated for diffblue/hw-cbmc, src/temporal-logic/rewrite_abort.cpp

`abort_ranged` unfolds `always [lo:hi]` and `s_eventually [lo:hi]` into `X`,
putting the abort condition in front of every cycle of the window.  The point
of that unfolding is `ranged_char` below: an obligation at offset `k` of the
window is discharged exactly when the condition held at **some** cycle of
`[i, i+k]`, not only at `i+k`.  `always [0:n] (b ∨ ψ)`, which is what pushing
the condition into the operand would give, asks for `b` at `i+k` itself and is
therefore strictly stronger; `Sanity.lean` exhibits a path that separates them.

`ranged_char` is the only induction over a window in this development.  Both
the unaborted case, `A_collapse` below, and the aborted case in
`Correctness.lean` are read off it.
-/

import RewriteAbort.Lemmas

namespace RewriteAbort

variable {S : Type}

/-- `Excused b π i m` : the abort condition held at some cycle of `[i, m]`, so
an attempt that started at `i` has been aborted by the time `m` is reached.
This is exactly the condition under which `m` lies outside the truncated path,
see `trunc_eq_none_iff`. -/
def Excused (b : S → Prop) (π : Path S) (i m : Nat) : Prop :=
  ∃ l, i ≤ l ∧ l ≤ m ∧ b (π l)

/-- An excuse earned from a later start is an excuse. -/
theorem Excused.of_succ {b : S → Prop} {π : Path S} {i m : Nat}
    (h : Excused b π (i + 1) m) : Excused b π i m := by
  obtain ⟨l, hil, hlm, hb⟩ := h
  exact ⟨l, Nat.le_trans (Nat.le_succ i) hil, hlm, hb⟩

/-- If the condition does not hold at the start, an excuse is earned later. -/
theorem Excused.to_succ {b : S → Prop} {π : Path S} {i m : Nat}
    (hi : ¬ b (π i)) (h : Excused b π i m) : Excused b π (i + 1) m := by
  obtain ⟨l, hil, hlm, hb⟩ := h
  refine ⟨l, ?_, hlm, hb⟩
  rcases Nat.eq_or_lt_of_le hil with rfl | hlt
  · exact absurd hb hi
  · exact hlt

/-- The condition holding now excuses every obligation of this attempt. -/
theorem Excused.of_now {b : S → Prop} {π : Path S} {i m : Nat}
    (him : i ≤ m) (hb : b (π i)) : Excused b π i m :=
  ⟨i, Nat.le_refl i, him, hb⟩

/-- An excuse spanning a single cycle is the condition at that cycle. -/
theorem Excused.self_iff {b : S → Prop} {π : Path S} {i : Nat} :
    Excused b π i i ↔ b (π i) := by
  constructor
  · intro ⟨l, hil, hli, hb⟩
    exact (Nat.le_antisymm hli hil : l = i) ▸ hb
  · exact fun hb => Excused.of_now (Nat.le_refl i) hb

/-- The statement of `ranged_char`, as a predicate on the window, so that the
two helper cases below can be stated without repeating it. -/
def RangedChar (b : S → Prop) (π : Path S) (op : Formula S) (lo : Nat)
    (extra : Option Nat) (i : Nat) : Prop :=
  (sat π (ranged b lo extra op true) i ↔
      ∀ k, inRange lo extra k → (sat π op (i + k) ∨ Excused b π i (i + k))) ∧
  (sat π (ranged b lo extra op false) i ↔
      ∃ k, inRange lo extra k ∧ (sat π op (i + k) ∨ Excused b π i (i + k)))

/-- Shifting the start of the window by one: the `from > 0` arm of
`abort_ranged`. -/
theorem rangedChar_shift {b : S → Prop} {π : Path S} {op : Formula S}
    (lo : Nat) (extra : Option Nat) (i : Nat)
    (ih : RangedChar b π op lo extra (i + 1)) :
    RangedChar b π op (lo + 1) extra i := by
  obtain ⟨ih1, ih2⟩ := ih
  refine ⟨?_, ?_⟩ <;> rw [ranged_succ]
  · constructor
    · intro hg k hk
      rcases hg with hb | hx
      · exact Or.inr (Excused.of_now (Nat.le_add_right i k) hb)
      · obtain ⟨k', rfl⟩ := inRange_shift_pos hk
        have hres := ih1.mp hx k' ((inRange_shift lo extra k').mp hk)
        have heq : i + 1 + k' = i + (k' + 1) := by omega
        rw [heq] at hres
        exact hres.imp id Excused.of_succ
    · intro hall
      by_cases hb : b (π i)
      · exact Or.inl hb
      · refine Or.inr (ih1.mpr (fun k' hk' => ?_))
        have hres := hall (k' + 1) ((inRange_shift lo extra k').mpr hk')
        have heq : i + (k' + 1) = i + 1 + k' := by omega
        rw [heq] at hres
        exact hres.imp id (Excused.to_succ hb)
  · constructor
    · intro hg
      rcases hg with hb | hx
      · exact ⟨lo + 1, inRange_lo (lo + 1) extra,
          Or.inr (Excused.of_now (Nat.le_add_right i (lo + 1)) hb)⟩
      · obtain ⟨k', hk', hsat⟩ := ih2.mp hx
        refine ⟨k' + 1, (inRange_shift lo extra k').mpr hk', ?_⟩
        have heq : i + 1 + k' = i + (k' + 1) := by omega
        rw [heq] at hsat
        exact hsat.imp id Excused.of_succ
    · intro hex
      obtain ⟨k, hk, hsat⟩ := hex
      by_cases hb : b (π i)
      · exact Or.inl hb
      · obtain ⟨k', rfl⟩ := inRange_shift_pos hk
        refine Or.inr (ih2.mpr ⟨k', (inRange_shift lo extra k').mp hk, ?_⟩)
        have heq : i + (k' + 1) = i + 1 + k' := by omega
        rw [heq] at hsat
        exact hsat.imp id (Excused.to_succ hb)

/-- Extending a bounded window by one cycle: the last arm of
`abort_ranged`. -/
theorem rangedChar_succ {b : S → Prop} {π : Path S} {op : Formula S}
    (hop : ∀ m, b (π m) → sat π op m) (e : Nat) (i : Nat)
    (ih : RangedChar b π op 0 (some e) (i + 1)) :
    RangedChar b π op 0 (some (e + 1)) i := by
  obtain ⟨ih1, ih2⟩ := ih
  have hself : ∀ k, (sat π op (i + k) ∨ Excused b π i (i + k)) → k = 0 →
      sat π op i := by
    intro k hk hk0
    subst hk0
    simp only [Nat.add_zero] at hk
    rcases hk with h | h
    · exact h
    · exact hop i (Excused.self_iff.mp h)
  refine ⟨?_, ?_⟩
  · rw [ranged_succ_true]
    constructor
    · intro hand k hk
      obtain ⟨hopi, hg⟩ := hand
      cases k with
      | zero => exact Or.inl (by simpa using hopi)
      | succ k' =>
          rcases hg with hb | hx
          · exact Or.inr (Excused.of_now (Nat.le_add_right i (k' + 1)) hb)
          · have hk' : inRange 0 (some e) k' := by
              rw [inRange_zero_some] at hk ⊢; omega
            have hres := ih1.mp hx k' hk'
            have heq : i + 1 + k' = i + (k' + 1) := by omega
            rw [heq] at hres
            exact hres.imp id Excused.of_succ
    · intro hall
      refine ⟨hself 0 (hall 0 ((inRange_zero_some (e + 1) 0).mpr
        (Nat.zero_le _))) rfl, ?_⟩
      by_cases hb : b (π i)
      · exact Or.inl hb
      · refine Or.inr (ih1.mpr (fun k' hk' => ?_))
        have hk : inRange 0 (some (e + 1)) (k' + 1) := by
          rw [inRange_zero_some] at hk' ⊢; omega
        have hres := hall (k' + 1) hk
        have heq : i + (k' + 1) = i + 1 + k' := by omega
        rw [heq] at hres
        exact hres.imp id (Excused.to_succ hb)
  · rw [ranged_succ_false]
    constructor
    · intro hor
      rcases hor with hopi | hg
      · exact ⟨0, (inRange_zero_some (e + 1) 0).mpr (Nat.zero_le _),
          Or.inl (by simpa using hopi)⟩
      · rcases hg with hb | hx
        · exact ⟨0, (inRange_zero_some (e + 1) 0).mpr (Nat.zero_le _),
            Or.inr (by simpa using Excused.self_iff.mpr hb)⟩
        · obtain ⟨k', hk', hsat⟩ := ih2.mp hx
          refine ⟨k' + 1, ?_, ?_⟩
          · rw [inRange_zero_some] at hk' ⊢; omega
          · have heq : i + 1 + k' = i + (k' + 1) := by omega
            rw [heq] at hsat
            exact hsat.imp id Excused.of_succ
    · intro hex
      obtain ⟨k, hk, hsat⟩ := hex
      cases k with
      | zero => exact Or.inl (hself 0 hsat rfl)
      | succ k' =>
          by_cases hb : b (π i)
          · exact Or.inr (Or.inl hb)
          · refine Or.inr (Or.inr (ih2.mpr ⟨k', ?_, ?_⟩))
            · rw [inRange_zero_some] at hk ⊢; omega
            · have heq : i + (k' + 1) = i + 1 + k' := by omega
              rw [heq] at hsat
              exact hsat.imp id (Excused.to_succ hb)

/-- An unbounded window: the `to = none` arm of `abort_ranged`. -/
theorem rangedChar_none {b : S → Prop} {π : Path S} {op : Formula S}
    (hop : ∀ m, b (π m) → sat π op m) (i : Nat) :
    RangedChar b π op 0 none i := by
  refine ⟨?_, ?_⟩
  · rw [ranged_none_true]
    constructor
    · intro hW k _
      rcases hW with ⟨m, him, hbm, hbefore⟩ | hall
      · by_cases hk : i + k < m
        · exact Or.inl (hbefore (i + k) (Nat.le_add_right i k) hk)
        · exact Or.inr ⟨m, him, Nat.not_lt.mp hk, hbm⟩
      · exact Or.inl (hall (i + k) (Nat.le_add_right i k))
    · intro hall
      by_cases hex : ∃ m, i ≤ m ∧ b (π m)
      · obtain ⟨m, hm⟩ := hex
        obtain ⟨c, ⟨hic, hbc⟩, hleast⟩ :=
          exists_least (fun m => i ≤ m ∧ b (π m)) m hm
        refine Or.inl ⟨c, hic, hbc, fun l hil hlc => ?_⟩
        have hres := hall (l - i) (inRange_zero_none _)
        rw [Nat.add_sub_cancel' hil] at hres
        rcases hres with hsat | ⟨d, hid, hdl, hbd⟩
        · exact hsat
        · exact absurd ⟨hid, hbd⟩ (hleast d (Nat.lt_of_le_of_lt hdl hlc))
      · refine Or.inr (fun l hil => ?_)
        have hres := hall (l - i) (inRange_zero_none _)
        rw [Nat.add_sub_cancel' hil] at hres
        rcases hres with hsat | ⟨d, hid, _, hbd⟩
        · exact hsat
        · exact absurd ⟨hid, hbd⟩ (fun hc => hex ⟨d, hc⟩)
  · rw [ranged_none_false]
    constructor
    · intro hF
      obtain ⟨m, him, hm⟩ := hF
      refine ⟨m - i, inRange_zero_none _, ?_⟩
      rw [Nat.add_sub_cancel' him]
      exact Or.inl hm
    · intro hex
      obtain ⟨k, _, hk⟩ := hex
      rcases hk with hsat | ⟨l, hil, _, hbl⟩
      · exact ⟨i + k, Nat.le_add_right i k, hsat⟩
      · exact ⟨l, hil, hop l hbl⟩

/-- A window of one cycle. -/
theorem rangedChar_zero {b : S → Prop} {π : Path S} {op : Formula S}
    (hop : ∀ m, b (π m) → sat π op m) (i : Nat) :
    RangedChar b π op 0 (some 0) i := by
  have hzero : ∀ k, inRange 0 (some 0) k → k = 0 :=
    fun k hk => Nat.le_zero.mp ((inRange_zero_some 0 k).mp hk)
  refine ⟨?_, ?_⟩ <;> rw [ranged_zero]
  · constructor
    · intro hsat k hk
      rw [hzero k hk]
      exact Or.inl (by simpa using hsat)
    · intro hall
      have hres := hall 0 ((inRange_zero_some 0 0).mpr (Nat.le_refl 0))
      simp only [Nat.add_zero] at hres
      rcases hres with h | h
      · exact h
      · exact hop i (Excused.self_iff.mp h)
  · constructor
    · intro hsat
      exact ⟨0, (inRange_zero_some 0 0).mpr (Nat.le_refl 0),
        Or.inl (by simpa using hsat)⟩
    · intro hex
      obtain ⟨k, hk, hsat⟩ := hex
      rw [hzero k hk] at hsat
      simp only [Nat.add_zero] at hsat
      rcases hsat with h | h
      · exact h
      · exact hop i (Excused.self_iff.mp h)

/-- What the rewritten window says: an obligation at offset `k` of the window
is either met, or excused by an abort at some cycle of `[i, i+k]`.

`hop` is the fact that the operand is itself rewritten, so that the abort
condition discharges it; at the call sites it is `guard_sat`. -/
theorem ranged_char {b : S → Prop} {π : Path S} {op : Formula S}
    (hop : ∀ m, b (π m) → sat π op m) :
    ∀ (lo : Nat) (extra : Option Nat) (i : Nat), RangedChar b π op lo extra i := by
  intro lo
  induction lo with
  | zero =>
      intro extra
      cases extra with
      | none => exact rangedChar_none hop
      | some e =>
          induction e with
          | zero => exact rangedChar_zero hop
          | succ e ihe => exact fun i => rangedChar_succ hop e i (ihe (i + 1))
  | succ lo ih =>
      exact fun extra i => rangedChar_shift lo extra i (ih extra (i + 1))

/-- With no abort at or after `i`, a window is the plain window. -/
theorem ranged_collapse {b : S → Prop} {π : Path S} {op : Formula S}
    (hop : ∀ m, b (π m) → sat π op m) (lo : Nat) (extra : Option Nat) (i : Nat)
    (h : ∀ k, i ≤ k → ¬ b (π k)) :
    (sat π (ranged b lo extra op true) i ↔
      ∀ k, inRange lo extra k → sat π op (i + k)) ∧
    (sat π (ranged b lo extra op false) i ↔
      ∃ k, inRange lo extra k ∧ sat π op (i + k)) := by
  have hnoexc : ∀ m, ¬ Excused b π i m := by
    intro m ⟨l, hil, _, hbl⟩
    exact h l hil hbl
  obtain ⟨h1, h2⟩ := ranged_char hop lo extra i
  refine ⟨h1.trans ⟨?_, ?_⟩, h2.trans ⟨?_, ?_⟩⟩
  · exact fun hall k hk => (hall k hk).resolve_right (hnoexc _)
  · exact fun hall k hk => Or.inl (hall k hk)
  · exact fun ⟨k, hk, hsat⟩ => ⟨k, hk, hsat.resolve_right (hnoexc _)⟩
  · exact fun ⟨k, hk, hsat⟩ => ⟨k, hk, Or.inl hsat⟩

/-! ## An attempt that is never aborted -/

/-- With no abort at or after `i`, the rewrite changes nothing.  This is the
case in which `accept_on` is the bare property. -/
theorem A_collapse {b : S → Prop} {π : Path S} (φ : Formula S) {i : Nat}
    (h : ∀ k, i ≤ k → ¬ b (π k)) : sat π (A b φ) i ↔ sat π φ i := by
  induction φ generalizing i with
  | atom p =>
      constructor
      · exact fun hor => hor.resolve_left (h i (Nat.le_refl i))
      · exact fun hp => Or.inr hp
  | and φ ψ ihφ ihψ => exact and_congr (ihφ h) (ihψ h)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ h) (ihψ h)
  | X φ ih =>
      constructor
      · intro hor
        exact ((ih (fun k hk => h k (Nat.le_trans (Nat.le_succ i) hk))).mp
          (hor.resolve_left (h i (Nat.le_refl i))))
      · exact fun hx => Or.inr ((ih (fun k hk =>
          h k (Nat.le_trans (Nat.le_succ i) hk))).mpr hx)
  | F φ ih =>
      constructor
      · exact fun ⟨k, hik, hk⟩ =>
          ⟨k, hik, (ih (fun l hl => h l (Nat.le_trans hik hl))).mp hk⟩
      · exact fun ⟨k, hik, hk⟩ =>
          ⟨k, hik, (ih (fun l hl => h l (Nat.le_trans hik hl))).mpr hk⟩
  | G φ ih =>
      constructor
      · intro hW k hik
        rcases hW with ⟨m, him, hbm, _⟩ | hall
        · exact absurd hbm (h m him)
        · exact (ih (fun l hl => h l (Nat.le_trans hik hl))).mp (hall k hik)
      · intro hall
        exact Or.inr (fun k hik =>
          (ih (fun l hl => h l (Nat.le_trans hik hl))).mpr (hall k hik))
  | U φ ψ ihφ ihψ =>
      constructor
      · exact fun ⟨k, hik, hψ, hφ⟩ =>
          ⟨k, hik, (ihψ (fun l hl => h l (Nat.le_trans hik hl))).mp hψ,
            fun m him hmk => (ihφ (fun l hl => h l (Nat.le_trans him hl))).mp
              (hφ m him hmk)⟩
      · exact fun ⟨k, hik, hψ, hφ⟩ =>
          ⟨k, hik, (ihψ (fun l hl => h l (Nat.le_trans hik hl))).mpr hψ,
            fun m him hmk => (ihφ (fun l hl => h l (Nat.le_trans him hl))).mpr
              (hφ m him hmk)⟩
  | R φ ψ ihφ ihψ =>
      constructor
      · intro hR k hik
        rcases hR k hik with hψ | ⟨m, him, hmk, hφ⟩
        · exact Or.inl ((ihψ (fun l hl => h l (Nat.le_trans hik hl))).mp hψ)
        · exact Or.inr ⟨m, him, hmk,
            (ihφ (fun l hl => h l (Nat.le_trans him hl))).mp hφ⟩
      · intro hR k hik
        rcases hR k hik with hψ | ⟨m, him, hmk, hφ⟩
        · exact Or.inl ((ihψ (fun l hl => h l (Nat.le_trans hik hl))).mpr hψ)
        · exact Or.inr ⟨m, him, hmk,
            (ihφ (fun l hl => h l (Nat.le_trans him hl))).mpr hφ⟩
  | W φ ψ ihφ ihψ =>
      constructor
      · intro hW
        rcases hW with ⟨k, hik, hψ, hφ⟩ | hall
        · exact Or.inl ⟨k, hik, (ihψ (fun l hl => h l (Nat.le_trans hik hl))).mp hψ,
            fun m him hmk => (ihφ (fun l hl => h l (Nat.le_trans him hl))).mp
              (hφ m him hmk)⟩
        · exact Or.inr (fun k hik =>
            (ihφ (fun l hl => h l (Nat.le_trans hik hl))).mp (hall k hik))
      · intro hW
        rcases hW with ⟨k, hik, hψ, hφ⟩ | hall
        · exact Or.inl ⟨k, hik, (ihψ (fun l hl => h l (Nat.le_trans hik hl))).mpr hψ,
            fun m him hmk => (ihφ (fun l hl => h l (Nat.le_trans him hl))).mpr
              (hφ m him hmk)⟩
        · exact Or.inr (fun k hik =>
            (ihφ (fun l hl => h l (Nat.le_trans hik hl))).mpr (hall k hik))
  | M φ ψ ihφ ihψ =>
      constructor
      · exact fun ⟨k, hik, hφ, hψ⟩ =>
          ⟨k, hik, (ihφ (fun l hl => h l (Nat.le_trans hik hl))).mp hφ,
            fun m him hmk => (ihψ (fun l hl => h l (Nat.le_trans him hl))).mp
              (hψ m him hmk)⟩
      · exact fun ⟨k, hik, hφ, hψ⟩ =>
          ⟨k, hik, (ihφ (fun l hl => h l (Nat.le_trans hik hl))).mpr hφ,
            fun m him hmk => (ihψ (fun l hl => h l (Nat.le_trans him hl))).mpr
              (hψ m him hmk)⟩
  | rangedG lo e φ ih =>
      show sat π (ranged b lo e (A b φ) true) i ↔ sat π (.rangedG lo e φ) i
      rw [(ranged_collapse (fun m hbm => guard_sat φ hbm) lo e i h).1]
      constructor
      · exact fun hall k hk =>
          (ih (fun l hl => h l (Nat.le_trans (Nat.le_add_right i k) hl))).mp (hall k hk)
      · exact fun hall k hk =>
          (ih (fun l hl => h l (Nat.le_trans (Nat.le_add_right i k) hl))).mpr (hall k hk)
  | rangedF lo e φ ih =>
      show sat π (ranged b lo e (A b φ) false) i ↔ sat π (.rangedF lo e φ) i
      rw [(ranged_collapse (fun m hbm => guard_sat φ hbm) lo e i h).2]
      constructor
      · exact fun ⟨k, hk, hsat⟩ => ⟨k, hk,
          (ih (fun l hl => h l (Nat.le_trans (Nat.le_add_right i k) hl))).mp hsat⟩
      · exact fun ⟨k, hk, hsat⟩ => ⟨k, hk,
          (ih (fun l hl => h l (Nat.le_trans (Nat.le_add_right i k) hl))).mpr hsat⟩

end RewriteAbort
