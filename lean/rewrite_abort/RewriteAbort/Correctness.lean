/-
Module: The rewrite is the abort

Author: generated for diffblue/hw-cbmc, src/temporal-logic/rewrite_abort.cpp

The headline theorem: on every infinite path and at every position, the
rewritten property holds exactly when the `accept_on` attempt succeeds, as
`Spec.lean` defines succeeding.

The proof splits on whether the attempt is aborted at all.  If it is not,
`A_collapse` says the rewrite changed nothing.  If it is, let `j` be the first
cycle at or after the start at which the condition holds; then the truncated
path is `π` cut at `j` (`trunc_eq_padAt`) and the work is in `cut` below, an
induction over the property in which the cut stays fixed.  Positions beyond
`j` never need the induction hypothesis: there the specification is satisfied
outright (`satT_true_padAt`) and so is the rewrite (`guard_sat`).
-/

import RewriteAbort.Collapse
import RewriteAbort.Spec

namespace RewriteAbort

variable {S : Type}

/-- Transferring an `until` across the cut.  Both sides quantify over a
release position; a release at or beyond the cut can be clamped to the cut
itself, because the cut releases on both sides. -/
theorem until_transfer {i j : Nat} (hij : i ≤ j)
    {ΦL ΦR ΨL ΨR : Nat → Prop}
    (hΦ : ∀ m, i ≤ m → m < j → (ΦL m ↔ ΦR m))
    (hΨ : ∀ k, i ≤ k → k < j → (ΨL k ↔ ΨR k))
    (hΨLj : ΨL j) (hΨRj : ΨR j) :
    (∃ k, i ≤ k ∧ ΨL k ∧ ∀ m, i ≤ m → m < k → ΦL m) ↔
    (∃ k, i ≤ k ∧ ΨR k ∧ ∀ m, i ≤ m → m < k → ΦR m) := by
  constructor
  · intro hex
    obtain ⟨k, hik, hΨk, hΦk⟩ := hex
    by_cases hkj : k < j
    · exact ⟨k, hik, (hΨ k hik hkj).mp hΨk,
        fun m him hmk => (hΦ m him (Nat.lt_trans hmk hkj)).mp (hΦk m him hmk)⟩
    · exact ⟨j, hij, hΨRj, fun m him hmj =>
        (hΦ m him hmj).mp
          (hΦk m him (Nat.lt_of_lt_of_le hmj (Nat.not_lt.mp hkj)))⟩
  · intro hex
    obtain ⟨k, hik, hΨk, hΦk⟩ := hex
    by_cases hkj : k < j
    · exact ⟨k, hik, (hΨ k hik hkj).mpr hΨk,
        fun m him hmk => (hΦ m him (Nat.lt_trans hmk hkj)).mpr (hΦk m him hmk)⟩
    · exact ⟨j, hij, hΨLj, fun m him hmj =>
        (hΦ m him hmj).mpr
          (hΦk m him (Nat.lt_of_lt_of_le hmj (Nat.not_lt.mp hkj)))⟩

/-- The rewrite against the path cut at a known first abort `j`.

`i` ranges over the positions from the start of the attempt up to and
including `j`; `hno` says that `j` really is the first abort at or after
`i`. -/
theorem cut {b : S → Prop} {π : Path S} {j : Nat} (hbj : b (π j)) :
    ∀ (φ : Formula S) (i : Nat), i ≤ j → (∀ k, i ≤ k → k < j → ¬ b (π k)) →
      (sat π (A b φ) i ↔ satT True (padAt j π) φ i) := by
  intro φ
  induction φ with
  | atom p =>
      intro i hij hno
      by_cases hlt : i < j
      · have hpad : padAt j π i = some (π i) := padAt_eq_some hlt
        simp only [satT, hpad]
        exact ⟨fun h => h.resolve_left (hno i (Nat.le_refl i) hlt), Or.inr⟩
      · have hji : j ≤ i := Nat.not_lt.mp hlt
        have hpad : padAt j π i = none := padAt_eq_none hji
        have hij' : i = j := Nat.le_antisymm hij hji
        simp only [satT, hpad]
        exact ⟨fun _ => trivial, fun _ => Or.inl (by rw [hij']; exact hbj)⟩
  | and φ ψ ihφ ihψ =>
      intro i hij hno
      exact and_congr (ihφ i hij hno) (ihψ i hij hno)
  | or φ ψ ihφ ihψ =>
      intro i hij hno
      exact or_congr (ihφ i hij hno) (ihψ i hij hno)
  | X φ ih =>
      intro i hij hno
      by_cases hlt : i < j
      · have hb : ¬ b (π i) := hno i (Nat.le_refl i) hlt
        have hno1 : ∀ k, i + 1 ≤ k → k < j → ¬ b (π k) :=
          fun k hk => hno k (Nat.le_trans (Nat.le_succ i) hk)
        exact ⟨fun hg => (ih (i + 1) hlt hno1).mp (hg.resolve_left hb),
          fun hx => Or.inr ((ih (i + 1) hlt hno1).mpr hx)⟩
      · have hji : j ≤ i := Nat.not_lt.mp hlt
        have hij' : i = j := Nat.le_antisymm hij hji
        exact ⟨fun _ => satT_true_padAt φ (Nat.le_trans hji (Nat.le_succ i)),
          fun _ => Or.inl (by rw [hij']; exact hbj)⟩
  | F φ _ =>
      intro i hij _
      exact ⟨fun _ => ⟨j, hij, satT_true_padAt φ (Nat.le_refl j)⟩,
        fun _ => ⟨j, hij, guard_sat φ hbj⟩⟩
  | G φ ih =>
      intro i hij hno
      constructor
      · intro hW k hik
        by_cases hkj : k < j
        · refine (ih k (Nat.le_of_lt hkj)
            (fun l hl hlj => hno l (Nat.le_trans hik hl) hlj)).mp ?_
          rcases hW with ⟨m, him, hbm, hbefore⟩ | hall
          · have hjm : j ≤ m := by
              by_cases h : m < j
              · exact absurd hbm (hno m him h)
              · exact Nat.not_lt.mp h
            exact hbefore k hik (Nat.lt_of_lt_of_le hkj hjm)
          · exact hall k hik
        · exact satT_true_padAt φ (Nat.not_lt.mp hkj)
      · intro hall
        refine Or.inl ⟨j, hij, hbj, fun m him hmj => ?_⟩
        exact (ih m (Nat.le_of_lt hmj)
          (fun l hl hlj => hno l (Nat.le_trans him hl) hlj)).mpr (hall m him)
  | U φ ψ ihφ ihψ =>
      intro i hij hno
      exact until_transfer hij
        (fun m him hmj => ihφ m (Nat.le_of_lt hmj)
          (fun l hl hlj => hno l (Nat.le_trans him hl) hlj))
        (fun k hik hkj => ihψ k (Nat.le_of_lt hkj)
          (fun l hl hlj => hno l (Nat.le_trans hik hl) hlj))
        (guard_sat ψ hbj) (satT_true_padAt ψ (Nat.le_refl j))
  | R φ ψ ihφ ihψ =>
      intro i hij hno
      constructor
      · intro hR k hik
        by_cases hkj : k < j
        · rcases hR k hik with hψ | ⟨m, him, hmk, hφ⟩
          · exact Or.inl ((ihψ k (Nat.le_of_lt hkj)
              (fun l hl hlj => hno l (Nat.le_trans hik hl) hlj)).mp hψ)
          · exact Or.inr ⟨m, him, hmk,
              (ihφ m (Nat.le_of_lt (Nat.lt_trans hmk hkj))
                (fun l hl hlj => hno l (Nat.le_trans him hl) hlj)).mp hφ⟩
        · exact Or.inl (satT_true_padAt ψ (Nat.not_lt.mp hkj))
      · intro hR k hik
        by_cases hkj : k < j
        · rcases hR k hik with hψ | ⟨m, him, hmk, hφ⟩
          · exact Or.inl ((ihψ k (Nat.le_of_lt hkj)
              (fun l hl hlj => hno l (Nat.le_trans hik hl) hlj)).mpr hψ)
          · exact Or.inr ⟨m, him, hmk,
              (ihφ m (Nat.le_of_lt (Nat.lt_trans hmk hkj))
                (fun l hl hlj => hno l (Nat.le_trans him hl) hlj)).mpr hφ⟩
        · rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hkj) with heq | hjk
          · exact Or.inl (by rw [← heq]; exact guard_sat ψ hbj)
          · exact Or.inr ⟨j, hij, hjk, guard_sat φ hbj⟩
      | W φ ψ ihφ ihψ =>
      intro i hij hno
      have hU := until_transfer (ΦL := fun m => sat π (A b φ) m)
        (ΦR := fun m => satT True (padAt j π) φ m)
        (ΨL := fun k => sat π (A b ψ) k)
        (ΨR := fun k => satT True (padAt j π) ψ k) hij
        (fun m him hmj => ihφ m (Nat.le_of_lt hmj)
          (fun l hl hlj => hno l (Nat.le_trans him hl) hlj))
        (fun k hik hkj => ihψ k (Nat.le_of_lt hkj)
          (fun l hl hlj => hno l (Nat.le_trans hik hl) hlj))
        (guard_sat ψ hbj) (satT_true_padAt ψ (Nat.le_refl j))
      constructor
      · intro hW
        rcases hW with hUL | hGL
        · exact Or.inl (hU.mp hUL)
        · exact Or.inl (hU.mp ⟨j, hij, guard_sat ψ hbj,
            fun m him _ => hGL m him⟩)
      · intro hW
        rcases hW with hUR | hGR
        · exact Or.inl (hU.mpr hUR)
        · exact Or.inl (hU.mpr ⟨j, hij, satT_true_padAt ψ (Nat.le_refl j),
            fun m him _ => hGR m him⟩)
  | M φ ψ ihφ ihψ =>
      intro i hij hno
      constructor
      · intro hM
        obtain ⟨k, hik, hφk, hψ⟩ := hM
        by_cases hkj : k < j
        · exact ⟨k, hik, (ihφ k (Nat.le_of_lt hkj)
            (fun l hl hlj => hno l (Nat.le_trans hik hl) hlj)).mp hφk,
            fun m him hmk =>
              (ihψ m (Nat.le_of_lt (Nat.lt_of_le_of_lt hmk hkj))
                (fun l hl hlj => hno l (Nat.le_trans him hl) hlj)).mp
                (hψ m him hmk)⟩
        · refine ⟨j, hij, satT_true_padAt φ (Nat.le_refl j),
            fun m him hmj => ?_⟩
          rcases Nat.eq_or_lt_of_le hmj with heq | hmlt
          · exact satT_true_padAt ψ (Nat.le_of_eq heq.symm)
          · exact (ihψ m (Nat.le_of_lt hmlt)
              (fun l hl hlj => hno l (Nat.le_trans him hl) hlj)).mp
              (hψ m him (Nat.le_trans (Nat.le_of_lt hmlt)
                (Nat.not_lt.mp hkj)))
      · intro hM
        obtain ⟨k, hik, hφk, hψ⟩ := hM
        by_cases hkj : k < j
        · exact ⟨k, hik, (ihφ k (Nat.le_of_lt hkj)
            (fun l hl hlj => hno l (Nat.le_trans hik hl) hlj)).mpr hφk,
            fun m him hmk =>
              (ihψ m (Nat.le_of_lt (Nat.lt_of_le_of_lt hmk hkj))
                (fun l hl hlj => hno l (Nat.le_trans him hl) hlj)).mpr
                (hψ m him hmk)⟩
        · refine ⟨j, hij, guard_sat φ hbj, fun m him hmj => ?_⟩
          rcases Nat.eq_or_lt_of_le hmj with heq | hmlt
          · exact by rw [heq]; exact guard_sat ψ hbj
          · exact (ihψ m (Nat.le_of_lt hmlt)
              (fun l hl hlj => hno l (Nat.le_trans him hl) hlj)).mpr
              (hψ m him (Nat.le_trans (Nat.le_of_lt hmlt)
                (Nat.not_lt.mp hkj)))
  | rangedG lo e φ ih =>
      intro i hij hno
      show sat π (ranged b lo e (A b φ) true) i ↔ _
      rw [(ranged_char (fun m hbm => guard_sat φ hbm) lo e i).1]
      constructor
      · intro hall k hk
        by_cases hkj : i + k < j
        · refine (ih (i + k) (Nat.le_of_lt hkj)
            (fun l hl hlj =>
              hno l (Nat.le_trans (Nat.le_add_right i k) hl) hlj)).mp ?_
          refine (hall k hk).resolve_right ?_
          intro hexc
          obtain ⟨l, hil, hlk, hbl⟩ := hexc
          exact hno l hil (Nat.lt_of_le_of_lt hlk hkj) hbl
        · exact satT_true_padAt φ (Nat.not_lt.mp hkj)
      · intro hall k hk
        by_cases hkj : i + k < j
        · exact Or.inl ((ih (i + k) (Nat.le_of_lt hkj)
            (fun l hl hlj =>
              hno l (Nat.le_trans (Nat.le_add_right i k) hl) hlj)).mpr
            (hall k hk))
        · exact Or.inr ⟨j, hij, Nat.not_lt.mp hkj, hbj⟩
  | rangedF lo e φ ih =>
      intro i hij hno
      show sat π (ranged b lo e (A b φ) false) i ↔ _
      rw [(ranged_char (fun m hbm => guard_sat φ hbm) lo e i).2]
      constructor
      · intro hex
        obtain ⟨k, hk, hsat⟩ := hex
        by_cases hkj : i + k < j
        · refine ⟨k, hk, (ih (i + k) (Nat.le_of_lt hkj)
            (fun l hl hlj =>
              hno l (Nat.le_trans (Nat.le_add_right i k) hl) hlj)).mp ?_⟩
          refine hsat.resolve_right ?_
          intro hexc
          obtain ⟨l, hil, hlk, hbl⟩ := hexc
          exact hno l hil (Nat.lt_of_le_of_lt hlk hkj) hbl
        · exact ⟨k, hk, satT_true_padAt φ (Nat.not_lt.mp hkj)⟩
      · intro hex
        obtain ⟨k, hk, hsat⟩ := hex
        by_cases hkj : i + k < j
        · exact ⟨k, hk, Or.inl ((ih (i + k) (Nat.le_of_lt hkj)
            (fun l hl hlj =>
              hno l (Nat.le_trans (Nat.le_add_right i k) hl) hlj)).mpr hsat)⟩
        · exact ⟨k, hk, Or.inr ⟨j, hij, Nat.not_lt.mp hkj, hbj⟩⟩

/-- **The rewrite is the abort.**  `abort_rec` turns the operand of
`accept_on (b)` into a property that holds exactly when the attempt
succeeds. -/
theorem sat_A_iff_acceptOn (b : S → Prop) (φ : Formula S) (π : Path S)
    (i : Nat) : sat π (A b φ) i ↔ AcceptOn b φ π i := by
  by_cases hex : ∃ m, i ≤ m ∧ b (π m)
  · obtain ⟨m, hm⟩ := hex
    obtain ⟨j, ⟨hij, hbj⟩, hleast⟩ :=
      exists_least (fun m => i ≤ m ∧ b (π m)) m hm
    have hno : ∀ k, i ≤ k → k < j → ¬ b (π k) :=
      fun k hik hkj hbk => hleast k hkj ⟨hik, hbk⟩
    show sat π (A b φ) i ↔ satT True (trunc b π i) φ i
    rw [trunc_eq_padAt hij hbj hno]
    exact cut hbj φ i hij hno
  · have hno : ∀ k, i ≤ k → ¬ b (π k) := fun k hik hbk => hex ⟨k, hik, hbk⟩
    rw [A_collapse φ hno]
    exact ((acceptOn_of_no_abort φ hno).1).symm

end RewriteAbort
