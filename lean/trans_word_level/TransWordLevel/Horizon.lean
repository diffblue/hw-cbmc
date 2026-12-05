/-
Module: Windows that overrun the unwinding

Author: generated for diffblue/hw-cbmc, src/trans-word-level/property.cpp

What the two shortcuts of `Encoding.lean` are sound for, and what they are
not.

The summary: a window that fits inside the unwinding is encoded exactly, and
everything is fine.  A window that overruns it is not determined by the
unwinding at all, so by `no_sound_two_valued_encoding` no obligation supports
both verdicts — and the two shortcuts each pick the value that is safe for
`REFUTED` and wrong for `PROVED`.  `both_verdicts_unsound` is the observed
consequence: a design on which a ranged property *and its negation* are both
reported proved.

The fix this points at is not a different constant.  Two obligations are
needed, `encAlways` to refute and `encAlwaysFits` to prove, which coincide
whenever the window fits; or, equivalently, the verdict layer must withhold
`PROVED` for a property whose window overran the bound.
-/

import TransWordLevel.Encoding

namespace TransWordLevel

variable {S : Type}

/-! ## A window inside the unwinding is encoded exactly -/

/-- When the window fits, the clamp does nothing and the obligation is the
property.  Nothing in this proof concerns that case. -/
theorem encAlways_exact (n lo hi : Nat) (p : S → Prop) (hfits : hi < n) (π : Path S) :
    encAlways n lo hi p π ↔ rangedAlways lo hi p π := by
  unfold encAlways rangedAlways
  constructor
  · intro h k hlo hhi
    exact h k hlo (by omega)
  · intro h k hlo hhi
    exact h k hlo (by omega)

/-- And likewise for `s_eventually`. -/
theorem encEventually_exact (n lo hi : Nat) (p : S → Prop)
    (hlo : lo < n) (hhi : hi < n) (π : Path S) :
    encEventually n lo hi p π ↔ rangedEventually lo hi p π := by
  unfold encEventually rangedEventually
  simp [hlo, hhi]

/-! ## Both shortcuts are sound for `REFUTED` -/

/-- The clamped `always` obligation never refutes a property that holds: a
violation it finds is inside the window, so the property really fails. -/
theorem encAlways_refutation_sound (n lo hi : Nat) (p : S → Prop) :
    RefutationSound (encAlways n lo hi p) (rangedAlways lo hi p) := by
  intro π hnenc hall
  refine hnenc ?_
  intro k hlo hhi
  exact hall k hlo (by omega)

/-- The `s_eventually` obligation never refutes either — trivially so when
the window overruns, since it is then the constant `true`.  That is what the
comment in `property.cpp` is after. -/
theorem encEventually_refutation_sound (n lo hi : Nat) (p : S → Prop) :
    RefutationSound (encEventually n lo hi p) (rangedEventually lo hi p) := by
  intro π hnenc hex
  refine hnenc ?_
  unfold encEventually
  by_cases hfits : lo < n ∧ hi < n
  · simp only [hfits]
    exact hex
  · simp [hfits]

/-! ## An overrunning window is not determined by the unwinding

Everything below is about the concrete shape of the counterexample ebmc
reports: an unwinding of six timeframes and the window `[0:9]`, which is
`--bound 5` on `s_always [0:9] p`.
-/

/-- The atom: the state is `true`. -/
def atTrue : Bool → Prop := fun s => s = true

/-- A path that satisfies the atom for the first six timeframes and then
stops.  Together with the constant-`true` path it witnesses that six
timeframes say nothing about the window `[0:9]`. -/
def sixThenFalse : Path Bool := fun i => decide (i < 6)

theorem sixThenFalse_lt {k : Nat} (h : k < 6) : sixThenFalse k = true := by
  simp [sixThenFalse, h]

/-- The two paths agree on the unwinding. -/
theorem agree_sixThenFalse : AgreeUpTo 6 (fun _ => true) sixThenFalse := by
  intro k hk
  exact (sixThenFalse_lt hk).symm

/-- **The unwinding does not determine the property.**  Six timeframes leave
`always [0:9] p` open: one extension satisfies it, another does not. -/
theorem rangedAlways_not_determined :
    ¬ Determines 6 (rangedAlways 0 9 atTrue) := by
  intro hdet
  have h := (hdet (fun _ => true) sixThenFalse agree_sixThenFalse).1
    (fun k _ _ => rfl)
  -- The second path fails the window at timeframe 6.
  have h6 := h 6 (by omega) (by omega)
  simp [atTrue, sixThenFalse] at h6

/-- **Therefore no obligation whatsoever supports both verdicts** for
`s_always [0:9]` in an unwinding of six timeframes.  Not the clamped window,
not the constant `true`, not the constant `false`, not anything else
`property_obligations_rec` could be made to return. -/
theorem no_obligation_works :
    ¬ ∃ enc : Encoding Bool,
        Respects 6 enc ∧ RefutationSound enc (rangedAlways 0 9 atTrue) ∧
        ProofSound enc (rangedAlways 0 9 atTrue) :=
  no_sound_two_valued_encoding rangedAlways_not_determined

/-! ## What the shortcuts cost: `PROVED` -/

/-- The clamped `always` obligation is not proof-sound: it holds on
`sixThenFalse`, where the property fails. -/
theorem encAlways_not_proof_sound :
    ¬ ProofSound (encAlways 6 0 9 atTrue) (rangedAlways 0 9 atTrue) := by
  intro hsound
  have h := hsound sixThenFalse (fun k _ hk => sixThenFalse_lt (by omega))
  have h6 := h 6 (by omega) (by omega)
  simp [atTrue, sixThenFalse] at h6

/-- The `s_eventually` shortcut is not proof-sound either: it is the constant
`true`, and the property fails on the constant-`true` path. -/
theorem encEventually_not_proof_sound :
    ¬ ProofSound (encEventually 6 0 9 (fun s => ¬ atTrue s))
        (rangedEventually 0 9 (fun s => ¬ atTrue s)) := by
  intro hsound
  obtain ⟨k, _, _, hnp⟩ := hsound (fun _ => true) (by simp [encEventually])
  exact hnp rfl

/-! ## The observed symptom: a property and its negation, both proved

`ebmc regression/verilog-fv/SVA/s_always1.sv --bound 5` reports

    [main.p0] s_always [0:9] main.x < 10: PROVED up to bound 5
    [main.p1] not (s_always [0:9] main.x < 10): PROVED up to bound 5

The design below is the abstraction of that: six timeframes are pinned, and
nothing beyond them is.  `p1` reaches the `s_eventually` shortcut because
`negate_property_node` rewrites `not s_always [0:9] φ` to
`s_eventually [0:9] ¬φ` — the rewrite proved sound in `lean/temporal_logic`.
-/

/-- The paths of a design that pins the first six timeframes and constrains
nothing after them. -/
def Design : Path Bool → Prop := fun π => ∀ k, k < 6 → π k = true

/-- **Both verdicts are wrong, on the same design and the same bound.**

The first two conjuncts are what the solver reports: each obligation holds on
every path of the design, so each property is reported proved.  The last two
are the counterexamples the design still contains: a path violating
`always [0:9] p`, and a path violating its negation.  Since the two
properties are complementary (`rangedEventually_not_iff_not_rangedAlways`),
at most one of the two verdicts could ever have been right, and in fact
neither is. -/
theorem both_verdicts_unsound :
    (∀ π, Design π → encAlways 6 0 9 atTrue π) ∧
    (∀ π, Design π → encEventually 6 0 9 (fun s => ¬ atTrue s) π) ∧
    (∃ π, Design π ∧ ¬ rangedAlways 0 9 atTrue π) ∧
    (∃ π, Design π ∧ ¬ rangedEventually 0 9 (fun s => ¬ atTrue s) π) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro π hd k _ hk
    exact hd k (by omega)
  · intro π _
    simp [encEventually]
  · refine ⟨sixThenFalse, fun k hk => sixThenFalse_lt hk, ?_⟩
    intro hall
    have h6 := hall 6 (by omega) (by omega)
    simp [atTrue, sixThenFalse] at h6
  · refine ⟨fun _ => true, fun _ _ => rfl, ?_⟩
    intro ⟨k, _, _, hnp⟩
    exact hnp rfl

/-! ## The shape of a fix

Two obligations, one per verdict.  `encAlways` refutes; the variant below,
which asks in addition that the window fitted, proves.  They coincide
whenever the window fits, so nothing changes for the properties that are
fine today.
-/

/-- The `always` obligation with the side condition that the window fitted
inside the unwinding. -/
def encAlwaysFits (n lo hi : Nat) (p : S → Prop) : Encoding S :=
  fun π => hi < n ∧ ∀ k, lo ≤ k → k ≤ min hi (n - 1) → p (π k)

theorem encAlwaysFits_respects (n lo hi : Nat) (p : S → Prop) (_hn : 0 < n) :
    Respects n (encAlwaysFits n lo hi p) := by
  intro π π' hagree
  unfold encAlwaysFits
  constructor
  · intro ⟨hfits, h⟩
    exact ⟨hfits, fun k hlo hhi => by rw [← hagree k (by omega)]; exact h k hlo hhi⟩
  · intro ⟨hfits, h⟩
    exact ⟨hfits, fun k hlo hhi => by rw [hagree k (by omega)]; exact h k hlo hhi⟩

/-- **It is sound to prove with.** -/
theorem encAlwaysFits_proof_sound (n lo hi : Nat) (p : S → Prop) :
    ProofSound (encAlwaysFits n lo hi p) (rangedAlways lo hi p) := by
  intro π ⟨hfits, h⟩ k hlo hhi
  exact h k hlo (by omega)

/-- **And unsound to refute with** — the mirror image of `encAlways`.  Which
is the point: the two verdicts need different obligations, and no single one
can do both (`no_obligation_works`). -/
theorem encAlwaysFits_not_refutation_sound :
    ¬ RefutationSound (encAlwaysFits 6 0 9 atTrue) (rangedAlways 0 9 atTrue) := by
  intro hsound
  -- The obligation fails on the constant-`true` path, because the window did
  -- not fit — yet the property holds there.
  exact hsound (fun _ => true) (fun h => by have := h.1; omega) (fun _ _ _ => rfl)

/-- When the window fits, the two obligations agree, so the fix changes
nothing for a property that is handled correctly today. -/
theorem encAlwaysFits_eq_encAlways (n lo hi : Nat) (p : S → Prop) (hfits : hi < n)
    (π : Path S) : encAlwaysFits n lo hi p π ↔ encAlways n lo hi p π := by
  unfold encAlwaysFits encAlways
  exact ⟨fun h => h.2, fun h => ⟨hfits, h⟩⟩

end TransWordLevel
