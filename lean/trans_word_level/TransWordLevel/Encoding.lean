/-
Module: The bounded encoding of the ranged operators

Author: generated for diffblue/hw-cbmc, src/trans-word-level/property.cpp

`property_obligations_rec` encodes a ranged SVA operator by walking the
timeframes its window covers.  When the window reaches past the end of the
unwinding, two branches take a shortcut.  Both are transcribed here, and
`Horizon.lean` says what they are and are not sound for.

**always [from:to] / s_always [from:to]** share one branch, which clamps the
window to the unwinding:

    if(to_expr.id() == ID_infinity)
      to = no_timeframes - 1;
    else
      to = std::min(current + *to_opt, no_timeframes - 1);
    ...
    for(mp_integer c = from; c <= to; ++c)
      obligations.add(property_obligations_rec(phi, ..., c, ...));

A window that starts past the end adds no obligation at all, since the loop
does not run.

**s_eventually [from:to]** returns the constant `true` instead:

    // We rely on NNF.
    // If the window extends beyond the bound, the operand may hold in a
    // time frame that is not part of the unwinding.  Such an attempt is
    // inconclusive and must not produce a counterexample.
    if(current + from >= no_timeframes || current + to >= no_timeframes)
      return obligationst{no_timeframes - 1, true_exprt()};

The operand is a state predicate in the fragment modelled here, so the
recursive call reduces to evaluating it in one timeframe.
-/

import TransWordLevel.Prefix

namespace TransWordLevel

variable {S : Type}

/-! ## The properties

On infinite paths the weak and the strong form of a ranged operator denote
the same set of paths, so each operator below is one predicate.  The weak and
strong distinction reappears in `Horizon.lean` as a question about what a
*prefix* determines, which is where it belongs.
-/

/-- `always [lo:hi] p` and `s_always [lo:hi] p`, as properties of an infinite
path: `p` holds at every timeframe of the window. -/
def rangedAlways (lo hi : Nat) (p : S → Prop) : Path S → Prop :=
  fun π => ∀ k, lo ≤ k → k ≤ hi → p (π k)

/-- `eventually [lo:hi] p` and `s_eventually [lo:hi] p`: `p` holds somewhere
in the window. -/
def rangedEventually (lo hi : Nat) (p : S → Prop) : Path S → Prop :=
  fun π => ∃ k, lo ≤ k ∧ k ≤ hi ∧ p (π k)

/-- The two are complementary, which is what makes a run that proves both a
property and its negation self-evidently wrong. -/
theorem rangedEventually_not_iff_not_rangedAlways (lo hi : Nat) (p : S → Prop)
    (π : Path S) :
    rangedEventually lo hi (fun s => ¬ p s) π ↔ ¬ rangedAlways lo hi p π := by
  constructor
  · intro ⟨k, hlo, hhi, hnp⟩ hall
    exact hnp (hall k hlo hhi)
  · intro h
    by_cases hex : ∃ k, lo ≤ k ∧ k ≤ hi ∧ ¬ p (π k)
    · exact hex
    · exact absurd (fun k hlo hhi =>
        Classical.byContradiction fun hnp => hex ⟨k, hlo, hhi, hnp⟩) h

/-! ## The encodings -/

/-- The obligation `property_obligations_rec` builds for `always [lo:hi]` and
for `s_always [lo:hi]`, in an unwinding of `n` timeframes: the window clamped
to `n - 1`.

`Nat` subtraction truncates, matching nothing in the C++ — there the
`DATA_INVARIANT(no_timeframes != 0)` rules the case out — so `n = 0` is
excluded by hypothesis wherever it matters. -/
def encAlways (n lo hi : Nat) (p : S → Prop) : Encoding S :=
  fun π => ∀ k, lo ≤ k → k ≤ min hi (n - 1) → p (π k)

/-- The obligation for `s_eventually [lo:hi]`: the window, or the constant
`true` when it reaches past the end of the unwinding. -/
def encEventually (n lo hi : Nat) (p : S → Prop) : Encoding S :=
  fun π => if lo < n ∧ hi < n then ∃ k, lo ≤ k ∧ k ≤ hi ∧ p (π k) else True

/-- Both encodings look only at the unwinding, as every obligation must. -/
theorem encAlways_respects (n lo hi : Nat) (p : S → Prop) (hn : 0 < n) :
    Respects n (encAlways n lo hi p) := by
  intro π π' hagree
  constructor
  · intro h k hlo hhi
    rw [← hagree k (by omega)]
    exact h k hlo hhi
  · intro h k hlo hhi
    rw [hagree k (by omega)]
    exact h k hlo hhi

theorem encEventually_respects (n lo hi : Nat) (p : S → Prop) :
    Respects n (encEventually n lo hi p) := by
  intro π π' hagree
  unfold encEventually
  by_cases hfits : lo < n ∧ hi < n
  · simp only [hfits]
    constructor
    · intro ⟨k, hlo, hhi, hp⟩
      exact ⟨k, hlo, hhi, by rw [← hagree k (by omega)]; exact hp⟩
    · intro ⟨k, hlo, hhi, hp⟩
      exact ⟨k, hlo, hhi, by rw [hagree k (by omega)]; exact hp⟩
  · simp [hfits]

end TransWordLevel
