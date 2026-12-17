/-
Module: Unwindings as prefixes of infinite paths

Author: generated for diffblue/hw-cbmc, src/trans-word-level/property.cpp

A BMC run unwinds the transition relation into `no_timeframes` timeframes and
hands a SAT solver one obligation per property.  Whatever the solver says is
a statement about the *prefix*; the property is a statement about the infinite
paths of the design.  This module is the bridge: what a prefix of `n`
timeframes does and does not determine.

That distinction is the whole subject of this proof, so it comes first.
-/

namespace TransWordLevel

/-- An infinite path of the design. -/
abbrev Path (S : Type) := Nat → S

variable {S : Type}

/-- Two paths agree on the first `n` timeframes, i.e. they are extensions of
the same unwinding.  `n` is `no_timeframes`: the timeframes are `0 … n-1`. -/
def AgreeUpTo (n : Nat) (π π' : Path S) : Prop :=
  ∀ k, k < n → π k = π' k

theorem AgreeUpTo.refl (n : Nat) (π : Path S) : AgreeUpTo n π π :=
  fun _ _ => rfl

theorem AgreeUpTo.symm {n : Nat} {π π' : Path S} (h : AgreeUpTo n π π') :
    AgreeUpTo n π' π :=
  fun k hk => (h k hk).symm

/-- A property of paths is *determined* by the first `n` timeframes when no
two extensions of the same unwinding disagree about it.

This is the precondition for a bounded run to be able to answer at all.  When
it fails, the obligation the solver is given cannot be a faithful
representation of the property, whatever it is — see
`no_sound_two_valued_encoding`. -/
def Determines (n : Nat) (φ : Path S → Prop) : Prop :=
  ∀ π π', AgreeUpTo n π π' → (φ π ↔ φ π')

/-- An encoding is what `property_obligations_rec` builds: a condition on the
timeframes of the unwinding, which the solver then decides.  Its argument is
the path, but a *faithful* encoding may only look at the first `n`
timeframes — which is what `Respects` below demands. -/
abbrev Encoding (S : Type) := Path S → Prop

/-- The encoding only looks at the unwinding.  Every obligation
`property_obligations_rec` produces does: it mentions the state variables of
timeframes `0 … n-1` and nothing else. -/
def Respects (n : Nat) (enc : Encoding S) : Prop :=
  ∀ π π', AgreeUpTo n π π' → (enc π ↔ enc π')

/-! ## What the two verdicts require of an encoding -/

/-- **Refutation soundness.**  If the solver finds the obligation violated on
some path, the property really fails on it.  This is what justifies
`REFUTED`, and it is what the comment in `property.cpp` is protecting when it
says an inconclusive attempt "must not produce a counterexample". -/
def RefutationSound (enc : Encoding S) (φ : Path S → Prop) : Prop :=
  ∀ π, ¬ enc π → ¬ φ π

/-- **Proof soundness.**  If the obligation holds on every path, the property
does too.  This is what justifies `PROVED up to bound k`. -/
def ProofSound (enc : Encoding S) (φ : Path S → Prop) : Prop :=
  ∀ π, enc π → φ π

/-- **A two-valued obligation cannot serve both verdicts on an unwinding that
does not determine the property.**

If `enc` only looks at the first `n` timeframes and is both refutation- and
proof-sound, then `enc` decides `φ`, and so the unwinding determines `φ`.
Contrapositively: for an undetermined property, *no* obligation
`property_obligations_rec` could return — `true_exprt`, `false_exprt` or
anything in between — supports both verdicts.

The consequence for the implementation is that the fix for such a property is
not a different obligation.  It is to withhold a verdict: the property must be
reported inconclusive at that bound, which is a decision in the verdict layer
and not in the encoding. -/
theorem determines_of_sound {n : Nat} {enc : Encoding S} {φ : Path S → Prop}
    (hresp : Respects n enc) (href : RefutationSound enc φ) (hproof : ProofSound enc φ) :
    Determines n φ := by
  intro π π' hagree
  constructor
  · intro hφ
    -- `φ π` forces the obligation on `π`, which transfers to `π'`.
    exact hproof π' ((hresp π π' hagree).1 (Classical.byContradiction fun hn =>
      href π hn hφ))
  · intro hφ'
    exact hproof π ((hresp π π' hagree).2 (Classical.byContradiction fun hn =>
      href π' hn hφ'))

theorem no_sound_two_valued_encoding {n : Nat} {φ : Path S → Prop}
    (hundet : ¬ Determines n φ) :
    ¬ ∃ enc : Encoding S, Respects n enc ∧ RefutationSound enc φ ∧ ProofSound enc φ :=
  fun ⟨_, hresp, href, hproof⟩ => hundet (determines_of_sound hresp href hproof)

end TransWordLevel
