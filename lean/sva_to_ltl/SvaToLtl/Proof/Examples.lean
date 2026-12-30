/-
Module: Proof — examples

Properties for which the translation used to be wrong, with the formula that
the code returns now.  They have empty matches, operands with more than one
match, or a temporal operand of `implies`.  They also show that the
hypotheses of `svaToLtl_sound` can be met.
-/

import SvaToLtl.Proof.Translate

namespace SvaToLtl.Examples

/-- `MAX_REPETITION_MATCHES` -/
def maxRepetitionMatches : Nat := 10000

/-- `SVA_to_LTL` returns `φ` for `p`, and this is equivalent. -/
def Translated (p : Sva S) (φ : Ltl S) : Prop :=
  svaToLtl maxRepetitionMatches p = some φ ∧ Equivalent φ p

theorem translated {p : Sva S} {φ : Ltl S} (h : p.WellFormed)
    (hφ : svaToLtl maxRepetitionMatches p = some φ) : Translated p φ :=
  ⟨hφ, svaToLtl_sound h hφ⟩

/-- `a[*0:1]` -/
def opt (a : Cond S) : Seq S := .rep (.bool a) (.bounded 0 1)

theorem opt_wellFormed (a : Cond S) : (opt a).WellFormed :=
  ⟨Nat.zero_le _, trivial⟩

variable (a b : S → Prop) (p q : Cond S)

/-- `a[*0:1] |=> p`: `p` must hold in the first cycle, too. -/
theorem implication_empty_match :
    Translated (.implication false (opt (.pred a)) (.state p))
      (.and (.implies (.state .tt) (.state p))
        (.implies (.state (.pred a)) (.X (.state p)))) :=
  translated ⟨opt_wellFormed _, trivial⟩ rfl

/-- `a[*0:1] #=# p` -/
theorem followedBy_empty_match :
    Translated (.followedBy false (opt (.pred a)) (.state p))
      (.or (.and (.state .tt) (.state p))
        (.and (.state (.pred a)) (.X (.state p)))) :=
  translated ⟨opt_wellFormed _, trivial⟩ rfl

/-- `a[*0:1] |-> p`: the empty match does not count. -/
theorem overlapped_empty_match :
    Translated (.implication true (opt (.pred a)) (.state p))
      (.implies (.state (.pred a)) (.state p)) :=
  translated ⟨opt_wellFormed _, trivial⟩ rfl

/-- `(a[*0:1])[*2]`: one of the repetitions may be empty. -/
theorem repetition_of_empty_match :
    Translated (.strong (.rep (opt (.pred a)) (.single 2)))
      (.or (.state (.pred a))
        (.and (.state (.pred a)) (.X (.state (.pred a))))) :=
  translated ⟨trivial, opt_wellFormed _⟩ rfl

/-- `a[*0:1] and b`: a match of `b` alone suffices. -/
theorem and_with_empty_match :
    Translated (.strong (.and (opt (.pred a)) (.bool (.pred b))))
      (.or (.state (.pred b)) (.state (.and (.pred a) (.pred b)))) :=
  translated ⟨opt_wellFormed _, trivial⟩ rfl

/-- `a[*0:1] ##2 b[*0:1]`: if both are empty, any letter matches. -/
theorem delay_of_empty_matches :
    Translated (.strong (.delay (opt (.pred a)) (.single 2) (opt (.pred b))))
      (.or (.state (.and (.pred a) .tt)) (.or (.X (.state (.pred b)))
        (.or (.state .tt) (.and (.state (.and (.pred a) .tt))
          (.X (.X (.state (.pred b)))))))) :=
  translated ⟨trivial, opt_wellFormed _, opt_wellFormed _⟩ rfl

/-- `a[*0] ##1 b` is `b`. -/
theorem delay_of_empty_repetition :
    Translated (.strong (.delay (.rep (.bool (.pred a)) (.single 0))
      (.single 1) (.bool (.pred b)))) (.state (.pred b)) :=
  translated ⟨trivial, ⟨trivial, trivial⟩, trivial⟩ rfl

/-- `(a or b)[*2]`: the two repetitions may match differently. -/
theorem repetition_of_different_matches :
    Translated
      (.strong (.rep (.or (.bool (.pred a)) (.bool (.pred b))) (.single 2)))
      (.or (.and (.state (.pred a)) (.X (.state (.pred a))))
        (.or (.and (.state (.pred a)) (.X (.state (.pred b))))
          (.or (.and (.state (.pred b)) (.X (.state (.pred a))))
            (.and (.state (.pred b)) (.X (.state (.pred b))))))) :=
  translated ⟨trivial, trivial, trivial⟩ rfl

/-- `(nexttime p) implies q` -/
theorem implies_operands :
    Translated (.sImplies (.nexttime (.state p)) (.state q))
      (.implies (.X (.state p)) (.state q)) :=
  translated ⟨trivial, trivial⟩ rfl

/-- `a[*1:$]` is not supported. -/
theorem unbounded_unsupported (limit : Nat) :
    svaToLtl limit (.strong (.rep (.bool p) (.unbounded 1))) = none := rfl

/-- `(a or b)[*2]` has four matches, which is too many for a limit of 3. -/
theorem limit_exceeded :
    svaToLtl 3 (.strong (.rep (.or (.bool p) (.bool q)) (.single 2))) = none :=
  rfl

end SvaToLtl.Examples
