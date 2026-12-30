/-
Module: Specification — well-formed ranges

The hypothesis of the theorems: the ranges `lo:hi` of delays and repetitions
are not empty.  The Verilog front end rejects them, and the code has
invariants to this effect.
-/

import SvaToLtl.Spec.Property

namespace SvaToLtl

def Range.WellFormed : Range → Prop
  | .bounded lo hi => lo ≤ hi
  | _ => True

def Seq.WellFormed : Seq S → Prop
  | .bool _ => True
  | .delay1 r b => r.WellFormed ∧ b.WellFormed
  | .delay a r b => r.WellFormed ∧ a.WellFormed ∧ b.WellFormed
  | .rep s r => r.WellFormed ∧ s.WellFormed
  | .or a b | .and a b => a.WellFormed ∧ b.WellFormed
  | .throughout _ s => s.WellFormed

/-- All sequences in the property are well-formed. -/
def Sva.WellFormed : Sva S → Prop
  | .state _ => True
  | .not p | .sNot p | .always p | .rangedAlways _ _ p | .sAlways _ _ p
  | .sEventually p | .nexttime p | .sNexttime p => p.WellFormed
  | .and p q | .or p q | .implies p q | .iff p q | .sAnd p q | .sOr p q
  | .sImplies p q | .sIff p q | .sUntil p q | .sUntilWith p q =>
      p.WellFormed ∧ q.WellFormed
  | .implication _ s p | .followedBy _ s p => s.WellFormed ∧ p.WellFormed
  | .weak s | .strong s => s.WellFormed

end SvaToLtl
