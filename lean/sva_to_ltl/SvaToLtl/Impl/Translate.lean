/-
Module: Implementation — `SVA_to_LTL`

Models src/temporal-logic/sva_to_ltl.cpp.  `none` is the exception
`sva_to_ltl_unsupportedt`, or a violated precondition.  The formula for a
match is

    // c0 ∧ X c1 ∧ XX c2 ....
    for(std::size_t i = 0; i < match.cond_vector.size(); i++)
      if(c != true)
        conjuncts.push_back(n_Xes(i, c));
    return conjunction(conjuncts);

and the implications and followed-by operators are

    for(auto &match : matches)
      if(match.empty_match() && overlapped)
        ; // ignore the empty match
      else
      {
        auto delay = match.length() + (overlapped ? 0 : 1) - 1;
        auto delayed_property = n_Xes(delay, property_rec);
        conjuncts.push_back(implies_exprt{ltl(match), delayed_property});
      }
    return conjunction(conjuncts);

with `and_exprt` and `disjunction` for followed-by.  Expressions without
temporal operators are returned as they are:

    else if(!has_temporal_operator(expr))
      return expr;

This test comes before the cases of the property operators.  `sva_and` and
`sva_or` count as temporal operators (`is_SVA_sequence_operator`), but
`sva_not`, `sva_implies` and `sva_iff` do not (`is_SVA_operator`).
There is no case for `sva_not`.  The parameter `limit` is the bound on the
number of matches of a repetition, see `Impl/Matches.lean`.
-/

import SvaToLtl.Spec.Property
import SvaToLtl.Impl.Matches

namespace SvaToLtl

/-- `n_Xes` -/
def nX : Nat → Ltl S → Ltl S
  | 0, p => p
  | n + 1, p => nX n (.X p)

/-- `conjunction` -/
def conjunction : List (Ltl S) → Ltl S
  | [] => .state .tt
  | [p] => p
  | p :: q :: ps => .and p (conjunction (q :: ps))

/-- `disjunction` -/
def disjunction : List (Ltl S) → Ltl S
  | [] => .ff
  | [p] => p
  | p :: q :: ps => .or p (disjunction (q :: ps))

/-- The conjuncts of `ltl`, from cycle `i`. -/
def matchConjuncts : Nat → Match S → List (Ltl S)
  | _, [] => []
  | i, c :: m =>
    if c.isTrue then matchConjuncts (i + 1) m
    else nX i (.state c) :: matchConjuncts (i + 1) m

/-- `ltl` -/
def matchLtl (m : Match S) : Ltl S := conjunction (matchConjuncts 0 m)

/-- `op ∧ X op ∧ ... ∧ X ... X op`, delayed by `lo`. -/
def rangedConjunction (lo hi : Nat) (p : Ltl S) : Ltl S :=
  nX lo (conjunction ((List.range (hi - lo + 1)).map (nX · p)))

/-- `has_temporal_operator` -/
def hasTemporal : Sva S → Bool
  | .state _ => false
  | .not p | .sNot p => hasTemporal p
  | .and p q | .or p q | .implies p q | .iff p q
  | .sImplies p q | .sIff p q => hasTemporal p || hasTemporal q
  | _ => true

/-- An expression without temporal operators, read as an LTL formula. -/
def asLtl : Sva S → Ltl S
  | .state c => .state c
  | .not p | .sNot p => .not (asLtl p)
  | .and p q => .and (asLtl p) (asLtl q)
  | .or p q => .or (asLtl p) (asLtl q)
  | .implies p q | .sImplies p q => .implies (asLtl p) (asLtl q)
  | .iff p q | .sIff p q => .iff (asLtl p) (asLtl q)
  | _ => .ff -- not reached: has temporal operators

/-- The matches that are not ignored. -/
def considered (overlapped : Bool) (ms : List (Match S)) : List (Match S) :=
  ms.filter fun m => !(m.isEmpty && overlapped)

/-- `delay` -/
def matchDelay (overlapped : Bool) (m : Match S) : Nat :=
  m.length + (if overlapped then 0 else 1) - 1

/-- `SVA_to_LTL` -/
def svaToLtl (limit : Nat) : Sva S → Option (Ltl S)
  | .always p => return .G (← svaToLtl limit p)
  | .rangedAlways lo (some hi) p => do
    let rec_ ← svaToLtl limit p
    if lo ≤ hi then return rangedConjunction lo hi rec_ else none
  | .rangedAlways lo none p => return nX lo (.G (← svaToLtl limit p))
  | .sAlways lo hi p => do
    let rec_ ← svaToLtl limit p
    if lo ≤ hi then return rangedConjunction lo hi rec_ else none
  | .sEventually p => return .F (← svaToLtl limit p)
  | .sNexttime p => return .X (← svaToLtl limit p)
  | .nexttime p => return .X (← svaToLtl limit p)
  | .implication o s p => do
    let ms ← sequenceMatches limit s
    let rec_ ← svaToLtl limit p
    return conjunction ((considered o ms).map fun m =>
      .implies (matchLtl m) (nX (matchDelay o m) rec_))
  | .followedBy o s p => do
    let ms ← sequenceMatches limit s
    let rec_ ← svaToLtl limit p
    return disjunction ((considered o ms).map fun m =>
      .and (matchLtl m) (nX (matchDelay o m) rec_))
  | .weak s | .strong s => do
    let ms ← sequenceMatches limit s
    return disjunction ((ms.filter fun m => !m.isEmpty).map matchLtl)
  | .sUntil p q => return .U (← svaToLtl limit p) (← svaToLtl limit q)
  -- strong release with swapped operands
  | .sUntilWith p q => do
    let lhs ← svaToLtl limit p
    let rhs ← svaToLtl limit q
    return .strongR rhs lhs
  | .state c => some (.state c)
  | .sImplies p q =>
    if !hasTemporal (.sImplies p q) then some (asLtl (.sImplies p q)) else do
    let lhs ← svaToLtl limit p
    let rhs ← svaToLtl limit q
    return .implies lhs rhs
  | .sIff p q =>
    if !hasTemporal (.sIff p q) then some (asLtl (.sIff p q)) else do
    let lhs ← svaToLtl limit p
    let rhs ← svaToLtl limit q
    return .iff rhs lhs
  | .sAnd p q => do
    let lhs ← svaToLtl limit p
    let rhs ← svaToLtl limit q
    return .and rhs lhs
  | .sOr p q => do
    let lhs ← svaToLtl limit p
    let rhs ← svaToLtl limit q
    return .or rhs lhs
  | .sNot p => if !hasTemporal p then some (.not (asLtl p)) else none
  -- For these, `return expr` and the recursion give the same formula.
  | .not p => return .not (← svaToLtl limit p)
  | .and p q => return .and (← svaToLtl limit p) (← svaToLtl limit q)
  | .or p q => return .or (← svaToLtl limit p) (← svaToLtl limit q)
  | .implies p q => return .implies (← svaToLtl limit p) (← svaToLtl limit q)
  | .iff p q => return .iff (← svaToLtl limit p) (← svaToLtl limit q)

end SvaToLtl
