/-
Module: Implementation — `LTL_sequence_matches`

Models src/temporal-logic/sva_sequence_match.cpp.  A match is the vector of
the conditions for the letters it consumes (`cond_vector`).  `none` is the
exception `sva_sequence_match_unsupportedt`.

Each repetition may use a different match of the operand.  The loop keeps the
matches of `n` repetitions in `power`, and gives up when there are too many:

    std::vector<sva_sequence_matcht> power = {true_match(0)};
    for(mp_integer n = 0; n <= to; ++n)
    {
      if(n != 0)
      {
        if(power.size() * matches_op.size() > MAX_REPETITION_MATCHES)
          throw sva_sequence_match_unsupportedt{sequence}; // too many
        ... // next_power: concat(match, match_op) for all pairs
      }
      if(n >= from)
        result.insert(result.end(), power.begin(), power.end());
    }

The bound is the parameter `limit` of the model.

The cycle delay is a cross product, without the empty matches:

    for(auto &lhs_match : lhs_matches)
      for(auto &delay_match : delay_matches)
        for(auto &rhs_match : rhs_matches)
        {
          // Drop empty matches, taken care of by rewrite_sva_sequence
          if(lhs_match.empty_match() || rhs_match.empty_match())
            continue;
          // Sequence concatenation is overlapping
          auto new_match =
            overlapping_concat(lhs_match, concat(delay_match, rhs_match));
          ...
        }

CBMC's `conjunction` drops a constant operand; the model keeps `c ∧ true`,
which has the same meaning.
-/

import SvaToLtl.Impl.Rewrite

namespace SvaToLtl

/-- `sva_sequence_matcht` -/
abbrev Match (S : Type) := List (Cond S)

/-- `c == true` -/
def Cond.isTrue : Cond S → Bool
  | .tt => true
  | _ => false

/-- `true_match` -/
def trueMatch (n : Nat) : Match S := List.replicate n .tt

/-- `overlapping_concat`: the last condition of `a` is conjoined with the
first one of `b`.  The empty cases are excluded by the preconditions. -/
def overlappingConcat : Match S → Match S → Match S
  | [], b => b
  | a, [] => a
  | [x], y :: b => (if x.isTrue then y else .and x y) :: b
  | x :: x' :: a, y :: b => x :: overlappingConcat (x' :: a) (y :: b)

/-- The match of `sva_and`: the conditions are conjoined cycle by cycle, up
to the length of the longer match. -/
def zipAnd : Match S → Match S → Match S
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => .and x y :: zipAnd a b

/-- `from, ..., to` -/
def interval (lo hi : Nat) : List Nat :=
  (List.range (hi + 1 - lo)).map (lo + ·)

/-- The values of the loop over a delay range; `none` for `lo:$`. -/
def Range.values : Range → Option (List Nat)
  | .single n => some [n]
  | .bounded lo hi => some (interval lo hi)
  | .unbounded _ => none

/-- The cross product of the cycle delay. -/
def cross (as : List (Match S)) (ds : List Nat) (bs : List (Match S)) :
    List (Match S) :=
  as.flatMap fun a => ds.flatMap fun d => bs.flatMap fun b =>
    if a.isEmpty || b.isEmpty then []
    else [overlappingConcat a (trueMatch d ++ b)]

/-- `power` in `repeat`, after `n` steps -/
def power (limit : Nat) (ms : List (Match S)) : Nat → Option (List (Match S))
  | 0 => some [[]]
  | n + 1 =>
    match power limit ms n with
    | none => none
    | some p =>
      if p.length * ms.length > limit then none
      else some (p.flatMap fun m => ms.map (m ++ ·))

/-- `repeat`: the result of the loop up to `to` -/
def repeatMatches (limit : Nat) (ms : List (Match S)) (from_ : Nat) :
    Nat → Option (List (Match S))
  | 0 => some (if from_ = 0 then [[]] else [])
  | n + 1 =>
    match repeatMatches limit ms from_ n, power limit ms (n + 1) with
    | some r, some p => some (if from_ ≤ n + 1 then r ++ p else r)
    | _, _ => none

/-- `sva_sequence_matches_rec` -/
def matchesRec (limit : Nat) : Seq S → Option (List (Match S))
  | .bool c => some [[c]]
  | .rep s r =>
    match matchesRec limit s, r with
    | some ms, .single n => repeatMatches limit ms n n
    | some ms, .bounded lo hi => repeatMatches limit ms lo hi
    | _, _ => none
  | .delay1 r b =>
    match r.values, matchesRec limit b with
    | some ds, some bs => some (cross [trueMatch 1] ds bs)
    | _, _ => none
  | .delay a r b =>
    match matchesRec limit a, r.values, matchesRec limit b with
    | some as, some ds, some bs => some (cross as ds bs)
    | _, _, _ => none
  | .and a b =>
    match matchesRec limit a, matchesRec limit b with
    | some as, some bs => some (as.flatMap fun x => bs.map (zipAnd x))
    | _, _ => none
  | .or a b =>
    match matchesRec limit a, matchesRec limit b with
    | some as, some bs =>
      if as.isEmpty || bs.isEmpty then none else some (as ++ bs)
    | _, _ => none
  | .throughout c s =>
    match matchesRec limit s with
    | some ms => some (ms.map (·.map (Cond.and c)))
    | none => none

/-- `LTL_sequence_matches` -/
def sequenceMatches (limit : Nat) (s : Seq S) : Option (List (Match S)) :=
  matchesRec limit (rewrite s)

end SvaToLtl
