/*******************************************************************\

Module: SVA Sequence Matches

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "sva_sequence_match.h"

#include <util/arith_tools.h>
#include <util/std_expr.h>

#include <verilog/sva_expr.h>

#include "rewrite_sva_sequence.h"

sva_sequence_matcht sva_sequence_matcht::true_match(const mp_integer &n)
{
  auto n_size_t = numeric_cast_v<std::size_t>(n);
  return sva_sequence_matcht{std::vector<exprt>(n_size_t, true_exprt{})};
}

// nonoverlapping concatenation
sva_sequence_matcht concat(sva_sequence_matcht a, const sva_sequence_matcht &b)
{
  a.cond_vector.insert(
    a.cond_vector.end(), b.cond_vector.begin(), b.cond_vector.end());
  return a;
}

// Bound on the number of matches of a repetition, which may grow
// exponentially in the number of repetitions.
static const std::size_t MAX_REPETITION_MATCHES = 10000;

// The matches of from, ..., to repetitions.  Each repetition may use a
// different match of the operand.
// Lean model, in lean/sva_to_ltl/SvaToLtl:
//   Impl/Matches.lean: power, repeatMatches
// Lean theorems:
//   Proof/Matches.lean: denotes_repeatMatches
static std::vector<sva_sequence_matcht> repeat(
  const std::vector<sva_sequence_matcht> &matches_op,
  const mp_integer &from,
  const mp_integer &to,
  const exprt &sequence)
{
  std::vector<sva_sequence_matcht> result;

  // the matches of n repetitions; zero repetitions are the empty match
  std::vector<sva_sequence_matcht> power = {sva_sequence_matcht::true_match(0)};

  for(mp_integer n = 0; n <= to; ++n)
  {
    if(n != 0)
    {
      if(power.size() * matches_op.size() > MAX_REPETITION_MATCHES)
        throw sva_sequence_match_unsupportedt{sequence}; // too many

      std::vector<sva_sequence_matcht> next_power;
      next_power.reserve(power.size() * matches_op.size());
      for(auto &match : power)
        for(auto &match_op : matches_op)
          next_power.push_back(concat(match, match_op));
      power = std::move(next_power);
    }

    if(n >= from)
      result.insert(result.end(), power.begin(), power.end());
  }

  return result;
}

// overlapping concatenation
sva_sequence_matcht
overlapping_concat(sva_sequence_matcht a, sva_sequence_matcht b)
{
  PRECONDITION(!a.empty_match());
  PRECONDITION(!b.empty_match());
  auto a_last = a.cond_vector.back();
  a.cond_vector.pop_back();
  if(a_last != true)
    b.cond_vector.front() = conjunction({a_last, b.cond_vector.front()});
  return concat(std::move(a), b);
}

// Lean model, in lean/sva_to_ltl/SvaToLtl:
//   Impl/Matches.lean: matchesRec
// Lean theorems:
//   Proof/Matches.lean: denotes_matchesRec
std::vector<sva_sequence_matcht> sva_sequence_matches_rec(const exprt &sequence)
{
  if(sequence.id() == ID_sva_boolean)
  {
    // atomic proposition
    return {sva_sequence_matcht{to_sva_boolean_expr(sequence).op()}};
  }
  else if(sequence.id() == ID_sva_sequence_repetition_star) // [*n], [*n:m]
  {
    auto &repetition = to_sva_sequence_repetition_star_expr(sequence);
    auto matches_op = sva_sequence_matches_rec(repetition.op());

    if(!repetition.repetitions_given() || repetition.is_unbounded())
      throw sva_sequence_match_unsupportedt{sequence}; // [*], [*n:$]

    if(repetition.is_range()) // [*n:m]
    {
      return repeat(
        matches_op,
        numeric_cast_v<mp_integer>(repetition.from()),
        numeric_cast_v<mp_integer>(repetition.to()),
        sequence);
    }
    else // [*n]
    {
      auto n = numeric_cast_v<mp_integer>(repetition.repetitions());
      return repeat(matches_op, n, n, sequence);
    }
  }
  else if(sequence.id() == ID_sva_cycle_delay)
  {
    auto &delay = to_sva_cycle_delay_expr(sequence);

    // These have an optional LHS and a RHS.
    std::vector<sva_sequence_matcht> lhs_matches;

    if(delay.lhs().is_nil())
    {
      // If the LHS is not given, it's equivalent to 'true'.
      lhs_matches = {sva_sequence_matcht::true_match(1)};
    }
    else
    {
      lhs_matches = sva_sequence_matches_rec(delay.lhs());
    }

    // The delay in between lhs and rhs
    std::vector<sva_sequence_matcht> delay_matches;

    auto from_int = numeric_cast_v<mp_integer>(delay.from());

    if(!delay.is_range()) // f ##n g
    {
      delay_matches = {sva_sequence_matcht::true_match(from_int)};
    }
    else if(delay.is_unbounded()) // f ##[from:$] g
    {
      throw sva_sequence_match_unsupportedt{sequence}; // can't encode
    }
    else // f ##[from:to] g
    {
      auto to_int = numeric_cast_v<mp_integer>(delay.to());

      for(mp_integer i = from_int; i <= to_int; ++i)
        delay_matches.push_back(sva_sequence_matcht::true_match(i));
    }

    // now do RHS
    auto rhs_matches = sva_sequence_matches_rec(delay.rhs());

    // cross product lhs x delay x rhs
    std::vector<sva_sequence_matcht> result;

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
          CHECK_RETURN(
            new_match.length() ==
            lhs_match.length() + delay_match.length() + rhs_match.length() - 1);
          result.push_back(std::move(new_match));
        }

    return result;
  }
  else if(sequence.id() == ID_sva_and)
  {
    // IEEE 1800-2017 16.9.5
    // 1. Both operands must match.
    // 2. Both sequences start at the same time.
    // 3. The end time of the composite sequence is
    //    the end time of the operand sequence that completes last.
    auto &and_expr = to_sva_and_expr(sequence);
    auto matches_lhs = sva_sequence_matches_rec(and_expr.lhs());
    auto matches_rhs = sva_sequence_matches_rec(and_expr.rhs());

    std::vector<sva_sequence_matcht> result;

    for(auto &match_lhs : matches_lhs)
      for(auto &match_rhs : matches_rhs)
      {
        std::vector<exprt> cond_vector;
        auto new_length = std::max(match_lhs.length(), match_rhs.length());
        cond_vector.resize(new_length);
        for(std::size_t i = 0; i < new_length; i++)
        {
          exprt::operandst conjuncts;
          if(i < match_lhs.cond_vector.size())
            conjuncts.push_back(match_lhs.cond_vector[i]);

          if(i < match_rhs.cond_vector.size())
            conjuncts.push_back(match_rhs.cond_vector[i]);

          cond_vector[i] = conjunction(conjuncts);
        }

        result.emplace_back(std::move(cond_vector));
      }

    return result;
  }
  else if(sequence.id() == ID_sva_or)
  {
    // IEEE 1800-2017 16.9.7
    // The set of matches of a or b is the set union of the matches of a
    // and the matches of b.
    std::vector<sva_sequence_matcht> result;

    for(auto &op : to_sva_or_expr(sequence).operands())
    {
      auto op_matches = sva_sequence_matches_rec(op);
      if(op_matches.empty())
        throw sva_sequence_match_unsupportedt{sequence}; // not supported
      for(auto &match : op_matches)
        result.push_back(std::move(match));
    }

    return result;
  }
  else if(sequence.id() == ID_sva_sequence_throughout)
  {
    // IEEE 1800-2017 16.9.9
    // The matches of the sequence for which the condition holds in every
    // cycle of the match.
    auto &throughout = to_sva_sequence_throughout_expr(sequence);
    auto matches = sva_sequence_matches_rec(throughout.sequence());

    for(auto &match : matches)
      for(auto &cond : match.cond_vector)
        cond = conjunction({throughout.lhs(), cond});

    return matches;
  }
  else
  {
    throw sva_sequence_match_unsupportedt{sequence}; // not supported
  }
}

// Lean model, in lean/sva_to_ltl/SvaToLtl:
//   Impl/Matches.lean: sequenceMatches
// Lean theorems:
//   Proof/Matches.lean: sequenceMatches_exact
std::vector<sva_sequence_matcht> LTL_sequence_matches(const exprt &sequence)
{
  // rewrite, then do recursion
  auto rewritten = rewrite_sva_sequence(sequence);
  return sva_sequence_matches_rec(rewritten);
}
