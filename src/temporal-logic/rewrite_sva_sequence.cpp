/*******************************************************************\

Module: Rewrite SVA Sequences

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "rewrite_sva_sequence.h"

#include <util/arith_tools.h>
#include <util/mathematical_types.h>

#include <verilog/sva_expr.h>

#include "temporal_logic.h"

#include <optional>
#include <vector>

/// 1800-2017 F.4.3
/// Returns true iff the given SVA sequence admits an empty match.
// Lean model, in lean/sva_to_ltl/SvaToLtl:
//   Impl/Rewrite.lean: admitsEmpty
// Lean theorems:
//   Proof/Rewrite.lean: admitsEmpty_iff
bool admits_empty(const exprt &expr)
{
  PRECONDITION(expr.type().id() == ID_verilog_sva_sequence);
  PRECONDITION(is_SVA_sequence_operator(expr));

  if(expr.id() == ID_sva_boolean)
    return false; // admits_empty(b) = 0
  else if(expr.id() == ID_sva_cycle_delay)
  {
    auto &cycle_delay = to_sva_cycle_delay_expr(expr);

    // admits_empty((r1 ##0 r2)) = 0
    // admits_empty((r1 ##1 r2)) = admits_empty(r1) && admits_empty(r2)
    // For n > 1, (empty ##n empty) is (##(n-1) empty), which has length n-1.
    const auto from = numeric_cast_v<mp_integer>(cycle_delay.from());

    const bool includes_one =
      !cycle_delay.is_range()
        ? from == 1
        : from <= 1 && (cycle_delay.is_unbounded() ||
                        numeric_cast_v<mp_integer>(cycle_delay.to()) >= 1);

    return includes_one && cycle_delay.lhs().is_not_nil() &&
           admits_empty(cycle_delay.lhs()) && admits_empty(cycle_delay.rhs());
  }
  else if(expr.id() == ID_sva_cycle_delay_star)
  {
    auto &cycle_delay = to_sva_cycle_delay_star_expr(expr);

    return cycle_delay.lhs().is_not_nil() && admits_empty(cycle_delay.lhs()) &&
           admits_empty(cycle_delay.rhs());
  }
  else if(expr.id() == ID_sva_cycle_delay_plus)
  {
    auto &cycle_delay = to_sva_cycle_delay_plus_expr(expr);

    return cycle_delay.lhs().is_not_nil() && admits_empty(cycle_delay.lhs()) &&
           admits_empty(cycle_delay.rhs());
  }
  else if(expr.id() == ID_sva_or)
  {
    // admits_empty((r1 or r2)) = admits_empty(r1) || admits_empty(r2)
    auto &or_expr = to_sva_or_expr(expr);
    return admits_empty(or_expr.lhs()) || admits_empty(or_expr.rhs());
  }
  else if(expr.id() == ID_sva_sequence_intersect)
  {
    // admits_empty((r1 intersect r2)) = admits_empty(r1) && admits_empty(r2)
    auto &intersect_expr = to_sva_sequence_intersect_expr(expr);
    return admits_empty(intersect_expr.lhs()) &&
           admits_empty(intersect_expr.rhs());
  }
  else if(expr.id() == ID_sva_sequence_first_match)
  {
    // admits_empty(first_match(r)) = admits_empty(r)
    auto &first_match_expr = to_sva_sequence_first_match_expr(expr);
    return admits_empty(first_match_expr.sequence());
  }
  else if(expr.id() == ID_sva_and)
  {
    // admits_empty((r1 and r2)) = admits_empty(r1) && admits_empty(r2)
    auto &and_expr = to_sva_and_expr(expr);
    return admits_empty(and_expr.lhs()) && admits_empty(and_expr.rhs());
  }
  else if(expr.id() == ID_sva_sequence_throughout)
  {
    // admits_empty(e throughout r) = admits_empty(r)
    auto &throughout_expr = to_sva_sequence_throughout_expr(expr);
    return admits_empty(throughout_expr.sequence());
  }
  else if(expr.id() == ID_sva_sequence_within)
  {
    // admits_empty((r1 within r2)) = admits_empty(r1) && admits_empty(r2)
    auto &within_expr = to_sva_sequence_within_expr(expr);
    return admits_empty(within_expr.lhs()) && admits_empty(within_expr.rhs());
  }
  else if(expr.id() == ID_sva_sequence_repetition_star)
  {
    // admits_empty(r[*0]) = 1
    // admits_empty(r[*1:$]) = admits_empty(r)
    auto &repetition_expr = to_sva_sequence_repetition_star_expr(expr);
    if(!repetition_expr.repetitions_given())
    {
      // s[*], same as s[0:$]
      return true;
    }
    else if(repetition_expr.is_range())
    {
      if(repetition_expr.from() == 0)
        return true;
      else
        return admits_empty(repetition_expr.op());
    }
    else // singleton
    {
      DATA_INVARIANT(
        repetition_expr.is_singleton(),
        "repetition must be singleton if not range");
      if(repetition_expr.repetitions() == 0)
        return true;
      else
        return admits_empty(repetition_expr.op());
    }
  }
  else if(expr.id() == ID_sva_sequence_repetition_plus)
  {
    // r[+] is r[*1:$], and admits_empty(r[*1:$]) = admits_empty(r)
    return admits_empty(to_sva_sequence_repetition_plus_expr(expr).op());
  }
  else if(
    expr.id() == ID_sva_sequence_goto_repetition ||
    expr.id() == ID_sva_sequence_non_consecutive_repetition)
  {
    return false;
  }
  else
  {
    DATA_INVARIANT(false, "unexpected SVA sequence: " + expr.id_string());
  }
}

/// Subtracts k from the delays of the given cycle delay, which may be a
/// singleton, a range, or unbounded, where the delays less than k are
/// dropped.  Returns the new 'from' and 'to', where 'to' is nil for a
/// singleton.  Returns {} if no delay is left.
static std::optional<std::pair<constant_exprt, exprt>>
shift_delay(const sva_cycle_delay_exprt &cycle_delay, const mp_integer &k)
{
  auto from = numeric_cast_v<mp_integer>(cycle_delay.from());
  DATA_INVARIANT(from >= 0, "delay must not be negative");

  if(!cycle_delay.is_range())
  {
    if(from < k)
      return {};

    return std::pair<constant_exprt, exprt>{
      from_integer(from - k, cycle_delay.from().type()), nil_exprt{}};
  }

  auto new_from = from_integer(
    from < k ? mp_integer{0} : from - k, cycle_delay.from().type());

  if(cycle_delay.is_unbounded())
    return std::pair<constant_exprt, exprt>{
      new_from, cycle_delay.operands()[2]};

  auto to = numeric_cast_v<mp_integer>(cycle_delay.to());
  DATA_INVARIANT(to >= from, "##[a:b] must have a<=b");

  if(to < k)
    return {};

  return std::pair<constant_exprt, exprt>{
    new_from, from_integer(to - k, cycle_delay.to().type())};
}

/// The union of the matches of the given sequences, or {} if there are none.
static std::optional<exprt>
sequence_union(std::vector<exprt> alternatives, const typet &type)
{
  if(alternatives.empty())
    return {};

  exprt result = std::move(alternatives.front());

  for(std::size_t i = 1; i < alternatives.size(); i++)
    result = sva_or_exprt{std::move(result), std::move(alternatives[i]), type};

  return result;
}

/// Returns a sequence whose matches are the non-empty matches of the given
/// sequence, or {} if there are none.  No subexpression of the result
/// admits an empty match.
// Lean model, in lean/sva_to_ltl/SvaToLtl:
//   Impl/Rewrite.lean: nonEmptyMatches
// Lean theorems:
//   Proof/Rewrite.lean: tight_nonEmptyMatches, nonEmptyMatches_ready
static std::optional<exprt> non_empty_matches(exprt expr)
{
  PRECONDITION(expr.type().id() == ID_verilog_sva_sequence);
  PRECONDITION(is_SVA_sequence_operator(expr));

  if(expr.id() == ID_sva_cycle_delay)
  {
    // 1800-2017 16.9.2.1
    // - (empty ##0 seq) does not result in a match.
    // - (seq ##0 empty) does not result in a match.
    // - (empty ##n seq), where n is greater than 0, is equivalent to (##(n-1) seq).
    // - (seq ##n empty), where n is greater than 0, is equivalent to (seq ##(n-1) `true).
    // For a range, this applies to each delay in the range.
    auto &cycle_delay = to_sva_cycle_delay_expr(expr);

    const bool has_lhs = cycle_delay.lhs().is_not_nil();
    const bool lhs_admits_empty = has_lhs && admits_empty(cycle_delay.lhs());
    const bool rhs_admits_empty = admits_empty(cycle_delay.rhs());

    const auto lhs =
      has_lhs ? non_empty_matches(cycle_delay.lhs()) : nil_exprt{};
    const auto rhs = non_empty_matches(cycle_delay.rhs());
    const auto true_sequence = sva_boolean_exprt{true_exprt{}, expr.type()};

    // The union of the matches without empty matches of the operands and
    // the alternatives for the empty matches of the operands.
    std::vector<exprt> alternatives;

    if(rhs_admits_empty && lhs.has_value())
    {
      // (seq ##n empty) is (seq ##(n-1) `true)
      if(auto shifted = shift_delay(cycle_delay, 1))
        alternatives.push_back(sva_cycle_delay_exprt{
          *lhs, shifted->first, shifted->second, true_sequence});
    }

    if(lhs_admits_empty && rhs.has_value())
    {
      // (empty ##n seq) is (##(n-1) seq)
      if(auto shifted = shift_delay(cycle_delay, 1))
        alternatives.push_back(sva_cycle_delay_exprt{
          nil_exprt{}, shifted->first, shifted->second, *rhs});
    }

    if(lhs_admits_empty && rhs_admits_empty)
    {
      // (empty ##n empty) is (##(n-1) empty), which is (##(n-2) `true) for
      // n > 1.  For n = 1, this is the empty match.
      if(auto shifted = shift_delay(cycle_delay, 2))
        alternatives.push_back(sva_cycle_delay_exprt{
          nil_exprt{}, shifted->first, shifted->second, true_sequence});
    }

    if(lhs.has_value() && rhs.has_value())
    {
      cycle_delay.lhs() = *lhs;
      cycle_delay.rhs() = *rhs;
      alternatives.push_back(cycle_delay);
    }

    return sequence_union(std::move(alternatives), expr.type());
  }
  else if(expr.id() == ID_sva_sequence_repetition_star)
  {
    auto &repetition = to_sva_sequence_repetition_star_expr(expr);

    if(
      repetition.is_empty_match() ||
      (repetition.is_bounded_range() && repetition.to() == 0))
      return {}; // [*0], [*0:0]

    const bool op_admits_empty = admits_empty(repetition.op());

    auto op = non_empty_matches(repetition.op());

    if(!op.has_value())
      return {};

    repetition.op() = std::move(*op);

    const auto one = from_integer(1, integer_typet{});

    if(!repetition.repetitions_given())
    {
      // f [*]      ---> f [*1:$]
      return sva_sequence_repetition_star_exprt{
        repetition.op(), one, infinity_exprt{integer_typet{}}};
    }
    else if(repetition.is_range())
    {
      // f [*0:x]   ---> f [*1:x]
      // If f admits an empty match, then any of the repetitions may be
      // empty, and f [*m:x] ---> f [*1:x].
      if(repetition.from() == 0 || op_admits_empty)
        repetition.from() = from_integer(1, repetition.from().type());
    }
    else if(op_admits_empty && repetition.repetitions() != 1)
    {
      // Likewise, f [*n] ---> f [*1:n]
      return sva_sequence_repetition_star_exprt{
        repetition.op(), one, repetition.repetitions()};
    }

    return repetition;
  }
  else if(expr.id() == ID_sva_sequence_repetition_plus)
  {
    auto &repetition = to_sva_sequence_repetition_plus_expr(expr);
    auto op = non_empty_matches(repetition.op());
    if(!op.has_value())
      return {};
    repetition.op() = std::move(*op);
    return repetition;
  }
  else if(expr.id() == ID_sva_or)
  {
    std::vector<exprt> alternatives;

    for(auto &op : expr.operands())
      if(auto op_matches = non_empty_matches(op))
        alternatives.push_back(std::move(*op_matches));

    return sequence_union(std::move(alternatives), expr.type());
  }
  else if(expr.id() == ID_sva_and)
  {
    // The matches of (r1 and r2) have the length of the longer one of the
    // matches of r1 and r2.  Hence, (empty and seq) is seq.
    auto &and_expr = to_sva_and_expr(expr);

    const bool lhs_admits_empty = admits_empty(and_expr.lhs());
    const bool rhs_admits_empty = admits_empty(and_expr.rhs());
    const auto lhs = non_empty_matches(and_expr.lhs());
    const auto rhs = non_empty_matches(and_expr.rhs());

    std::vector<exprt> alternatives;

    if(lhs_admits_empty && rhs.has_value())
      alternatives.push_back(*rhs);

    if(rhs_admits_empty && lhs.has_value())
      alternatives.push_back(*lhs);

    if(lhs.has_value() && rhs.has_value())
    {
      and_expr.lhs() = *lhs;
      and_expr.rhs() = *rhs;
      alternatives.push_back(and_expr);
    }

    return sequence_union(std::move(alternatives), expr.type());
  }
  else if(expr.id() == ID_sva_sequence_intersect)
  {
    // The matches of the operands have the same length.
    auto &intersect = to_sva_sequence_intersect_expr(expr);
    auto lhs = non_empty_matches(intersect.lhs());
    auto rhs = non_empty_matches(intersect.rhs());
    if(!lhs.has_value() || !rhs.has_value())
      return {};
    intersect.lhs() = std::move(*lhs);
    intersect.rhs() = std::move(*rhs);
    return intersect;
  }
  else if(expr.id() == ID_sva_sequence_within)
  {
    // 1800-2017 F.3.4.2.4: (r1 within r2) is
    // ((1[*0:$] ##1 r1 ##1 1[*0:$]) intersect r2).
    // The empty match is within every match of r2.
    auto &within = to_sva_sequence_within_expr(expr);
    auto rhs = non_empty_matches(within.rhs());
    if(!rhs.has_value())
      return {};
    if(admits_empty(within.lhs()))
      return rhs;
    auto lhs = non_empty_matches(within.lhs());
    if(!lhs.has_value())
      return {};
    within.lhs() = std::move(*lhs);
    within.rhs() = std::move(*rhs);
    return within;
  }
  else if(expr.id() == ID_sva_sequence_first_match)
  {
    // The empty match is a prefix of every other match, and hence the only
    // first match, if there is one.
    auto &first_match = to_sva_sequence_first_match_expr(expr);
    if(admits_empty(first_match.sequence()))
      return {};
    auto sequence = non_empty_matches(first_match.sequence());
    if(!sequence.has_value())
      return {};
    first_match.sequence() = std::move(*sequence);
    return first_match;
  }
  else if(expr.id() == ID_sva_cycle_delay_star)
  {
    // ##[*] is ##[0:$], which has the empty match rules of ##n.
    return non_empty_matches(to_sva_cycle_delay_star_expr(expr).lower());
  }
  else if(expr.id() == ID_sva_cycle_delay_plus)
  {
    // ##[+] is ##[1:$], which has the empty match rules of ##n.
    return non_empty_matches(to_sva_cycle_delay_plus_expr(expr).lower());
  }
  else if(expr.id() == ID_sva_sequence_throughout)
  {
    auto &throughout = to_sva_sequence_throughout_expr(expr);
    auto sequence = non_empty_matches(throughout.sequence());
    if(!sequence.has_value())
      return {};
    throughout.sequence() = std::move(*sequence);
    return throughout;
  }
  else if(
    expr.id() == ID_sva_sequence_goto_repetition ||
    expr.id() == ID_sva_sequence_non_consecutive_repetition)
  {
    // these take a Boolean as argument, not a sequence
    return expr;
  }
  else if(expr.id() == ID_sva_boolean)
  {
    return expr;
  }
  else
  {
    DATA_INVARIANT(false, "unexpected SVA sequence: " + expr.id_string());
  }
}

// Lean model, in lean/sva_to_ltl/SvaToLtl:
//   Impl/Rewrite.lean: rewrite
// Lean theorems:
//   Proof/Rewrite.lean: tight_rewrite
exprt rewrite_sva_sequence(exprt expr)
{
  const auto type = expr.type();

  std::vector<exprt> alternatives;

  if(admits_empty(expr))
  {
    // 1[*0]
    alternatives.push_back(sva_sequence_repetition_star_exprt{
      sva_boolean_exprt{true_exprt{}, type}, from_integer(0, integer_typet{})});
  }

  if(auto non_empty = non_empty_matches(std::move(expr)))
    alternatives.push_back(std::move(*non_empty));

  // no match at all is the same as 'false'
  return sequence_union(std::move(alternatives), type)
    .value_or(sva_boolean_exprt{false_exprt{}, type});
}
