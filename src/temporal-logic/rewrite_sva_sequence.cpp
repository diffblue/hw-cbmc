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

/// 1800-2017 F.4.3
/// Returns true iff the given SVA sequence admits an empty match.
bool admits_empty(const exprt &expr)
{
  PRECONDITION(expr.type().id() == ID_verilog_sva_sequence);
  PRECONDITION(is_SVA_sequence_operator(expr));

  if(expr.id() == ID_sva_boolean)
    return false; // admits_empty(b) = 0
  else if(expr.id() == ID_sva_cycle_delay)
  {
    auto &cycle_delay = to_sva_cycle_delay_expr(expr);

    if(cycle_delay.from() == 0 && !cycle_delay.is_range())
    {
      // admits_empty((r1 ##0 r2)) = 0
      return false;
    }
    else
    {
      // admits_empty((r1 ##1 r2)) = admits_empty(r1) && admits_empty(r2)
      return cycle_delay.lhs().is_not_nil() &&
             admits_empty(cycle_delay.lhs()) && admits_empty(cycle_delay.rhs());
    }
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
    return admits_empty(first_match_expr.lhs()) &&
           admits_empty(first_match_expr.rhs());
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

/// Computes the delay of (empty ##n seq), which is (##(n-1) seq) for n > 0,
/// for the delay n of the given cycle delay, which may be a singleton, a
/// range, or unbounded.  For a range ##[m:n], this is the union over the
/// delays in the range, i.e., ##[max(m,1)-1:n-1].
/// Returns the new 'from' and 'to', where 'to' is nil for a singleton.
/// Returns {} if there is no match, i.e., for ##0.
static std::optional<std::pair<constant_exprt, exprt>>
shift_delay(const sva_cycle_delay_exprt &cycle_delay)
{
  auto from = numeric_cast_v<mp_integer>(cycle_delay.from());
  DATA_INVARIANT(from >= 0, "delay must not be negative");

  if(!cycle_delay.is_range())
  {
    if(from == 0)
      return {};

    return std::pair<constant_exprt, exprt>{
      from_integer(from - 1, cycle_delay.from().type()), nil_exprt{}};
  }

  auto new_from = from_integer(
    from == 0 ? mp_integer{0} : from - 1, cycle_delay.from().type());

  if(cycle_delay.is_unbounded())
    return std::pair<constant_exprt, exprt>{
      new_from, cycle_delay.operands()[2]};

  auto to = numeric_cast_v<mp_integer>(cycle_delay.to());
  DATA_INVARIANT(to >= from, "##[a:b] must have a<=b");

  if(to == 0)
    return {};

  return std::pair<constant_exprt, exprt>{
    new_from, from_integer(to - 1, cycle_delay.to().type())};
}

exprt rewrite_sva_sequence(exprt expr)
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
    auto &cycle_delay_expr = to_sva_cycle_delay_expr(expr);

    bool lhs_admits_empty = cycle_delay_expr.lhs().is_not_nil() &&
                            admits_empty(cycle_delay_expr.lhs());

    bool rhs_admits_empty = admits_empty(cycle_delay_expr.rhs());

    // apply recursively to operands
    if(cycle_delay_expr.lhs().is_not_nil())
      cycle_delay_expr.lhs() = rewrite_sva_sequence(cycle_delay_expr.lhs());

    cycle_delay_expr.rhs() = rewrite_sva_sequence(cycle_delay_expr.rhs());

    // consider empty match cases
    if(!lhs_admits_empty && !rhs_admits_empty)
      return cycle_delay_expr;

    // 1800-2017 16.9.2: for a delay of n > 0 cycles, an empty match on one
    // side turns ##n into ##(n-1), and ##0 does not result in a match.
    // For a range, this applies to each delay in the range.
    auto shifted_opt = shift_delay(cycle_delay_expr);

    if(!shifted_opt.has_value())
      return cycle_delay_expr; // ##0

    auto &[shifted_from, shifted_to] = shifted_opt.value();

    // The union of the match without empty matches and the alternatives
    // for the empty matches of the operands.
    exprt result = cycle_delay_expr;

    if(lhs_admits_empty)
    {
      // (empty ##n seq) is (##(n-1) seq)
      auto empty_match_case = sva_cycle_delay_exprt{
        nil_exprt{}, shifted_from, shifted_to, cycle_delay_expr.rhs()};
      result = sva_or_exprt{empty_match_case, result, expr.type()};
    }

    if(rhs_admits_empty)
    {
      // (seq ##n empty) is (seq ##(n-1) `true)
      auto empty_match_case = sva_cycle_delay_exprt{
        cycle_delay_expr.lhs(),
        shifted_from,
        shifted_to,
        sva_boolean_exprt{true_exprt{}, expr.type()}};
      result = sva_or_exprt{empty_match_case, result, expr.type()};
    }

    return result;
  }
  else if(expr.id() == ID_sva_sequence_repetition_star)
  {
    auto &repetition_expr = to_sva_sequence_repetition_star_expr(expr);

    // Any of the repetitions may be empty, and the rewritten f no longer
    // has the empty match.  Hence, f [*m:$] g ---> f [*1:$] g
    if(
      repetition_expr.is_unbounded() && repetition_expr.from() != 0 &&
      repetition_expr.from() != 1 && admits_empty(repetition_expr.op()))
    {
      repetition_expr.from() = from_integer(1, repetition_expr.from().type());
    }

    repetition_expr.op() = rewrite_sva_sequence(repetition_expr.op());

    if(repetition_expr.is_empty_match())
    {
      // Empty match. Leave as is. Now denotes "no match".
    }
    else if(!repetition_expr.repetitions_given())
    {
      // f [*] g    ---> f [*1:$] g
      repetition_expr = sva_sequence_repetition_star_exprt{
        repetition_expr.op(),
        from_integer(1, integer_typet{}),
        infinity_exprt{integer_typet{}}};
    }
    else if(
      repetition_expr.is_bounded_range() && repetition_expr.from() == 0 &&
      repetition_expr.to() == 0)
    {
      // f [*0:0]   ---> f [*0]
      repetition_expr = sva_sequence_repetition_star_exprt{
        repetition_expr.op(), repetition_expr.from()};
    }
    else if(repetition_expr.is_range() && repetition_expr.from() == 0)
    {
      // f [*0:x] g ---> f [*1:x] g
      repetition_expr.from() = from_integer(1, repetition_expr.from().type());
    }

    return repetition_expr;
  }
  else if(expr.id() == ID_sva_sequence_repetition_plus)
  {
    auto &repetition_expr = to_sva_sequence_repetition_plus_expr(expr);
    repetition_expr.op() = rewrite_sva_sequence(repetition_expr.op());
    return repetition_expr;
  }
  else if(expr.id() == ID_sva_and)
  {
    auto &and_expr = to_sva_and_expr(expr);

    const bool lhs_admits_empty = admits_empty(and_expr.lhs());
    const bool rhs_admits_empty = admits_empty(and_expr.rhs());

    auto lhs = rewrite_sva_sequence(and_expr.lhs());
    auto rhs = rewrite_sva_sequence(and_expr.rhs());

    exprt result = sva_and_exprt{lhs, rhs, expr.type()};

    // 1800-2017 16.9.5: the match ends with the operand that completes
    // last, and hence, (empty and seq) is seq.
    if(lhs_admits_empty)
      result = sva_or_exprt{std::move(result), rhs, expr.type()};

    if(rhs_admits_empty)
      result = sva_or_exprt{std::move(result), lhs, expr.type()};

    return result;
  }
  else if(
    expr.id() == ID_sva_sequence_within &&
    admits_empty(to_sva_sequence_within_expr(expr).lhs()))
  {
    // 1800-2017 F.3.4.2.4: (r1 within r2) is
    // ((1[*0:$] ##1 r1 ##1 1[*0:$]) intersect r2), which is r2 if r1
    // admits the empty match.
    return rewrite_sva_sequence(to_sva_sequence_within_expr(expr).rhs());
  }
  else if(
    expr.id() == ID_sva_or || expr.id() == ID_sva_sequence_intersect ||
    expr.id() == ID_sva_sequence_within)
  {
    // All operands are sequences
    for(auto &op : expr.operands())
      op = rewrite_sva_sequence(op);
    return expr;
  }
  else if(expr.id() == ID_sva_sequence_first_match)
  {
    auto &first_match = to_sva_sequence_first_match_expr(expr);
    first_match.sequence() = rewrite_sva_sequence(first_match.sequence());
    return first_match;
  }
  else if(expr.id() == ID_sva_cycle_delay_star)
  {
    // ##[*] is ##[0:$], which has the empty match rules of ##n.
    return rewrite_sva_sequence(to_sva_cycle_delay_star_expr(expr).lower());
  }
  else if(expr.id() == ID_sva_cycle_delay_plus)
  {
    // ##[+] is ##[1:$], which has the empty match rules of ##n.
    return rewrite_sva_sequence(to_sva_cycle_delay_plus_expr(expr).lower());
  }
  else if(expr.id() == ID_sva_sequence_throughout)
  {
    auto &throughout = to_sva_sequence_throughout_expr(expr);
    throughout.sequence() = rewrite_sva_sequence(throughout.sequence());
    return expr;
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
