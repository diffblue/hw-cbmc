/*******************************************************************\

Module: System Verilog Asssertion Expressions

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "sva_expr.h"

#include <util/arith_tools.h>
#include <util/mathematical_types.h>

exprt sva_iff_exprt::implications() const
{
  return sva_and_exprt{
    sva_implies_exprt{lhs(), rhs()}, sva_implies_exprt{rhs(), lhs()}, type()};
}

exprt sva_ranged_s_eventually_exprt::lower() const
{
  PRECONDITION(is_unbounded());

  // 1800-2017 F.3.4.3.9:
  // s_eventually [m:$] p --> s_nexttime[m] s_eventually p, for m > 0
  // s_eventually [0:$] p is s_eventually p
  // The type is preserved, as it may have been changed to bool.
  auto s_eventually = sva_s_eventually_exprt{op()};
  s_eventually.type() = type();

  if(from().is_zero())
    return std::move(s_eventually);

  auto s_nexttime =
    sva_indexed_s_nexttime_exprt{from(), std::move(s_eventually)};
  s_nexttime.type() = type();
  return std::move(s_nexttime);
}

exprt sva_cycle_delay_plus_exprt::lower() const
{
  // same as ##[1:$]
  return sva_cycle_delay_exprt{
    lhs(),
    from_integer(1, integer_typet{}),
    exprt{ID_infinity, integer_typet{}},
    rhs()};
}

exprt sva_cycle_delay_star_exprt::lower() const
{
  // same as ##[0:$]
  return sva_cycle_delay_exprt{
    lhs(),
    from_integer(0, integer_typet{}),
    exprt{ID_infinity, integer_typet{}},
    rhs()};
}

exprt sva_case_exprt::lower() const
{
  auto &case_items = this->case_items();

  // The default item, if any, applies when none of the patterns match,
  // irrespective of its position among the case items.  Without a
  // default, the case property is true when no pattern matches.
  exprt result = true_exprt{};

  for(auto &case_item : case_items)
    if(case_item.is_default())
      result = case_item.result();

  // Build the if-then-else chain from the last item to the first,
  // skipping the default.
  for(auto it = case_items.rbegin(); it != case_items.rend(); ++it)
  {
    if(it->is_default())
      continue;

    exprt::operandst disjuncts;
    disjuncts.reserve(it->patterns().size());

    for(auto &pattern : it->patterns())
    {
      disjuncts.push_back(equal_exprt{
        typecast_exprt::conditional_cast(case_op(), pattern.type()), pattern});
    }

    result = if_exprt{disjunction(disjuncts), it->result(), std::move(result)};
  }

  return result;
}

exprt sva_sequence_repetition_plus_exprt::lower() const
{
  // [+] is the same as [*1:$]
  return sva_sequence_repetition_star_exprt{
    op(), from_integer(1, integer_typet{}), infinity_exprt{integer_typet{}}};
}

exprt sva_sequence_repetition_star_exprt::lower() const
{
  PRECONDITION(
    op().type().id() == ID_bool || op().type().id() == ID_verilog_sva_sequence);

  if(!repetitions_given())
  {
    // op[*] is the same as op[*0:$]
    return sva_sequence_repetition_star_exprt{
      op(), from_integer(0, integer_typet{}), infinity_exprt{integer_typet{}}};
  }
  else if(is_empty_match())
  {
    // [*0] is a special case, denoting the empty match
    PRECONDITION(false);
  }
  else if(!is_range())
  {
    // expand x[*n] into x ##1 x ##1 ...
    auto n = numeric_cast_v<mp_integer>(repetitions());
    PRECONDITION(n >= 1);

    exprt result = op();

    for(; n >= 2; --n)
    {
      result = sva_cycle_delay_exprt{
        std::move(result), from_integer(1, integer_typet{}), nil_exprt{}, op()};
    }

    return result;
  }
  else if(is_unbounded())
  {
    PRECONDITION(false);
  }
  else // bounded range
  {
    // expand x[*a:b] into x[*a] or x[*a+1] or ... or x[*b]
    auto from_int = numeric_cast_v<mp_integer>(from());
    auto to_int = numeric_cast_v<mp_integer>(to());

    DATA_INVARIANT(from_int >= 0, "number of repetitions must not be negative");
    DATA_INVARIANT(
      to_int >= from_int, "number of repetitions must be interval");

    exprt result = sva_sequence_repetition_star_exprt{op(), from()};

    for(mp_integer n = from_int + 1; n <= to_int; ++n)
    {
      auto n_expr = from_integer(n, integer_typet{});
      result = sva_or_exprt{
        std::move(result),
        sva_sequence_repetition_star_exprt{op(), n_expr},
        verilog_sva_sequence_typet{}};
    }

    return result;
  }
}

exprt sva_sequence_throughout_exprt::lower() const
{
  // 1800-2017 16.9.9: exp throughout seq is (exp[*0:$]) intersect seq
  auto repetition = sva_sequence_repetition_star_exprt{
    sva_boolean_exprt{lhs(), verilog_sva_sequence_typet{}}};

  return sva_sequence_intersect_exprt{std::move(repetition), sequence()};
}

exprt sva_sequence_within_exprt::lower() const
{
  // 1800-2017 16.9.10: seq1 within seq2 is
  // (1[*0:$] ##1 seq1 ##1 1[*0:$]) intersect seq2
  auto any = sva_sequence_repetition_star_exprt{
    sva_boolean_exprt{true_exprt{}, verilog_sva_sequence_typet{}}};

  auto padded = sva_cycle_delay_exprt{
    sva_cycle_delay_exprt{any, from_integer(1, integer_typet{}), lhs()},
    from_integer(1, integer_typet{}),
    any};

  return sva_sequence_intersect_exprt{std::move(padded), rhs()};
}
