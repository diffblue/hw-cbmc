/-
Module: Implementation, the completeness threshold engine

Models src/ebmc/completeness_threshold.cpp (audited revision in README.md).
The C++ it models, abridged to the decisions:

```cpp
std::optional<mp_integer>
recurrence_diameter(const transition_systemt &transition_system)
{
  mp_integer total_bits = 0;
  ... // state variables, and inputs in init or with a next-state constraint
  if(total_bits > 8)
    return {};
  return power(mp_integer{2}, total_bits) - 1;
}

std::optional<mp_integer>
completeness_threshold(const exprt &expr, const std::optional<mp_integer> &rd)
{
  if(!has_temporal_operator(expr))
    return 0; // state predicate only
  else if(expr.id() == ID_X)
  {
    auto ct_p = completeness_threshold(to_X_expr(expr).op(), rd);
    if(ct_p.has_value())
      return *ct_p + 1;
    else
      return {};
  }
  else if(expr.id() == ID_sva_ranged_always)
  {
    if(has_temporal_operator(always_expr.op()))
      return {};
    if(always_expr.is_range() && !always_expr.is_unbounded())
    {
      auto ct_op = completeness_threshold(always_expr.op(), rd);
      if(ct_op.has_value())
        return *ct_op + to_int;
      else
        return {};
    }
    else
      return {};
  }
  else if(expr.id() == ID_sva_s_always)
  {
    if(to_int < 0)
      return {};
    auto ct_op = completeness_threshold(s_always_expr.op(), rd);
    if(ct_op.has_value())
      return *ct_op + to_int;
    else
      return {};
  }
  else if(expr.id() == ID_sva_strong || expr.id() == ID_sva_weak ||
          expr.id() == ID_sva_implicit_strong ||
          expr.id() == ID_sva_implicit_weak)
    return completeness_threshold(sequence, rd);
  else if(expr.id() == ID_sva_boolean)
    return 0; // state predicate only
  else if(expr.id() == ID_sva_cycle_delay)
  {
    mp_integer ct_lhs = 0;
    if(cycle_delay.lhs().is_not_nil())
    {
      auto ct_lhs_opt = completeness_threshold(cycle_delay.lhs(), rd);
      if(ct_lhs_opt.has_value())
        ct_lhs = ct_lhs_opt.value();
      else
        return {};
    }
    if(cycle_delay.is_range())
      return {};
    else // singleton
    {
      auto ct_rhs = completeness_threshold(cycle_delay.rhs(), rd);
      if(ct_rhs.has_value())
        return ct_lhs + from + *ct_rhs;
      else
        return {};
    }
  }
  else if(is_Gp(expr) || is_Fp(expr) || is_SVA_always_p(expr) ||
          is_SVA_s_eventually_p(expr))
    return rd; // the recurrence diameter is a CT
  else
    return {};
}

std::optional<mp_integer> max_completeness_threshold(
  const ebmc_propertiest &properties, const std::optional<mp_integer> &rd)
{
  std::optional<mp_integer> max_ct;
  for(auto &property : properties.properties)
  {
    auto ct_opt = completeness_threshold(property, rd);
    if(ct_opt.has_value())
      max_ct = std::max(max_ct.value_or(0), *ct_opt);
  }
  return max_ct;
}

property_checker_resultt completeness_threshold(...)
{
  auto rd_opt = recurrence_diameter(transition_system);
  auto max_ct_opt = max_completeness_threshold(properties, rd_opt);
  if(!max_ct_opt.has_value())
    return property_checker_resultt{properties}; // give up
  auto &bound = max_ct_opt.value();
  auto result = bmc(bound, ...);
  for(auto &property : result.properties)
  {
    if(property.is_proved_with_bound())
    {
      auto property_ct_opt = completeness_threshold(property, rd_opt);
      if(property_ct_opt.has_value() && bound >= property_ct_opt.value())
        property.proved("CT=" + integer2string(*property_ct_opt));
      else
        property.unknown();
    }
  }
  return result;
}
```

Not modelled: `has_temporal_operator` (a state predicate is `Formula.state`,
every other constructor is temporal), the `PRECONDITION(false)` branches for
`sva_nexttime`, `sva_s_nexttime` and `sva_sequence_property` (they are
rewritten away by normalize_property), `to_int < 0` of `s_always` (the bounds
are `Nat`), the computation of `total_bits` from the transition system
(`recurrenceDiameter` takes the result), and the call to `bmc`.
-/

import CompletenessThreshold.Spec.Semantics

namespace CompletenessThreshold

variable {A : Type}

/-- `has_temporal_operator` is false. -/
def Formula.isState : Formula A → Bool
  | .state _ => true
  | _ => false

/-- The sequence case of `completeness_threshold`.  Without a left operand
`ct_lhs` is 0. -/
def ctSeq : Seq A → Option Nat
  | .atom _ => some 0
  | .lead n rhs =>
    match ctSeq rhs with
    | some ct_rhs => some (0 + n + ct_rhs)
    | none => none
  | .delay lhs n rhs =>
    match ctSeq lhs with
    | none => none
    | some ct_lhs =>
      match ctSeq rhs with
      | some ct_rhs => some (ct_lhs + n + ct_rhs)
      | none => none
  | .other _ => none

/-- `completeness_threshold(expr, rd)`. -/
def ct (rd : Option Nat) : Formula A → Option Nat
  | .state _ => some 0
  | .X φ =>
    match ct rd φ with
    | some ct_p => some (ct_p + 1)
    | none => none
  | .rangedAlways _ b φ =>
    if φ.isState then
      match ct rd φ with
      | some ct_op => some (ct_op + b)
      | none => none
    else none
  | .rangedAlwaysUnbounded _ _ => none
  | .sAlways _ b φ =>
    match ct rd φ with
    | some ct_op => some (ct_op + b)
    | none => none
  | .seqProp s => ctSeq s
  | .G φ => if φ.isState then rd else none
  | .F φ => if φ.isState then rd else none
  | .always φ => if φ.isState then rd else none
  | .sEventually φ => if φ.isState then rd else none
  | .other _ => none

/-- `recurrence_diameter`, given `total_bits`. -/
def recurrenceDiameter (bits : Nat) : Option Nat :=
  if 8 < bits then none else some (2 ^ bits - 1)

/-- `max_completeness_threshold`: the loop over the properties, with the
running maximum as accumulator. -/
def maxCT : Option Nat → List (Option Nat) → Option Nat
  | acc, [] => acc
  | acc, none :: cts => maxCT acc cts
  | acc, some v :: cts => maxCT (some (max (acc.getD 0) v)) cts

/-- The test after the call to `bmc`: a property that `bmc` proved with bound
`bound` is proved unbounded when `bound` reaches its own threshold. -/
def ctProves (rd : Option Nat) (bound : Nat) (φ : Formula A) : Prop :=
  ∃ c, ct rd φ = some c ∧ bound ≥ c

end CompletenessThreshold
