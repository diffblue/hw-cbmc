/-
Module: Implementation — the negation normal form

Author: generated for diffblue/hw-cbmc, src/temporal-logic/nnf.cpp

Models the three functions of src/temporal-logic/nnf.cpp.

`negate_property_node(expr)` returns a property equivalent to `¬expr` whose
top operator is the dual of `expr`'s, or nothing when it does not know how.
`negateNode` is that function, case for case.

`propertyNnf` is the recursive driver, `property_nnf_rec`:

    if(expr.id() == ID_not)
    {
      auto &op = to_not_expr(expr).op();
      auto node_opt = negate_property_node(op);

      if(node_opt.has_value())
        return property_nnf_rec(std::move(*node_opt));

      for(auto &op_op : op.operands())
        op_op = property_nnf_rec(op_op);

      return expr;
    }
    else if(expr.id() == ID_implies)
    {
      auto &implies = to_implies_expr(expr);
      expr = or_exprt{not_exprt{implies.lhs()}, implies.rhs()};
    }
    else if(
      expr.id() == ID_equal && to_equal_expr(expr).lhs().type().id() == ID_bool)
    {
      auto &equal = to_equal_expr(expr);
      expr = and_exprt{
        implies_exprt{equal.lhs(), equal.rhs()},
        implies_exprt{equal.rhs(), equal.lhs()}};
    }

    // Do the operands, recursively
    for(auto &op : expr.operands())
      op = property_nnf_rec(op);

    return expr;

`isPropertyNnf` is `is_property_nnf`, the postcondition of `property_nnf`:

    if(expr.id() == ID_not)
    {
      if(negate_property_node(to_not_expr(expr).op()).has_value())
        return false;
    }
    else if(expr.id() == ID_implies)
      return false;
    else if(
      expr.id() == ID_equal && to_equal_expr(expr).lhs().type().id() == ID_bool)
    {
      return false;
    }

    for(auto &op : expr.operands())
      if(!is_property_nnf(op))
        return false;

    return true;

An atom has no operands in this model; see README.md.
-/

import TemporalLogic.Spec.Syntax

namespace TemporalLogic

variable {S : Type}

/-- `negate_property_node`.  `none` is the C++'s empty `std::optional`, which
makes `property_nnf` leave the negation in place. -/
def negateNode : Formula S → Option (Formula S)
  -- ¬(φ U ψ) ≡ (¬φ R ¬ψ)
  | .U φ ψ => some (.R (.not φ) (.not ψ))
  -- ¬(φ R ψ) ≡ (¬φ U ¬ψ)
  | .R φ ψ => some (.U (.not φ) (.not ψ))
  -- ¬G φ ≡ F ¬φ, and `not always p --> s_eventually not p`
  | .G φ => some (.F (.not φ))
  -- ¬F φ ≡ G ¬φ, and `not s_eventually p --> always not p`
  | .F φ => some (.G (.not φ))
  -- ¬X φ ≡ X ¬φ
  | .X φ => some (.X (.not φ))
  -- ¬(a->b) ≡ a && ¬b
  | .implies φ ψ => some (.and φ (.not ψ))
  -- de Morgan, operand-wise
  | .and φ ψ => some (.or (.not φ) (.not ψ))
  | .or φ ψ => some (.and (.not φ) (.not ψ))
  -- ¬¬φ ≡ φ
  | .not φ => some φ
  -- ¬(c ? a : b) ≡ (c ? ¬a : ¬b)
  | .ite c φ ψ => some (.ite c (.not φ) (.not ψ))
  -- ¬(a ↔ b) ≡ (a ∧ ¬b) ∨ (¬a ∧ b)
  | .iff φ ψ => some (.or (.and φ (.not ψ)) (.and (.not φ) ψ))
  -- not always [x:y] p --> s_eventually [x:y] not p
  | .rangedG lo hi φ => some (.rangedF lo hi (.not φ))
  -- not s_eventually [x:y] p --> always [x:y] not p
  | .rangedF lo hi φ => some (.rangedG lo hi (.not φ))
  -- ¬(φ weakU ψ) ≡ (¬ψ s_until_with ¬φ); note the swap
  | .W φ ψ => some (.sUntilWith (.not ψ) (.not φ))
  -- ¬(φ strongU ψ) ≡ (¬ψ until_with ¬φ)
  | .sUntil φ ψ => some (.untilWith (.not ψ) (.not φ))
  -- ¬(φ until_with ψ) ≡ (¬ψ strongU ¬φ)
  | .untilWith φ ψ => some (.sUntil (.not ψ) (.not φ))
  -- ¬(φ s_until_with ψ) ≡ (¬ψ weakU ¬φ)
  | .sUntilWith φ ψ => some (.W (.not ψ) (.not φ))
  -- An atom has no dual operator: `return {}`.
  | .atom _ => none

/-- The termination measure of `propertyNnf`.  A negation doubles the weight
of its operand, which pays for the negations that `negateNode` puts in front
of the operands of the result.  `implies` and `iff` are heavier than what they
are expanded to. -/
def weight : Formula S → Nat
  | .atom _ => 1
  | .not φ => 2 * weight φ
  | .and φ ψ | .or φ ψ | .U φ ψ | .sUntil φ ψ | .R φ ψ | .W φ ψ
  | .untilWith φ ψ | .sUntilWith φ ψ => weight φ + weight ψ + 1
  | .implies φ ψ => 2 * weight φ + weight ψ + 2
  | .iff φ ψ => 2 * weight φ + 2 * weight ψ + 3
  | .ite c φ ψ => weight c + weight φ + weight ψ + 1
  | .X φ | .F φ | .G φ | .rangedG _ _ φ | .rangedF _ _ φ => weight φ + 1

theorem weight_pos (φ : Formula S) : 0 < weight φ := by
  induction φ <;> simp only [weight] <;> omega

/-- The recursive call on the result of `negate_property_node` is on a
smaller formula, although the result can have more nodes. -/
theorem weight_negateNode {φ χ : Formula S} (h : negateNode φ = some χ) :
    weight χ < weight (.not φ) := by
  cases φ <;> simp only [negateNode, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> simp only [weight] <;> try omega
  case not φ => have := weight_pos φ; omega

/-- `property_nnf_rec`, and hence `property_nnf`, which adds only the
postcondition. -/
def propertyNnf : Formula S → Formula S
  | .not φ =>
    match _h : negateNode φ with
    | some χ => propertyNnf χ
    -- `φ` is an atom, which has no operands.
    | none => .not φ
  | .implies φ ψ => .or (propertyNnf (.not φ)) (propertyNnf ψ)
  | .iff φ ψ => .and (propertyNnf (.implies φ ψ)) (propertyNnf (.implies ψ φ))
  | .atom p => .atom p
  | .and φ ψ => .and (propertyNnf φ) (propertyNnf ψ)
  | .or φ ψ => .or (propertyNnf φ) (propertyNnf ψ)
  | .ite c φ ψ => .ite (propertyNnf c) (propertyNnf φ) (propertyNnf ψ)
  | .X φ => .X (propertyNnf φ)
  | .F φ => .F (propertyNnf φ)
  | .G φ => .G (propertyNnf φ)
  | .U φ ψ => .U (propertyNnf φ) (propertyNnf ψ)
  | .sUntil φ ψ => .sUntil (propertyNnf φ) (propertyNnf ψ)
  | .R φ ψ => .R (propertyNnf φ) (propertyNnf ψ)
  | .W φ ψ => .W (propertyNnf φ) (propertyNnf ψ)
  | .untilWith φ ψ => .untilWith (propertyNnf φ) (propertyNnf ψ)
  | .sUntilWith φ ψ => .sUntilWith (propertyNnf φ) (propertyNnf ψ)
  | .rangedG lo hi φ => .rangedG lo hi (propertyNnf φ)
  | .rangedF lo hi φ => .rangedF lo hi (propertyNnf φ)
termination_by φ => weight φ
decreasing_by
  all_goals first
    | exact weight_negateNode _h
    | (simp only [weight]; omega)

/-- `is_property_nnf`. -/
def isPropertyNnf : Formula S → Bool
  | .not φ => (negateNode φ).isNone && isPropertyNnf φ
  | .implies _ _ | .iff _ _ => false
  | .atom _ => true
  | .and φ ψ | .or φ ψ | .U φ ψ | .sUntil φ ψ | .R φ ψ | .W φ ψ
  | .untilWith φ ψ | .sUntilWith φ ψ => isPropertyNnf φ && isPropertyNnf ψ
  | .ite c φ ψ => isPropertyNnf c && isPropertyNnf φ && isPropertyNnf ψ
  | .X φ | .F φ | .G φ | .rangedG _ _ φ | .rangedF _ _ φ => isPropertyNnf φ

end TemporalLogic
