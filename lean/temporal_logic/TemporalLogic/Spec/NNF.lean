/-
Module: Specification — negation normal form

Author: generated for diffblue/hw-cbmc, src/temporal-logic/nnf.cpp

What it means for a property to be in negation normal form, stated without
reference to the code: `is_property_nnf` defines it by what
`negate_property_node` returns, and `Proof/NNF.lean` shows that this is the
same.
-/

import TemporalLogic.Spec.Syntax

namespace TemporalLogic

variable {S : Type}

/-- Negation is applied to atoms only, and there is no implication and no
Boolean equality. -/
inductive IsNNF : Formula S → Prop where
  | atom (p) : IsNNF (.atom p)
  | notAtom (p) : IsNNF (.not (.atom p))
  | and {φ ψ} : IsNNF φ → IsNNF ψ → IsNNF (.and φ ψ)
  | or {φ ψ} : IsNNF φ → IsNNF ψ → IsNNF (.or φ ψ)
  | ite {c φ ψ} : IsNNF c → IsNNF φ → IsNNF ψ → IsNNF (.ite c φ ψ)
  | X {φ} : IsNNF φ → IsNNF (.X φ)
  | F {φ} : IsNNF φ → IsNNF (.F φ)
  | G {φ} : IsNNF φ → IsNNF (.G φ)
  | U {φ ψ} : IsNNF φ → IsNNF ψ → IsNNF (.U φ ψ)
  | sUntil {φ ψ} : IsNNF φ → IsNNF ψ → IsNNF (.sUntil φ ψ)
  | R {φ ψ} : IsNNF φ → IsNNF ψ → IsNNF (.R φ ψ)
  | W {φ ψ} : IsNNF φ → IsNNF ψ → IsNNF (.W φ ψ)
  | untilWith {φ ψ} : IsNNF φ → IsNNF ψ → IsNNF (.untilWith φ ψ)
  | sUntilWith {φ ψ} : IsNNF φ → IsNNF ψ → IsNNF (.sUntilWith φ ψ)
  | rangedG {lo hi φ} : IsNNF φ → IsNNF (.rangedG lo hi φ)
  | rangedF {lo hi φ} : IsNNF φ → IsNNF (.rangedF lo hi φ)

end TemporalLogic
