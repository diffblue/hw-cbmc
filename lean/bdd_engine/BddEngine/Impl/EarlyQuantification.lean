/-
Module: Implementation — early quantification

Models `bdd_model_checkert::conjoin_and_quantify`:

    mini_bddt result = conjuncts.front();
    for(std::size_t i = 0; i < conjuncts.size(); i++)
    {
      if(i != 0)
        result = result & conjuncts[i];
      for(auto var : quantify_after[i])
        result = exists(result, var);
    }

where `quantify_after[i]` holds the quantified variables whose *last*
occurrence (by `support()`) is in conjunct `i`.  The schedule is the list of
pairs `(conjuncts[i], quantify_after[i])`.
-/

import BddEngine.Spec.EarlyQuantification

namespace BddEngine

namespace EarlyQuant

/-- The loop body of `conjoin_and_quantify`, from an accumulator. -/
def run (acc : StateSet Valuation) : List Entry → StateSet Valuation
  | [] => acc
  | (c, vs) :: rest => run (existsVars vs (acc ∩ c)) rest

/-- `conjoin_and_quantify(conjuncts, quantified_vars)` itself: the first
conjunct seeds the accumulator (the C++ `result = conjuncts.front()` with the
`i != 0` guard), and the remaining entries are folded. -/
def conjoinAndQuantify : List Entry → StateSet Valuation
  | [] => StateSet.univ -- excluded by PRECONDITION(!conjuncts.empty())
  | (c, vs) :: rest => run (existsVars vs c) rest

end EarlyQuant

end BddEngine
