/-
Module: Implementation — the frontier fixed point `backward_lfp`

Models `bdd_model_checkert::backward_lfp` (src/ebmc/bdd_model_checker.cpp),
which `EF` and `EU` now call:

    hw_bddt
    bdd_model_checkert::backward_lfp(const hw_bddt &init, const hw_bddt &guard)
    {
      if(!options.frontier)
      {
        return fixedpoint(
          [this, init, guard](hw_bddt x) { return x | init | (guard & EX(x)); },
          init);
      }

      hw_bddt x = init;
      hw_bddt frontier = init;

      while(!frontier.is_false())
      {
        hw_bddt from = options.frontier_restrict
                         ? mgr.restrict_care(frontier, frontier | !x)
                         : frontier;
        hw_bddt image = guard & EX(from);
        frontier = image & !x;
        x = x | frontier;
      }

      return x;
    }

    hw_bddt bdd_model_checkert::EF(hw_bddt f)
    { return backward_lfp(f, mgr.True()); }

    hw_bddt bdd_model_checkert::EU(hw_bddt f1, hw_bddt f2)
    { return backward_lfp(f2, f1); }

`mgr.restrict_care(f, c)` (the Coudert/Madre generalised cofactor of the BDD
package) is modelled by the only property the engine relies on: its result
agrees with `f` on every state in `c` (`RestrictCare`).  Every theorem holds
for every such function.  `check_AGp` uses the same minimisation
(`fromSet`).

`Proof.Frontier` shows that `backwardLfp` returns the least fixed point that
the old code computed, i.e. `EUsym`, for every setting of the options and
every `restrict_care`; so `EFcode = EFsym` and `EUcode = EUsym`.
-/

import BddEngine.Impl.ModelChecker

namespace BddEngine

attribute [local instance] Classical.propDecidable

set_option linter.unusedVariables false

variable {S : Type}

/-- `mgr.restrict_care(f, c)`: some function whose result agrees with `f` on
every state of the care set `c`.  What it returns outside `c` is arbitrary. -/
structure RestrictCare (S : Type) where
  fn : StateSet S → StateSet S → StateSet S
  agree : ∀ f c s, c s → (fn f c s ↔ f s)

/-- The identity is a `restrict_care`. -/
def RestrictCare.id : RestrictCare S := ⟨fun f _ => f, fun _ _ _ _ => Iff.rfl⟩

/-- `from` in `backward_lfp` and in the `image` lambda of `check_AGp`:

    from = frontier_restrict ? mgr.restrict_care(frontier, frontier | !reached)
                             : frontier; -/
def fromSet (restrict : Bool) (rc : RestrictCare S) (frontier reached : StateSet S) :
    StateSet S :=
  if restrict then rc.fn frontier (frontier ∪ reached.compl) else frontier

/-- The new frontier of one iteration of the `while` loop of `backward_lfp`:
`image = guard & EX(from); frontier = image & !x;`. -/
def lfpFrontier (R : S → S → Prop) (restrict : Bool) (rc : RestrictCare S)
    (guard x frontier : StateSet S) : StateSet S :=
  (guard ∩ pre R (fromSet restrict rc frontier x)) ∩ x.compl

/-- The `while(!frontier.is_false())` loop of `backward_lfp`, from `x` and
`frontier`.  Lean accepts it with the measure `card x.compl`, plus one while
the frontier is not empty: an iteration either adds a state to `x`, or
leaves `x` unchanged and empties the frontier. -/
noncomputable def frontierLoop [Enumerated S] (R : S → S → Prop) (restrict : Bool)
    (rc : RestrictCare S) (guard x frontier : StateSet S) : StateSet S :=
  if h : frontier = StateSet.empty then x
  else
    frontierLoop R restrict rc guard (x ∪ lfpFrontier R restrict rc guard x frontier)
      (lfpFrontier R restrict rc guard x frontier)
termination_by card x.compl + (if frontier = StateSet.empty then 0 else 1)
decreasing_by
  rw [ite_no h]
  by_cases hn : lfpFrontier R restrict rc guard x frontier = StateSet.empty
  · rw [ite_yes hn]
    have := card_compl_union_le x (lfpFrontier R restrict rc guard x frontier)
    omega
  · rw [ite_no hn]
    obtain ⟨s, hs⟩ := StateSet.ne_empty_iff.1 hn
    have := card_compl_union_lt (x := x) hs hs.2
    omega

/-- `bdd_model_checkert::backward_lfp(init, guard)`; `frontier` and
`restrict` are `options.frontier` and `options.frontier_restrict`.  The
fallback passes `x | init | (guard & EX(x))`, which is `tauEU R guard init`,
to `fixedpoint`. -/
noncomputable def backwardLfp [Enumerated S] (R : S → S → Prop) (frontier restrict : Bool)
    (rc : RestrictCare S) (init guard : StateSet S) : StateSet S :=
  if frontier then frontierLoop R restrict rc guard init init
  else lfpFrom (tauEU R guard init) (tauEU_infl R guard init) init

/-- `bdd_model_checkert::EF`: `backward_lfp(f, mgr.True())`. -/
noncomputable def EFcode [Enumerated S] (R : S → S → Prop) (frontier restrict : Bool)
    (rc : RestrictCare S) (f : StateSet S) : StateSet S :=
  backwardLfp R frontier restrict rc f StateSet.univ

/-- `bdd_model_checkert::EU`: `backward_lfp(f2, f1)`. -/
noncomputable def EUcode [Enumerated S] (R : S → S → Prop) (frontier restrict : Bool)
    (rc : RestrictCare S) (f1 f2 : StateSet S) : StateSet S :=
  backwardLfp R frontier restrict rc f2 f1

end BddEngine
