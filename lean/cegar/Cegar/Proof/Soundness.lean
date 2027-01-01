/-
Module: Proof — soundness of the verdicts of `bmc_cegart::operator()`

* PROVED by `verify` via the simple-path check, or via the induction
  step: the property holds in the concrete model;
* BOUNDED (`--bound k`): no concrete counterexample with length at most k;
* REFUTED by `simulate`: the concrete run violates the property in some
  timeframe, which is a concrete counterexample;
* "spurious counterexample on precise abstraction" cannot happen: once
  `refine` reports that the abstraction is precise, every abstract
  counterexample is concrete.
-/

import Cegar.Proof.Abstraction
import Cegar.Proof.SimplePath
import Cegar.Proof.Precision
import Cegar.Proof.Refine

namespace Cegar

variable {L ι : Type} {D : Design L ι}

theorem verdict_proved_simple_path {V : L → Prop} {k : Nat}
    (hbase : ∀ j, j < k → NoSimpleCex D V j) (hpath : NoSimplePath D V k) :
    HoldsConcrete D :=
  abstraction_sound (simple_path_sound hbase hpath)

theorem verdict_proved_induction {V : L → Prop} {k : Nat}
    (hbase : ∀ j, j ≤ k → NoSimpleCex D V j) (hstep : NoStepCex D V k) :
    HoldsConcrete D :=
  abstraction_sound (k_induction_sound hbase hstep)

theorem verdict_bounded {V : L → Prop} {k : Nat}
    (hbase : ∀ j, j ≤ k → NoSimpleCex D V j) : HoldsUpTo D k :=
  bounded_sound hbase

/-- `simulate`: the concrete run with `k` transitions violates the
property in some timeframe. -/
theorem verdict_refuted {σ : Nat → State L} {χ : Nat → ι} {k : Nat}
    (hrun : IsInitRun D allLatches σ χ k)
    (hfail : ∃ t, t ≤ k ∧ ¬ D.prop (σ t) (χ t)) : ¬ HoldsConcrete D := by
  intro hholds
  obtain ⟨t, ht, hp⟩ := hfail
  exact hholds σ χ t ⟨hrun.prefix ht, hp⟩

/-- Once `refine` reports that the abstraction is precise, an abstract
counterexample is a concrete one. `deps l` must contain the latches that
the next-state function of `l` reads, and `supp` the latches that the
property and the constraints read; the visible latches contain `supp`,
since `initial_abstraction` starts with it and `refine` only adds. -/
theorem verdict_precise [DecidableEq L] {deps : L → List L}
    {supp V : List L}
    (hnext : NextReads D (fun l l' => l' ∈ deps l))
    (hreads : PropConsReads D (fun l => l ∈ supp))
    (hsupp : ∀ l ∈ supp, l ∈ V) (hrefine : refine deps V = none)
    {σ : Nat → State L} {χ : Nat → ι} {k : Nat}
    (hcex : IsCex D (fun l => l ∈ V) σ χ k) : ¬ HoldsConcrete D :=
  fun hholds => hholds _ _ k
    (precise_of_closed hnext hreads (closed_of_refine_none hsupp hrefine)
      hcex)

end Cegar
