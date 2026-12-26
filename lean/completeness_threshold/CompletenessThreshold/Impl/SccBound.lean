/-
Module: Model of `reachable_states_boundt` in `src/trans-netlist/compute_ct.cpp`

For each SCC `i` in topological order, the code either

* computes the set of reachable values of the latches of the SCC
  (`computed i = true`), by a breadth-first search from the initial values
  `initC i`, where the latches that the SCC reads from SCCs that are computed
  take values reachable in those SCCs, and all other variables it reads are
  free; or
* gives up, as the SCC and its fan-in have too many bits, and counts all
  `2^width` valuations of its latches (`computed i = false`).

`SccReach N computed initC i` is the set that the breadth-first search
computes.  The code enumerates the values of the variables in the fan-in of
the SCC only; `SccReach` quantifies over the values `v` of all SCCs instead.
Both give the same set, as the next-state functions of SCC `i` read only
SCC `i` and SCCs earlier in the topological order
(`Netlist.next_reads_upstream`), and the constraint on `v j` for `j < i`
restricts exactly the latches of SCC `j` that SCC `i` reads to the
projections of the values reachable in SCC `j`.  The constraints are
ignored, and hence, so are they here.

`initC i` holds for the valuations of SCC `i` that satisfy the conjuncts of
the initial-state constraint that only mention latches of SCC `i`.

The bound is the product of the numbers of values, minus one.  `MAX_CT` is
not modelled: the code returns `MAX_CT` when the bound is `MAX_CT` or larger,
and `--compute-ct` reports `CT >= MAX_CT` in that case.
-/

import CompletenessThreshold.Impl.Netlist

namespace CompletenessThreshold

variable {S ι β : Type}

/-- the values of the latches of SCC `i` found by the breadth-first search -/
inductive SccReach (N : Netlist S ι β) (computed : Nat → Bool)
    (initC : Nat → β → Prop) : Nat → β → Prop
  | init {i b} : initC i b → SccReach N computed initC i b
  | step {i} (v : Nat → β) (x : ι) :
      SccReach N computed initC i (v i) →
      (∀ j, j < i → computed j = true → SccReach N computed initC j (v j)) →
      SccReach N computed initC i (N.next i v x)

/-- the product of a list of numbers -/
def product : List Nat → Nat
  | [] => 1
  | n :: ns => n * product ns

/-- The CT that `compute_ct` returns, where `states i` lists the values
counted for SCC `i`: the reachable ones if `computed i`, and all others. -/
def ctBound (N : Netlist S ι β) (states : Nat → List β) : Nat :=
  product ((List.range N.k).map (fun i => (states i).length)) - 1

end CompletenessThreshold
