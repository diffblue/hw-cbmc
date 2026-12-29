# Completeness thresholds from SCC-wise reachable states

Proof that the completeness threshold (CT) that `compute_ct` in
`src/trans-netlist/compute_ct.cpp` computes, and that `--compute-ct`
reports, is sound: every reachable state of the netlist is reachable with
at most CT transitions (`IsCT`), and hence, an invariant that holds in the
states reachable with at most CT transitions holds in all reachable states
(`IsCT.invariant`).

## The algorithm

The latches are partitioned into the SCCs of the latch dependency graph,
taken in topological order. For each SCC, a breadth-first search computes
the values of its latches that are reachable from the initial values, where
the latches that the SCC reads from earlier SCCs take values that are
reachable in those SCCs, and the inputs are free. An SCC whose latches and
fan-in have too many bits counts with all its `2^width` valuations, and its
latches are free for the SCCs that read them. The CT is the product of the
numbers of values, minus one.

## What is proved

* `sccReach_sound`: in every reachable state, the latches of a computed SCC
  have values that the breadth-first search finds (`SccReach`).
* `shortcut`: a path that visits a state twice can be shortened.
* `pigeonhole`: a list contains at least as many elements as there are
  pairwise different values that are all in the list.
* `compute_ct_sound` (headline): the CT is a completeness threshold. A
  shortest path to a reachable state visits pairwise different states, all
  of which are combinations of values counted for the SCCs, and there are
  at most as many of these as the product.

## Assumptions, and what is not modelled

* `Impl/Netlist.lean` models the netlist as a state that is the combination
  of the valuations of the SCCs (`ext`), with next-state functions per SCC
  that read the state and the inputs (`proj_step`). The SCCs, and their
  topological order, are taken as given: the proof does not model the LDG,
  `grapht::SCCs` or the topological sort. `next_reads_upstream` records
  that an SCC reads only itself and earlier SCCs; the proofs do not need
  it, but it is what makes the rule of `SccReach`, which quantifies over
  the values of all SCCs, describe the code, which enumerates the fan-in of
  the SCC only.
* The in-state and transition constraints restrict the transitions; the
  breadth-first search ignores them, which only adds values.
* `initC` is the set of valuations of an SCC that satisfy the conjuncts of
  the initial-state constraint whose support is in the SCC; the hypothesis
  `hinit` of `compute_ct_sound` states that the initial states satisfy
  these conjuncts, which holds as they are conjuncts of the constraint. The
  flattening of the constraint into conjuncts is not modelled.
* The bit-parallel simulation of the AIG, the bitmaps and the projections
  of the reachable values of earlier SCCs onto the fan-in are not
  modelled: the hypotheses `hcomputed` and `hall` state that the values
  counted for an SCC include the values found by the search, or all
  values, respectively.
* `MAX_CT` is not modelled: the code returns `MAX_CT` when the CT is
  `MAX_CT` or larger, which `--compute-ct` reports as `CT >= MAX_CT`.
* `compute_ct(const ldgt &)`, the bound `2^n-1` for `n` latches, is the
  special case in which no SCC is computed.

## Building

    lake build
    LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
