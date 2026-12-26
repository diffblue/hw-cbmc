# Lean proof of the interpolation engine

A machine-checked soundness proof of the interpolation engine behind
`--interpolation`: the McMillan interpolants that `cadical_itpt` computes
from CaDiCaL's proofs, and the interpolation-based model checking loop of
`interpolation_engine.cpp`. Technique (A) of
[`doc/LEAN-FOR-EBMC.md`](../../doc/LEAN-FOR-EBMC.md), spec-and-audit, with
Lean core only.

Audited C++: `src/interpolation/` at commit `4aab9ad83`. To check that a
function has not changed since, use for example

    git log --oneline -L :interpolant:src/interpolation/cadical_itp.cpp 4aab9ad83..HEAD

```bash
cd lean/interpolation && lake build
LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
```

## Layout

| Directory | Contents |
|---|---|
| `Interpolation/Spec/` | What is claimed. `Cnf.lean`: clauses, `IsInterpolant`. `System.lean`: netlists, `Counterexample`, `Safe`. |
| `Interpolation/Impl/` | The models, with the C++ quoted in the module headers. `Aig.lean`: `itp_aigt`. `McMillan.lean`: `cadical_itpt::interpolant` and the proof that `itp_tracert` records. `Imc.lean`: the queries of `imct` and what the loop concludes from their answers. |
| `Interpolation/Proof/` | `Aig.lean`: the simplifications of `itp_aigt::land` preserve the value. `McMillan.lean`: the interpolant is a Craig interpolant. `Imc.lean`: the verdicts. |
| `Interpolation/Sanity.lean` | Anti-vacuity checks. |

## What is proved

* `interpolant_sound`: if `cadical_itpt::interpolant` returns `p`, then `p`
  is a Craig interpolant (`IsInterpolant`) of the clauses added in the A
  partition and those added in the B partition. The proof is McMillan's
  invariant (`Inv`): an original clause establishes it (`inv_originalA`,
  `inv_originalB`), a resolution step preserves it (`Inv.resolve`), and so
  does adding literals (`Inv.mono`). The chain of a derived clause is
  replayed as resolution steps: forward, the unit literal of each antecedent;
  backward, a resolution step on the unit literal of each antecedent whose
  complement is in the resolvent. The resolvent is a subclause of the
  derived clause (`forward_falsified`), so `replay_inv` gives the invariant
  for the derived clause. The replay checks each chain itself, so the
  theorem does not assume that CaDiCaL's proof is correct, only that its
  original clauses are the ones that were added (`ProofOk`).
* `Formula.eval_land`, `eval_lor`: the constant propagation and the
  trivial cases of `itp_aigt::land` preserve the value; `leaves_land`,
  `leaves_lor`: they introduce no leaf.
* `safe_of_proved`: a run of the engine that ends in `PROVED` (`ProvedRun`)
  implies `Safe`. The argument: every state of a run from an initial state
  that satisfies the constraints is in `Reach reach`, since the last
  interpolant contains the image of `Reach reach` and is contained in it;
  such a state is neither a bad initial state nor a bad state of an
  interpolant, since every interpolant excludes the states from which a
  solution of B starts, which every bad state does (`queryB_of_bad`).
* `counterexample_of_initial_bad`, `counterexample_of_querySat`: `REFUTED`
  is sound. `trace_of_querySat`: the trace that `imct::counterexample`
  searches for exists within the number of states that the loop reports,
  so `REFUTED` always comes with a trace when one is requested.
* `badLoop_snd`: the `bad` literals that `imct::query` builds with the
  `prefix` literal say that the property fails in one of the timeframes
  `1` to `k`, with the constraints holding up to it, and not after it.

## Assumptions and what is not modelled

* **The SAT solver and the netlist encoding.** An answer of a query is a
  hypothesis of `ProvedRun`, `QuerySat` or `ItpAnswer` that states what the
  code takes it to mean. In particular, `ItpAnswer` assumes that an
  interpolant of the CNF of A and B, as `interpolant_sound` gives it,
  denotes a set of states of timeframe 1 with the properties `img` and
  `excl`. This needs the CNF to encode the netlist faithfully, and the
  shared variables to be the latches of timeframe 1; the C++ checks the
  latter with an INVARIANT when it maps the interpolant to the latches
  (`imct::query`).
* **`is_contained` quantifies the input universally.** `Contained` is
  `J s → ∀ i, Reach reach s i`, which is what an unsatisfiable `J ∧ ¬R`
  with a free input establishes. This is stronger than `J ⊆ ∃ i. R`, so the
  check may fail to see a fixpoint when the initial-state predicate depends
  on an input (`--reset`); it is never wrong.
* **`ProofOk` and the labels.** The original clauses that CaDiCaL reports to
  the tracer are the clauses that `cadical_itpt::lcnf` passed to it, with
  the partition that was current at the time (CaDiCaL reports them
  synchronously), and the occurrence marks are exactly the variables of
  these clauses (`hlA`, `hlB`).
* **Trimming and coloring** (the DRUP-interpolant approach of Gurfinkel
  and Vizel, FMCAD 2014). The chains that `cadical_itpt` replays are the
  result of an untrusted search (`derive`), modelled as an arbitrary
  function `pick`; `interpolant_sound` holds for any `pick`, since every
  chain is checked by unit propagation (`forward`). A lemma whose
  antecedents are all A-colored (B-colored) and whose variables all occur in
  A (B) is A-colored (B-colored) and gets the partial interpolant of an A
  (B) clause. This is sound because A (B) implies the lemma
  (`forward_sound`, `entails_of_forward`) and `inv_coloredA`
  (`inv_coloredB`) gives the invariant for any implied clause over A's (B's)
  variables.
* **Clause ids are unique**, and the proof is reported antecedents first;
  `run` goes through the proof in this order, and the memoizing traversal of
  the C++ computes the same partial interpolants for the clauses in the cone
  of the empty clause.
* **Not modelled:** clauses that CaDiCaL restores after weakening them;
  CaDiCaL restores only for incremental use, `cadical_itpt` solves once,
  and `add_original_clause` rejects restored clauses with an `INVARIANT`.
  Also not modelled: the arrays of the C++ for the assignment and the resolvent, which
  agree with the lists of the model while neither contains a variable with
  both signs (`Impl/McMillan.lean`); structural hashing and the order of the
  operands of `land`; the counterexample trace's values (only that the trace
  query is satisfiable); the conversion of the properties and the
  assumptions to netlist literals; liveness-to-safety.
* **Semantics of the constraints.** A `Counterexample` requires the
  invariant constraints in all its timeframes and the transition constraints
  on the transitions it takes, but nothing after its last state. This
  differs from netlist BMC and IC3, which also require the transition
  constraints in the last state (the KNOWNBUG tests `BMC/trans_dead_end1.aig`
  and `ic3/trans_dead_end1`), and from the
  infinite-path semantics of, e.g., [`joint_induction`](../joint_induction)
  for a netlist with states that have no constraint-satisfying successor.
