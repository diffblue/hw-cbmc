# Optimisation investigation

This note records a follow-up investigation after the reductions,
`X` rewrites and successor construction improvements in this translator.
It distinguishes measured opportunities from ideas that looked plausible
but did not pay off. It is not part of the correctness claim.

## Plan

1. Establish the current size and speed baseline.
2. Profile the remaining slow benchmark families.
3. Test whether formula simplification and reverse simulation can close a
   measurable remaining gap.
4. Prototype only changes with a measurable opportunity, while keeping the
   proof/checker discipline.

## Baseline

At commit `75b54748`, versus Spot 2.16.3 with a 30-second per-formula
limit:

| corpus | mode | states / Spot | edges / Spot | failures |
|---|---|---:|---:|---:|
| random LTL, 1000 | TGBA | 1.07 | 1.08 | 0 |
| random LTL, 1000 | `-B -C` | 1.10 | 1.12 | 0 |
| random PSL, 974 | TGBA | 1.03 | 1.04 | 0 |
| random PSL, 974 | `-B -C` | 1.07 | 1.09 | 0 |
| Spot `genltl`, 420 | TGBA | 1.45 | 1.36 | 8 |
| Spot `genltl`, 420 | `-B -C` | 1.35 | 1.34 | 12 |

The `genltl` failures are concentrated in `kr-n`, `sejk-f`,
`tv-nim-mealy`, `chomp-mealy` and related families.

## Profiling

Stack sampling used `eu-stack` while translating the named `genltl`
instances.

| instance | result | dominant work |
|---|---|---|
| `kr-n=4` | 131 states in 9.5 s, Spot 130 states in 0.47 s | construction and reductions; state count is already near Spot |
| `sejk-f=4` | 19 states in 8.0 s, Spot 16 in 0.17 s | repeated successor construction and post-processing despite the small final graph |
| `tv-nim-mealy=3` | not complete after 90 s; Spot also timed out at 120 s | successor construction before output: first `Bdd.and` from `IChoice.conj`/`cproduct`, later `Nnf.nowParts`/`keepUnimplied`/`reduceState` |

For `tv-nim-mealy=3`, RSS grew from 66 MiB at 10 seconds to 189 MiB at
90 seconds. This rules out printing and the global reductions as the
first bottleneck.

## Formula simplification

Applying Spot's `ltlfilt -r3` before our translator to a fixed random
300-formula corpus produced only a small additional improvement:

| mode | normal input | after `ltlfilt -r3` |
|---|---:|---:|
| TGBA states / Spot | 1.07 | 1.05 |
| `-B -C` states / Spot | 1.10 | 1.09 |

The existing `X`-pushing rules already capture most of this easy gain.
Containment-based simplification remains useful for individual formulas,
but is not the best next general optimisation.

## Reverse simulation

A fixed 600-formula corpus was generated with:

```bash
randltl -n 600 --seed 20250308 a b c d --tree-size=5..25
```

Its SHA-256 is
`3d829f8ed62376e3f0796b6a6fa771441e011782828a36c5a96b7c69e7ab8d2e`.
Spot's simulation options gave the following total state counts:

| mode | direct | reverse only | iterated direct/reverse |
|---|---:|---:|---:|
| TGBA | 2,578 | 2,615 | 2,521 |
| `-B -C` | 3,187 | 3,214 | 3,127 |

Reverse-only simulation is counterproductive. Iterating direct and reverse
simulation is a real opportunity in principle: it makes 35 TGBA formulas
smaller (57 total states) and 38 `-B -C` formulas smaller (60 states).

An untrusted bounded reverse-direct-simulation quotient was prototyped and
accepted only after the existing fair-simulation certificate checker proved
input and output equivalent. The certificate gate accepted too few:

| mode | baseline Lean states | prototype states | reduction |
|---|---:|---:|---:|
| TGBA | 2,712 | 2,711 | 1 |
| `-B -C` | 3,374 | 3,372 | 2 |

The prototype was discarded. The current fair/delayed certificate solver
cannot validate most of the quotients that Spot's iterated simulation finds.
A more complete inclusion certificate is the next state-count opportunity,
not a new unchecked reverse-simulation pass.

## Decisions

### Implemented

Three changes to when and how the reductions run. None changes what a
reduction may produce, and each result is still checked as before.

* **Reductions not repeated.** The reductions are one function, `reduce`
  (`Impl/Pipeline.lean`, lemma `reduce_spec`). They run again after the
  Büchi stage only when that stage changed the automaton. Without `-b` or
  `-B`, and for an automaton with exactly one acceptance set, the second
  pass used to repeat the first on its own result.
* **Candidate pairs for `ValRed`.** The delayed and the fair game are
  played only from pairs of distinct states that simulate each other when
  all marks are removed, and `valRed` returns its input when there are
  none. Duplicator must answer every move in both games, so every pair the
  games can find is a candidate. Unlike the graph-size gate discarded
  below, this loses no merge.
* **Row-wise refinement in `Sim.relation`.** The row of a state is
  recomputed only when the row of one of its successors changed in the
  previous round. This matters where the refinement needs many rounds
  (`sejk-f=6,8`: 9.1 s to 2.9 s) and not on random formulas.

Measured on macOS against Spot 2.12.1, before and after the three changes.
The random formulas are translated by one process reading a file. The
`genltl` set is every family at parameters 1 to 8 with a 30-second limit
(450 distinct formulas).

| measurement | mode | before | after | Spot |
|---|---|---:|---:|---:|
| 1000 random LTL, time | TGBA | 0.69 s | 0.34 s | 0.34 s |
| 1000 random LTL, time | `-B -C` | 1.14 s | 0.73 s | 0.38 s |
| 1000 random PSL, time | TGBA | 0.38 s | 0.23 s | 0.20 s |
| 1000 random PSL, time | `-B -C` | 0.68 s | 0.51 s | 0.22 s |
| `genltl`, failures where Spot succeeds | TGBA | 14 | 5 | |
| `genltl`, failures where Spot succeeds | `-B -C` | 16 | 9 | |

The automata are identical on every `genltl` formula that both versions
translate. On the random sets at most one automaton per mode has one state
more, where the second pass had found one more merge. The remaining cost
of `ValRed` is building its game, which it does once for the delayed and
once for the fair game.

### Investigated and discarded

* **Row-wise subsumption in `cproduct`.** A prototype accumulated each
  product row and called `subsume` before creating the next row. It kept
  identical automata, but was slower on `chomp-mealy=3` (5.10 s versus
  3.78 s) and `pps-arbiter-strict=4` (0.35 s versus 0.28 s), while it did
  not improve `kr-n=4`. Sorting and subsuming every row costs more than
  the discarded temporary choices on these inputs.
* **Accumulator-based `nowParts`.** A fuel-bounded work-list traversal
  produced the same automata, but did not show a stable speed benefit:
  `kr-n=4` became 9.73 s from 9.52 s, `chomp-mealy=3` 3.63 s from 3.79 s,
  and `pps-arbiter-strict=4` 0.30 s from 0.28 s. It is not worth the extra
  termination and equivalence proof.
* **A no-op gate for `ValRed`.** Disabling it changed `sejk-f=4` from
  0.171 s to 0.130 s and `kr-n=4` from 9.56 s to 8.60 s, while the named
  final automata stayed the same. The reduction is retained because its
  measured state-count benefit on the random corpus is material; a simple
  graph-size gate would discard useful cases as well.
* **Dropping a fulfilled until from a tableau state.** `g` implies
  `a U g` and `F g`, and a choice of `g` is already the fulfilling branch
  of `expand (a U g)`, so the until can be dropped inside the choice
  argument of the tableau proof. An until has no now-parts but itself, so
  deleting it does not uncover another obligation. The rule was implemented
  both when `g` itself is kept and when `g` is a now-part of a kept
  obligation, and measured against `75b547488` with a 30 s timeout. The
  corpora were `randltl --seed 1` with tree size 15..25 over `a b c d`
  (1000 LTL formulas, and 1000 PSL formulas with `--psl`) and every
  `genltl` family of Spot 2.12.1 at parameter 1..8 (464 formulas; that
  Spot has no `tv-nim-mealy`). On every formula both translators finished,
  the states and the edges were identical: 1000/1000 LTL for TGBA and for
  `-B -C`, 967/967 PSL for both modes (the other 33 are rejected by both),
  and 438 TGBA and 430 `-B -C` genltl formulas. Two genltl formulas that
  finish without the rule hit the timeout with it. One of them, 154 states
  in 1.45 s without the rule, had not finished after 180 s. The cost is the
  walk over `nowParts`, with fuel equal to the formula size, on every pair
  of obligations. The later reductions already remove whatever this would
  have removed.

### Retain and implement next

1. **Streaming successor products.** `cproduct` currently materialises a
   full Cartesian product and only then subsumes it. Process rows or bounded
   batches with an accumulator, so discarded `IChoice` objects and their
   BDD labels are never all materialised. The existing `subsume` proofs
   already describe letter-wise coverage; the new proof obligation is that
   incremental subsumption has the same coverage as subsuming the complete
   product.
2. **Accumulator-based state canonicalisation.** `nowParts` should traverse
   with a work list and accumulator instead of building append trees, while
   retaining exact output order. Prove equality with the current definition
   before replacing it.

### Defer

* **Hash-consed BDDs and memoised `and`/`or`/`andNot`.** This is the likely
  next step if streaming products do not fix `tv-nim-mealy`. It requires an
  arena or a threaded memo table and a substantially larger representation
  and proof change.
* **A stronger inclusion certificate.** This is the promising state-count
  path for the demonstrated iterated-simulation gap.
* **Containment-based formula simplification.** It has a small average gain
  after `X` rewrites, so it should follow the higher-confidence speed work.

## Reproduction

The named formulas can be generated with:

```bash
export SPOT_BIN=/path/to/spot/bin
for x in 'kr-n=4' 'sejk-f=4' 'tv-nim-mealy=3'; do
  genltl --${x%=*}=${x#*=} > "${x%=*}${x#*=}.ltl"
done
```

`eu-stack -p <pid>` samples a running translator. Lean execution uses a
worker thread; symbols are prefixed `lp_ltl2tgba_`.
