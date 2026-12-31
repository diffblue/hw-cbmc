# Optimisation investigation

This note records a follow-up investigation after the reductions,
`X` rewrites and successor construction improvements in this translator.
It distinguishes measured opportunities from ideas that looked plausible
but did not pay off. It is not part of the correctness claim.

## Reproducing the measurements

* Corpora: `tools/corpus.sh OUT` writes `rand-ltl.ltl`, `rand-psl.ltl`,
  `rand-psl-fstar.ltl`, `genltl2.ltl` (with `genltl2-named.txt`) and
  `named.ltl` with Spot 2.16.3's `randltl` and `genltl`.  The 600-formula
  corpus of the first rounds is given where it is used.
* `bench.py`, `attrib.py` and `spottable.py` are in `tools/`.
* Commit hashes, and the binaries `bins/<name>` built from them (each
  section names the commit), are those of the development branch before
  its history was squashed into the commits of this pull request; they are
  not in the repository.  The size and time columns are relative to them.
* The SAT and deterministic-candidate studies used prototype scripts
  (Python, MiniSat 2.2.1 as a process) that are not in the repository; the
  sections describe the method and give the numbers.  Their outcome is
  recorded so that the measurement need not be repeated.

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

The existing `X`-pushing rules already capture most of this easy gain on
random formulas.

### Ceiling and attribution on the fixed corpora

A later measurement used the fixed corpora of the optimisation round
(1000 random LTL, 932 random PSL without `[:*]`, 624 lines of `genltl`
families at parameters 1 to 8, of which 256 multi-parameter lines are not
valid formulas and fail for every translator). Each formula was rewritten
by `ltlfilt --simplify=OPTS` (keeping the original when `ltlfilt` failed or
took more than 20 s), translated by the baseline binary (`4f1b5433`), and
compared with Spot's automaton for the original formula. The table gives
the geometric mean of states / Spot (`genltl -B -C` was not measured).

| simplification | LTL TGBA | LTL `-B -C` | PSL TGBA | PSL `-B -C` | `genltl` TGBA |
|---|---:|---:|---:|---:|---:|
| none | 1.059 | 1.089 | 1.025 | 1.066 | 1.473 |
| `basics` | 1.050 | 1.083 | 1.019 | 1.061 | 1.191 |
| `event-univ` | 1.057 | 1.089 | 1.025 | 1.066 | |
| `-r1` (basics, event-univ) | 1.047 | 1.082 | 1.018 | 1.060 | 1.144 |
| `basics,synt-impl` | 1.038 | 1.071 | 1.017 | 1.058 | 1.190 |
| `basics,containment-checks` | 1.037 | 1.070 | 1.015 | 1.056 | |
| `-r2` (adds synt-impl) | 1.035 | 1.070 | 1.015 | 1.057 | 1.144 |
| `-r3` (adds containment) | 1.034 | 1.068 | 1.014 | 1.055 | 1.125 |

`unit-propagation` and `boolean-to-isop` added nothing to `basics` and
`-r1`. On the random formulas the gain splits about evenly between Spot's
`basics` rules (51 of 132 TGBA states on LTL) and syntactic implication
(57 more); language-containment checks add 7. On `genltl` almost all of it
comes from `basics`, in particular from grouping `F`, `G` and `G F`
operands (`or-fg`, `or-gf`, `gh-r`, `sejk-k`, `ms-phi-*`, `gf-implies`,
`pps-arbiter-*`, `tv-*-counter*-mealy`), stripping `X` and `F` under
`G F` (`gf-implies-xn`) and the `G (F (a & e))` rules (`gxf-and`).

### Implemented: grouping, `F`/`G` rules and syntactic implication

`Impl/Simplify.lean` ports these families as rewrites between two `xpush`
passes (`Formula → NNF → xpush → simplify → xpush → tableau`):
grouping of `F`, `G`, `F G`, `G F`, `X`, `U` and `R` operands of a
conjunction or disjunction, suspendable operands joining a `G` or an `F`,
Spot's rules for `F` and `G` of conjunctions and disjunctions, and the
syntactic-implication rules for `&`, `|`, `U` and `R` with an implication
test `impl` that follows Spot's table. `simplify_sat` proves that the
rewrite keeps the meaning at every position; `impl_sound` proves the
implication test sound. `impl` threads a budget of 256 calls through its
recursion and is not called on pairs of more than 96 nodes or on lists of
more than 32 operands. Language-containment checks are not ported.

Spot's `G (a | q) = G a | q` for a suspendable `q` was left out: without
it the random state totals are the same or smaller (LTL `-B -C`: 5657
instead of 5661) and 8 instead of 16 random automata are larger than the
baseline's. Conjunctions and disjunctions
are rebuilt nested to the left, as the parser nests them: nesting them to
the right made `chomp-mealy=3` 28% slower (4.6 s against 3.6 s) with the
same automaton.

Measured against the PR head `61019c22` in one run, 30 s per formula
(states / Spot, then the total over formulas both translate):

| corpus | mode | head | simplified | smaller | larger | time / head |
|---|---|---:|---:|---:|---:|---:|
| random LTL | TGBA | 1.060 | 1.038 | 32 | 4 | 1.03 |
| random LTL | `-B -C` | 1.090 | 1.070 | 32 | 3 | 1.01 |
| random PSL | TGBA | 1.025 | 1.018 | 11 | 2 | 1.01 |
| random PSL | `-B -C` | 1.066 | 1.059 | 12 | 1 | 1.02 |
| `genltl` | TGBA | 1.491 | 1.141 | 109 | 0 | 0.92 |
| `genltl` | `-B -C` | 1.396 | 1.131 | 100 | 0 | 0.83 |

The random ratios are within 0.004 of `ltlfilt -r3`. On `genltl` 340
formulas translate instead of 338 (TGBA) and 335 instead of 329
(`-B -C`); `gxf-and`, `kr-nlogn`, `tv-double-counters-mealy` and
`ms-phi-*` gain, and `kr-n=4` takes 3.7 s instead of 8.5 s.

Two costs remain. First, `F a | q = F (a | q)` makes the tableau of
`F (G F p1 | G p2) & F (G F p2 | G p3) & …` larger before the reductions:
`gh-r=7` and `sejk-k=7` time out (head: 9.6 s and 22 s) and `gh-r=6` takes
3.6 s instead of 0.6 s, while `gh-r=5` has 16 states instead of 30
(Spot 14). Without this rule `genltl` gives
1.183 and 1.154, both formulas translate, and 45 TGBA automata are larger
than with it. Second, a smaller automaton can fall below the 400-state
limit of simulation, whose cost then dominates: `pps-arbiter-strict=4`
has 175 states (Spot 175, head 403) and takes 2.6 s instead of 0.23 s
(`-B -C`: 264 states, 7.2 s instead of 0.29 s), and
`pps-arbiter-strict=5` (372 states without the time limit, as Spot)
times out. Stack samples of these runs show the time in the tableau
(`gh-r=7`) and in `Sim` (`gh-r=5`, `pps-arbiter-strict`), not in the
rewrite.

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

### Reverse-simulation certificates (implemented)

`Impl/RevSim.lean` merges states that reverse-simulate each other (Spot's
cosimulation: the start state only by itself, at least the state marks,
every incoming edge matched letter-wise by incoming edges with at least
the marks from a reverse-simulating source), and alternates this with the
direct-simulation quotient up to four times while states are removed, as
Spot's iterated simulation does. It runs after `valRed` in `reduce` and
after state-based acceptance, up to 150 states.

A quotient is kept only when `checkBwd` accepts a reverse-simulation
certificate in each direction: for each state of one automaton, a list
of states of the other that reverse-simulate it. The certificates are
the greatest such relations, computed by unverified refinement.
`checkBwd_sound` (`Proof/RevSim.lean`) shows that a passing check gives
language inclusion: every finite prefix of an accepting run is dominated
by a path of the other automaton, and König's lemma, proved for the tree
of dominating paths, gives an infinite dominating run. The checker uses
lists and structural recursion only and evaluates under `decide +kernel`.

Measured with the quotients first accepted unconditionally: on the fixed
600-formula corpus the checker accepted every candidate, so the checked
and unchecked results were identical. Against `61019c22`, total states on
that corpus:

| mode | `61019c22` | with reverse simulation | formulas smaller | Spot iterated improves | of these, ours smaller |
|---|---:|---:|---:|---:|---:|
| TGBA | 2,714 | 2,640 | 50 | 35 | 27 |
| `-B -C` | 3,375 | 3,298 | 50 | 38 | 28 |

No automaton became larger. On the shared corpora (30 s limit, states
over formulas Spot and both binaries translate; time as geometric mean
relative to `4f1b5433`):

| corpus | mode | states `61019c22` | states new | st/Spot | time `61019c22` | time new |
|---|---|---:|---:|---:|---:|---:|
| random LTL, 1000 | TGBA | 4,638 | 4,501 | 1.060 → 1.045 | 1.044 | 1.026 |
| random LTL, 1000 | `-B -C` | 5,767 | 5,623 | 1.090 → 1.077 | 1.060 | 1.089 |
| random PSL, 932 | TGBA | 3,114 | 3,066 | 1.025 → 1.018 | 0.983 | 0.985 |
| random PSL, 932 | `-B -C` | 3,972 | 3,920 | 1.066 → 1.059 | 0.993 | 1.010 |
| `genltl` | TGBA | 45,314 | 44,801 | 1.490 → 1.360 | 0.726 | 0.714 |
| `genltl` | `-B -C` | 42,668 | 42,152 | 1.396 → 1.304 | 0.834 | 0.833 |
| named, 7 | TGBA | 576 | 568 | 1.351 → 1.232 | 0.735 | 0.731 |
| named, 7 | `-B -C` | 1,001 | 993 | 1.985 → 1.895 | 0.922 | 0.920 |

Timing differences are within the noise of the shared host; `kr-n=4`
takes 9.0 to 9.6 s with both versions.

### Iterated simulation: reverse pruning, transient merging, larger limits (implemented)

The round-2 attribution (`attrib.py`) put 42 excess TGBA states on
random LTL (28 formulas) and 3,028 on `genltl2` on Spot's `simul`, and 28
more on `simul-trans-pruning`. Running `autfilt --small --high -x
wdba-minimize=0` with only some simulation options on *our* output for
the 28 random formulas (279 states, Spot 237) located the difference in
the reduction, not upstream: direct simulation alone (`simul=1`, with or
without pruning) gave 279 and 276, iterated simulation without pruning
(`simul=3,simul-trans-pruning=0`) 273, and with pruning 244, reaching
Spot's size on 21 formulas. Calling Spot's `simulation` and
`cosimulation` one at a time on our automata showed two things the
reverse simulation of `Impl/RevSim.lean` did not do. Spot's cosimulation
removes incoming edges dominated by an edge into the same state from a
state that reverse-simulates the source (after which whole SCCs become
useless), and it merges a state that lies on no cycle into a state on a
cycle when their incoming signatures agree once the marks are dropped
(typically the tableau's two copies of a successor, with and without the
acceptance mark). On `genltl2` the gap was the 150-state limit: `kv-psi`
(288 to 3,072 states) reduces to Spot's size by one cosimulation.

Implemented, in `reduce` in place of `revIter` (which still runs after
state-based acceptance):

* `Impl/RevPrune.lean`: reverse pruning (the label fixpoint of
  `Impl/SimPrune.lean`, on incoming edges), and `simIter`, up to 8 rounds
  of: merge by reverse simulation, then by direct simulation when that
  merged states (`revMergeStep`), reverse pruning, `revWeak`, then direct
  merging and pruning when the round changed anything. Merging comes
  before pruning, as in Spot; pruning first hid a merge (8 against 9
  states on `X(((X(0) R b) <-> GFc) & F((d W Xc) W Ga))`). Under `-C`,
  pruning gives back the letters a complete state would lose entirely,
  since the sink state would cost more (without this, 5 random `-B -C`
  automata grew). The pruned automaton is kept when its edges are edges
  of the input with fewer letters (`shapeOk`), `idCert` shows inclusion
  in the input and a reverse-simulation certificate the converse.
* `Impl/RevWeak.lean`: merging of a transient state (alone in its SCC,
  no self-loop) into a state on a cycle when both reverse-simulate each
  other with all marks removed. The usual certificates cannot show this,
  since the marks on the way into the transient state differ. The new
  checker `checkBwdW` lists *weak* states (matched whatever the marks)
  besides the strong ones, and a rank per state that no edge increases;
  a strong state may be entered from a weak one only on an edge that
  decreases the rank. `checkBwdW_sound` (`Proof/RevWeak.lean`): ranks
  settle on an accepting run (`eventually_const`), after which the
  dominating paths of `checkBwd_sound` exist for the marks from that
  position on, and König's lemma of `Proof/RevSim.lean` applies.
* Speed, needed for the larger limits: `Cert.outL`/`marksL` by array
  access in compiled code (`@[csimp]` lemmas, the kernel keeps the list
  form; `outL` converted the whole edge array to a list per call); the
  relations by a worklist (`Sim.gfp`) from an initial relation filtered
  by the union of the letters of each state's edges and by masks of the
  words of up to 3 letters (at most 6 propositions), with the old
  round-based refinement below 48 states; certificates for quotients and
  pruning read off the relation before new ones are solved; and
  `checkBwdF`, the conditions of `checkBwd` with incoming-edge lists and
  membership arrays (`checkBwdF_sound`), since `checkBwd` iterates over
  every listed source for each listed target. On `ms-example=8,7` the
  pruning check took 7.5 s with `checkBwd` and 0.47 s with `checkBwdF`.
* Limits: reverse passes up to 400 states, up to 1,024 when an estimate
  of the first refinement round (initial pairs weighted by in-degrees,
  `RevSim.cost`) is at most 60M, and up to 4,096 with at most two edges
  per state; direct simulation up to 400 states or 1,024 with at most 8
  edges per state. Without the estimate, `sejk-f=8,*` (769 states, 34,000
  edges, relation 42 s) and `pps-arbiter-strict=6` timed out.

Measured against `2f00c298` (one run of `bench.py`, 8 jobs, 30 s per
formula; "excess" is the total of states minus Spot's over the formulas
all three translate, so a smaller automaton than Spot's counts negative):

| corpus | mode | states / Spot | excess | smaller | larger | failures |
|---|---|---|---:|---:|---:|---|
| random LTL | TGBA | 1.024 → 1.017 | 126 → 69 | 31 | 0 | 0 → 0 |
| random LTL | `-B -C` | 1.058 → 1.050 | 200 → 149 | 30 | 2 | 0 → 0 |
| random PSL | TGBA | 1.012 → 1.009 | 58 → 37 | 14 | 0 | 0 → 0 |
| random PSL | `-B -C` | 1.053 → 1.052 | 140 → 125 | 11 | 1 | 0 → 0 |
| PSL fusion-star | TGBA | 1.000 → 0.997 | −3 → −4 | 1 | 0 | 0 → 0 |
| PSL fusion-star | `-B -C` | 1.102 → 1.100 | 8 → 7 | 1 | 0 | 0 → 0 |
| `genltl2` | TGBA | 1.318 → 1.256 | 23,211 → 14,901 | 41 | 0 | 7 → 4 |
| `genltl2` | `-B -C` | 1.281 → 1.221 | 21,688 → 13,498 | 41 | 0 | 5 → 4 |
| named | both | 1.000 → 1.000 | 0 → 0 | 1 | 0 | 1 → 1 |

Total states on random LTL: 4,406 → 4,349 (TGBA) and 5,527 → 5,476
(`-B -C`); on the 600-formula corpus of "Reverse simulation" 2,601 →
2,576 and 3,263 → 3,237 (Spot 2,521 and 3,127). The `genltl2` failures
are timeouts near 30 s on both sides (`sejk-f=7,*`, `tv-nim-mealy=2,5`,
`pps-arbiter-*`); which ones fail changes between runs on the shared
host. On `genltl2` the gains are `kv-psi` (Spot's size), `ms-example`
(896 to 135 states at `8,6`, from direct pruning now allowed above 400
states; Spot 16 by WDBA minimization), `chomp-mealy` (392 to 251 at
`2,4`, Spot 45), `kr-nlogn` (Spot's size), `gh-r=6` (729 to 25; Spot
times out), `ms-phi-s=8` (484 to 63) and `sejk-k=6`. The larger random
`-B -C` automata (`XGX!FG(!FGa xor X(XXc <-> F!c))`: 28 to 35, and two
others by one state) have smaller TGBA (27 to 23 states) that
degeneralizes worse; adding acceptance cleanup after the rounds made the
totals worse (5,481), and skipping reverse pruning before
degeneralization too (5,494).

Rerunning `attrib.py` on the round-2 gap formulas with the new binary:

| | rand-ltl TGBA | rand-ltl `-B -C` | rand-psl `-B -C` | genltl2 TGBA |
|---|---|---|---|---|
| explained by `simul` | 42 (28) → 9 (8) | 61 (33) → 20 (11) | 16 (9) → 8 (4) | 3,028 (11) → 4 (3) |
| explained by `simul-trans-pruning` | 28 (16) → 5 (4) | 42 (24) → 16 (9) | 10 (6) → 2 (2) | 4 → 4 (3) |

and Spot's iterated simulation (`simulation`, `cosimulation`,
`scc_filter`, three times) applied to our random LTL TGBA improves 4
formulas by 6 states in total, against 19 formulas and 28 states before.

Limits and iterations: on the random corpora the limits do not matter
(identical totals with 150, 400, 1,000 and 4,000 states); one round
instead of eight gives 4,356 instead of 4,349 TGBA states, two rounds
already 4,349. On the 41 `genltl2` formulas with 250 to 3,000 states,
raising the reverse limit from 400 to 1,000 saved 4,084 states (time
×2) and the direct one 4,838 (time ×5, two timeouts), which led to the
edge and cost conditions above.

Time, translating a whole corpus in one process (best of three, same
host load for both):

| corpus | mode | `2f00c298` | now |
|---|---|---:|---:|
| random LTL | TGBA | 0.67 s | 0.74 s |
| random LTL | `-B -C` | 2.07 s | 2.37 s |
| random PSL | TGBA | 0.33 s | 0.38 s |
| random PSL | `-B -C` | 1.19 s | 0.88 s |

About a third of the `-B -C` increase on random LTL is `valRed` on the
Büchi automata, which are shaped differently now (0.45 s to 0.81 s); the
iterated simulation itself takes 0.04 s there.

`genltl2` (one process per formula): the geometric mean of the time
ratio is 1.17 (TGBA) and 1.24 (`-B -C`), the total time about equal
(4,223 s and 4,111 s with timeouts). The formulas more than twice as slow
are the ones that shrink (`kv-psi=8` 0.66 s to 2.3 s, `ms-example=8,7`
0.16 s to 5.5 s, Spot 0.5 s and 3.2 s), and `rv-counter-carry=7`,
`tv-counter-mealy=8`, `tv-double-counters-mealy=4` (0.05 to 0.26 s
before, 0.5 to 1.5 s now). Named formulas (best of three): `kr-n=4` 4.3 s and 4.2 s,
`pps-arbiter-strict=4` 2.7 s and 1.3 s, `chomp-mealy=3` 3.0 s and 4.7 s
(786 to 760 states), `tv-nim-mealy=3` 16.2 s and 25.1 s (same 510
states: the reverse passes now run on its 510 states and 35,000 edges
and find nothing; its cost estimate, 8M, is under the budget, so the
estimate does not predict the work for automata with many propositions).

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

### Hash-consed labels for large successor computations

Option 1 of `next-optimisations.md`, measured against the PR head
`61019c22` (`head`) on the shared Linux host.

**Profile.** `eu-stack` samples of `tv-nim-mealy=3` at the head showed
about 56% of the time in `Bdd.andNot` (the narrowing of `subsume`) and
22% in `Bdd.and` (products), with `Bdd.mk` and the derived `Bdd`
equality under both. A trace of the first state showed why: `subsume`
received 1754 choices and kept 1238, whose labels had up to 57453 tree
nodes (2.96 million in total). The trees share nothing, while the same
functions have small decision diagrams. On `kr-n=4` and `chomp-mealy=3`
the `Bdd` operations are a minority of the time; subsumption (`Key.sub`,
`insertKey`) and the later reductions dominate.

**Implementation.** `Impl/Arena.lean` keeps labels as identifiers of
hash-consed nodes (`vars`/`los`/`his` arrays, a unique table keyed by a
packed `Nat` with a triple-keyed fallback) and a direct-mapped operation
cache in two `Nat` arrays that grows with the node count. `and`, `or`,
`andNot` and `not` repeat the case distinctions of the tree operations
on identifiers. `Impl/SuccsG.lean` is the successor computation of
`Impl/Succs.lean` written once for any label representation
(`LabelAlg`). `Impl/SuccsFast.lean` runs it first on trees, checking
every product and kept label against a limit of 200 nodes
(`Bdd.within`), and when a label reaches the limit it starts that state
again on a fresh arena. The tableau uses `succsFast`.

**Proof boundary.** Everything is proved; nothing is checked at run time.
`Proof/Arena.lean` defines a consistency invariant `Arena.Ok` (children
older than parents, both unique tables sound and complete, every cache
entry a correct result) and proves that each operation keeps it and
yields the identifier of exactly the tree the `Bdd` operation computes
(`and_spec`, `or_spec`, `andNot_spec`, `not_spec`). The key lemma is
`toBdd_inj`: in a consistent arena equal trees have equal identifiers,
so the arena's `l = h` test agrees with `Bdd.mk`'s tree equality. The
cache needs no more than "every stored entry is correct", so lossy
overwrites and resets are free. `Proof/SuccsG.lean` proves, for any
representation with a `LabelOk` instance, that the generic computation
returns exactly `succsRaw` when its final state is good
(`hsuccsRaw_eq`). `Proof/SuccsFast.lean` gives the two instances (a tree
label stands for itself while the limit state is positive; an arena
label stands for its `toBdd`) and concludes `succsFast_eq : succsFast =
succs`, so `Proof/Succs.lean` and the tableau proofs are reused with a
rewrite and `translate_correct` keeps its statement.

**Variants measured** (before proving; times on the 4f1b5433 base).
An arena per state for every state, with `Std.HashMap` memo tables, was
1.5 times slower on `kr-n=4` (15.2 s against 9.9 s) and 1.6 times on
`chomp-mealy=3`; storing nodes in three `Nat` arrays and replacing the
memo maps with the direct-mapped cache brought it to 11.5 s and 3.3 s,
but `tv-double-counters-mealy=4` stayed 2 times slower (6.6 s against
3.3 s), because its states build arenas of over 200000 nodes for labels
that are small as trees. Skipping the cache for shallow nodes, packing
cache keys, preallocating tables and accumulator-style product loops did
not help. Threading a work budget through the tree operations cost 28%
on `chomp-mealy=3`, from the pair returned at every node; the size check
on products and kept labels costs nothing measurable. Checking only kept
labels switched too late on `chomp-mealy=3` (4.1 s); a limit of 30 nodes
switched too often (`kr-n=4` 12.1 s). The kept variant is the tree/arena
switch at 200 nodes.

**Results.** States and edges are identical to the head on every formula
that both translate. Named formulas, TGBA, three runs each (base,
head, this change):

| formula | base | head | hashcons |
|---|---:|---:|---:|
| `kr-n=4` | 9.49 s | 8.55 s | 8.79 s |
| `sejk-f=4` | 0.16 s | 0.10 s | 0.10 s |
| `chomp-mealy=3` | 3.66 s | 3.59 s | 3.02 s |
| `pps-arbiter-strict=4` | 0.28 s | 0.23 s | 0.24 s |
| `sejk-f=5` | 1.00 s | 0.52 s | 0.49 s |
| `tv-nim-mealy=3` | > 90 s | > 90 s | > 90 s; finishes in 349 s, 2763 states |
| `kr-n=5` | > 90 s | > 90 s | > 90 s |

In 60 s the head explores 48 states of `tv-nim-mealy=3` and this change
1605. In `genltl2.ltl` (30 s limit) `tv-nim-mealy=2,5` and `=3,2` now
finish in both modes, and `sejk-f=7,7` and `=7,8` in `-B -C`, both near
the limit; 22 `chomp-mealy` instances that the head abandons with "out of
memory" under the harness's 8 GiB limit after 9 to 25 s now run into the
30 s timeout instead, which raises the corpus's total time. Peak RSS over
the corpus drops from 6011 MiB to 4361 MiB. On formulas the head needs
more than 0.5 s for, the time geomean is 0.95 (TGBA) and 0.96 (`-B -C`).
`bench.py` shows 1.02 to 1.06 time ratios on the random corpora and 1.05
to 1.07 on the small `genltl2` formulas, but one process translating each
whole random corpus with `-F`, three alternating runs, takes the same
time (rand-ltl TGBA 638 to 664 ms against 639 to 645 ms; `-B -C` 2122 to
2142 ms against 2140 to 2167 ms; rand-psl within 1%), as does the set of
405 `genltl2` formulas the head translates in under 0.5 s (16.93 to
17.05 s against 16.93 to 16.98 s). The per-process ratios are noise.

`tv-nim-mealy=3` is now limited by `subsume`'s quadratic `Key.sub`
tests, whose obligation masks are big numbers here, and by
`reduceState`'s `keepUnimplied` / `nowParts`, not by labels.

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

* **General syntactic implication between the obligations of a state.**
  A prototype dropped an obligation `f` of a tableau state when another
  obligation `g` implied it by structural rules whose tableau proof is a
  choice argument (equality, `&` and `|` on either side, `g ⇒ b` giving
  `g ⇒ a U b`, `g ⇒ c` and `g ⇒ d` giving `g ⇒ c R d`, monotonicity of
  `R` and `X`). With both formulas of size at most 40, against
  `4f1b5433`, it built 4.3% fewer tableau states on random LTL, 2.4% on
  random PSL and 1.9% on `genltl`, but no final automaton changed on any
  corpus in either mode, and it was slower: `genltl` took 287 s instead
  of 224 s with one more timeout, and `kr-n=4` 29.0 s instead of 10.6 s.
  Almost every drop was a disjunct or an until goal under `X`. A rule
  restricted to exactly that case (`Nnf.weakens`, fully proved) built
  19,226 instead of 19,981 tableau states on `kr-n=4` and saved 7% of its
  time, changed no automaton and left the random corpora unchanged; it
  was not kept, because 7% on one family does not justify the proof.
  The tableau gap on `kr-n=4` is not an implication gap: Spot's own
  `ltl_to_tgba_fm` builds 7,217 states for it without a simplifier
  (5,781 with `--low --any`), against our 19,226.
* **Reverse-simulation quotients validated by bounded-delay
  certificates.** The bounded-delay checker (`Impl/DelayCert.lean`) and
  `InclProof.trans` were already proved but unused. A pass merged states
  that reverse-simulate each other, then pruned and merged by direct
  simulation, for up to four rounds on automata of at most 60 states, and
  kept a round only when a fair certificate, or a delay-1 or delay-2
  certificate chained through a copy of the result split along the
  input's letter classes, proved it equivalent. A new solver of the
  delay game produced the certificates. On random LTL it removed 75 TGBA
  and 82 `-B -C` states, and on the 600-formula corpus of "Reverse
  simulation" 47 and 53, against 74 and 77 for the reverse-simulation
  certificates above, which validate every candidate. Translating a whole
  corpus in one process it was 2.28 times slower on random LTL (TGBA)
  and 1.21 times on the small `genltl` formulas, so it was discarded.
  Lookahead certificates were not tried: the certificate study found
  lookahead ≤ 3 weaker than delay ≤ 2. The pass's one lasting result is
  a fix to `ValRed.numberOpts`, which read `keys.size` after
  `keys.push`, so the game's key array was copied for every new node;
  that fix is kept.

### Combined result

The input simplification, the reverse-simulation certificates, the
`numberOpts` fix and the hash-consed labels were measured together
against `61019c22` and against Spot 2.16.3, on one quiet Linux host with
8 parallel jobs and 30 s per formula. The corpora are 1000 random LTL
formulas (`randltl -n 1000 --seed 20261212 a b c d --tree-size=5..25`),
932 random PSL formulas (the same with `--psl`, without `[:*]`) and 624
`genltl` formulas (every family at parameters 1 to 8). States and edges
are geometric means of ours / Spot over the formulas both translate;
"failed" counts formulas Spot translates and we do not, "Spot failed"
the converse; times are totals over formulas both translate, one process
per formula.

| set | options | version | states | edges | ours ≤ Spot | failed | Spot failed | time ours / Spot |
|---|---|---|---:|---:|---:|---:|---:|---|
| random LTL | TGBA | `61019c22` | 1.06 | 1.08 | 849 | 0 | 0 | 18 s / 18 s |
| random LTL | TGBA | now | 1.02 | 1.03 | 923 | 0 | 0 | 19 s / 18 s |
| random LTL | `-B -C` | `61019c22` | 1.09 | 1.12 | 782 | 0 | 0 | 18 s / 18 s |
| random LTL | `-B -C` | now | 1.06 | 1.07 | 856 | 0 | 0 | 19 s / 18 s |
| random PSL | TGBA | `61019c22` | 1.03 | 1.03 | 865 | 0 | 0 | 17 s / 17 s |
| random PSL | TGBA | now | 1.01 | 1.01 | 891 | 0 | 0 | 18 s / 17 s |
| random PSL | `-B -C` | `61019c22` | 1.07 | 1.07 | 797 | 0 | 0 | 17 s / 17 s |
| random PSL | `-B -C` | now | 1.05 | 1.06 | 825 | 0 | 0 | 18 s / 17 s |
| `genltl` | TGBA | `61019c22` | 1.66 | 1.60 | 213 | 11 | 26 | 399 s / 324 s |
| `genltl` | TGBA | now | 1.32 | 1.29 | 370 | 8 | 26 | 335 s / 322 s |
| `genltl` | `-B -C` | `61019c22` | 1.56 | 1.59 | 193 | 16 | 25 | 441 s / 287 s |
| `genltl` | `-B -C` | now | 1.30 | 1.31 | 346 | 8 | 28 | 422 s / 315 s |

Each random formula takes about 18 ms per process for both translators,
mostly start-up. Translating each whole random corpus in one process
(`-F`, best of three):

| corpus | options | Spot | `61019c22` | now |
|---|---|---:|---:|---:|
| random LTL | TGBA | 0.72 s | 0.67 s | 0.67 s |
| random LTL | `-B -C` | 0.78 s | 2.14 s | 2.05 s |
| random PSL | TGBA | 0.32 s | 0.32 s | 0.37 s |
| random PSL | `-B -C` | 0.34 s | 0.95 s | 1.19 s |

The 390 `genltl` formulas that `61019c22` translates in under 0.2 s take
7.7 s instead of 8.0 s (TGBA) and 96 s instead of 165 s (`-B -C`) in one
process. Named formulas, TGBA (`-B -C` behaves the same):

| formula | `61019c22` | now | Spot |
|---|---|---|---|
| `kr-n=4` | 131 states, 8.5 s | 130 states, 3.9 s | 130 states, 0.46 s |
| `sejk-f=4` | 19 states, 0.10 s | 16 states, 0.09 s | 16 states, 0.16 s |
| `chomp-mealy=3` | 786 states, 3.6 s | 786 states, 2.9 s | 60 states, 28 s |
| `tv-nim-mealy=3` | > 30 s | 510 states, 15.7 s | > 30 s |
| `pps-arbiter-strict=4` | 403 states, 0.23 s | 175 states, 2.6 s | 175 states, 0.88 s |

`tv-nim-mealy=3` finishes only with both the simplified input and the
hash-consed labels (511 states in 29 s with `-B -C`). The slowdown of
`pps-arbiter-strict=4` (`-B -C`: 0.29 s to 7.0 s) is direct simulation on
an automaton that the smaller input brings below its 400-state limit.

### Unbounded fusion-star

Not an optimisation, but measured with the same harness. `r[:+]` is a SERE
constructor (`Spec/Sere.lean`, `fplus`); `r[:*]`, `r[:*i..]` are parser
sugar over it (`r[:*0..] = 1 | r[:+]`, `r[:*(n+1)..] = r : r[:*n..]`).
Its derivatives are those of `r`, each also fused with `r[:+]` (except a
residual `eps`); no fixpoint is needed, because a copy of `r` that matches
one letter can be dropped from a match (`NFIter_first`). Everything is
proved; nothing is checked at run time.

On the 68 random PSL formulas with `[:*]` (`rand-psl-fstar.ltl`), the PR
head translates 37 (bounded fusion-stars only) and this version all 68,
at 0.999 (TGBA) and 1.101 (`-B -C`) times Spot's states; on the other
corpora the automata are identical. Fused chains of SEREs with many
derivatives are slow inside `G` or `M`, as they already were for `:`
(`G({a[*]:a[*]:a[*]:a[*]:a[*]:a[*]}<>=> e)` times out at the PR head);
`x M ({a[*3..][:*3..]}<>=> e)` takes 43 s, and
`(F1 -> "a b") M ({a[*3..][:*6..]}<>=> e)` times out, against 0.03 s for
Spot.

### One choice per label for `{r}<>-> f` and `{r}`

The fusion slowdown recorded above came from the tableau step. `expand`
made one choice per live residual of `{r}<>-> f` and of `{r}`; a fused
chain `a[*]:a[*]:…` has one residual per copy, all labelled `a`, and
under `G` or `M` several such obligations are active at once, so their
choices multiplied. Now `byLabel` (`Impl/Tableau.lean`) groups the live
residuals by label, and each group gives one choice whose next obligation
is over the disjunction (`orList`) of its residuals. The nullable
branches and `{r}[]-> f`, `!{r}` are unchanged. Proved: `byLabel_sound`
(a match of a group is a match of a member with the same label) and
`byLabel_complete` (every residual's matches are matches of its group);
the breakpoint argument for `{r}<>-> f` needs only that the successor
obligation matches no later than the shortest match of `r`, which the
group does. Nothing is checked at run time.

The first prototype grouped by letter class instead (`NSere.partitions`,
the subset construction of `.fm`). It fixes the same formulas, but turns
the per-obligation choice into a subset construction, which is larger
when residuals have different but overlapping labels:
`F({(a|b)[*2..]:(a|d)[*2..]:(b|d)[*2..]:a[*2..]}<>-> e)` grows from 6 to
15 states (Spot 6), `G(c -> ({…same…}<>-> e))` from 15 to 38 (Spot 16;
but 13 s to 0.5 s), and with the classes also for `{r}`,
`G(c -> {(a|b)[*2..];(a|d)[*2..];(b|d)[*2..];a[*2..];e})` from 41 to 153
states (Spot's 153). On rand-psl-fstar it adds 4 states, on 400
SERE-heavy random formulas 2. Grouping by equal label leaves all of these
unchanged. The class version is better on one fuzzer formula,
`("q\"t" | (X[!]Ua & XaUb)) R (((({!a}[]=> a) -> xorb) xor (({b}[]=> "F x") & ({1;{c;[*0..1];{a | !c}}[:*1..2]}<>=> q))) -> e)`:
1646 states in 95 s before, 722 in 62 s by class, 2125 in 100 s by label
(Spot: 345 in 4.6 s).

Measured against the fusion-star binary (`bins/fstar`), same run, times
the same over three runs:

| formula | before | after |
|---|---|---|
| `G({a[*]:a[*]:a[*]:a[*]:a[*]:a[*]}<>-> e)` | 0.29 s | 0.008 s |
| `x M ({a[*3..][:*3..]}<>-> e)` | 25 s | 0.04 s |
| `(F1-> "a b") M ({a[*3..][:*6..]}<>-> e)` | > 60 s | 1.0 s (14 states, Spot 14) |
| `G(c -> {(a[*2..]:a[*2..]:a[*2..]:a[*2..])&&(true[*5..]);b})` | 36 s | 0.016 s |
| `G(c -> {(a[*3..][:*6..]);b})` | > 60 s | 37 s (14 states, Spot 14 in 0.23 s) |
| `G(c -> {a[*1..3]:a[*1..3]:a[*1..3]:a[*1..3]:a[*1..3];b})` | 1.4 s, 29 edges | 0.67 s, 34 edges |
| `G(c -> ({(a\|b)[*2..]:(a\|d)[*2..]:(b\|d)[*2..]:a[*2..]}<>-> e))` | 13 s | 13 s |

All are equivalent to Spot's automata. On the corpora (TGBA / `-B -C`):
rand-psl identical (3041 / 3895 states); rand-psl-fstar the same totals
(191 / 234), one formula smaller and one larger; 400 SERE-heavy random
formulas 1010 to 1008 and 1344 to 1342 states, none larger; named and
genltl2 (no SEREs, same code path) identical automata, time differences
within the host noise (equal when re-run sequentially).

### Degeneralization and the state-based automaton

Measured at `2f00c298` on the `-B -C` gap formulas of round 2 (where we
are larger than Spot and Spot with `degen-lskip=0` or `ba-simul=0` is no
smaller). Spot's `autfilt -B -C -x simul=0,ba-simul=0,wdba-minimize=0` on
our own TGBA, that is Spot's degeneralizer with all its heuristics
(`lskip`, `lcache`, `degen-reset`, `degen-remscc`, the in/out common
acceptance sets) but none of its simulations, gives 5544 states on
rand-ltl and 3867 on rand-psl, against our 5527 and 3895; with
`ba-simul=3` 5493 and 3853. Turning off any single `degen-*` option of
Spot changes nothing except `degen-lskip=0` (5952), which we already do.
Spot's SBA degeneralization applied to our `-b` output is never smaller
than our state-based conversion of it (5497 against 5477). So Spot's
degeneralizer has no systematic advantage over ours; the gap came from
three things, of which the first is not a degeneralization feature at
all.

* **Empty languages with `-C`** (implemented, `rejecting`,
  `rejecting_spec` in `Proof/Complete.lean`). An automaton whose start
  state has no edge has an empty language; completion now returns one
  state with a non-accepting `[t]` loop, as Spot does, instead of the
  start state plus a sink. This is 38 states on rand-ltl and 45 on
  rand-psl (every formula equivalent to false), in `-C` modes only.
* **All reductions after the switch to state-based acceptance**
  (implemented, `sbReduceStage`). Before, only the validated merging
  (`valRed`, `revIter`) ran on the state-based automaton. Running the full
  `reduce` (prune, bisimulation, direct simulation, which now compares
  state marks, edge pruning, then the validated merging) saves 12 states
  on rand-ltl and 3 on rand-psl. On large automata it cost up to twice
  the time with no gain (`chomp-mealy=1,8` 13.9 s to 27.5 s, `Fp1 & … &
  Fp8` 3.1 s to 5.7 s, all 75 genltl2 formulas taking 1 to 25 s: 515 s to
  573 s, same states), so it runs only up to 100 states (`sbReduceMax`);
  larger automata get the validated merging as before. Limits of 30, 100
  and 300 states give the same random-corpus totals.
* **The order of the acceptance sets** (implemented, `degenSAut A ord`,
  `degenTry`). The levels of the degeneralization wait for the sets in an
  order; Spot uses `k-1, …, 0`, we used `0, …, k-1`, and neither is better
  overall (reversed alone: rand-ltl -B -C 5473 against 5477, 62 formulas
  smaller and 12 larger). Degeneralizing along both and keeping the
  smaller result (states, then edges) gives 5452 and 3843. Trying all
  rotations and their reversals (2k orders up to four sets) gives 5449 and
  3843 but on genltl2 two more timeouts and six larger automata, because
  the raw size misleads (`tv-uu=6` 44 states against 34); all
  permutations up to four sets give 5453. Choosing the order by the size
  after the reductions would save 7 more states on rand-ltl at twice the
  reduction cost. The second order is tried only when the first result
  has at most 1000 states (`degenTryMax`). `degen_accepts` is proved for
  every order that lists every set below `k` and nothing else
  (`validOrder`), which is checked at run time.

Investigated and discarded: the remaining heuristics of Spot's
`degen.cc`, prototyped on top of the above with Tarjan components
(`Acc.components`). Adding to an edge the sets common to all internal
outgoing edges of its destination, choosing the level on entering a
component from the sets common to the destination's internal edges
(Spot's `otheracc`), skipping levels again after a wrap, and resetting the
level to 0 on edges between components (`degen-reset`): rand-ltl -B -C
5480, 5475 and 5476 for the first three cumulatively (5482 with the reset
alone) against 5477, rand-psl 3848 to 3850 against 3847. With both
orders, the reset gives 5455 / 3836 against 5452 / 3843 without it; the
7 states on rand-psl did not justify the component proof. The reset does
make `Xd R (F(c xor Xa) M (F!b | GFd))` five times faster (0.83 s to
0.17 s, 30 to 31 states).

Result (bench.py, reference `2f00c298`, `-B -C`): rand-ltl 5527 to 5452
states (Spot ratio 1.058 to 1.027, 59 formulas smaller, 1 larger),
rand-psl 3895 to 3843 (1.053 to 1.017, 52 smaller, 1 larger),
rand-psl-fstar 234 to 225 (1.102 to 1.006, 9 smaller); `-b` rand-ltl
4425 to 4420, rand-psl 3037 to 3034. genltl2 -B -C keeps the same states
(55963, ratio 1.299) and gains 101 edges (ratio 1.307 to 1.314): on
`sejk-f` the reversed order gives a smaller raw degeneralization that
reduces to the same states with 2 to 12 more edges (on `tv-uu` and
`pps-arbiter` it gives fewer). Breaking ties of states by the raw edge
count is still better than ignoring edges (rand-ltl 5452 against 5458).
TGBA output is unchanged on every corpus. The one
larger formula on each corpus is a case where the smaller raw
degeneralization reduces worse (rand-psl: `Xd R (F(c xor Xa) M (F!b |
GFd))`, 30 to 35 states). Time in one process (`-F`, best of 3, host
load about 60): rand-ltl -B -C 2.56 s to 2.65 s, rand-psl 1.57 s to
1.74 s; the named formulas re-timed sequentially are unchanged (kr-n=4
5.9 / 6.3 s, sejk-f=4 1.0 / 0.9 s, pps-arbiter-strict=4 10.6 / 11.1 s).
Spot attribution on the round-2 gap formulas, rand-ltl -B -C: excess
252 states (144 formulas) to 184 (91), `degen-lskip` 49 to 26, `ba-simul`
23 to 18; rand-psl -B -C: 148 (107) to 91 (56), `degen-lskip` 22 to 17,
`ba-simul` 4 to 1. What `degen-lskip=0` still "explains" is not level
skipping, which we do; Spot without it is just larger. Most of the rest
is WDBA minimization (100 and 56 states).

### Split conjunctions and `G F` automata

Two formula-level constructions of Spot's `translate.cc`, which explained
most of the `genltl2` gap at `2f00c298` (14,310 of 23,937 excess TGBA
states over Spot, by Spot's `-x gf-guarantee=0` and `-x ltl-split=0`).
Both are in `Impl/Split.lean` and `Proof/Split.lean`, and are proved;
the run-time checks are on component numbers only.

* **`ltl-split`** (`Split.plan`). A formula that is not a syntactic
  obligation and is a conjunction with suspendable `G` conjuncts is split
  into the obligations, the rest and the suspendable conjuncts, with
  Spot's rules: for TGBA, `G (q & e & f) = q & G e & G f` first
  (suspendable `q`, eventual `e`), safety obligations join the rest when
  there is one, and for Büchi output the suspendable conjuncts stay apart
  only when there is no rest. Each part is translated by the same
  function, two levels deep, and the automata are multiplied
  (`Split.product`). The automaton of a suspendable conjunct runs only
  while the other one is in an accepting component, and restarts when it
  enters one (Spot's `product_susp`). `prod_accepts` proves the product's
  language is the intersection when the components settle along every
  run, every accepting run settles in a target, and the right automaton
  is suspendable (or every state is a target); the components and their
  flags come from `Impl/Acc.lean` and are checked by `Acc.check`, and
  when that check fails or the right automaton has no set the plain
  product is built. `plan_spec` proves the split keeps the meaning. Spot
  splits disjunctions too, but only for deterministic or parity output,
  so there is no union.
* **`gf-guarantee`** (`Split.gfAut`). For `G F a`, and `G (F a & F b & …)`
  read as `G F (a & F (b & …))`, the automaton of `F a` is built and its
  edges into the accepting sink `t` (a `true` self-loop with every set)
  are sent back to the start with the only Büchi mark. `gfCheck` checks,
  with the same component numbers, that some set is on internal edges
  only at `t`, so every accepting run of `F a` reaches `t`. Then
  `gf_sound` (the result accepts only words with infinitely many suffixes
  accepted by `F a`) and `gf_complete` (it accepts every word all of whose
  suffixes are) give `G F a` (`gfCand_spec`); suffixes are related to
  positions by `sat_shift` (`Proof/Shift.lean`). Spot minimises the
  `F a` automaton as a WDBA first and replays histories into the
  start state; on `GF(a <-> X^n a)` our nondeterministic `F a` automaton
  gives Spot's 2n+1 states for n ≥ 3 (3^n before), and one state more
  than Spot for n = 1, 2. The result replaces the normal one
  when it has fewer states (then fewer sets): for the whole formula after
  the last stage, for a split part before the Büchi stage.

The pipeline is `tgbaOf` and `finish` (`Impl/Pipeline.lean`);
`translate_correct` keeps its statement. Measured against `2f00c298`
(`bins/fusion`); "split" and "gf" are unverified prototypes with only
one construction, the same code otherwise. States are geometric means of
ours / Spot and totals over the formulas both translate; "smaller" and
"larger" are against `2f00c298`.

| corpus | mode | `2f00c298` | split | gf | both (final) | smaller / larger |
|---|---|---|---|---|---|---|
| genltl2 | TGBA | 1.323, 54,568 | 1.277, 49,054 | 1.261, 44,853 | 1.084, 37,542 | 55 / 0 |
| genltl2 | `-B -C` | 1.299, 55,963 | 1.253, 50,449 | 1.241, 46,210 | 1.076, 38,634 | 47 / 0 |
| rand-ltl | TGBA | 1.024, 4,406 | same | same | 1.024, 4,406 | 0 / 0 |
| rand-ltl | `-B -C` | 1.058, 5,527 | same | same | 1.058, 5,527 | 0 / 0 |
| rand-psl | TGBA | 1.012, 3,041 | same | same | 1.011, 3,039 | 1 / 0 |
| rand-psl | `-B -C` | 1.053, 3,895 | same | same | 1.053, 3,895 | 0 / 0 |
| rand-psl-fstar | TGBA / `-B -C` | 191 / 234 | same | same | 191 / 234 | 0 / 0 |
| named | TGBA / `-B -C` | 1,126 / 206 | same | same | 1,126 / 206 | 0 / 0 |
| 600-formula corpus | TGBA / `-B -C` | 2,601 / 3,263 | | | 2,600 / 3,263 | |

The two constructions are worth more together than apart. In
`ms-example=k,n` (`F (b1 & F (b2 & …)) & G F (a1 & X a2 & …)`) the `G F`
construction alone does not apply to the conjunction, and the split alone
keeps the tableau's 2^(k-1) states for the `G F` part: `ms-example=8,8`
has 1,152 states at `2f00c298`, 1,152 with `gf` alone, 136 with the
split alone and 16 with both, as Spot (n+k). On `genltl2` the excess
over Spot falls from 23,937 states on 109 formulas to 6,911 on 55 (TGBA)
and from 23,909 on 128 to 6,938 on 81 (`-B -C`); what `gf-guarantee`
and `ltl-split` explain drops from 10,623 and 3,687 to 2 and 0 (TGBA) and
from 10,576 and 3,644 to 1 and 0 (`-B -C`) (`attrib.py` on the
round-2 gap formulas). Most of the rest is
WDBA minimisation (1,331 on 30 formulas) and simulation (3,028 on 11).

One process over a whole corpus (`-F`, best of 3, loaded host) takes the
same time: rand-ltl 0.74 / 0.75 s (TGBA) and 2.32 / 2.39 s (`-B -C`),
rand-psl 0.39 / 0.38 s and 1.32 / 1.34 s, ours / `2f00c298`. A `G F`
formula is translated twice (the `F a` automaton and the whole formula),
which shows on slow ones: `G F (((c W a) R d) <-> X X G (F a & X c))`
with `-B -C` takes 45 s against 36 s at `2f00c298`, for the same 66
states. Not done: Spot moves the start state of a deterministic
suspendable automaton into its bottom component, splits under leading
`X`s, and uses `product_or` and `product_xor` for other outputs.

### WDBA minimisation (implemented)

Spot's `wdba-minimize` (`minimize_obligation`, `spot/twaalgos/minimize.cc`)
was the largest single explanation of the size gap on random formulas
(attribution at `2f00c298`: 60 of 157 excess TGBA states on rand-ltl, 98
of 252 with `-B -C`, 56 of 148 on rand-psl `-B -C`, and 1331 states on
genltl2, mostly `chomp-mealy`).

*Construction (unverified, `Impl/Wdba.lean`).* The powerset of the
automaton after the first reductions, with the letters of each set split
into parts with distinct destination sets by refining one destination
label at a time; the accepting components of the powerset are those under
an accepting component of its product with the automaton; Löding's levels
give the final and non-final states and drop the components that reach no
accepting one; partition refinement minimises the result like a DFA. The
candidate has one acceptance set on states, so it suits `-B` and `-S`.

*Validation (proved).* The candidate `M` replaces the result `R` only
when, completed if `-C` asks for it, it has fewer states (or as many and
fewer edges) and passes two emptiness checks: `A × flipAcc (complete M)`,
which shows `L(A) ⊆ L(M)` for the automaton `A` of the formula, and
`M × A¬` for the tableau automaton `A¬` of the negated formula (with
merged parallel edges, not reduced: the reductions of `A¬` took 11 s on
`sejk-f=4`). The emptiness checker (`Impl/Empty.lean`) is generic: it
explores the product of two generalized Büchi automata, numbers its
components (Tarjan, unverified) and emits a certificate, a component
number for each product state and a missing acceptance set for each
component; `check` verifies that every enabled product edge leads to a
listed state with a smaller number, or an equal one and without the
missing set. `isEmpty_sound` (`Proof/Empty.lean`, and `isEmpty_sound_hoa`
for the HOA automata of `Spec/Omega.lean`) needs only that check: the
numbers along a pair of runs settle, and then one set is never visited.
`flipAcc_accepts` (`Proof/Wdba.lean`) shows that a complete automaton with
one set rejects a word only if the automaton with flipped edge marks
accepts it; neither determinism nor weakness of `M` is needed, so the
proof never mentions the WDBA theory. `wdbaStage_spec`
(`Proof/Pipeline.lean`) combines them; `translate_correct` is unchanged.

*Effort.* Unbounded, the stage made `sejk-f=4` 100 times slower (0.1 s to
10 s, a wrong candidate for a non-obligation, rejected only after the
negation was translated) and `tv-nim-mealy=3` time out (the powerset
of a 510-state automaton over many propositions). Now:

* it is not tried when `R` has one state or is deterministic (on the
  random corpora the candidate was never smaller then), nor when the
  automaton has more than 1000 states (64 for formulas that are not
  syntactic obligations);
* the powerset is limited to `2048 + m` states for syntactic obligations
  (Spot's classification in `spot/tl/formula.cc`, `Wdba.isObligation`)
  and `2m + 2` otherwise (`m` the automaton's states), and the label
  splitting to 10^8 and 2·10^6 units of work (`wdbaEffort`);
* before the negation is translated, up to 48 ultimately periodic words
  along lassos through accepting states of `M` (all-false, all-true and
  pseudo-random letters) are tested against `A` (`Wdba.refuted`); on
  rand-ltl this rejects 210 of the 273 candidates smaller than `R`, and
  49 of the other 63 are accepted (the inclusion check rejected none);
* the negation's tableau may have at most `2n + 20` states (`n + 20` for
  non-obligations), `n` the formula's; unless the candidate has at most
  half the states of `R`, the negation is only translated when `n ≤ 100`,
  with at most `n + 20` states (on the random corpora the negation of an
  accepted candidate never had more than `n + 4`; the negations of
  `tv-nim-mealy` cost as much per tableau state as the formula itself,
  about 0.17 s at `2,4`).

Two prototypes were slower and discarded: splitting by destination with
Shannon expansion over the propositions (exponential in the propositions
of `tv-nim-mealy`), and a powerset that records for every part the edges
it follows so that the product with the automaton needs no conjunctions
(more parts, `tv-nim-mealy=3` 66 s).

*Result* (`bins/fusion` = `2f00c298` as reference, same run, 30 s
limit; states summed over formulas both translate):

| corpus | mode | ref states | WDBA states | ref / Spot | WDBA / Spot | smaller | larger |
|---|---|---:|---:|---:|---:|---:|---:|
| rand-ltl (1000) | TGBA | 4406 | 4322 | 1.024 | 1.004 | 38 | 0 |
| rand-ltl | `-B -C` | 5527 | 5399 | 1.058 | 1.030 | 58 | 0 |
| rand-psl (932) | TGBA | 3041 | 3006 | 1.012 | 1.003 | 25 | 0 |
| rand-psl | `-B -C` | 3895 | 3831 | 1.053 | 1.038 | 41 | 0 |
| rand-psl-fstar (68) | TGBA | 191 | 189 | 1.000 | 0.995 | 2 | 0 |
| rand-psl-fstar | `-B -C` | 234 | 230 | 1.102 | 1.091 | 3 | 0 |
| 600-formula corpus | TGBA | 2601 | 2569 | 1.017 | 1.010 | 16 | 0 |
| 600-formula corpus | `-B -C` | 3263 | 3204 | 1.052 | 1.036 | 35 | 0 |
| genltl2 (624) | TGBA | 55494 | 52519 | 1.318 | 1.237 | 31 | 0 |
| genltl2 | `-B -C` | 56165 | 53208 | 1.296 | 1.213 | 50 | 0 |

The ratios are geometric means of the per-formula ratios to Spot. On
`named`, `chomp-mealy=3` drops from 786 to 60 states (TGBA, Spot 60 in
29.5 s when it finishes) and from 787 to 61 (`-B -C`, Spot times out);
the others are unchanged. On 500 random LTL and 300 random PSL formulas
that Spot classifies as (semantic) obligations, totals go from 1797 to
1688 (Spot 1682) and 2212 to 2073 (Spot 2030) for LTL, 840 to 825
(Spot 825) and 1077 to 1053 (Spot 1034) for PSL, TGBA and `-B -C`.
After it, `attrib.py` attributes to `wdba-minimize` 7 excess TGBA states
(2 formulas) on rand-ltl, 8 (2) with `-B -C`, and 5 (1) on rand-psl
`-B -C`, against 60, 98 and 56 before.

Time in one process (`ltl2tgba -F`, best of 3, wall clock, loaded host):
rand-ltl 0.67 s to 0.76 s (TGBA, +14%) and 2.06 s to 2.15 s (`-B -C`,
+5%), rand-psl 0.33 s to 0.39 s (+17%) and 1.19 s to 1.27 s (+7%).
Spot takes 0.89 s and 0.38 s on rand-ltl and rand-psl (TGBA). Most of
the extra time on rand-ltl is the candidate construction on the 414
formulas where it is tried (mostly the powerset and its product with the
automaton), the rest the checks and the 63 translations of negations.
`tv-nim-mealy=3` takes 20 s instead of 17 s (its powerset runs out of
budget) and `chomp-mealy=3` 8.9 s instead of 3.8 s.

On genltl2 the gains are in `chomp-mealy` (2732 states over 13
formulas, in both modes), `tv-counter-mealy` (998 over 7, e.g. 767 to
257 states at 8), `tv-nim-mealy` (13 / 32), `eil-gsi` (8), `gh-q` (1 / 6)
and, with `-B -C`, `ccj-beta` and `ccj-beta-prime` (13). These close
nearly all of the `chomp-mealy` excess over Spot (2774 states at
`2f00c298`) and all of the `tv-counter-mealy` excess (998). Slower by more than 2 s: `chomp-mealy=3,3` (3.8 s to 8.9 s),
`tv-nim-mealy=1,8` (0.9 s to 4.5 s, no gain: the negation exceeds its
limit), `tv-nim-mealy=2,4` (24.5 s to 28.9 s, and with `-B -C` 23.5 s to
a timeout; the candidate alone costs 4 s) and `tv-nim-mealy=3,3`; Spot
times out on all of these but `chomp-mealy=3,3` (TGBA, 29.5 s). The
other differences in translated formulas (`sejk-f=7,*`) are timeouts near
30 s in either binary, where the stage is not tried.

### Combined result (round 2)

The four round-2 branches combined on `2f00c298`, in the order iterated
simulation, degeneralization and state-based reductions, split and
`G F` automata, WDBA minimisation (one commit or group each, so that each
step can be built and measured on its own).

*How the stages fit together.* `reduce` takes the `keep` flag of the
iterated simulation (`o.complete`) everywhere, including in the split's
`core`, `gfCand`, `prodList` and `tgbaOf`, so every split part and every
product of parts gets the full per-part pipeline with simIter. `finish`
runs the state-based reductions of the degeneralization branch
(`sbReduceStage`: all of `reduce` up to 100 states, the validated merging
with `revIter` above). `front` translates the whole formula with `tgbaOf`;
`translate` is `front`, `finish`, `withGF`, then `wdbaStage` on the final
automaton of the whole formula, with the `tgbaOf` automaton as the
automaton the candidate is built from and checked against. The WDBA
effort needs the formula's tableau size `n`: `coreN` returns it when the
formula is not split, and for a split formula the states of the product
stand in for it. WDBA is not applied per split part: `Split.plan` splits
only formulas that are not syntactic obligations, and on the remaining
gap (below) Spot's `ltl-split` explains nothing. Name clashes: the
degeneralization's `smaller` is `degenSmaller`, the split's is
`fewerStates` (the simulation's `smaller` in `Impl/RevPrune.lean` keeps
its name), and the WDBA branch's `GAut.numEdges` is the one of
`Impl/Sim.lean`. `tableau_stage` takes the exploration limit, as the WDBA
branch needed for the negation.

*Each part's contribution* (`bench.py`, one run, reference `2f00c298`
first, 30 s per formula; states summed over the formulas Spot and that
binary both translate; smaller/larger against the reference):

| corpus | mode | ref | + sim | + degen | + split | + WDBA (final) |
|---|---|---:|---:|---:|---:|---:|
| rand-ltl | TGBA | 4406 (1.024) | 4349 (1.017) | 4349 | 4349 | 4279 (0.999), 64 / 0 |
| rand-ltl | `-B -C` | 5527 (1.058) | 5476 (1.050) | 5413 (1.021) | 5413 | 5304 (0.997), 136 / 3 |
| rand-psl | TGBA | 3041 (1.012) | 3020 (1.009) | 3020 | 3018 (1.008) | 2987 (1.000), 36 / 0 |
| rand-psl | `-B -C` | 3895 (1.053) | 3880 (1.052) | 3820 (1.014) | 3820 | 3764 (1.000), 100 / 1 |
| rand-psl-fstar | TGBA | 191 (1.000) | 190 (0.997) | 190 | 190 | 189 (0.995), 2 / 0 |
| rand-psl-fstar | `-B -C` | 234 (1.102) | 233 (1.100) | 224 (1.003) | 224 | 221 (0.996), 12 / 0 |
| 600-formula corpus | TGBA | 2601 (1.017) | 2576 (1.013) | 2576 | 2575 | 2546 (1.006), 30 / 0 |
| 600-formula corpus | `-B -C` | 3263 (1.052) | 3237 (1.048) | 3201 (1.019) | 3201 | 3146 (1.005), 76 / 0 |
| genltl2 | TGBA | 56341 (1.322) | 48468 (1.261) | 48468 | 35940 (1.070) | 32973 (1.010), 103 / 0 |
| genltl2 | `-B -C` | 56383 (1.293) | 48073 (1.233) | 48073 | 35600 (1.063) | 33295 (1.005), 114 / 0 |

Ratios in parentheses are geometric means of ours / Spot. On genltl2 the
reference fails on 8 formulas that Spot translates, every step on 6
(TGBA) and 8 (`-B -C`), so the reference's total covers 4 fewer
formulas. `named` (7 formulas) is unchanged in states where Spot
finishes (340 TGBA, 206 `-B -C`); `chomp-mealy=3` drops from 786 to 60
states, where Spot needs 29 s or times out. The gains add up: against the
best of the four branches alone, per formula, the combination is never
larger in TGBA and larger by 9 states on 3 rand-ltl formulas and 1 on one
rand-psl formula with `-B -C`; the largest of these
(`XGX!FG(!FGa xor X(XXc <-> F!c))`, 28 to 35 states) is the iterated
simulation's own case, already at its step.

*Spot comparison* (`spottable.py`, same run; "failed": Spot translates
and we do not; "Spot failed": the converse):

| set | options | version | states | edges | ours ≤ Spot | ours < Spot | failed | Spot failed | time ours / Spot |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| random LTL | TGBA | `2f00c298` | 1.02 | 1.03 | 923 | 17 | 0 | 0 | 14 s / 15 s |
| random LTL | TGBA | now | 1.00 | 0.99 | 983 | 20 | 0 | 0 | 15 s / 15 s |
| random LTL | `-B -C` | `2f00c298` | 1.06 | 1.07 | 856 | 28 | 0 | 0 | 15 s / 15 s |
| random LTL | `-B -C` | now | 1.00 | 0.99 | 986 | 34 | 0 | 0 | 16 s / 15 s |
| random PSL | TGBA | `2f00c298` | 1.01 | 1.01 | 891 | 5 | 0 | 0 | 13 s / 15 s |
| random PSL | TGBA | now | 1.00 | 1.00 | 922 | 9 | 0 | 0 | 14 s / 15 s |
| random PSL | `-B -C` | `2f00c298` | 1.05 | 1.06 | 825 | 7 | 0 | 0 | 14 s / 15 s |
| random PSL | `-B -C` | now | 1.00 | 1.00 | 923 | 7 | 0 | 0 | 15 s / 15 s |
| `genltl` | TGBA | `2f00c298` | 1.32 | 1.29 | 370 | 0 | 8 | 26 | 365 s / 322 s |
| `genltl` | TGBA | now | 1.01 | 0.96 | 466 | 0 | 6 | 28 | 381 s / 336 s |
| `genltl` | `-B -C` | `2f00c298` | 1.29 | 1.30 | 345 | 4 | 8 | 29 | 438 s / 298 s |
| `genltl` | `-B -C` | now | 1.00 | 1.00 | 450 | 4 | 8 | 34 | 409 s / 298 s |

*Time.* Whole corpus in one process (`-F`, best of 3, host load about
9), reference, the four steps:

| corpus | mode | ref | + sim | + degen | + split | + WDBA |
|---|---|---:|---:|---:|---:|---:|
| rand-ltl | TGBA | 0.66 s | 0.75 s | 0.73 s | 0.75 s | 0.82 s |
| rand-ltl | `-B -C` | 2.04 s | 2.35 s | 2.35 s | 2.35 s | 2.42 s |
| rand-psl | TGBA | 0.32 s | 0.37 s | 0.37 s | 0.38 s | 0.43 s |
| rand-psl | `-B -C` | 1.19 s | 0.88 s | 0.98 s | 0.98 s | 1.04 s |

The costs are those of the branches alone (iterated simulation and the
WDBA candidates), with no extra cost from combining them. Formulas that
some branch made slower (TGBA, one process, best of 3):

| formula | ref | + sim | + degen | + split | + WDBA |
|---|---|---|---|---|---|
| `chomp-mealy=3` | 786 st., 2.9 s | 760, 5.0 s | 760, 5.3 s | 760, 5.4 s | 60, 10.0 s |
| `kv-psi=8` | 3072 st., 0.58 s | 1279, 2.2 s | 1279, 2.2 s | 1279, 2.2 s | 1279, 2.2 s |
| `ms-example=8,7` | 1024 st., 0.15 s | 135, 5.1 s | 135, 5.1 s | 15, 0.05 s | 15, 0.05 s |
| `tv-nim-mealy=2,4` | 153 st., 22.1 s | 153, 6.1 s | 153, 5.6 s | 153, 5.6 s | 153, 9.6 s |
| `tv-nim-mealy=3` | 510 st., 16.1 s | 510, 25.3 s | 510, 25.0 s | 510, 25.0 s | 510, 27.9 s |

The split makes the simulation's slowdown on `ms-example` disappear (its
`G F` part is translated on its own). The WDBA stage adds 4 to 5 s on
`chomp-mealy=3` (the candidate and the negation, as in its branch alone)
and 3 to 4 s on the `tv-nim-mealy` formulas, where the candidate fails.

*Interaction tuning, measured and not adopted.* Only the first
degeneralization order (`degenTryMax = 0`) with the iterated simulation:
rand-ltl `-B -C` 5304 to 5329 (15 formulas larger, 1 smaller), rand-psl
3764 to 3774, so trying the reversed order still pays. WDBA effort: 128
instead of 64 states for non-obligations, or the negation translated
for tableaux up to 200 instead of 100 states, give identical automata on
the random corpora and 1 to 10% more time. On the 67 genltl2 formulas
with more than 100 states under `-B -C`, `simIter` instead of `revIter`
above `sbReduceMax`, or `sbReduceMax = 400`, give the same 25,727 states
and 2 and 3 more timeouts.

*Remaining gap* (`attrib.py` on the round-2 gap formulas, final binary;
excess states over Spot, and what Spot with one feature off explains):
rand-ltl TGBA 34 states over 17 formulas (`simul` 9, `wdba-minimize` 7,
`simul-trans-pruning` 5; `--low` 12), `-B -C` 38 over 14 (`degen-lskip`
9, `wdba-minimize` 8, `simul` 8, `simul-trans-pruning` 8); rand-psl TGBA
16 over 10, `-B -C` 17 over 9 (`degen-lskip` 9); genltl2 TGBA 106 over
15 and `-B -C` 95 over 22, of which `wdba-minimize` explains 100 and 82
(`tv-nim-mealy`, `chomp-mealy`: candidates over the effort limits) and
`ltl-split` nothing. At `2f00c298` the excess was 157 (rand-ltl TGBA),
252 (rand-ltl `-B -C`), 148 (rand-psl `-B -C`) and 23,937 / 23,909
states (genltl2).

*Open problems.* The time of `chomp-mealy=3` (10 s) and `tv-nim-mealy=3`
(28 s), see "Remaining options"; the last WDBA gap on `tv-nim-mealy` and
`chomp-mealy`; Spot's `degen-lskip` still "explains" a few `-B -C`
states, which are degeneralizations of differently reduced TGBA rather
than missing level skipping.

### Greedy merging checked against the negation (implemented)

Candidate 1 of the size study after round 2: merge states greedily and
keep a merge when the quotient's product with an automaton of the negated
formula is empty. A quotient accepts every word of the automaton (the
image of a run is a run), so emptiness of that product is the only
check needed.

*Search (unverified, `Impl/Merge.lean`).* Pairs of states are tried most
similar first (a score from shared destinations, equal letters and equal
marks, then index order). Merging class `b` into class `a` gives the
merged class the edges and marks of both; the merge is kept when
Couvreur's on-the-fly emptiness check finds no accepting cycle in the
product of the quotient with the tableau automaton `A¬` of `¬φ`. The
product edges of each pair of states are cached across attempts. A
rejected merge stays rejected (a coarser quotient accepts more words),
so one pass over the pairs suffices.

*Validation (proved).* `quotSAut_accepts` and `quotient_spec`
(`Proof/Merge.lean`) show that the explicit quotient of any partition
that lists every state in its class (`memOk`) is well formed and accepts
every word of the automaton. `mergeWith` keeps the quotient (completed
for `-C`) only when it is smaller, or as large with fewer edges, and the
certified `disjoint` check of `Impl/Empty.lean` shows its product with
`A¬` empty; `mergeWith_spec`, `greedyOpt_spec` and `negAut_spec`
(`Proof/Pipeline.lean`) give the language, `Good o` and the kind of
acceptance. `translate_correct` keeps its statement.

*Where and how much.* The pass runs on the final automaton and, with `-B`
or `-S`, also on the generalized Büchi automaton before degeneralization,
with one translation of `¬φ` for both. It is tried on automata of 3 to
200 states (4 with state-based acceptance); `A¬` is translated only when
the formula's tableau has at most 100 states, with at most `2n + 20`
states. Per automaton the search stops after 1000 attempts, 500,000
units of work (label conjunctions computed or cached edges read) or 100
rejected merges in a row (`mergeFails`).

*Effort limits, measured* (`bench.py`, 30 s per formula, states; the
reference is `bins/size-combo`):

| `mergeFails` | rand-ltl TGBA | rand-ltl `-B -C` | rand-psl TGBA | rand-psl `-B -C` | 600 TGBA | 600 `-B -C` |
|---|---:|---:|---:|---:|---:|---:|
| reference | 4279 | 5304 | 2987 | 3764 | 2546 | 3146 |
| 30 | 4061 | 5044 | 2877 | 3630 | 2385 | 2963 |
| 100 | 4026 | 5021 | 2868 | 3620 | 2383 | 2959 |
| 300 | 4022 | 5017 | 2867 | 3620 | 2382 | 2958 |
| 1000 | 4022 | 5017 | 2867 | 3620 | 2381 | 2958 |

In one process, rand-ltl `-B -C` takes 2.78 s with 30, 2.93 s with 100
and 2.98 s with 300; TGBA and rand-psl do not change. 100 was kept. Two
variants were measured and not adopted: `A¬` with at most `n + 20`
states loses 11 and 14 states on rand-ltl (TGBA, `-B -C`) and 4 and 5 on
the 600-formula corpus, for 1 to 2 s less on `sejk-f=5,*` and
`tv-nim-mealy=1,8`; merging only the final automaton with `-B -C` gives
5047 instead of 5021 states on rand-ltl (14 formulas larger, 2 smaller),
3621 on rand-psl and 2964 on the 600-formula corpus, for 2% less time.

*Result* (reference `bins/size-combo` = `e0fe2daf`, same run, 30 s per
formula; states summed over the formulas Spot and that binary both
translate, geometric mean of ours / Spot in parentheses; smaller / larger
against the reference):

| corpus | mode | ref states | merged states | smaller | larger |
|---|---|---:|---:|---:|---:|
| rand-ltl (1000) | TGBA | 4279 (0.999) | 4026 (0.966) | 115 | 0 |
| rand-ltl | `-B -C` | 5304 (0.997) | 5021 (0.965) | 125 | 1 |
| rand-psl (932) | TGBA | 2987 (1.000) | 2868 (0.983) | 47 | 0 |
| rand-psl | `-B -C` | 3764 (1.000) | 3620 (0.982) | 59 | 1 |
| rand-psl-fstar (68) | TGBA | 189 (0.995) | 186 (0.990) | 2 | 0 |
| rand-psl-fstar | `-B -C` | 221 (0.996) | 218 (0.991) | 2 | 0 |
| 600-formula corpus | TGBA | 2546 (1.006) | 2383 (0.963) | 64 | 0 |
| 600-formula corpus | `-B -C` | 3146 (1.005) | 2959 (0.964) | 74 | 1 |
| genltl2 (624) | TGBA | 32903 (1.010) | 32831 (0.986) | 46 | 0 |
| genltl2 | `-B -C` | 33314 (1.005) | 33180 (0.979) | 79 | 0 |

Edges go down by about the same share (rand-ltl TGBA 0.993 to 0.967
times Spot). The three larger `-B -C` automata (`Xa R ((FXa R !c) M (c W
b))` 10 to 11 states, `0 R ((Xa R Fc) M (b xor c))` 3 to 5, `!(X(F(Xa ->
(b M a)) W d) -> !c)` 7 to 8) come from merging before degeneralization:
the merged generalized automaton degeneralizes worse. On genltl2 the
gain is small because most large automata exceed the limits; it is
spread over `ms-example` (28 states with `-B -C`), `sejk-f` (16),
`gh-r`, `sejk-k`, `gf-equiv`, `chomp-mealy` and others. The size study
measured 400 / 506 states on rand-ltl on the `2f00c298` output; the
reference now already has the WDBA and simulation gains that overlap
with them. `named` is unchanged in states and time (best of 3, 120 s
limit; `kr-n=5` times out in both).

*Time.* One process (`-F`, best of 3): rand-ltl 0.87 s to 1.17 s (TGBA)
and 2.53 s to 2.93 s (`-B -C`), rand-psl 0.47 s to 0.57 s and 1.12 s to
1.12 s. Per formula in `bench.py`, the geometric mean of the time ratio
is 1.00 to 1.06 on the random corpora and 1.20 on genltl2, where total
time goes up by 1% to 3%. Slower by more than 1 s,
with no gain: `tv-nim-mealy=1,8` (5.0 s to 9.4 s) and `sejk-f=5,*`,
`sejk-j=8` (0.6 s to 2.8 s, 2.8 s to 4.5 s); there the translation of
`A¬` runs into its limit (the negation of `sejk-f=5,1` has 1101 states)
or the search finds nothing.

*Open.* Sharing `A¬` with the WDBA stage, which also translates the
negation; a cheaper test before translating `A¬` (the tableau of
`sejk-f` and `tv-nim-mealy` negations is the cost); candidates from a
simulation pre-order instead of the similarity score; and choosing
between merging before and after degeneralization per formula, which
would remove the three larger `-B -C` cases.

### SAT-based minimisation and merging (measured, not implemented)

Three uses of a SAT solver were measured on the output of the reference
(`bins/size-greedy`, `6828e701`) with MiniSat 2.2.1 as an external
process and Spot as the equivalence oracle; none pays under the proof
boundary, so nothing was added to the translator (prototype
`satmin.py`, not in the repository).

*Encoding.* For an automaton `R` (our output) and a size `m`, a CNF asks
for an automaton `C` with `m` states over `R`'s letter classes (letters
that no label of `R` separates; a minimum automaton can always be taken
uniform on them), with `R`'s number of acceptance sets for TGBA, or
state-based, complete and with one set for `-B -C`. States are numbered
in breadth-first order (the smallest predecessor of each state is
smaller, and these predecessors do not decrease), which makes every state
reachable. `L(C) ⊆ L(φ)` is encoded either by negative lasso words
(counterexample-guided, words from the oracle) or in one step by the
product of `C` with Spot's automaton of `¬φ`: a reachable set of product
states closed under successors, binary ranks that do not grow along
product edges, and, between product states of equal rank, an acceptance
set that the edge misses (so no product cycle is accepting). The product
form needs no refinement loop: for `sim` on rand-ltl TGBA it had fewer
timeouts at 30 s per formula than the lasso form at 60 s (76 against
98), with at most 8 SAT calls per formula instead of 142. For
`L(φ) ⊆ L(C)` there are four variants:

* `sim`: a direct simulation of `R` by `C` (relation variables; `C`'s
  matching edge carries at least `R`'s marks), so the inclusion holds by
  construction and is checkable by the existing fair-simulation
  certificate checker (`checkIncl`, `Impl/Cert.lean`);
* `fair`: a certificate in exactly the format `checkIncl` accepts
  (entries `(r, c, owed)` with ranks, `succOwed` and `rankOk` as in the
  checker), so the SAT model is itself the certificate;
* `quot`: `C` is a quotient of `R` (an ordered partition, the edges are
  the images of `R`'s edges with their marks), candidate 2 of the task:
  the best partition rather than the greedy one of `Impl/Merge.lean`;
* `none`: no anchor, positive lasso words from the oracle as in the size
  study's `nbamin.py`. This is the exact minimum (the ceiling), but a
  result needs a check of `L(φ) ⊆ L(C)` that the project does not have
  (complementing `C`).

The search goes `m = 1, 2, …` until a candidate is equivalent (exact
minimum for that variant) or `m = |R|`; 30 s per formula, automata of at
most 40 states and 10 propositions (larger ones count with their
reference size).

*Ceilings* (states summed over the formulas that Spot and the reference
both translate; a formula whose search times out counts with its
reference size; `valid` is the per-formula best of the four `sim` and
`fair` runs, i.e. what the existing checkers could accept; `quot` is
measured on the output of `bins/size-combo`, before greedy merging,
whose total is in the `combo` column):

| corpus | mode | reference | Spot | combo | quot | sim | fair | valid | none (ceiling) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| rand-ltl | TGBA | 4026 | 4280 | 4279 | 4024 | 3999 | 4014 | 3992 | 3841 |
| rand-ltl | `-B -C` | 5021 | 5327 | 5304 | 5028 | 5011 | 4980 | 4974 | 4889 |
| rand-psl | TGBA | 2868 | 2983 | | | 2865 | | 2863 | 2748 |
| rand-psl | `-B -C` | 3620 | 3755 | | | 3616 | | 3608 | 3541 |
| 600-formula corpus | TGBA | 2383 | 2521 | | | 2375 | | 2371 | 2281 |
| 600-formula corpus | `-B -C` | 2959 | 3127 | | | 2952 | | 2948 | 2904 |
| genltl2 | TGBA | 32901 | 32867 | | | 32890 | | 32890 | 32893 |
| genltl2 | `-B -C` | 33241 | 33310 | | | 33241 | | 33241 | 33230 |

`fair` was run exactly only on rand-ltl; elsewhere `valid` includes the
budgeted `fair` runs below. Timeouts: `sim` 34 to 130 formulas per
random corpus and mode, `fair` 134 / 206 on rand-ltl, `none` 55 to 216;
the `none` ceiling is therefore a lower bound on what an exact minimum
saves (4.6% of rand-ltl TGBA, 2.6% of `-B -C`, 4.2% / 2.2% on rand-psl,
4.3% / 1.9% on the 600-formula corpus). Edges of the SAT automata were
not minimised (the first model is taken) and are up to 7% higher.

* What the existing checkers can validate (`valid`) is 34 / 47 states on
  rand-ltl (0.8% / 0.9%), 5 / 12 on rand-psl, 12 / 11 on the 600-formula
  corpus and 11 / 0 on genltl2. Most of the exact minimum is not
  reachable by simulation: on 128 rand-ltl TGBA formulas `none` finds a smaller
  automaton while `sim` and `fair` prove (UNSAT up to `|R| - 1`) or fail
  to find one, worth 146 states. A typical case is `!c <-> Xc`: our 4
  states end in a state accepting everything; the 3-state minimum
  replaces it by nondeterministic edges into all three other states,
  whose union accepts everything, which no single state of `C` can
  simulate.
* Greedy merging is already as good as the best partition: the optimal
  quotient of the pre-merging automaton has 4024 TGBA states on rand-ltl
  against 4026 after greedy merging (10 formulas timed out), and 5028
  `-B -C` states against 5021, where merging also runs before
  degeneralization. A MaxSAT choice of merge classes (candidate 2)
  would gain about 2 states in TGBA and nothing with `-B -C`.

*Cost of a translator stage.* A stage would search downwards from
`|R| - 1` and stop at the first UNSAT or unknown answer, with a conflict
budget. With 10,000 conflicts (MiniSat, product form, Spot's smaller
automaton of `¬φ`; ours is the unreduced tableau, so a real stage would
be slower) it saves 5 / 10 states on rand-ltl with `sim` (7 / 9 with
`fair`), 2 / 4 (3 / 9) on rand-psl and 5 / 5 (6 / 3) on the 600-formula
corpus, at 88 s / 110 s of MiniSat time for rand-ltl (`fair`: 196 s /
251 s) against 8.7 s / 10.2 s for the whole translation of the corpus
(per process). Nearly every formula pays one hard query: the query at
`m = |R| - 1` is the hardest of the ladder, and 98% to 99% of the
formulas get no smaller automaton from it. The CNFs reach 1.4 M
variables and 11.8 M clauses for 30- to 40-state automata (the Python
encoder ran out of its 3 GiB on 0 to 18 formulas per run). MiniSat alone
takes 3 to 27 times the time of the whole translation of the corpus, and
a pure-Lean solver written for this study (not in the repository), which reproduces
MiniSat's search, is 2.7 to 4.5 times slower than MiniSat, for under 1%
of the states.

*Speed (candidate 3).* Sampling the reference with `eu-stack` on the
slow genltl2 formulas (1 to 30 s) puts the time in the direct simulation
relation (`Sim.relation`, `gfp`, `covered`: 79% to 92% on `sejk-f=7,2`,
`ms-phi-r=8`, `pps-arbiter-strict=5`, `pps-arbiter-standard=6 -B -C`), the fair-simulation games of `valRed`
(92% on `gf-equiv=8`, 50% on `gh-r=6 -B -C`) and the tableau successors
(`succsFast`: 45% to 90% on `tv-nim-mealy=3,3`, `chomp-mealy=2,5`,
`tv-double-counters-mealy=6`). The emptiness checks of the WDBA stage and
of greedy merging do not appear in any sample. All hot spots are
fixed-point or expansion computations with polynomial algorithms, not
search problems, so a SAT call replaces none of them.

*CNF sample.* 1509 of the queries (all SAT answers and an even spread
of the UNSAT ones by size) were kept with MiniSat's times: 39 SAT
(median 41,202 clauses, 0.06 s, at most 6.4 s) and 1470 UNSAT (median
1,469 clauses, 0.009 s, at most 23.9 s and 919,557 conflicts).

*Open.* Most of the ceiling needs `L(φ) ⊆ L(C)` for a `C` that does not
simulate `R`: a complement of `C` (feasible when `C` is deterministic,
with a `Fin`-capable emptiness check; the size study bounds that case by
5 to 18 states after greedy merging) or a stronger certificate than fair
simulation. The Ramsey-based certificate of the next section is such a
certificate and validates nearly all of the ceiling.

### Inclusion by Ramsey certificates; accepting sinks redirected (implemented, off by default)

The checker and its proofs are in the translator; the redirection stage
runs only with `--redirect-sinks` (our extension, `Tuning.redirectSinks`
in `Impl/Pipeline.lean`, passed to `translateWith`), because it costs
about five times the translation time on random TGBA formulas for 3% to
4% fewer states (*Result* below). Without the option the output is byte
for byte that of the reference without the stage (`bins/size-greedy`),
and the negation is translated exactly as before.

The checkers of `L(R) ⊆ L(C)` (fair simulation `Cert.checkIncl`, bounded
delay, reverse simulation) validate at most 0.9% of the SAT ceiling above,
because the exact minima are nondeterministic in ways no simulation
follows. A complete certificate closes that gap, and it also justifies a
cheap candidate that needs no SAT solver. *Measurement on the SAT minima* (prototype `ramsey.py`, unverified Python,
the 535 `none` minima of `satmin` against our automaton). The
Ramsey-based test of Fogarty and Vardi with Abdulla et al.'s arcs: the
graph of a finite word in `C` is the set of triples `(q, q', F)` (a path
from `q` to `q'` visiting the sets `F`), an arc is a path of `R` between
two states with the sets it visits and the graph of its word, the
certificate is the set of arcs closed under appending an edge of `R`, and
every prefix arc from `R`'s start to `p` with every loop arc at `p` that
visits all of `R`'s sets and has an idempotent graph must give a lasso of
`C`. It is complete, so it is only a question of size. With graphs kept
as antichains of maximal `F` it certifies all 535 minima within 10^5
arcs (median 62 to 551 arcs per corpus and mode, at most 82,531; 525
within 1 s of Python); with exact sets of `F` (the form implemented, which
needs no subsumption argument) 527 within 10^5 arcs and 10 s, 517 within
10^4 arcs. The states this would validate, against `valid` (the existing
checkers) of the table above:

| corpus | mode | valid | Ramsey (exact `F`) | `none` ceiling |
|---|---|---:|---:|---:|
| rand-ltl | TGBA | 34 | 182 | 185 |
| rand-ltl | `-B -C` | 47 | 101 | 132 |
| rand-psl | TGBA | 5 | 119 | 120 |
| rand-psl | `-B -C` | 12 | 79 | 79 |
| 600-formula corpus | TGBA | 12 | 98 | 102 |
| 600-formula corpus | `-B -C` | 11 | 55 | 55 |

(4.5% / 2.0%, 4.1% / 2.2%, 4.1% / 1.9% of the reference's states.) A
spot check of the prototype against `autfilt --included-in` on 167
random pairs of our automata and minima agreed on all. Rank-based
complementation and antichain fixpoints were not needed: the Ramsey sets
are small for automata of this size, and the check is the simplest to
prove.

What a SAT stage with this checker would gain is bounded by the budgeted
downward search (unanchored `none` encoding, 10,000
conflicts, Spot as the oracle in place of the two checks): 95 / 56 states
on rand-ltl, 87 / 56 on rand-psl and 53 / 19 on the 600-formula corpus,
for 548 s / 428 s, 257 s / 162 s and 322 s / 243 s of MiniSat alone (the
whole translation of rand-ltl takes 10 s). That remains too slow, and the
TGBA part is beaten by the candidate below.

*Accepting sinks redirected* (prototype `redirect.py` with Spot as the
oracle, then `Impl/Redirect.lean`). Most TGBA minima remove a state that
accepts every word (a `tt` self-loop with all sets) by sending the edges
into it to several other states, as in `!c <-> Xc`. The candidate: drop
such a sink `q` and send every edge into `q` to all other states (label
and marks kept). Such a `C` accepts only words of `R` (a run of `C` that
takes a redirected edge corresponds to one of `R` that enters `q`), and
`L(R) ⊆ L(C)` holds when the other states together cover what `q` had to
accept, which is what the Ramsey check decides. In Python, trying every
such sink saved 170 / 34 states on rand-ltl, 95 / 10 on rand-psl and 95 /
16 on the 600-formula corpus with 611 / 588 / 348 candidates; trying every
state instead of only the sinks found 3 more on rand-ltl. Edges grow by up
to 46%, so a search then drops redirected targets one at a time while the
inclusion holds (+5% edges instead).

*Implementation.* `Impl/RamseyCert.lean`: letter classes (atoms of all
labels; checked to cover every letter and to be inside or outside every
label of `R`), a numbered table of graphs of `C` from the empty word with
the successor number per class (only those needed), arcs that refer to
graphs by number, and the checker `Ramsey.check` (closure of the arcs,
graph table, lasso test); the generator explores arcs and computes graphs
on demand, with limits on classes (64), arcs and graphs (5,000) and
computed triples (40 per allowed arc). `check` takes the normalisation of
graphs and the arc membership test as parameters (merge sort and a hash
set in compiled code, insertion sort and `List.contains` in
`checkKernel`). `Proof/Ramsey.lean` proves Ramsey's theorem for pairs
(colours from a list); `Proof/RamseyCert.lean` proves `Ramsey.check_sound`
(`check` ⇒ `∀ w, R.Accepts w → C.Accepts w`), with `seg_compose` (the
graph of a concatenation has the triples of the composed graphs, which
makes the Ramsey colour idempotent) and `glue` (paths between increasing
positions form a run), and `RamseyExample.incl`, the `!c <-> Xc`
inclusion checked by `decide +kernel`. The stage (`redirectStage`, after
the final greedy merging, without state-based acceptance, on automata of
at most 40 states when the negation was translated) tries the sinks in
order. The search uses `Impl/RamseyFast.lean`, the same test with graphs
as bit sets (one row per state, bit `q' * 2^k + f`), per-class tables of
what one letter reaches from each bit, and the lasso test done as arcs
appear (a failing candidate stops early); it is unverified and decides
only what to try. A candidate is kept when it is well formed with `R`'s
acceptance kind and sets, its product with the negation's tableau
automaton is empty, the list certificate checks, and after `reduce` and
the optional completion it is better than `R` (`redirectWith_spec`). The
target search drops half of an edge's remaining targets at a time and
halves a part that cannot be dropped, within 5,000 arcs in all.

Costs measured on the way (rand-ltl TGBA, one process for the whole
corpus; reference 1.1 s, 8829 edges): the list generator alone for the
search, one target per trial, 20,000 arcs: 13.6 s, 9178 edges; halves:
12.4 s, 9169; with the bit-set search: 9.2 s, 9130 at 20,000 arcs, 6.5 s,
9306 at 5,000, 5.2 s, 9741 without the search (the validation and the
candidates that fail cost the 4 s that remain). Redirecting to the states
that no other state simulates first, instead of to all, was slower (8.6 s
without the search): sparser candidates have more distinct graphs. With
`-B -C` the stage saved 18 states on rand-ltl (and 41 when also applied
before degeneralization) for 12.4 s instead of 2.9 s, so it is not tried
with state-based acceptance.

*Result* (against `bins/size-greedy`, 4 jobs; states
and edges over the formulas both translate; `-B -C` is unchanged):

| corpus | mode | reference | inclcert | Spot | edges ref / inclcert / Spot | t/ref | time ref / inclcert |
|---|---|---:|---:|---:|---:|---:|---:|
| rand-ltl | TGBA | 4026 | 3877 | 4280 | 8829 / 9306 / 9521 | 1.076 | 10.2 s / 14.7 s |
| rand-psl | TGBA | 2868 | 2779 | 2983 | 5123 / 5381 / 5443 | 1.023 | 9.1 s / 12.3 s |
| 600-formula corpus | TGBA | 2383 | 2301 | 2521 | 5212 / 5425 / 5657 | 1.094 | 5.9 s / 8.2 s |
| named | TGBA | 400 | 400 | | | 1.004 | 72.8 s / 73.2 s |
| genltl2 | TGBA | 32841 | 32839 | | | 1.103 | 3742 s / 3719 s |

These are the numbers with `--redirect-sinks`; without it the result is
the reference's. States: −3.7% on rand-ltl TGBA, −3.1% on rand-psl, −3.4% on the
600-formula corpus (the SAT ceiling: −4.6%, −4.2%, −4.3%), against 0.9%
for the existing checkers on the SAT minima. No automaton is larger.
Edges grow by 4% to 5% and stay below Spot's. The per-process times
hide the cost: translating a whole corpus in one process (`-F`, three runs
each) takes 5.9 to 6.1 s instead of 1.1 s on rand-ltl TGBA and 3.7 s
instead of 0.54 s on rand-psl (`-B -C`: 2.9 s / 1.07 s, as before). The
search for targets accounts for 1 to 2 s of it; the rest is the bit-set
test on the all-target candidates and the checked certificate of the
result.

Verification: `lake build` without warnings, axioms (only `propext`,
`Classical.choice`, `Quot.sound`, including `ramsey`, `check_sound`,
`inclRamsey_sound`, `RamseyExample.incl`, `redirectOpt_spec`), no
forbidden constructs, `ci-check.sh` on a clean export; crosscheck against
Spot (seeds 70000 to 70305, 1200 formulas each): 0 bogus for LTL TGBA,
PSL TGBA and PSL `-B -C`, 2 for LTL `-B -C` (`Comp(N0)*Comp(P0) is
nonempty`, Spot issue #673; both equivalent to Spot's TGBA by `autfilt
--equivalent-to`); `ltlcross` on the 149 + 89 + 82 + 2 formulas that the
stage changes on rand-ltl, rand-psl, the 600-formula corpus and genltl2:
0 bogus; ebmc `test-buechi` all successful (smv 21, verilog 150).


*Open.* With `-B -C` the minima differ from ours mostly in other ways than
accepting sinks (101 states validatable, 18 found); a candidate generator
for them (or the SAT stage, if it can be made cheap) would use the same
checker. Graph antichains (subsumption) would make certificates smaller
but need a proof that idempotence and the lasso test survive the
reduction.

### Deterministic candidates checked by complementation (measured, not implemented)

The open point above: for a deterministic candidate `C`, `L(φ) ⊆ L(C)`
needs no simulation and no `Fin` acceptance.  `complD C` has `k + 2`
copies of each state of `C` (`k` sets): copy 0 follows `C` without
marks, copy `i + 1` follows only the edges that miss set `i`, each with
mark 0, copy 0 may jump to copy `i + 1` along an edge that misses `i`,
and a sink with a marked loop is entered from copy 0 by the letters that
no edge of the state reads.  It has one acceptance set, so
`Empty.isEmpty A (complD C)` is the existing check.  Every word that `C`
rejects is accepted by `complD C`, for any `C` whose start and
destinations exist: a non-accepting run misses some set from some
position on, and a word without a run has a greedy path that gets stuck.
So emptiness proves `L(A) ⊆ L(C)` for every `C`, deterministic or not,
and incomplete candidates need no completion.  Determinism is needed only
for completeness (argued, not proved): a word of a deterministic `C` has
one run, which visits every set infinitely often and never gets stuck, so
`complD C` rejects it.  The restricted product is
entered after a prefix in the full product, which the jump edges model.
`inclIn` of the WDBA stage is the weak special case (`flipAcc (complete
M)`).  The soundness theorems (`complD_rejected`, `incl_of_empty`, axioms
`propext`, `Classical.choice`, `Quot.sound`) were first proved in a separate
file checked against this library; `-D` (next
section) now uses them (`Impl/DetCompl.lean`, `Proof/DetCompl.lean`).

*Ceiling.* The prototype `detmin.py` (MiniSat 2.2.1 as a process,
satmin's encoder) searches for the smallest deterministic `C` over the
letter classes of the reference `R`: TGBA with `R`'s number of sets (at
least 1) and incomplete edges allowed (the missing sink is not counted),
or state-based, complete and with one set for `-B -C`.  Both inclusions
are encoded, so each size takes one SAT call: `L(C) ⊆ L(φ)` by the
product with Spot's automaton of `¬φ` as in satmin, and `L(R) ⊆ L(C)` by
ranks on `R × C` restricted, for each set `i` of `C`, to the edges of `C`
that miss `i`, plus an edge of `C` wherever a reachable pair needs one.
Every model was confirmed equivalent by Spot.  Sizes go up from 1 to
`|R|`, 30 s per formula, at most 40 states and 10 propositions; formulas
whose search timed out below `|R|` were searched downwards from `|R| - 1`
again with 30 s per query.  States summed over the formulas that Spot and
the reference both translate (a formula without a result counts with its
reference size); `valid` is satmin's best of the `sim` and `fair` runs,
the existing checkers (recomputed from its result files; 3991 against
3992 above on rand-ltl TGBA):

| corpus | mode | reference | Spot | deterministic | smaller | valid | valid + deterministic | undecided |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| rand-ltl | TGBA | 4026 | 4280 | 4016 | 9 | 3991 | 3984 | 87 |
| rand-ltl | `-B -C` | 5021 | 5327 | 5015 | 6 | 4974 | 4971 | 137 |
| rand-psl | TGBA | 2868 | 2983 | 2857 | 8 | 2863 | 2853 | 31 |
| rand-psl | `-B -C` | 3620 | 3755 | 3612 | 6 | 3608 | 3607 | 46 |
| 600-formula corpus | TGBA | 2383 | 2521 | 2377 | 6 | 2371 | 2368 | 54 |
| 600-formula corpus | `-B -C` | 2959 | 3127 | 2953 | 6 | 2948 | 2946 | 76 |
| genltl2 | TGBA | 32901 | 32867 | 32899 | 2 | 32890 | 32889 | 156 |
| genltl2 | `-B -C` | 33241 | 33310 | 33239 | 2 | 33241 | 33239 | 185 |

`smaller` counts formulas with a smaller deterministic automaton,
`undecided` those whose search gave no answer below `|R|` (nearly all
unknown at `|R| - 1` in the second pass too; the Python encoder ran out
of memory on 0 to 41 per run).  A deterministic automaton with at most
`|R|` states exists for 50% to 68% of the random formulas, and `R` is
already deterministic for 58% to 76%; no deterministic `R` got smaller.
Deterministic candidates save 0.01% to 0.4% of the states, below what the
existing checkers validate except on rand-psl TGBA, and they add 1 to 10
states beyond them per corpus and mode.  The exact (nondeterministic)
minimum's lead comes from nondeterminism, as in the `!c <-> Xc` example
above.  On the undecided formulas Spot's deterministic automaton
(`ltl2tgba -D`, then `autfilt --sat-minimize`, 30 s each) is smaller than
ours once (2 states, rand-psl `-B -C`); it is deterministic for only 11
to 103 of them per run.

*Cost of a stage.* Searching downwards from `|R| - 1` until the first
UNSAT or unknown answer, 10,000 conflicts per query, skipping
deterministic `R` and one-state automata, saves 9 / 3 states on rand-ltl
(TGBA / `-B -C`) for 109 s / 122 s of MiniSat time, 9 / 7 on rand-psl
(30 s / 39 s) and 5 / 3 on the 600-formula corpus (56 s / 67 s), against
8.7 s / 10.2 s for translating all of rand-ltl.  The CNFs of the stage
reach 1.0 M variables and 11.6 M clauses.  With the pure-Lean solver (2.7
to 4.5 times slower than MiniSat) such a stage would multiply the
translation time of rand-ltl by about 30 to 60 for 0.1% to 0.3% of the
states, so it was not implemented.

### `-D`: deterministic candidates (implemented)

What Spot 2.16.3 does.  For generalized Büchi and Büchi output, `-D` is
a preference; the man page says to combine it with `--generic` to be
sure of a deterministic automaton.  In `translate.cc`, `-D` turns on
`new-oblig` (syntactic obligations go through `obligation_to_mtdswa`,
which is deterministic), asks `gf_guarantee_to_ba_maybe` for a
deterministic automaton and returns it directly when it applies, and
otherwise prefers the more deterministic of two candidates.  In `postproc.cc`
(`PREF_ == Deterministic`) WDBA minimisation runs on every formula that
is an obligation or for which it is guaranteed to work, without the size
limit (`wdba-det-max`) and kept even when it is larger; otherwise the
simulation-reduced automaton is used, deterministic or not.  The
powerset determinization `tba_determinize` (`powerset.cc`: powerset,
simple cycles of its components, the edges of cycles whose product with
the automaton is nonempty marked unless they are on a rejecting cycle,
checked by both inclusions) only runs with `-x tba-det`, off by
default.  Parity determinization is used only with `-G`/`-P` (agent
`gen`).  Spot's HOA printer lists `deterministic` whenever the automaton
is, with or without `-D`.

What we do (`Impl/Det.lean`, `detStage` in `Impl/Pipeline.lean`).  With
`-D`, when the result is not deterministic, the automaton of `φ` has at
most 200 states and there is an automaton of `¬φ` (the one the merging
stage translated, or the tableau automaton when the formula's tableau
has at most 100 states, with at most `2n + 20` states), deterministic
candidates are built without proof and validated: well formed, the
acceptance the options ask for, deterministic, product of the automaton
of `φ` with `complD C` empty, and product with the automaton of `¬φ`
empty (`Det.valid_sound` in `Proof/Det.lean`; products of at most 50,000
states, candidates of at most 2,000 edges).  The smallest
valid one replaces the result, larger or not, and is then reduced when
the reductions keep it deterministic, smaller and valid, and completed
with `-C`.  The candidates are the automata met on the way (the
automaton of `φ`, its merged form, the results before and after the
WDBA stage), the minimal WDBA (no size condition), the powerset of the
automaton of `φ` with a set on an edge when some, or every, destination
state is entered by an edge with that set, and Spot's cycle-based
`tba_determinize` on a powerset refined so that each edge follows fixed
edges of the automaton, in Spot's variant and with every edge of an
accepting cycle marked (at most 4096 cycles, `8m + 16` powerset states,
as Spot's `tba_determinize_check` allows 8 times the size).  Each is put
through the Büchi and state-based stages, and parallel edges with the
same marks are merged.  Merging and sink redirection
after the WDBA stage are undone with `-D` when they make a deterministic
automaton nondeterministic (`keepDet`).  The contract is unchanged: like
Spot, nothing is promised about determinism for these acceptance types.
The printer lists `deterministic` whenever `Aut.isDetB` holds, with or
without `-D`, as Spot does (proved sound for `Aut.Deterministic`,
`Spec/Omega.lean`).  When this was merged with `--name`/`-o`, the output
without options was checked against the previous version on rand-ltl,
rand-psl, rand-psl-fstar and named, TGBA and `-B -C`: identical except
for the added `deterministic` (on 585, 688, 59 and 1 of the TGBA and
610, 708, 63 and 1 of the `-B -C` automata).  `-a` and `--small` undo
`-D`, as in Spot.

Measured (prototype `detstats.py`, one process per formula, 4 jobs, 30 s; "det"
counts deterministic outputs, states summed over formulas all tools
translate; "Spot tba-det" is `ltl2tgba -D -x tba-det=1`, one process):

| corpus | mode | Spot -D det | Spot tba-det det | ref det | ours -D det | Spot -D states | ref states | ours -D states |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| rand-ltl | TGBA | 696 | 742 | 585 | 746 | 4372 | 4026 | 4235 |
| rand-ltl | `-B` | 698 | 744 | 590 | 748 | 4652 | 4287 | 4633 |
| rand-psl | TGBA | 768 | 802 | 688 | 802 | 3080 | 2868 | 2961 |
| rand-psl | `-B` | 770 | 803 | 688 | 801 | 3185 | 2971 | 3104 |
| genltl2 (470 formulas) | TGBA | 322 | | 182 | 254 | 57650 | 44339 | 44419 |
| genltl2 (466 formulas) | `-B` | 322 | | 174 | 254 | 58904 | 45027 | 45235 |

genltl2 counts only the formulas that all three translate within 30 s
(624 formulas; Spot fails on 152 and 154, ours with `-D` on 115 and 118,
the same as without it).

On rand-ltl every formula for which Spot's `-D` is deterministic is
deterministic here too, and 50 more (TGBA and `-B`); on rand-psl one
formula is deterministic only with Spot (59 states against our 20
nondeterministic ones).  The price is 5% (TGBA) and 8% (`-B`) more
states than without `-D` on rand-ltl, 3% and 4% on rand-psl, still
fewer than Spot's `-D`.  On genltl2 Spot's `-D` is deterministic on 70
formulas where ours is not (`ms-example` 32, `tv-nim-mealy` 9, `kr-n`,
`kv-psi`, `gf-equiv-xn`, `or-g`, `gh-q`, …), with 36,449 states against
our 23,248 nondeterministic ones (`kr-n=3`: 2,240 against 57,
`ms-example=7,1`: 65 against 8).  Our result has more than 200 states
on 9 of them; on the others (for example `ms-example=5,1`, whose
automaton has 6 states and whose powerset has Spot's 17 states) no
candidate passes the validation, or the tableau is too large for the
negation.  Spot's deterministic automata there come from its own
constructions (the `G F`-guarantee translation asked for a
deterministic result, `obligation_to_mtdswa`) that we do not have.
Ours is deterministic and Spot's not on 2.  On the validation side, per candidate kind on
the 458 rand-ltl formulas whose automaton is nondeterministic: the WDBA
is valid on 146, the powerset with "some" marks on 162, with "every"
marks on 47, the cycle construction on 187 (every accepting cycle
marked) and 200 (Spot's variant).  Time for a whole corpus in one
process (median of 3, the reference binary ignores `-D`): rand-ltl 1.16 s
without and 1.96 s with `-D` (TGBA), 2.85 s and 3.87 s (`-B`); rand-psl
0.55 s and 0.94 s, 1.05 s and 1.48 s.  On genltl2 the sums of the
per-formula times (30 s per timeout) are 1108 s without and 1054 s with
`-D` (TGBA), 1175 s and 1234 s (`-B`).  SAT-based deterministic minimisation (item (d) of
the task) was not added: the previous section measured it at 30 to 60
times the translation time for 0.1% to 0.3% of the states.

### Generic acceptance, `-G` (implemented)

*Spot.* `-G` sets the postprocessor type to `Generic`; the last of `-G`,
`-b`, `-B`, `--tgba` wins, `-S` and `-C` combine with it, and `-G -D`
determinizes (`tgba_determinize`, then parity simplification).  For
`Generic` the translator splits Boolean combinations at the top
(`ltl-split`, also `|`, `xor`, `<->`, and `F(q | u | f)`), translates
`F G` of a safety formula as the dual of the deterministic Büchi
automaton of `G F` of its negation (`fg_safety_to_dca_maybe`), multiplies
the parts with `product`, `product_or`, `product_xor`, `product_xnor`,
and simplifies the condition (`simplify_acceptance`).  Measured with
Spot 2.16.3 (`ltl2tgba --stats`): on rand-ltl `-G` gives 4209 states
against 4280 for Spot's TGBA, 54 automata use other than generalized
Büchi acceptance (44 co-Büchi), and the non-Büchi ones have 103 states
where the TGBA have 176; on rand-psl 2934 against 2983 (27 non-Büchi,
24 co-Büchi).  `-G -S` is larger than the TGBA (4579, 3087).  `-G -D`
is always deterministic but larger (5117 states on rand-ltl, 250
automata with `Fin`; 3064 on rand-psl).  On `genltl` Spot's `-G` gives
one state for `gf-equiv`, `gf-implies`, `gh-r`, `ms-phi-r`, `ms-phi-s`,
`sejk-j`, `sejk-k`, where the TGBA grow linearly or exponentially.  Our
TGBA (4026 on rand-ltl) is already smaller than Spot's `-G`; Spot's `-G`
beat it on 60 formulas by 70 states, 43 of them co-Büchi.

*Specification.* `Spec/Omega.lean` gives `Aut` an `acc : AccCond`, a
positive Boolean combination of `Inf i` and `Fin i` with `t` and `f`;
`AcceptingRun` is `acc.Holds` of the sets visited infinitely often, and
`WellFormed` requires the condition's sets to exist.  `genBuchi k` is
`Inf(0)&…&Inf(k-1)`, and `Aut.acceptingRun_genBuchi` shows that with it
`AcceptingRun` is the previous definition.  `Fulfils` gains one conjunct,
`o.generic = false ∨ o.buchi = true → A.acc = genBuchi A.numSets`, so the
promises of every other option keep their meaning; `-G` itself promises
only well-formedness and the language.

*Constructions* (`genAut` in `Impl/Pipeline.lean`, `Impl/Generic.lean`;
all proved, `Proof/Generic.lean`, `genAut_spec` in `Proof/Pipeline.lean`):

1. The dual of the complete automaton of the negation when it is
   deterministic and smaller (`dual_accepts`).  This covers Spot's
   `fg_safety_to_dca` and more: every formula whose negation our pipeline
   translates into a small deterministic automaton.  Alone it gave 3970
   states on rand-ltl and 2840 on rand-psl.  Every dual that paid replaced
   an automaton of at most 6 states, so it is tried only up to 16 states
   and when the tableau of the negation has at most `4n + 16` states;
   without these limits the negation of `kv-psi=4` (79 states, 0.04 s)
   took more than 30 s.
2. Products of the parts of a Boolean combination with a suspendable
   operand (`splitWorthy`), with the combined condition; the parts are
   complete when the connective needs it and deterministic for `xor`,
   `<->` and the left of `->`.  Negations are pushed into Boolean
   combinations (`pushNot`) or taken on complete deterministic automata
   by negating the condition.  Below the top a split formula is not also
   translated whole (as in Spot), operands with more than 64 tableau
   states are not translated for a product, and products are built only
   when the two automata have at most 256 states multiplied; at the top
   the product is used when it has one state or is smaller than the
   automaton of the whole formula.  Translating every split formula whole
   as well made `pps-arbiter-standard=4` take 3 s instead of 0.4 s and 16
   genltl formulas time out.

No acceptance simplification was needed for these results; products can
have many sets (`ms-phi-r=8`: 18) and, unlike Spot, we do not merge
equivalent ones, so `ms-phi-r=7` has 65536 edges where Spot has 5103.
Spot's `F(q | u | f)` split and its parity reduction were not ported;
the remaining formulas where Spot's `-G` is smaller (24 on rand-ltl, 31
states; 13 on rand-psl, 17) are products whose parts we translate without
`Fin` or with nondeterministic parts (`X (F c & F G a)`, 4 states against
3), and `ms-phi-h`, where our `F G` parts are nondeterministic.

*Result* (bench.py, 30 s per formula, 4 jobs; states over the formulas
that Spot's TGBA and the binary translate; `smaller` counts formulas
smaller than our TGBA, none is larger; the times are the totals of
separate runs of the plain binaries, one after the other, as the
harness passes the same options to both):

| corpus | mode | ours | ours `-G` | Spot `-G` | smaller | time |
|---|---|---:|---:|---:|---:|---|
| rand-ltl | TGBA / `-G` | 4026 | 3962 | 4209 | 56 | 9.8 s → 10.8 s |
| rand-psl | TGBA / `-G` | 2868 | 2832 | 2933 | 34 | 8.7 s → 9.1 s |
| rand-ltl | `-S -C` / `-G -S -C` | 5039 | 4978 | | 61 | 10.9 s → 12.4 s |
| rand-psl | `-S -C` / `-G -S -C` | 3615 | 3575 | | 40 | 9.5 s → 9.6 s |
| genltl | TGBA / `-G` | 30666 | 30336 | | 76 | 969 s → 774 s |
| genltl2 | TGBA / `-G` | 32841 | 32502 | | 76 | 3771 s → 3564 s |
| named | TGBA / `-G` | 340 | 340 | | 0 | 75 s → 76 s |

On `genltl`, `-G` translates 346 formulas within 30 s against 342 for the
TGBA (`gh-r=7,8`, `sejk-k=7,8` in addition), none gets larger, and
`ms-phi-s=8` takes 1 s instead of 2.6 s; on `genltl2` 513 against 509.
Spot's `-G` is smaller than ours on 24 rand-ltl formulas, ours on 129.
Verification: crosschecks with ltlcross against Spot's `-G` (seeds
73000 to 73110; 4 × 1200 formulas per run, `-G`, `-G -S -C`, PSL `-G`
and `-G -C`): no bad formula except "Comp(N0)*Comp(P0) is nonempty" with
`-G -S`, which is Spot's (ours is equivalent to Spot's TGBA by
`autfilt --equivalent-to`); 314 `genltl` formulas checked the same way;
every `-G` automaton with `Fin` on rand-ltl, rand-psl and rand-psl-fstar
(and with `-S -C`) is equivalent to our TGBA.

*`-G -D`* is rejected.  Our generalized Büchi automaton is deterministic
on 585 of the 1000 random LTL formulas and that of the negation on 629;
one of the two on 730 (796 of 932 PSL).  The rest needs a determinization
(Safra trees or Spot's `tgba_determinize` to parity), which could be
validated rather than proved: a deterministic candidate `C` with any
condition is correct when `L(A_φ) ∩ L(C with negated condition)` and
`L(A_¬φ) ∩ L(C)` are empty, which needs an emptiness check for a product
of a generalized Büchi automaton with an Emerson-Lei one (for example by
the disjunctive normal form of the condition, each disjunct a generalized
Büchi check on the SCCs without its `Fin` sets, proved like
`Impl/Empty.lean`), plus the determinization itself.

*Merged with `-D`, `--name` and `-o`.*  `-D` is det's
`Options.deterministic`, and `Cli.parse` rejects `-G -D` through it.
Spot names a condition from its own representation, which merges `Inf`
terms under `&` and `Fin` terms under `|`, so gen's printer missed
`acc-name:` lines that Spot writes for our automata: generalized Büchi
conditions built by products (`genltl`: `generalized-Buchi 3` to `8`),
and on Boolean combinations of `G F`/`F G` formulas `Rabin 1`,
`Streett 1`, `generalized-Rabin` and `parity min even`.
`Front/SpotAcc.lean` ports that representation, the printer and the
tests of Spot's `acc.cc`; the `acc-name:` line, `%g` and `%[…]g` now
equal `autfilt`'s on our `-G`, `-G -S`, `-G -C` and `-G -S -C` output of
rand-ltl, rand-psl, 66 `genltl` formulas and 600 such combinations, and
`%c` decides accepting and rejecting cycles of an SCC for any condition.
With `-G` the output differs from gen's only by these `acc-name:` lines
and by `deterministic` in `properties:` (641 of the 1000 rand-ltl
automata with `-G`).

### Parity acceptance, `-P` and `-p` (implemented)

*Spot.* `-P`/`--parity[=…]` and `-p`/`--colored-parity[=…]`
(`bin/common_post.cc`) set the postprocessor type to `Parity` with the
kind and style of the argument (`argmatch`: exact match, or a unique
prefix up to synonyms; an empty argument is ambiguous); without argument
an earlier parity type is kept.  `-p` also sets `Colored`, which `-b`,
`-B`, `-G`, `-M`, `--tgba` clear but `-P` does not; `-B` before `-P`
keeps state-based acceptance.  The translator splits like `-G`
(`split_hard`), the postprocessor degeneralizes generalized (co-)Büchi
conditions and otherwise converts to parity (`acd_transform`), and
`finalize` calls `reduce_parity_here` (Carton–Maceiras colour reduction)
and `change_parity_here`.  With `-D` it determinizes
(`tgba_determinize`, Safra trees in Piterman's form with SCC and
simulation optimisations, `parity min odd`), then simplifies.  Measured
with Spot 2.16.3, `ltl2tgba --stats`-like counts from the HOA output (30 s
per formula, 4 jobs): on rand-ltl `-P` gives 4280 states (625 Büchi, 329
`t`, 42 co-Büchi, 4 with two colours), `-P -D` 5075 states, all
deterministic, 110 with two or more colours.

*Specification.* `AccCond.parity max odd k` (`Spec/Omega.lean`) is
Spot's `acc_code::parity` text; `Proof/ParityCond.lean` proves its
meaning (`holds_parity_min`: the least colour visited infinitely often,
or `k`, has the accepting parity; `holds_parity_max` likewise with the
greatest) and `holds_parity_min_flip` (the other style is the negation).
`Options` gets `parity`, `parityMax`, `parityOdd`, `colored`; `Fulfils`
three conjuncts for `parityOut` (parity and neither `buchi` nor
`generic`): the condition is `AccCond.parity max odd numSets` with the
requested kind and style, colored with `-p` (`Aut.Colored`),
deterministic with `-D`.  The generalized Büchi conjunct now reads
`(generic = false ∧ parity = false) ∨ buchi = true → …`.

*Without `-D`.*  On rand-ltl (states, Spot 4280): our Büchi automaton
(`-b`) has 4048 states and one set each (1000 sets, Spot's `-P` 675);
the `-G` stage with Büchi parts, whose result is used when its condition
is equivalent by truth table to a parity condition (`Fin(0)|Inf(1)` is
`parity max odd 2`; syntactic equality misses it, as the product writes
`Fin(0)|Inf(1)` and `AccCond.parity` `Inf(1)|Fin(0)`), with the co-Büchi
dual of the negation: 3997 states.  Dropping a Büchi set that marks
every edge gave 762 sets; dropping it when it marks every edge on a cycle
(a rank certificate from the SCC numbers, `Parity.rankOk_ev`) 676 (Spot
675).

*With `-D`, measured before proving (rand-ltl, Spot 5075 states):* the
deterministic candidates that exist anyway (the `-P` automaton when
deterministic, the whole formula's automaton with `-D`), Safra otherwise:
9532 states (75 determinized automata, 2156 states over Spot on them,
and 2301 more on products that are deterministic but large).  Adding the
dual of the negation's deterministic Büchi automaton, the determinization
of the negation complemented, Moore minimization, and the smallest
candidate overall: 4809 states, 28 s (Spot 14 s).  Running the
determinization only when no deterministic candidate exists or the best
has more than twice the states of the whole formula's automaton, and not
translating the whole formula a second time when it is not split: 4835
states, 22 s.  Not ported: Spot's simulation-based optimisations of the
determinization (`pps-arbiter-strict=4`: Spot 193 states in 1.1 s, our
determinization exceeds 20000 states) and its ACD conversion of
Emerson-Lei products (the conjunctions of `FG b | GF a` in `genltl`
time out for us).

The validation of determinized automata suggested under "`-G -D`" above
is what `Parity.valid` does, with `chain` in place of a general
Emerson-Lei emptiness check (a parity `min` condition is a disjunction
of `Inf(c)` and `Fin` of the colours below `c`).

*Verification.*  ltlcross against Spot with the same options (randltl,
seeds 91000 to 92070, 4 × 200 formulas per run): `-P`, `-P -D`,
`-p -D`, `-p`, `-P -S -C`, `-p -D -S`, `-Pmax odd`, `-pmin even -D -C`,
`--parity=max -B -P -D`, `-Pmax even -D`, `-pmax -D -S`, `-Podd`,
`-peven -C -D`, `-pmax odd -C`, and on PSL `-P`, `-P -D`, `-p -D -S`,
`-pmax odd -D`: no bad formula except three "Comp(N0)*Comp(P0) is
nonempty" with state-based parity output (`-P -S -C`, `-B -P -D`),
where Spot's own automaton is wrong (not equivalent to its TGBA by
`autfilt --equivalent-to`, for the formula or its negation) and ours is
equivalent to Spot's TGBA.  The first `-Pmax odd` run found a bug: `shift`
took the kind of a condition that is both `min` and `max` (`Inf(0)`)
from `kindOf` instead of the requested kind, so the result (of the right
language, which is proved) had the wrong kind, and the final shape check
stopped with an internal error instead of printing it.

*Proof boundary.*  Kind, style and colours by proved renamings
(`Parity.recolor_lang` with the sequence lemmas `rev_min_max`,
`rev_max_min`, `shift_min`, `shift_max`, `color_min`).  The
determinization and its minimization are not proved; `Parity.valid`
checks the result (deterministic, complete, `parity min` up to
equivalence, and both inclusions: `chain P` (Büchi, `chain_complete`)
disjoint from the negation's Büchi automaton, the formula's Büchi
automaton disjoint from `chain` of `P` with the other style), and
`valid_sound` is proved.  A failed check never gives an automaton: the
translator stops with an error.

*Result* (per-formula runs of the plain binaries as in `bench.py`, 30 s
and 4 GiB per formula, 4 jobs; states, sets and times over the formulas
both translate; failures are timeouts, errors and out-of-memory exits;
Spot's runs were on a quieter host than ours, so the times favour it):

| corpus | options | states ours / Spot | geomean ours/Spot | ours ≤ Spot | acc. sets ours / Spot | deterministic ours / Spot | failed ours / Spot | time ours / Spot |
|---|---|---:|---:|---:|---:|---:|---:|---|
| rand-ltl (1000) | `-P` | 3997 / 4280 | 0.965 | 985 of 1000 | 676 / 675 | 627 / 693 | 0 / 0 | 11 s / 13 s |
| rand-ltl (1000) | `-P -D` | 4835 / 5075 | 1.002 | 887 of 1000 | 933 / 796 | 1000 / 1000 | 0 / 0 | 22 s / 14 s |
| rand-ltl (1000) | `-p -D` | 4835 / 5075 | 1.002 | 887 of 1000 | 1933 / 1954 | 1000 / 1000 | 0 / 0 | 22 s / 14 s |
| rand-psl (932) | `-P` | 2837 / 2957 | 0.983 | 925 of 932 | 485 / 477 | 710 / 756 | 0 / 0 | 9 s / 12 s |
| rand-psl (932) | `-P -D` | 3064 / 3093 | 1.008 | 877 of 932 | 545 / 516 | 932 / 932 | 0 / 0 | 12 s / 13 s |
| rand-psl (932) | `-p -D` | 3064 / 3093 | 1.008 | 877 of 932 | 1477 / 1773 | 932 / 932 | 0 / 0 | 12 s / 13 s |
| genltl2 (624) | `-P` | 34634 / 36122 | 0.963 | 436 of 480 | 384 / 517 | 199 / 307 | 116 / 137 | 474 s / 346 s |
| genltl2 (624) | `-P -D` | 44676 / 224516 | 1.046 | 306 of 402 | 649 / 406 | 402 / 402 | 222 / 165 | 682 s / 128 s |
| genltl2 (624) | `-p -D` | 44676 / 224516 | 1.046 | 306 of 402 | 1051 / 882 | 402 / 402 | 222 / 165 | 667 s / 125 s |
| named (7) | `-P` | 495 / 464 | 1.002 | 4 of 5 | 5 / 5 | 1 / 1 | 1 / 2 | 16 s / 55 s |
| named (7) | `-P -D` | 70 / 24361 | 0.020 | 2 of 2 | 5 / 4 | 2 / 2 | 5 / 4 | 29 s / 12 s |
| named (7) | `-p -D` | 70 / 24361 | 0.020 | 2 of 2 | 7 / 6 | 2 / 2 | 5 / 4 | 30 s / 13 s |

Without `-D` we are smaller than Spot on all corpora except `named`
(`pps-arbiter-strict=4`, 250 states against 215: Spot's Büchi automaton
is smaller there too), and on `genltl2` 28 formulas that Spot does not
translate within 30 s are translated (7 the other way).  With `-D` every
automaton is deterministic, on the random corpora no formula fails and
the sizes are Spot's within 1%.  The determinization is needed (no other
candidate is deterministic) on 125 rand-ltl formulas: 1494 states
against Spot's 1748 on them, 12.5 s against 2.1 s; without it these 125
would fail and the corpus would take 16.9 s instead of 22.0 s.  On
rand-psl it is needed on 48 formulas, 342 states against 386, 2.4 s
against 0.7 s.  Where another deterministic candidate exists and the
determinization was tried as well (more than twice the states of the
whole formula's automaton), it never won on these corpora; trying it on
every formula that is not deterministic without `-D` gave 4809 states
instead of 4835 on rand-ltl, for 30 s instead of 26 s.

On `genltl2` 57 formulas that Spot translates fail with `-D` (35 timeouts, 22 determinizations beyond 20000 states:
`sejk-f`, `tv-nim-mealy`, which are slow without `-D` too, and Boolean
combinations of `G F` formulas whose product condition is not a parity
condition, such as `gf-equiv`, `gf-implies`, `ms-phi-*`, where Spot
converts the Emerson-Lei product by ACD); none that Spot fails.  On the
formulas both translate Spot's sum is dominated by `sejk-f=4,1` to
`4,8` (about 24300 states each, ours 7 to 14), and ours is 4.6% larger
in geometric mean (larger mostly on `ms-example`, `gh-q`, `gf-implies`).  The
ACD (or a latest-appearance-record conversion of the deterministic
Emerson-Lei products, validated by the same check) is the next step.

### Proved determinization, fallback of `-P -D` (implemented)

*Problem.*  The determinization of `-D` with parity acceptance
(`Impl/Safra.lean`) is unproved and only used after `Parity.valid`
checks it; when no candidate passed the check, or the port exceeded
20000 states, and no other deterministic candidate existed, `ltl2tgba`
stopped with an error.

*Construction* (`Impl/PSafra.lean`).  Safra's construction in Piterman's
form (Piterman, LMCS 2007) for transition-based Büchi automata, written
for the proof rather than for speed: a tree is a list of (state, path of
braces) pairs, the braces numbered in the order of their creation; a
step takes the best candidate path per destination (`better`: the older
brace at the first difference, the deeper of two nested braces), cuts
the paths after green braces (braces that end no path, colour `2b + 1`),
and renumbers the remaining braces by rank; a brace that disappears is
red (colour `2b`); `parity min odd`.  Considered and not chosen:
proving the port itself (its `finalize` works on bit arrays and parent
arrays, and its SCC data come from unproved code: the invariants would
have to be restated on that representation first) and Schewe's history
trees or the profile construction (same proof structure, no smaller
automata).  As in Spot, braces are opened only in components with an
accepting edge, and a state that enters another component gets a fresh
path; the component numbers (`Acc.components`) are checked to never
increase along an edge, and "has an accepting edge" is computed
directly, so neither needs a proof.  Spot's simulation and stutter
optimisations and the Moore minimization of the port are not used.

Measured by forcing the construction on every `-D` formula (a temporary
build in which `parityAut` always calls `provedDet`; `bench.py`, 30 s,
4 jobs, against the port forced the same way):

| corpus | options | port + minimization | proved | proved without components |
|---|---|---:|---:|---:|
| rand-ltl (1000) | `-P -D` | 5410 | 8154 | 10914 |
| rand-ltl (1000) | `-p -D` | 5410 | 8154 | 10914 |
| rand-psl (932) | `-P -D` | 3649 | 4912 | 8545 |
| rand-psl (932) | `-p -D` | 3649 | 4912 | 8545 |

(Spot's own `-P -D`: 5075 and 3093 states.)  Moore minimization, which
would need a proof too, took the variant without components from 10914
to 7590 and from 8545 to 5115 states; it is not used.
The proved construction is 51% (rand-ltl) and 35% (rand-psl) larger
than the port with minimization, so it does not replace it: it is used
only where the old code stopped with an error.  The components matter
on Boolean combinations of `G F` and `F G`: `ms-phi-r=3` takes 46 s
(4115 states) with them and more than 110 s without them (Spot: 18
states, by ACD).

*Proof* (`Proof/PSafraOrder.lean`, `PSafraStep`, `PSafraBraces`,
`PSafraSound`, `PSafraComplete`, `PSafra`, 2600 lines).
`PSafra.determinize_correct`: well formed, complete, deterministic,
`parity min odd` over an even number of colours, the language of the
Büchi automaton.  Soundness: when the least colour seen infinitely often
is `2b + 1`, brace `b` stays with its number, and between two green steps
every state in it is reached from one in it by a path with an accepting
edge; König's lemma on these levels and the concatenation of the paths
give the accepting run.  Completeness: an accepting run eventually stays
in one component, which has accepting edges; from then on the path of
its state up to its first brace `≥ b` (`pre b`) never gets worse while no
colour below `2b` is emitted, and gets better at every accepting edge
(no brace `≥ b` on the path) and every red step of `b` (one on it), which
a sequence of lists of bounded length cannot do infinitely often
(`PSafra.stab`).  If the least colour seen infinitely often were `2b`,
or there were none (then the number of braces stabilizes and serves as
`b`), that would happen.  The bound on path lengths comes from the
explored automaton being finite, so no invariant on the shape of the
trees is needed.  `-S` uses `toStateBased`, now proved for any condition
(`PSafra.toStateBased_eAut`).

*Verification.*  Output byte-identical to the base binary on rand-ltl
and rand-psl with no option, `-B -C`, `-P -D`, `-p -D` and `-P -D -S`
(the fallback is never needed there).  The forced build against Spot
with ltlcross: 1200 random LTL formulas with `-P -D`, 1200 with
`-p -D`, 1200 PSL with `-P -D`, 400 with `-P -D -S`, 400 with
`-p -D -S -C`: no bogus formula, no timeout.

*Result on genltl2* (624 formulas, `-P -D`, 30 s and 4 GiB per formula,
4 jobs, base binary and this one in the same run): on every formula
both translate the output is the same.  Of the 28 formulas on which the
base binary stopped with the determinization error, 3 were translated
by the fallback without a bound (`(GFa1 & … & GFa5) <-> GFz`: 13053
states in 21 s, Spot 26; `G(p1 -> (p1 U (p2 & … (p6 U p7))))`: 626
states, Spot 4994; one `sejk`-like formula, 4371 states, Spot 3057),
while 24 ran into the timeout and 1 into the memory limit instead of
stopping within seconds.

*Bound.*  The fallback is therefore bounded.  A cap of 20000 trees
alone does not make it fail quickly: with 5 to 7 propositions each tree
has many classes of letters to follow, and on the 28 formulas (60 s
each) it translated 3, failed on 6 and ran into the timeout on 19.  The
bound is a work budget instead (`provedDetLimit`): a tree has at most
`labelClasses B` successors, each computed from at most every edge of
the Büchi automaton `B`, so the number of trees is limited to the budget
divided by classes × edges, and to 20000.  On the 28 formulas, 60 s and
4 GiB each, 4 jobs:

| | translated | error | timeout | memory | error after (median / max) |
|---|---:|---:|---:|---:|---|
| base binary (no fallback) | 0 | 28 | 0 | 0 | 8.8 s / 24.5 s |
| budget 200,000,000 | 5 | 18 | 2 | 3 | 18.7 s / 47.7 s |
| budget 50,000,000 (adopted) | 4 | 23 | 1 | 0 | 12.5 s / 34.5 s |

The theorem holds for any bound, so the proofs do not depend on it.

### Monitors, `-M` (implemented)

*Spot.* `-M` sets the postprocessor type to `Monitor` (the last of `-b`,
`-B`, `--tgba`, `-G`, `-P`, `-p`, `-M` wins).  `postprocessor::run` removes the
useless SCCs (`scc_filter_states`), and then with `-D` calls
`minimize_monitor` (`tgba_powerset`, then `minimize_dfa` with every state
in one class), and otherwise strips the acceptance and runs simulation;
at the default `--high` it keeps `minimize_monitor`'s result when it has
at most as many states.  `-C` completes the monitor with a rejecting
sink, which needs Büchi acceptance (`Inf(0)`, all other states marked);
Spot keeps acceptance `t` when the monitor is complete.  Spot 2.16.3 has
two bugs here (Spot issue #681, ours; fixed by adl in `next`, which we
follow): ltl-split built the monitor of a conjunction as the product of
the monitors of its conjuncts (`Fc & (b U G!c)` accepts `(!b & !c)^ω`),
and `-M -D` returned the deterministic Büchi automaton of syntactic
obligations (`-MD Fb` has `acc-name: Buchi` and rejects `(!b)^ω`; 2,816
of 10,000 random formulas).  We never build monitors of parts: the
generalized Büchi automaton of the whole formula (split conjuncts are
multiplied as generalized Büchi automata, which is exact) is turned into
a monitor, and `-D` does not change how it is built.

*Specification.* `Spec/Safety.lean` defines `SafetyClosure L w`: for
every `n`, some word of `L` agrees with `w` on its first `n` letters.
`Fulfils` gets a conjunct for `o.monitor = true`: the language is the
safety closure of the models, without `-C` there are no acceptance sets
and the condition is `t`, and with `-D` the automaton is deterministic.
The language conjunct of the other options now starts with
`o.monitor = false →`; nothing else changed.

*Construction and proofs.*  See README.md, "Monitors".  Two choices
avoid larger proofs.  The useful states are those of `Prune.useful`
(proved to contain every state of every accepting run), and that each
starts an accepting run is checked with ranks per acceptance set; the
runs of the check must read letters of the formula's propositions, so
the label of every edge they take is checked against a valuation built
from its first cube.  Determinism of the powerset is checked
(`Aut.isDetB`) rather than proved.  König's lemma is proved once for
symbolic automata (`Monitor.run_of_paths`, by the classical argument on
the finitely many edges of a state, without needing finitely many
states) and used for both the closure and the powerset.  Minimisation of
the deterministic monitor is the existing bisimulation pass
(`Impl/Bisim.lean`), which on a deterministic automaton without marks
is Moore's algorithm; it gave the minimal monitor on every formula of
the corpora (same state counts as Spot's `minimize_monitor`).

*Result* (bench.py, 30 s per formula, 4 jobs, against Spot `next` with
the #681 fix (2.17.2.dev, 2fe5dc2e) and against Spot 2.16.3; states over
the formulas both translate, "larger"/"smaller" count formulas where ours
has more/fewer states; times are totals over the corpus):

| corpus | mode | ours | Spot fixed | larger | smaller | Spot 2.16.3 | time ours / fixed |
|---|---|---:|---:|---:|---:|---:|---|
| rand-ltl (1000) | `-M` | 2360 | 2361 | 8 | 9 | 2367 | 11.5 s / 15.4 s |
| rand-psl (932) | `-M` | 2021 | 2019 | 6 | 6 | 2025 | 10.3 s / 14.5 s |
| rand-psl-fstar (68) | `-M` | 159 | 165 | 0 | 1 | 165 | 0.8 s / 1.1 s |
| genltl (329 both) | `-M` | 18345 | 18345 | 0 | 0 | | 1020 s / 1134 s |
| named (5 both) | `-M` | 193 | 193 | 0 | 0 | | 76 s / 91 s |
| rand-ltl (1000) | `-M -D` | 2575 | 2575 | 0 | 0 | 3015 | 11.1 s / 16.5 s |
| rand-psl (932) | `-M -D` | 2102 | 2102 | 0 | 0 | 2501 | 9.7 s / 14.9 s |
| rand-psl-fstar (68) | `-M -D` | 165 | 165 | 0 | 0 | 171 | 0.7 s / 1.1 s |
| genltl (328 both) | `-M -D` | 43904 | 43904 | 0 | 0 | | 1292 s / 1201 s |
| named (4 both) | `-M -D` | 125 | 125 | 0 | 0 | | 102 s / 44 s |

The formulas where `-M` differs from Spot are random, in both
directions (simulation finds different quotients); ours is never
larger with `-M -D`.  On `genltl` (368 formulas that parse; the others
are rejected by both) `-M` translates 341 within 30 s and fixed Spot 330;
Spot translates 1 that we do not (`(GFp1 | FGp2) & … & (GFp7 | FGp8)`,
23 s for Spot), we 12 that Spot does not (`(FGa7 & GFb7) | …` and
similar families, one state).  With `-M -D` both translate 332, each 4
that the other does not; ours are formulas whose generalized Büchi
automaton already takes more than 30 s (`kr-n`, `sejk-f`), and one of
Spot's has 1,040,814 states.  On the named corpus Spot translates 6
with `-M -D`, we 4.  Against Spot 2.16.3, `-M -D` is smaller on 217
rand-ltl formulas and 187 rand-psl formulas (its Büchi automata of
obligations, the second bug), and 2.16.3's `-M` is smaller than ours on
5 `genltl` formulas, its products of split conjuncts.

Measured alternatives (same harness and Spot, final binary first):
without the deterministic candidate for `-M` (simulation only, which is
what Spot does below `--high`) 2385 states on rand-ltl (10 formulas
larger), 2032 on rand-psl (3 larger), and 1.003 times Spot on genltl;
without the reductions before the powerset (and for `-M`) 2471 on
rand-ltl (38 larger), 2052 on rand-psl and 1.155 times Spot on genltl,
and `-M -D` gives the same sizes 2 to 5% slower.

*Verification.* `autfilt --equivalent-to` against fixed Spot (`ltlcross`
cannot compare monitors: it checks products with the automaton of the
negation, and the closures of `φ` and `¬φ` overlap; with `--no-checks`
it checks nothing): 1000 random LTL formulas (`randltl a b c d
--tree-size=5..25`, seeds 7100 to 7103) with `-M`, `-M -D`, `-M -C`
and `-M -D -C`, and 1000 random PSL formulas (seeds 7400 to 7403) with
`-M` and `-M -D`: all equivalent, every `-M -D` automaton deterministic
by `autfilt --is-deterministic`, and acceptance `t` without `-C`,
except one PSL formula, `GX({{c | d[*0..3]}[:*1..3][*2..3]}<>-> Gb)`,
which the translator without `-M` does not translate within 60 s
either.  Without `-M` the output is byte-identical to the base on
rand-ltl, rand-psl, rand-psl-fstar and named, with no option, `-B -C`,
`-D` and `-G`.

### Profiling the executable (implemented)

The executable was profiled with `perf` on a Linux host (x86-64, 36
cores) with Lean 4.36.0, against Spot 2.16.3. Lean's C output is
compiled without frame pointers, and `perf --call-graph=dwarf` unwinds it
poorly, so the profiled builds add
`moreLeancArgs = ["-fno-omit-frame-pointer", "-g"]` to both targets in
`lakefile.toml` (not committed; it costs a few percent). The times below
are for one process translating a whole corpus (`-F`), best of three,
built without frame pointers.

*Profile of the starting point.* With `-B -C` on random LTL, `valRed`
took 46% of the time and its game solver 36%: the inner `νX` recomputed
`CPre` for every node in every round, and `CPre` built unions of
labels. Allocation and reference counting were about 25% throughout,
the merge search 10%, `Sim.relation` 8% and the scanner 3% (8% in TGBA
mode). `XGX!FG(!FGa xor X(XXc <-> F!c))` took 1.2 s of the 4.4 s.

*Changes.* None changes what a stage computes. The output is
byte-identical to that of the starting point on the random corpora in
nine modes (TGBA, `-B -C`, `-B`, `-S -C`, `-G`, `-P`, `-M -D`, `-D`,
`-P -D`), and on every `genltl` formula that both versions translate
within 30 s, in TGBA and `-B -C` mode.

* The game solver of `ValRed` (unverified) computes `νX` by a worklist
  that re-checks only the nodes with a priority-0 answer into a node
  that left `X`, pushes a node at most once while it waits, and skips the
  nodes of the previous `μY` level, which the next level contains.
  `solveIncl` stops once the start node leaves `Z`. The nodes of a game
  are numbered by a code `(p * w + q) * 2 ^ n + owed`, with the owed sets
  as a bit mask.
* Label masks (`Impl/Classes.lean`, unverified). The labels of one or two
  automata become truth tables when they read at most 5 propositions,
  and otherwise masks over the classes of letters on which every label
  is constant (at most 62 classes). `Sim.relation`, `RevSim.relation`
  and the games of `ValRed` test covering and intersection on masks. The
  checks (`simCheck`, `checkBwd`, `checkEquiv`) still use the labels.
* Costs of the compiled code that the source does not show:
  - In Lean 4.36 `Nat.shiftLeft` (`lean_nat_shiftl`) and `Nat.pow`
    construct a GMP integer for every nonzero argument, so that each
    `1 <<< m` allocated. Bit masks now multiply with a table of powers of
    two (`Classes.pow2`).
  - `(sts.push s, idx.insert s sts.size, …)` reads `sts` after the push,
    so that the array is still shared at the push and is copied, once per
    new state of an exploration (`numberEdges`, the product of `Empty`,
    the powersets of `Wdba` and `Det`, Safra's construction). The size is
    now read first; the proofs did not change.
  - `implB` combines budgeted tests with `orT` and `andT`, which were
    compiled as closures. `@[inline]` on them and on the rule tables
    removes the closures and leaves the definitions as they were.
  - The scanner converted about a hundred literal strings to `List Char`
    for every token; they are now converted once.
* The merge search numbers its product states `c * w + q`.

*Result* (one process, best of three):

| corpus | mode | before | after | Spot |
|---|---|---:|---:|---:|
| 1000 random LTL | TGBA | 1.69 s | 1.11 s | 1.06 s |
| 1000 random LTL | `-B -C` | 4.38 s | 2.08 s | 1.15 s |
| 932 random PSL | TGBA | 0.79 s | 0.51 s | 0.45 s |
| 932 random PSL | `-B -C` | 1.61 s | 0.89 s | 0.49 s |
| 1000 random LTL | `-D` | 2.82 s | 2.14 s | 1.12 s |
| 1000 random LTL | `-P -D` | 23.3 s | 12.3 s | 1.34 s |
| `XGX!FG(!FGa xor X(XXc <-> F!c))` | `-B -C` | 1.20 s | 0.24 s | 0.02 s |
| `kr-n=4` | TGBA | 6.0 s | 5.2 s | 0.71 s |
| `sejk-k=4` | `-B -C` | 6.9 s | 3.5 s | 0.87 s |
| `sejk-j=8` | TGBA | 6.8 s | 5.9 s | 35.8 s |

On `genltl` (every family at parameters 1 to 8, 624 formulas, one
process per formula, 30 s each, both versions run side by side) the
formulas that both versions translate take 556 s instead of 565 s in TGBA
mode (498 formulas) and 582 s instead of 668 s with `-B -C` (492); one
more `-B -C` formula finishes (`ms-phi-s`, in 28 s). None of the
formulas that took at least 0.5 s became more than 10% slower.

*Discarded.*

* Splitting the label of each move of a game into atoms (the parts on
  which every answer is true everywhere or nowhere, at most 64) made the
  random corpora faster before the label masks existed. It made
  `sejk-j=7` and `=8` (14 and 16 propositions, without masks) 2.3 to
  3 times slower, as most of the time went into splitting moves that
  then exceeded the limit. With the masks, the random corpora no longer
  used the atoms.
* Reading the letters of the word masks off truth tables
  (`Sim.letters`) was 3% slower on random LTL, as the tables of the
  propositions were rebuilt for every label.

*Remaining.* With `-B -C` the translation still takes 1.8 times Spot's
time. Of the 2.1 s on random LTL, the reductions after degeneralization
take a third (mostly the fair merging of `valRed`, which solves up to 40
games), the merge search 18%, the reductions of the generalized
automaton 18% and the tableau of the negation 6%. The product of
`Empty.certify` (unverified) computes a label conjunction for every
pair of edges, 5% of `-P -D`, where masks would do. `simCheck` and
`Empty.check` (verified) would need a proof about masks.

### Remaining options

* **Cheaper WDBA minimisation.** The candidate construction (powerset and
  its product with the automaton) and the translation of the negation
  dominate the stage's cost (+14% on rand-ltl TGBA, 4 s on
  `tv-nim-mealy=2,4`). A proof that the construction is correct for
  syntactic obligations would make the negation unnecessary for them;
  `tv-nim-mealy=1,7` and `1,4` would then also shrink (42 to 35, 27 to 20).
* **Simulation cost below the 400-state limit** (`Impl/Sim.lean`), which
  now dominates `pps-arbiter-strict` and `gh-r=5`.
* **Tableau size.** On `kr-n=4` our tableau has 19,226 states and Spot's
  7,217; `tv-nim-mealy=3` is limited by the quadratic `Key.sub` tests of
  `subsume` and by `reduceState`, no longer by labels.
* **`F a | q = F (a | q)`** in the simplifier makes `gh-r=7` and
  `sejk-k=7` time out (9.6 s and 22 s before). Without it `genltl` gives
  1.18 / 1.15 instead of 1.14 / 1.13 times Spot (measured on the
  simplifier alone), with 45 TGBA automata larger.
* **Language-containment checks in the simplifier.** Spot's
  `containment-checks` add 7 TGBA states on the random LTL corpus beyond
  syntactic implication; a verified port would need an
  automaton-inclusion checker in the rewriter.
* **SERE obligations with overlapping labels.** After the grouping by
  label, `G(c -> ({(a|b)[*2..]:(a|d)[*2..]:(b|d)[*2..]:a[*2..]}<>-> e))`
  still takes 13 s and `G(c -> {(a[*3..][:*6..]);b})` 37 s (Spot: 0.02 s
  and 0.23 s); grouping by letter class is fast on the first but larger
  elsewhere (see "One choice per label"). A choice per group that is
  neither the label nor the letter class, or Spot's BDD encoding of the
  next states, are the candidates.
* **Remaining simulation gap.** After iterated simulation
  ("Iterated simulation" above), Spot's `simul` still explains 9 TGBA and
  20 `-B -C` excess states on random LTL; the `-B -C` part is mostly
  degeneralization of differently pruned TGBA. The relation computation
  is the cost on large dense automata (2.2 s for `ms-example=8,7`, 1,024
  states, 9 propositions, where the word masks are off).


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
