# A verified `ltl2tgba` in Lean 4

A drop-in replacement for the subset of Spot's `ltl2tgba` (Spot 2.16.3)
that EBMC uses: it reads LTL and PSL formulas (SEREs included) in Spot's
syntax and prints generalized Büchi automata in the HOA format.  Unlike the other
directories under `lean/`, the Lean code here *is* the implementation:
the executable is compiled from the definitions the theorems are about.

```bash
cd lean/ltl2tgba && lake build            # library, proofs and executable
.lake/build/bin/ltl2tgba -f 'G(a -> F b)'
LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
```

EBMC's `--buechi` runs `ltl2tgba --sba --complete --hoaf=1.1 FORMULA`; put
`.lake/build/bin` first on `PATH` to use this translator instead of Spot.

## What is proved

`translate_correct` (`Proof/Pipeline.lean`): whenever `translate o φ`
returns an automaton `A`, then `Fulfils o φ A` (`SpotContract/Options.lean`):

* `A` is well formed (`Aut.WellFormed`: states, start state, edge
  destinations, marks and propositions are consistent);
* `A` accepts exactly the words satisfying `φ` (or `¬φ` with `--negate`),
  for the LTL/PSL semantics of `Spec/LTL.lean` and `Spec/Sere.lean` and
  the automaton semantics of `Spec/Omega.lean`;
* with `-b`/`-B` it has exactly one acceptance set; with `-S`/`-B` the
  acceptance is on states; with `-C` it is complete.

`Axioms.lean` shows that the theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`.

## Assumptions and what is not verified

The trusted part, which the theorem does not cover:

1. **The specification.** `Spec/LTL.lean` and `Spec/Sere.lean` (LTL, SERE
   and SERE-binding semantics, following Spot's `doc/tl/tl.pdf`),
   `Spec/Omega.lean` (the HOA automaton model and
   generalized Büchi acceptance) and `SpotContract/Options.lean` (what each
   option promises).  Read these first; they are short.
2. **The front end** (`Front/`): the scanner and parser (a port of
   `spot/parsetl/scantl.ll` and `parsetl.yy`), the formula printer for the
   HOA `name:` line, the HOA printer, and the command line.  They are tested
   against Spot (`tools/parsefuzz.py`, `tools/crosscheck.sh`), not proved.
   In particular, the claim that the parser reads a string as Spot does is
   a tested claim; this includes the expansion of SERE sugar (`[+]`,
   `[->]`, `[=]`, `##`, bounded `[:*]`, `{r}!`, `[]=>`, `<>=>`).
3. **Termination.** Every construction gives up after `stateLimit` states,
   and the search that decides whether a SERE can still be completed gives
   up after a fixed number of derivatives, with an error; the theorem says
   nothing about runs that fail.
4. **Lean's compiler and runtime**, which turn the definitions into the
   executable.

## Supported options

| Option | Effect |
|---|---|
| `-f F`, `-F FILE`, positional formulas, standard input | input, as in Spot |
| `--negate` | translate the negation |
| `--tgba` (default), `-b`, `-B`/`--sba`, `-S` | acceptance type |
| `-C`/`--complete` | complete automaton |
| `-H`/`--hoaf[=1\|1.1\|s\|l]` | HOA output (the default) |
| `-q` | no output |
| `-a`, `-D`, `-8`, `--small`, `--low`, `--medium`, `--high` | accepted, no effect |

Every other option of Spot's `ltl2tgba` is recognised and rejected with
`option '…' is not supported by this implementation` and exit status 2.
Quantifiers (`∃`, `∀`) and Spot's unbounded fusion-star (`[:*]`, `[:+]`,
`[:*i..]`, a Spot extension that PSL does not have) are rejected with an
`unsupported:` error.  Like Spot, long options may be abbreviated to a
unique prefix.

The automata are correct but usually larger than Spot's: on 600 random
LTL formulas the geometric mean of the state counts is 1.10 times Spot's
for TGBA and 1.19 times for `-B -C`.  There is no formula simplifier, no
WDBA minimisation and no reduction specific to Büchi automata.  The automaton's `name:` line prints the formula as parsed,
without Spot's normalisation.

## Translation

Formula → negation normal form (`Impl/Nnf.lean`) → `X` moved outwards
(`Impl/XPush.lean`: `X a U X b = X (a U b)` and the like for `&`, `|`,
`R`, `F`, `G`, and `X q = q`, `a U e = e`, `a R u = u`, `q U X f = X (q U f)`
for eventual `e`, universal `u` and suspendable `q`, plus `F (a U b) = F b`,
`G (a R b) = G b`, `e M b = e & b`, `u W b = u | b`) → tableau
(`Impl/Tableau.lean`, Couvreur's construction with one acceptance set per
until; a state is a set of obligations; SEREs are unrolled with partial
derivatives, `Impl/Sere.lean`, and `{r}<>-> f` and `!{r}` use a
breakpoint construction with one more acceptance set; the successors of a
state are computed by `Impl/Succs.lean` without multiplying out the choice
lists, by subsumption of choices that need more obligations and by
dropping choices that contradict the obligations already multiplied) →
breadth-first exploration
(`Impl/Explore.lean`) → merging of parallel edges → reductions → optional
degeneralization to one set (`Impl/Post.lean`) → reductions again →
optional state-based acceptance and completion (`Impl/Post.lean`) → HOA labels (`Impl/Bdd.lean` labels printed as
disjunctions of cubes).

The reductions are, in order: removal of states that no accepting run
visits (`Impl/Prune.lean`), merging of bisimilar states
(`Impl/Bisim.lean`), merging of states that simulate each other (direct simulation,
`Impl/Sim.lean`, only up to 400 states),
and acceptance cleanup by strongly connected component
(`Impl/Acc.lean`), followed by bisimulation merging again, then pruning
of edges dominated by an edge with at least the same marks into a state
that simulates its destination (`Impl/SimPrune.lean`, up to 400 states),
followed by removal of useless states and simulation merging.  Each one
computes its partition, relation or component structure without proof and
then runs a checker; if the check fails the reduction returns its input,
so the proofs depend only on the checked properties.

## Layout

| Module | Role |
|---|---|
| `Spec/` | LTL and automata semantics; no code |
| `SpotContract/Options.lean` | what `ltl2tgba` promises for each option |
| `Impl/` | the translator |
| `Proof/` | one file per construction (`TableauSound`/`TableauComplete` for the tableau, `Sere` for derivatives), and `Pipeline.lean` for the headline theorem |
| `Front/` | scanner, parser, printers, command line (trusted, tested) |
| `Main.lean` | the executable |
| `tools/` | differential testing against Spot |

## Testing against Spot

Spot's tools are needed; build them from the release tarball (see the
plan in the PR description).  Then:

```bash
tools/crosscheck.sh OUT SHARDS PER_SHARD SEED "OPTIONS"   # ltlcross on randltl formulas
tools/parsefuzz.py -n 5000 --out OUT                      # parser against ltlfilt
tools/equiv.sh [OPTIONS --] FORMULA...                    # one formula at a time
tools/sizecmp.py FILE --opts "-B -C" --csv OUT.csv        # sizes and times against Spot
tools/spot-suite.sh SPOT_BUILD_DIR OUT                    # Spot's own test scripts
```
