# Next optimisation options

This note turns the measured opportunities in
[`optimisation.md`](optimisation.md) into implementation options. The
order is deliberate: each option should be measured against the previous
one, and retained only if it improves the documented baseline without
weakening the proof boundary.

## Decision criteria

An optimisation is suitable when it meets all of these conditions:

1. It has a reproducible opportunity in a fixed corpus or named benchmark.
2. It does not make the random LTL and PSL state-count ratios materially
   worse.
3. Its output is either proved directly or accepted only after a verified
   certificate checker proves input and output equivalent.
4. It preserves the `translate_correct` statement and continues to use
   only `propext`, `Classical.choice` and `Quot.sound`.
5. It does not make ordinary formulas slower merely to improve a single
   pathological family.

The commands and existing benchmark corpus are described in
[`optimisation.md`](optimisation.md) and `tools/`.

## Option 1: hash-consed BDDs and memoised apply

### Opportunity

`tv-nim-mealy=3` remains in successor construction for at least 90 seconds.
Sampling shows first `Bdd.and` and `Bdd.andNot` during the Cartesian
products, then state canonicalisation. Its BDDs are reduced ordered trees
without node sharing, so repeated apply operations rebuild structurally
identical subtrees.

Spot also times out on this instance at a 120-second cap, so the goal is
not merely to match Spot. It is to make the translator usable on this
family.

### Design

Replace or supplement the current inductive tree BDD with an arena:

* terminal identifiers for true and false;
* canonical non-terminal nodes `(variable, low-id, high-id)` stored in a
  node table;
* a unique table mapping triples to node identifiers;
* memo tables for `and`, `or` and `andNot` keyed by pairs of identifiers.

The arena must be threaded through the successor computation, or be local
to a call of `succs`. A local arena is the smaller first step: labels are
converted back to the current tree representation when the successor
computation finishes, so the rest of the translator and the existing
correctness proof do not initially need to change.

### Proof boundary

The implementation can be unverified if it emits existing `Bdd` trees and
the existing successor proof is reused. The required verified statement is
only that the conversion of an arena identifier to a `Bdd` has the intended
`Bdd.eval` value. A table well-formedness invariant is sufficient:

* every identifier is a terminal or points to an earlier node;
* non-terminal children differ;
* variables are ordered along edges;
* the unique table agrees with the arena.

The memo tables are a performance cache. They need no correctness invariant
if a cache miss computes the structural operation and a hit is validated by
its stored result's evaluation theorem. A simpler first implementation may
skip validating cache hits and use a pure, fuel-bounded arena construction
that is proved directly.

### Acceptance test

Retain this option only if it:

* completes `tv-nim-mealy=3` under the current 90-second cap, or reduces
  its measured time and peak RSS substantially;
* does not regress the random LTL / PSL geometric mean time by more than
  5%;
* passes LTL and PSL crosschecks and all ebmc Büchi regressions;
* keeps state and edge ratios within measurement noise.

### Cost and risk

This is the largest implementation and proof option. It changes a central
representation and needs careful memory limits. It should be done in a
separate branch and landed only after an isolated benchmark report.

### Outcome

Implemented as a switch from trees to an arena when a label reaches 200
nodes, with the arena operations and the generic successor computation
proved, so `succsFast = succs` (`optimisation.md`, "Hash-consed labels
for large successor computations"). `tv-nim-mealy=3` explores about 33
times more states per minute and finishes (349 s, 2763 states; a base run stopped after 341 s had explored far fewer states), but not under 90 s;
it is now limited by subsumption and `reduceState`, not by labels. Random
corpora, state and edge counts are unchanged.

## Option 2: stronger inclusion certificates

### Opportunity

Spot's iterated direct/reverse simulation removes 57 TGBA states and 60
`-B -C` states on a fixed 600-formula corpus. A reverse-simulation
prototype found candidate quotients, but the current fair/delayed
certificate checker could validate only a one-state TGBA and two-state
`-B -C` aggregate reduction.

The limitation is therefore the certificate language, not evidence that
reverse-style reduction cannot help.

### Design choices

Investigate these in order:

1. **Reverse-simulation certificates.** Add a certificate that matches
   predecessors rather than successors, with a start-state reachability
   witness. This targets the exact missing relation without making the
   current `ValRed` solver more complicated first.
   *Implemented* (`Impl/RevSim.lean`, `Proof/RevSim.lean`); no start
   reachability witness is needed, because the certificate lists only the
   start state for the start state and must list a state for every state.
   It validates 27 of the 35 TGBA and 28 of the 38 `-B -C` formulas and
   removes 74 / 77 states on the 600-formula corpus (`optimisation.md`).
2. **Delayed proxy / lookahead certificates.** The proof-pattern study
   found that simple lookahead was weaker than bounded delay for the
   translation gap, but it may validate reverse-style automaton quotients.
   The certificate should carry a bounded buffer and a rank, like
   `DelayCert`, rather than rely on an unverified quotient theorem.
3. **Compositional certificates.** Allow an inclusion proof to chain
   existing plain, delay and reverse certificates through intermediate
   automata. `InclProof.trans` already establishes the pattern.

Choices 2 and 3 were tried together: the existing delay certificates,
chained by `InclProof.trans` through a label-split copy of the result,
validated fewer reverse-simulation quotients than choice 1 and were
slower, so that pass was discarded (`optimisation.md`, "Investigated and
discarded").

All candidate reductions remain unverified. The pipeline accepts a result
only if the verified checker proves input and output equivalent.

### Proof boundary

The new proof is the certificate soundness theorem, not a proof of a
specific reduction algorithm. It must build a matching run from a source
run and transport generalized Büchi acceptance. The existing fair and
delay checkers are templates for this structure.

### Acceptance test

Retain an added certificate type only if it validates a meaningful share
of the 35 TGBA / 38 `-B -C` formulas that Spot iterated simulation improves,
and reduces the corresponding aggregate state counts by more than the
current 1–2 state prototype result. Its solver must have a fixed game-size
limit and fall back to the identity when it cannot construct a certificate.

### Cost and risk

This has a smaller runtime-representation risk than hash-consing, but a
larger semantic-proof risk. It is the strongest current state-count option
because it retains the existing translation-validation discipline.

## Option 3: containment-based formula and state normalisation

Use 1, the input normalisation, is implemented in `Impl/Simplify.lean`;
`optimisation.md` ("Formula simplification") records the measured ceiling,
the rule families and the result. Use 2, implication between the
obligations of a tableau state, changed no final automaton and was not
kept (`optimisation.md`, "Investigated and discarded").

### Opportunity

Spot's `ltlfilt -r3` improves the current fixed 300-formula corpus by only
about 2% for TGBA and 1% for `-B -C`, after the existing `X` rewrites.
It does fix individual remaining gaps, including formula-containment cases
that `xpush` cannot express.

`kr-n=4` already has nearly Spot's final state count (131 versus 130), but
it spends about 9.5 seconds constructing and reducing many intermediate
states. This suggests normalising tableau states, rather than only the
input formula.

### Design

Implement a decidable, syntactic implication relation on NNF formulas.
Start with rules whose proof is structural:

* conjunction and disjunction subset rules;
* `a ∧ b ⇒ a`, `a ⇒ a ∨ b`;
* monotonicity of `X`, `U` and `R`;
* eventual/universal containment rules already justified by `XPush`;
* duplicate and complementary literal elimination.

Use it in two places:

1. `xpush` or a separate input-normalisation pass, with a semantic
   equivalence proof; and
2. `reduceState`, to remove an obligation implied by another obligation
   in the same tableau state, with a proof that the state satisfaction
   relation is unchanged.

Do not call a general automata-containment solver from the translator. It
would make ordinary formulas slower and would be difficult to prove.

### Proof boundary

Each syntactic implication rule has a theorem
`Sat w i a → Sat w i b`. State normalisation uses that theorem to show
that dropping an implied obligation preserves the conjunction of state
obligations. The rewriter then follows the same `xpush_sat` / `NoMark`
pattern as `Impl/XPush.lean`.

### Acceptance test

Retain each family of rules separately only when it improves a fixed
corpus or named family. The external simplifier result means a broad
rewrite system should not be accepted merely because it is mathematically
valid.

### Cost and risk

This is the smallest representation change, but can silently become
quadratic if every pair of state obligations is compared. Use a cheap
syntactic prefilter and a size threshold. It is the best option for
reducing intermediate-state construction in `kr-n` and `sejk-f`.

## Status

Options 1, 2 (design choice 1) and 3 (use 1) are implemented; their
combined effect against `61019c22` and Spot is in `optimisation.md`
("Combined result"), and the measured remaining options are listed after
it. Option 2, design choices 2 and 3, and option 3, use 2, were measured
and discarded.
