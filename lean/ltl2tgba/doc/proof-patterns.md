# From equivalence proofs to reductions

This note records a study that shaped the reductions in this translator,
and how to reproduce it with the scripts in `tools/cert/`. It is not part
of what `translate_correct` covers.

The method:
1. Collect formulas where our automaton is larger than Spot's.
2. Prove our automaton equivalent to Spot's smaller one in Lean.
3. Classify the proofs by pattern.
4. Turn each pattern into a reduction on our automaton alone, and prove
   the reduction correct.

## Certificates

Language inclusion between two explicit automata is proved from a
certificate computed outside Lean:

| checker | theorem | certificate |
|---|---|---|
| `Impl/Cert.lean` | `checkIncl_sound`, `checkEquiv_sound` | fair simulation with ranks |
| `Impl/DelayCert.lean` | `checkDelay_sound`, `checkProof_sound`, `checkEquivProof_sound` | the same game where Duplicator may answer up to d steps late |

**Fair-simulation certificates.** A certificate is a list of game
positions (p, q, O, rank):
* p is a state of A and q a state of B.
* O is the list of acceptance sets that B still owes.
* Every A-edge from p must be matched, letter by letter on `Bdd` labels,
  by B-edges from q into listed positions.
* While O stays non-empty, ranks must not increase, and they must strictly
  decrease when A visits an acceptance set.

Direct and delayed simulation are special cases. The proofs need no
well-formedness, and they depend only on `propext`, `Classical.choice`
and `Quot.sound`.

**Delay certificates.** A position also carries a buffer of at most d
unanswered A-edges, and Duplicator answers the oldest one. `InclProof`
combines plain certificates, delay certificates and an intermediate
automaton (`trans`). The generator uses this to refine A's edges by the
letter classes of B's labels.

**Per-formula proofs.** For a concrete pair, `tools/cert` writes a Lean
file that defines both automata as `GAut` literals together with the
certificates. Each file proves

    theorem equiv : ∀ w, ours.Accepts w ↔ spot.Accepts w :=
      checkEquiv_sound ours spot c1 c2 (by decide +kernel)

The kernel evaluates the checker, and no `native_decide` is used. Labels
must be written as `Bdd.node`/`.tt`/`.ff` literals: `Bdd.and`, `Bdd.or` and
`Bdd.not` are defined by well-founded recursion and block kernel
reduction. Plain proofs take 1 to 4 s for automata up to a few hundred
states. Delay proofs with about 1000 certificate entries take up to about
2 minutes.

## The study

**Data.** The data set is 600 random LTL formulas with `-B`. The
translator then already had disjunction merging and top-down edge
pruning. With it, our automaton was larger than Spot's on 213 of 595
translated formulas.

**Proofs.** 150 of these 213 pairs got a Lean equivalence proof:
* 101 with fair-simulation certificates in both directions;
* 49 more with delay certificates (delay at most 2).

Every proof compiles.

**Certificate kinds by direction:**

| ours ⊆ Spot | Spot ⊆ ours | pairs |
|---|---|---|
| direct | fair | 82 |
| fair | fair | 12 |
| fair | direct | 7 |
| direct | none | 62 |
| fair | none | 23 |
| none | fair or direct | 14 |
| none | none | 13 |

No pair had direct certificates in both directions. The direct
simulation quotient (`Impl/Sim.lean`) and edge pruning
(`Impl/SimPrune.lean`) already remove those.

### Patterns

* **P1 (cluster, delayed-equivalent; 59 clusters).** Several of our states
  correspond to one Spot state, and they are mutually delayed-similar in
  our automaton alone. Typically one copy is an entry state without the
  acceptance mark and the other is an accepting loop with the same future.
  This is an artefact of degeneralization: `Ga` gives `0 -a-> 1{acc} -a-> 1`
  where Spot gives `0{acc} -a-> 0`.
* **P2 (cluster, only fair-equivalent; 45 clusters).** As P1, but the
  states are only fair-similar. Quotients by fair simulation do not
  preserve the language in general.
* **P3 (unmatched cyclic states).** Edges are dominated by edges that a
  one-pass pruning had itself removed.
* **P4 (one-step commitment).** Our tableau decides at position i
  something about the letter at position i+1, while Spot decides when it
  reads that letter. Examples are `GF X c` and `X(a -> d) R (b <-> d)`.
  * Lookahead simulation (Clemente and Mayr) with lookahead up to 3
    certifies only 17 of the 112 pairs without plain certificates.
  * A bounded-delay game, where Duplicator answers d steps late and
    Spoiler's moves are binding, certifies 49 with d ≤ 2. 39 of them need
    delay 1 in the direction Spot ⊆ ours.
  * 46 pairs remain without any simulation certificate, and 17 were too
    large to analyse.

### From patterns to reductions

| pattern | reduction | module | how it is proved |
|---|---|---|---|
| P3 | edge pruning with labels computed top-down to a fixpoint: new(e) = label(e) ∧ ¬⋁ new(dominators of e) | `Impl/SimPrune.lean` | checker: every removed letter is covered by a kept edge with at least the same marks into a simulating state |
| P1 | quotient by mutual delayed simulation (A1) | `Impl/ValRed.lean` | translation validation: `checkEquiv` on certificates computed for input and output |
| P2 | greedy merging of fair-equivalent states, each merge kept only if certified (A2) | `Impl/ValRed.lean` | as A1 |
| P4 | `X` moved outwards and related rules | `Impl/XPush.lean` | one semantic lemma per rule (`xpush_sat`) |

P4 cannot be removed by any reduction of our automaton: Spot's smaller
automaton has states that are equivalent to none of ours. Its fix
therefore belongs in the translation. `Impl/XPush.lean` handles the cases
where the formula has an `X` that can move.

**Effect on the same 600 formulas (`-B -C`, states as a multiple of
Spot's):**

| | states | edges | `-B` formulas where ours is larger |
|---|---|---|---|
| one-pass pruning | 1.30 | 1.44 | — |
| top-down pruning (P3) | 1.19 | 1.25 | 213 |
| + A1 and A2 (P1, P2) | 1.12 | 1.15 | 118 |
| + `X` rewrites (P4) | 1.09 | 1.12 | 101 |

### What is left

* **Formula and state normalisation.** Spot's simplifier (`ltlfilt -r3`)
  fixes 16 of the remaining 101 pairs, mostly by containment-based rules.
* **Commitment cases without a movable `X`.** These would need lazy `X`
  expansion in the tableau.
* **The 46 pairs without any certificate.**

## Reproducing

The scripts need Spot's command-line tools: `ltl2tgba`, `randltl` and
`autfilt`. Set `SPOT_BIN` to their directory. `OURS` defaults to this
project's executable.

```bash
cd lean/ltl2tgba && lake build
C=tools/cert
randltl -n 600 a b c d > f.ltl
python3 $C/pairs.py f.ltl data --opts=-B     # pairs where ours is larger
python3 $C/analyze.py data                   # certificate kind per direction
python3 $C/gen_lean.py data proofs           # Lean files, plain certificates
python3 $C/delaygame.py data 2               # least delay per direction
python3 $C/gen_delay.py data dproofs         # Lean files, delay certificates
bash $C/compile_proofs.sh proofs             # compile against the library
bash $C/compile_proofs.sh dproofs
```

The game solvers in these scripts are slow on large automata.
`analyze.py` skips pairs with more than 7 propositions in total, and
`delaygame.py` skips pairs with more than 25 states or more than 5
propositions.
