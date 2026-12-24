# A verified `ltl2tgba` in Lean 4

A drop-in replacement for the subset of Spot's `ltl2tgba` (Spot 2.16.3)
that EBMC uses: it reads LTL and PSL formulas (SEREs included) in Spot's
syntax and prints generalized Büchi automata in the HOA format (with `-G`,
automata with any Emerson-Lei acceptance condition, with `-P` and `-p`
parity automata).  Unlike the other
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
  the automaton semantics of `Spec/Omega.lean`, except with `-M`;
* with `-b`/`-B` it has exactly one acceptance set; with `-S`/`-B` the
  acceptance is on states; with `-C` it is complete;
* its acceptance condition is `Inf(0) & … & Inf(k-1)` (generalized
  Büchi), unless `-G`, `-P`, `-p` or `-M` is given (and no later
  `-b`/`-B`/`--tgba`); with `-M` (and `-C`) it is `Inf(0)`;
* with `-P` or `-p` it is `AccCond.parity max odd k` (`Spec/Omega.lean`,
  HOA's `parity min|max odd|even k` as Spot writes it) for the kind and
  style the argument asks for (either when it does not say); with `-p`
  the automaton is colored (`Aut.Colored`: every edge, or every state,
  in exactly one set); with `-P -D` or `-p -D` it is deterministic
  (`Aut.Deterministic`), as Spot guarantees;
* with `-M` (a monitor), `A` accepts exactly the safety closure of the
  models (`SafetyClosure` in `Spec/Safety.lean`: the words every finite
  prefix of which some model starts with), its acceptance is `t` with no
  acceptance sets unless `-C` is given (the rejecting sink of a completed
  monitor needs one set, `Inf(0)`, as in Spot), and with `-D` it is
  deterministic (`Aut.Deterministic`).

Otherwise `-D` adds no promise to the contract: Spot's `-D` is a
preference for generalized Büchi and Büchi output, deterministic output
is only guaranteed with `--generic`, `--parity` or `--monitor`.

Like Spot's, the HOA header lists the property `deterministic` whenever
the printed automaton is deterministic, with or without `-D`
(`Aut.isDetB_spec` in `Proof/Det.lean`: the test is sound for
`Aut.Deterministic` of `Spec/Omega.lean`), in Spot's order and with
Spot's breaking of the `properties:` line (`Front/Print.lean`).  We
print fewer properties than Spot: `complete` only with `-C`, `state-acc`
only with `-S`/`-B`, `colored` only with `-p`, and never `stutter-invariant`,
`terminal`, `weak`, `very-weak`, `inherently-weak`, `unambiguous`,
`semi-deterministic`, nor the negated properties of HOA v1.1
(`!complete`, `!deterministic`, `exist-branch`, ...).

The executable calls `translateWith t o φ`, where the tuning `t`
(`Tuning` in `Impl/Pipeline.lean`) holds our own options that are not
part of the contract (`--redirect-sinks`); `translateWith_correct` proves
the same contract for every tuning, and `translate` is `translateWith`
with the default tuning.

`Axioms.lean` shows that the theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`.

### When the translator does not fail

`translate_correct` says nothing about runs that return an error.
`translate_total` (`Proof/Total.lean`) gives conditions under which there
is none: for the automata with acceptance on transitions and a
generalized Büchi or (`-b`) Büchi condition, with any of `-C`, `-D`,
`--negate`, `translateWith t o φ` returns an automaton whenever
`totalFits o φ` holds, and with `translate_total_correct` that automaton
fulfils the contract.

```lean
theorem translate_total (t : Tuning) (o : Options) (φ : LTL) (hm : o.monitor = false)
    (hp : o.parityOut = false) (hg : (o.generic && !o.buchi) = false)
    (hs : o.stateBased = false) (h : totalFits o φ = true) : ∃ A, translateWith t o φ = .ok A
```

`totalFits` is computed from the formula the tableau translates (`ψ`, in
negation normal form, simplified) and follows the split into
conjunctions; it checks bounds proved for every construction that can
fail:

* SERE derivatives: the derivatives reachable from a SERE `r` are among
  the `dcSize r` members of the list `dc r` (`dc_closed`,
  `Proof/SereFinite.lean`; Antimirov's linear bound for the operators of
  regular expressions, products for `&`, the bounds of a repetition,
  lists of derivatives for `first_match`), so the liveness search, which
  explores one SERE per step, answers when `dcSize r < 200000`
  (`isLive_isSome_of_dc`) and the error "the liveness test gave up" does
  not occur;
* the tableau: its states are lists of obligations from the closure of
  `ψ`; without SEREs the canonical order of states is a strict total
  order (`Proof/TableauSorted.lean`), so a state is a set and there are
  at most `2 ^ n` of them, `n` the number of obligations a state can
  hold (`stateCands`); with SEREs the order falls back to hash values,
  and the bound counts lists without duplicates (`arrCount n`, about
  `e · n!`);
* exploration does not give up when the reachable states lie in a list
  shorter than its limit (`explore_ok`, `Proof/ExploreTotal.lean`); the
  reductions add neither states nor acceptance sets (`reduce_ok`); a
  product of a split of automata of `n` and `m` states has at most
  `n * (m + 1)` states; degeneralization multiplies the states by the
  acceptance sets (`toBuchi_ok`);
* the other stages fall back to their input when they fail.

For example `G F a` has a tableau bound of 16 states and `G(a -> F b)`
of 64; `Proof/TotalSanity.lean` checks such values in the kernel and
derives `∃ A, translate {} (G F a) = .ok A ∧ Fulfils {} (G F a) A`.  On
the corpora of `tools/corpus.sh`, `totalFits` holds for 961 of the 1000
formulas of `rand-ltl.ltl` (952 with `-b`) and 856 of the 932 of
`rand-psl.ltl` (851 with `-b`; 76 of the 145 formulas that still have
SEREs after simplification).  A tableau stays within `stateLimit` for
up to 20 possible obligations without SEREs (`2 ^ 20 < stateLimit`), and
up to 9 with SEREs.

Not covered: `-S` and `-B` (the state-based automaton has a state per
state and mark set of an entering edge, which the bounds do not follow),
`-G` without `-b`, `-P`/`-p` and `-M` (their determinizations and checks
can fail).

## Assumptions and what is not verified

The trusted part, which the theorem does not cover:

1. **The specification.** `Spec/LTL.lean` and `Spec/Sere.lean` (LTL, SERE
   and SERE-binding semantics, following Spot's `doc/tl/tl.pdf`),
   `Spec/Omega.lean` (the HOA automaton model and
   Emerson-Lei acceptance conditions, of which generalized Büchi is the
   special case `AccCond.genBuchi`), `Spec/Safety.lean` (the safety
   closure of a language) and `SpotContract/Options.lean` (what each
   option promises).  Read these first; they are short.
2. **The front end** (`Front/`): the scanner and parser (a port of
   `spot/parsetl/scantl.ll` and `parsetl.yy`), the formula printer for the
   HOA `name:` line, the HOA printer (with a port of Spot's naming of
   acceptance conditions, `Front/SpotAcc.lean`), the FORMAT expansion and
   the command line.  They are tested against Spot (`tools/parsefuzz.py`,
   `tools/crosscheck.sh`, `tools/fmtcheck.py`), not proved.
   In particular, the claim that the parser reads a string as Spot does is
   a tested claim; this includes the expansion of SERE sugar (`[+]`,
   `[->]`, `[=]`, `##`, `[:*]`, `[:*i..j]`, `[:*i..]`, `{r}!`, `[]=>`,
   `<>=>`).
3. **Termination.** Every construction gives up after `stateLimit` states,
   and the search that decides whether a SERE can still be completed gives
   up after 200000 derivatives, with an error; `translate_correct` says
   nothing about runs that fail.  `translate_total` (above) proves that
   no error occurs for formulas within `totalFits`, with acceptance on
   transitions and a generalized Büchi or Büchi condition; for larger
   formulas and for `-S`, `-B`, `-G`, `-P`, `-p`, `-M` errors are not
   excluded.
4. **Lean's compiler and runtime**, which turn the definitions into the
   executable.

## Supported options

| Option | Effect |
|---|---|
| `-f F`, `-F FILE`, positional formulas, standard input | input, as in Spot |
| `--negate` | translate the negation |
| `--tgba` (default), `-b`, `-B`/`--sba`, `-S` | acceptance type |
| `-C`/`--complete` | complete automaton |
| `-G`/`--generic` | any acceptance condition (below); the last of `-G`, `-b`, `-B`, `--tgba`, `-P`, `-p`, `-M` wins, as in Spot |
| `-P`/`--parity[=ARG]`, `-p`/`--colored-parity[=ARG]` | parity acceptance, colored with `-p` (below); ARG is `any`, `min`, `max`, `odd`, `even`, `min odd`, `odd min`, ... as in Spot (a unique prefix will do); without ARG the kind of an earlier `-P`/`-p` is kept; `-P` after `-p` keeps colored, `-b`, `-B`, `-G`, `--tgba`, `-M` drop it; with `-D` deterministic |
| `-M`/`--monitor` | a monitor (below): acceptance `t`, the safety closure of the formula; with `-D` the minimal deterministic monitor |
| `-H`/`--hoaf[=1\|1.1\|s\|l]` | HOA output (the default) |
| `-q` | no output |
| `--name=FORMAT` | the automaton's `name:` line (default `%f`), below |
| `-o`/`--output=FORMAT` | write each automaton to the file FORMAT expands to, below |
| `-D`/`--deterministic` | prefer a deterministic automaton (below); like Spot, no guarantee for the Büchi acceptance types, guaranteed with `-P`/`-p`; `-a` and `--small` undo it; rejected with `-G` (below) |
| `-8`, `--low`, `--medium`, `--high` | accepted, no effect |
| `--redirect-sinks` | our extension (not in Spot): also remove accepting sinks by redirection, below; off by default |

`--name` and `-o` expand FORMAT as Spot does (`Front/Format.lean`):
`%f` the formula, `%F` and `%L` the input file and line (empty and 0 for
`-f`), `%l` the serial number, `%m` the name (in `-o`), `%<`, `%>` (empty),
`%%`; statistics of our automaton `%s`, `%e`, `%t` (`[r]`, `[a]`, `[u]`),
`%a`, `%c` (with Spot's SCC filters; `%S` is the same), `%d`, `%n`, `%p`,
`%g` (the condition, or with `[…]` its name, as Spot prints and names
the condition it reads from our `Acceptance:` line; `%c` decides accepting
and rejecting cycles for any condition), `%u` (always 0), `%x` (`[…]` lists
the propositions), `%h` (one-line HOA; `[1|1.1|s|l|K]` only; the same
properties as the printed automaton, and `%d` is 1 exactly when it lists
`deterministic`); `"…"` CSV
quoting; other escapes are copied, as in Spot.  `%r`, `%R` (time) and
`%w` (an accepting word) are rejected: our values would differ from
Spot's.  For `-o`, `-` is standard output, the first automaton sent to a
file truncates it unless FORMAT starts with `>>`, several automata may go
to one file, and errors (an unwritable file, a bad escape) stop with
Spot's message and exit status 2.  `%f` prints the formula as our `name:`
line does, so it can differ from Spot's.  `tools/fmtcheck.py` compares
both options with Spot.

Every other option of Spot's `ltl2tgba` is recognised and rejected with
`option '…' is not supported by this implementation` and exit status 2.
Quantifiers (`∃`, `∀`) are rejected with an `unsupported:` error.  The
rest of Spot's LTL and PSL syntax is supported, including Spot's
fusion-star extension (`r[:*]`, `r[:+]`, `r[:*i..j]`, `r[:*i..]`), whose
unbounded form `r[:+]` is a SERE operator of its own (`Spec/Sere.lean`).  Like Spot, long options may be abbreviated to a
unique prefix.

The automata are correct and about as small as Spot's on average.
On 1000 random LTL formulas the geometric mean of the state counts is
1.00 times Spot's for TGBA and for `-B -C`, and ours is no larger than
Spot's on 983 and 986 of them. On 932 random PSL formulas the ratios are
also 1.00 (no larger on 922 and 923). On Spot's benchmark families
(`genltl`, every family at parameters 1 to 8, 624 formulas) they are 1.01
and 1.00; 6 and 8 formulas that Spot translates time out after 30 s, and
28 and 34 that we translate time out for Spot (`doc/optimisation.md`,
"Combined result (round 2)"). The formula rewriting is limited to the
rules listed below. The automaton's `name:` line prints the formula
as parsed, without Spot's normalisation.

## Translation

Formula → negation normal form (`Impl/Nnf.lean`) → `X` moved outwards
(`Impl/XPush.lean`: `X a U X b = X (a U b)` and the like for `&`, `|`,
`R`, `F`, `G`, and `X q = q`, `a U e = e`, `a R u = u`, `q U X f = X (q U f)`
for eventual `e`, universal `u` and suspendable `q`, plus `F (a U b) = F b`,
`G (a R b) = G b`, `e M b = e & b`, `u W b = u | b`) → simplification
(`Impl/Simplify.lean`: the grouping, `F`/`G` and syntactic-implication
rules of Spot's simplifier, e.g. `F a | F b = F (a | b)`,
`G a & G b = G (a & b)`, `G F (a | X b) = G F (a | b)`, `a U b = b` when
`a ⇒ b`, and dropping a conjunct implied by another; `impl` decides the
implications syntactically with a call budget) → `X` moved outwards
again → split of a conjunction with suspendable `G` conjuncts into
obligations, the rest and the suspendable conjuncts, each translated by
the rest of this list and multiplied (`Impl/Split.lean`, Spot's
`ltl-split`; the automaton of a suspendable conjunct runs only inside the
accepting components of the other one, restarting on each entry, as in
Spot's `product_susp`; the components are checked) → tableau
(`Impl/Tableau.lean`, Couvreur's construction with one acceptance set per
until; a state is a set of obligations; SEREs are unrolled with partial
derivatives, `Impl/Sere.lean` (for `r[:+]`, the derivatives of `r`, each
also fused with `r[:+]`); `{r}<>-> f` and `{r}` continue with one
choice per derivative label, whose residuals are joined by `|`; and
`{r}<>-> f` and `!{r}` use a
breakpoint construction with one more acceptance set; the successors of a
state are computed by `Impl/Succs.lean` without multiplying out the choice
lists, by subsumption of choices that need more obligations and by
dropping choices that contradict the obligations already multiplied; when
a label grows beyond 200 tree nodes the state is recomputed with
hash-consed labels, `Impl/Arena.lean` and `Impl/SuccsFast.lean`, proved
to give the same successors) →
breadth-first exploration
(`Impl/Explore.lean`), and for `G F a` (also `G (F a & F b)`) also the
automaton of `F a` with the edges into its accepting sink sent back to
the start, kept when it is smaller and every accepting run is checked to
reach the sink (`Impl/Split.lean`, Spot's `gf-guarantee`) → merging of
parallel edges → reductions → optional
degeneralization to one set (`Impl/Post.lean`; the levels wait for the
sets in the order `0, …, k-1` or its reversal, whichever gives fewer
states) → reductions again (unless
degeneralization left the automaton unchanged) →
optional state-based acceptance (`Impl/Post.lean`) → reductions again
(only validated merging above 100 states) → optional completion
(`Impl/Post.lean`; an automaton whose start state has no edge becomes one
rejecting state) → validated WDBA minimisation (`Impl/Wdba.lean`, below)
→ greedy state merging checked against the negation (`Impl/Merge.lean`,
below; with `-B` or `-S` also before degeneralization) → only with
`--redirect-sinks`, removal of an accepting sink by redirecting its edges,
checked by a Ramsey-based inclusion certificate (`Impl/Redirect.lean`,
below; not with state-based acceptance) → HOA labels
(`Impl/Bdd.lean` labels printed as disjunctions of cubes).

The reductions are, in order: removal of states that no accepting run
visits (`Impl/Prune.lean`), merging of bisimilar states
(`Impl/Bisim.lean`), merging of states that simulate each other (direct simulation,
`Impl/Sim.lean`, up to 400 states, or 1024 with at most eight edges per
state),
and acceptance cleanup by strongly connected component
(`Impl/Acc.lean`), followed by bisimulation merging again, then pruning
of edges dominated by an edge with at least the same marks into a state
that simulates its destination (`Impl/SimPrune.lean`, same limits),
followed by removal of useless states and simulation merging, and
finally merging of states by delayed simulation and, where a certificate
confirms it, by fair simulation (`Impl/ValRed.lean`, up to 150 states;
after state-based acceptance too; only when some pair of distinct states
simulates each other with all marks removed), followed by up to eight
rounds of iterated simulation (`Impl/RevPrune.lean`), each of which merges
states that reverse-simulate each other (`Impl/RevSim.lean`) and then
states that simulate each other, prunes edges dominated by an edge into
the same state from a state that reverse-simulates the source, merges a
state on no cycle into a state on a cycle when the paths into both read
the same words whatever their marks (`Impl/RevWeak.lean`), and, when any
of this changed the automaton, merges and prunes by direct simulation
again (the reverse passes up to 400 states, up to 1024 states when an
estimate of the work is small, and up to 4096 states with at most two
edges per state; after state-based acceptance, merging by reverse
simulation alternates with direct simulation as before).  Each one
computes its partition,
relation or component structure without proof and then runs a checker; if
the check fails the reduction returns its input, so the proofs depend only
on the checked properties.  `Impl/ValRed.lean` is checked by translation
validation: it computes simulation certificates between its input and its
output, and `checkEquiv` (`Impl/Cert.lean`, proved in `Proof/Cert.lean`)
must accept them.  `Impl/RevSim.lean` is checked the same way, by
reverse-simulation certificates in both directions that `checkBwd` must
accept (`checkBwd_sound` in `Proof/RevSim.lean`, which uses König's lemma
for the tree of dominating finite paths; `checkBwdF` checks the same
conditions by array access), and so is the reverse pruning of
`Impl/RevPrune.lean`.  `Impl/RevWeak.lean` needs a weaker certificate in
one direction: `checkBwdW` (`checkBwdW_sound` in `Proof/RevWeak.lean`)
also lists, for each state, states reached by paths that read the same
letters whatever their marks, and ranks that no edge increases; marks may
be ignored only on edges that decrease the rank, which an accepting run
takes finitely often.

Last, unless the result is deterministic, the minimal weak deterministic
Büchi automaton (WDBA) of the generalized Büchi automaton (the reduced
tableau automaton, or the product of the parts of a split formula) is
computed without proof (`Impl/Wdba.lean`: powerset, accepting components
from a product with the automaton, Löding's levels, DFA minimisation).
Completed when `-C` asks for it, it replaces the result when it has
fewer states, or as many and fewer edges, and passes two checks: the
product of the automaton with the complement of the completed candidate
is empty, and so is the product of the candidate with the tableau
automaton of the negated formula.  The complement of a complete
automaton with one acceptance set is the same automaton with its marks
flipped (`flipAcc_accepts` in `Proof/Wdba.lean`; this needs neither
determinism nor weakness), and the emptiness of a product of two
generalized Büchi automata is checked from a certificate of component
numbers and missing acceptance sets (`Impl/Empty.lean`, `isEmpty_sound`
in `Proof/Empty.lean`).  The candidate is only correct for obligation
properties; for other formulas the checks fail and the result is kept.
The effort is bounded (`wdbaEffort` in `Impl/Pipeline.lean`): sizes of the
automaton, the powerset and the negation's tableau, and the work of the
powerset's label splitting.

Then pairs of states are merged greedily, most similar first (shared
destinations, letters and marks): the merged state has the edges and
marks of both, and edges into either go to it.  Such a quotient accepts
every word the automaton accepts (`quotSAut_accepts` in
`Proof/Merge.lean`, for any partition), so it is equivalent when its
product with the tableau automaton of the negated formula is empty.  The
search is unverified (Couvreur's on-the-fly emptiness check, which stops
at the first accepting cycle); the quotient of the final partition
replaces the automaton only when the certified `Empty.isEmpty` shows that
product empty (`mergeWith_spec` in `Proof/Pipeline.lean`).  A rejected
merge stays rejected after later merges (a coarser quotient accepts more
words), so one pass over the pairs suffices.  The effort is bounded
(`Impl/Pipeline.lean`): automata of 3 to 200 states (4 with state-based
acceptance), at most 1000 attempts and 500,000 units of work per
automaton, at most 100 rejected merges in a row, and the negation is only translated when the formula's tableau
has at most 100 states, with at most `2n + 20` states.  With `-B` or `-S`
the generalized Büchi automaton is merged before degeneralization and the
final automaton again, with one translation of the negation.

Last, only with `--redirect-sinks` (our extension, off by default) and
without state-based acceptance, a state other than the start whose
`tt` self-loop carries every acceptance set (it accepts every word) is
removed, and every edge into it is sent, with its label and marks, to all
other states instead; a budgeted search then drops redirected targets
while the inclusion below still holds (`Impl/Redirect.lean`, with a fast
unverified version of the test in `Impl/RamseyFast.lean`).  The candidate,
reduced again, replaces the automaton when it is smaller (or as large with
fewer edges), its product with the tableau automaton of the negation is
empty, and a certificate shows that it accepts every word of the
automaton (`redirectWith_spec` in `Proof/Pipeline.lean`).  Simulation
cannot show this inclusion: on `!c <-> Xc` the edges into the sink go to
two states whose union accepts every word, and no single state does.  The
certificate is Ramsey-based (Fogarty and Vardi; `Impl/RamseyCert.lean`):
letter classes, the numbered graphs of finite words in the candidate
(triples `(q, q', F)`: a path from `q` to `q'` visiting exactly the sets
`F`), their successors per class, and the set of arcs (a path of the
automaton between two states with the sets it visits and the number of
the graph of its word), closed under appending an edge; for every arc
from the start state to `p` and every arc from `p` to `p` with all sets
and an idempotent graph, the candidate has a path from its start to a
state with a loop visiting all its sets.  The check is complete for
inclusion between nondeterministic generalized Büchi automata; its
soundness (`Ramsey.check_sound` in `Proof/RamseyCert.lean`) uses Ramsey's
theorem for pairs (`ramsey` in `Proof/Ramsey.lean`).  The checker takes
the graph normalisation and the arc membership test as parameters, so that
compiled code sorts and hashes while `checkKernel` uses lists, and the
kernel checks an example by `decide +kernel` (`RamseyExample.incl`).  The
stage is tried on automata of at most 40 states when the negation was
translated, with at most 64 letter classes and 5,000 arcs or graphs per
certificate, and 5,000 arcs in all for the search.  The stage is off by
default because of its cost: on 1000 random LTL formulas (TGBA) it gives
3.7% fewer states (3877 instead of 4026; 3.1% on random PSL) for about
five times the translation time of the whole corpus in one process (6 s
instead of 1.1 s), and nothing with `-B -C` (`doc/optimisation.md`).

With `-D` (`--deterministic`), when the result is not deterministic, the
formula's automaton has at most 200 states and the negation is translated
(tableau of at most 100 states),
deterministic candidates replace it, even when larger, as Spot's `-D`
does with WDBA minimisation (`Impl/Det.lean`, `detStage` in
`Impl/Pipeline.lean`): the automata met on the way, the minimal WDBA,
powersets of the automaton with marks chosen in three ways (one of them
Spot's cycle-based `tba_determinize`, which Spot only runs with
`-x tba-det`), each put through the Büchi and state-based stages.  None
of this is proved.  The smallest candidate that is deterministic, has
an empty product with the tableau automaton of the negation, and whose
complement contains no word of the formula's automaton is taken.  The
complement is `complD C` (`Impl/DetCompl.lean`): `k + 2` copies of the
candidate, one following it without marks, one per acceptance set `i`
following only the edges that miss `i` and accepting, and an accepting
sink for the letters no edge reads; it accepts every word the candidate
rejects (`DetCompl.complD_rejected` in `Proof/DetCompl.lean`), so the
existing emptiness check proves the inclusion (`DetCompl.incl_of_empty`,
`Det.valid_sound` in `Proof/Det.lean`).  Merging and sink redirection
are undone with `-D` when they would make a deterministic automaton
nondeterministic.  On 1000 random LTL formulas 74.6% of the TGBA are
deterministic with `-D` (Spot's `-D`: 69.6%, ours without `-D`: 58.5%),
for 5% more states than without it (`doc/optimisation.md`, "`-D`").

## Generic acceptance (`-G`)

With `-G` the acceptance condition may be any Emerson-Lei condition
(`AccCond` in `Spec/Omega.lean`), and the automaton is built from three
proved constructions (`genAut` in `Impl/Pipeline.lean`, proofs in
`Proof/Generic.lean` and `Proof/Pipeline.lean`):

* **Dual of the negation.** When the generalized Büchi automaton of the
  formula has at most 16 states, the formula's negation is translated by
  the same pipeline with `-C`.  If that automaton is deterministic (its
  states have pairwise disjoint edge labels, `Wdba.isDet`), it has exactly
  one run on every word, so with acceptance `Fin(0) | … | Fin(k-1)` it
  accepts the formula (`dual_accepts`); it is used when it has fewer
  states (or as many and fewer edges).  `F G a` gets one state instead of
  two.
* **Products of Boolean combinations.** A conjunction, disjunction,
  `xor`, `<->` or `->` with a suspendable operand (`G F a`, `F G a`, …),
  is translated operand by operand, and the automata are multiplied with
  the same Boolean combination of their conditions, sets of the right
  automaton shifted (Spot's `product`, `product_or`, `product_xor`,
  `product_xnor`; `Impl/Generic.lean`).  A pair of runs is a run of the
  product (`Generic.prod_runs`), so this is correct for `&` always, for
  `|` when both automata are complete, and for the others when the
  operands that are negated are also deterministic (`Generic.product_lang`;
  completeness is checked on the product, determinism with `isDetB`).  A
  negation is pushed into a Boolean combination, or taken by negating the
  condition of a complete deterministic automaton (`neg_accepts`).  As in
  Spot, a split formula is not also translated as a whole below the top;
  at the top the product is compared with the automaton of the whole
  formula unless it has one state.  `(GFa1 & GFa2 & GFa3) <-> GFz` gets
  one state with acceptance `Inf(0)&Inf(1)&Inf(2)&Inf(3)|(Fin(0)|Fin(1)|Fin(2))&Fin(3)`,
  where the generalized Büchi automaton has 4.
* Otherwise the generalized Büchi automaton above.

The HOA printer writes the condition and the `acc-name:` that Spot's
printer gives the condition Spot reads from that line (generalized
(co-)Büchi, Rabin, Streett, generalized Rabin, parity;
`Front/SpotAcc.lean` ports Spot's representation of conditions, which
merges `Inf` and `Fin` terms, and its tests).  With `-G` the printer lists
`deterministic` as without it.  `-S` and `-C` apply to every part.  As in
Spot, the last of `-G`, `-b`, `-B`, `--tgba`, `-P`, `-p`, `-M` wins.  `-G -D`
(deterministic automata with any acceptance, which Spot obtains by
determinization to parity automata) is rejected with an error; `-P -D`
gives deterministic parity automata (below).  On 1000 random LTL formulas
`-G` gives 3962 states instead of 4026 (Spot's `-G`: 4209), on 932
random PSL formulas 2832 instead of 2868 (Spot: 2933), for 5% to 10% more
translation time; on `genltl` the families `gf-equiv`, `gf-implies`,
`gh-r`, `ms-phi-r`, `ms-phi-s`, `sejk-j`, `sejk-k`, `and-fg`, `or-fg` and
`fxg-or` get Spot's `-G` sizes (mostly one state), four more formulas
are translated within 30 s and none is larger (`doc/optimisation.md`,
"Generic acceptance").

## Parity acceptance (`-P`, `-p`)

With `-P` the automaton has a parity condition (`parityWith` in
`Impl/Pipeline.lean`, `Impl/Parity.lean`; proofs in
`Proof/ParityCond.lean`, `Proof/Parity.lean` and `parityWith_correct` in
`Proof/Pipeline.lean`):

* **The automaton.** The `-G` stage runs with Büchi parts (`partOpts`),
  so that the product of two parts (a Büchi or co-Büchi condition each)
  has a condition such as `Fin(0) | Inf(1)`; when the condition of the
  result is equivalent to a parity condition over its sets (decided by
  truth table, `Parity.sameOn_sound`), it is used, and otherwise the
  automaton of the whole formula: the Büchi automaton (`Inf(0)`, which is
  `parity min even 1`) or the dual of the deterministic automaton of the
  negation (`Fin(0)`, `parity min odd 1`).  A Büchi set that marks every
  edge, or a co-Büchi set that marks none, is dropped (`t`).
  `GFa -> GFb` gets one state, as with Spot.
* **Kind, style, colours.** Renamings of colours give the kind and style
  asked for, as Spot's `change_parity` (`Parity.reverse`: colour `i`
  becomes `k-1-i`, `min` and `max` swap, and the style changes when `k`
  is even; `Parity.shift`: colour `i` becomes `i+1`, which changes the
  style, and with `max` an edge without colour gets colour `0`), and
  with `-p` a colored automaton (`Parity.colorize`: with `min` an edge
  keeps its least colour and an edge without colour gets colour `k`).
  Each renaming is proved to keep the language (`Parity.recolor_lang`
  and the sequence lemmas `rev_min_max`, `shift_min`, `shift_max`,
  `color_min`, from the meaning of parity conditions,
  `AccCond.holds_parity_min`, `AccCond.holds_parity_max`).
* **Deterministic automata (`-D`).** The smallest deterministic one is
  taken among the automaton above, the automaton of the whole formula,
  the dual of the negation's, and, when there is none or it has more than
  twice the states of the whole formula's automaton, the
  determinizations of the Büchi automata of the formula and of its
  negation, the latter complemented by the other style
  (`Impl/Safra.lean`: a port of the core of Spot's `tgba_determinize`,
  Safra trees in Piterman's form with Spot's use of strongly connected
  components, then Moore minimization, and with `-S` state-based
  acceptance).  The determinization is not proved.  Its result is used
  only when `Parity.valid` accepts it (`Parity.valid_sound`): it is
  deterministic and complete, its condition is a `parity min` condition,
  the product of `chain P` with the Büchi automaton of the negation is
  empty, and so is the product of the Büchi automaton of the formula with
  `chain` of the complement (`P` with the other style, which accepts
  exactly the words `P` rejects because `P` has one run per word).
  `chain P` is a Büchi automaton that accepts every word `P` accepts
  (`Parity.chain_complete`): copy 0 follows `P` without marks and may
  jump into the copy of an accepting colour `c`, which follows only the
  edges whose colours are at least `c` and marks those with colour `c`.
  For a deterministic `P` the check is complete.  When no candidate is
  valid, `ltl2tgba` stops with an error (`-D with parity acceptance: ...`,
  exit status 2).
* The final automaton is checked for the shape the options ask for (the
  parity condition of the requested kind written as `AccCond.parity`,
  well-formedness, completeness with `-C`, state-based acceptance with
  `-S`, colours with `-p`, determinism with `-D`); this check cannot
  fail on the constructions above, and makes the shape part of the
  theorem trivial.

The HOA header lists `colored` with `-p`.  Spot's `reduce_parity`
(fewest colours) and its simulation-based reductions of deterministic
parity automata are not ported, so our conditions can have more colours
than Spot's.  On 1000 random LTL formulas `-P` gives 3997 states
(Spot's `-P`: 4280) and `-P -D` 4835 (Spot: 5075), every automaton
deterministic and none failing; on 932 random PSL formulas 2837 and 3064
(Spot: 2957 and 3093).  On `genltl` (624 formulas, 30 s each) `-P -D`
fails on 57 formulas that Spot translates (timeouts, and
determinizations beyond 20000 states, for example for `gf-equiv`, whose
products have conditions that are not parity conditions and which Spot
converts by its ACD) and on none that Spot fails (`doc/optimisation.md`,
"Parity acceptance").

## Monitors (`-M`)

A monitor rejects a word by having no run on it, and accepts the safety
closure of the formula's models: the words all of whose finite prefixes
can be extended to a model.  As in Spot (`postprocessor::run` with type
`Monitor`), it is the automaton of the formula restricted to its useful
states, with every state accepting; with `-D` Spot's `minimize_monitor`
(powerset and DFA minimisation); without, the result of simulation, or
the minimal deterministic monitor when it has at most as many states.
We follow Spot with the fixes of its issue #681 (in Spot's `next`
branch): the conjuncts of a formula are not turned into monitors
separately, since the closure of `φ ∧ ψ` can be smaller than the
intersection of the closures (`Fc & (b U G!c)`; we multiply the
generalized Büchi automata of split conjuncts first), and `-M -D` gives
the monitor, not the deterministic Büchi automaton, of an obligation
(`Fb`).

The construction (`monitorG` in `Impl/Pipeline.lean`, `Impl/Monitor.lean`,
proofs in `Proof/Monitor.lean` and `monitorWith_correct` in
`Proof/Pipeline.lean`):

1. The generalized Büchi automaton `G` of the formula, by the pipeline
   above without `-b`, `-S`, `-C`, `-D`.
2. `Prune.useful G`, which contains every state of every accepting run,
   and a check (`liveCheck`) that each of its states starts an accepting
   run: an edge into the set and, for each acceptance set, an edge into
   the set that carries it or leads to a state of smaller rank (ranks
   computed without proof).  These runs must read letters of the
   formula's propositions: the label of each edge must hold for a
   valuation built from its first cube (`realizable`).  If the check
   fails, the translation stops with an error (it never did on the
   corpora).
3. `G` restricted to these states, without marks, acceptance `t` and
   state-based.  `restrict_closure` proves that it accepts the index word
   of `w` exactly when every prefix of `w` starts a word that `G`
   accepts: a run of the monitor continues from position `n` with the
   accepting run of the check (`live_run`), and conversely the accepting
   runs of `G` on extensions of longer and longer prefixes give paths of
   the monitor of every length, which König's lemma (`run_of_paths`,
   proved for automata with finitely many edges per state) joins into a
   run.
4. The reductions above (they keep the language of an automaton without
   acceptance sets).
5. With `-D`, and without it when the result is no smaller (and the
   powerset has at most `8n + 16` states): the powerset automaton
   (`powSAut`; its states are sets of states, the letters of the edges
   leaving a set are split into classes on which every label is
   constant) with bisimilar states merged, which on a deterministic
   automaton is Moore's minimisation.  `pow_accepts` proves that the
   powerset has a run on exactly the words the monitor has one on
   (König's lemma again).  Determinism is not proved: with `-D` the
   printed automaton must pass `Aut.isDetB` (sound by `Aut.isDetB_spec`),
   or the translation stops with an error (it never did).
6. With `-C`, completion as for the other acceptance types: when a state
   lacks a letter, a rejecting sink and Büchi acceptance with every other
   state marked, as Spot does.

Like Spot we print `state-acc` for monitors, but not Spot's `terminal`,
`weak`, `very-weak` or `stutter-invariant`, and `complete` only with
`-C`.  On 1000 random LTL formulas `-M` gives 2360 states and `-M -D`
2575, the same number as fixed Spot on every formula for `-M -D` and
1.000 times as many on average for `-M` (`doc/optimisation.md`,
"Monitors").

`doc/proof-patterns.md` explains how these reductions were found, by
proving our automata equivalent to Spot's smaller ones in Lean and
classifying the proofs. `doc/optimisation.md` records the current
measurement-led optimisation plan and discarded candidates.
`doc/next-optimisations.md` compares the remaining implementation options
and their proof boundaries.

## Layout

| Module | Role |
|---|---|
| `Spec/` | LTL and automata semantics; no code |
| `SpotContract/Options.lean` | what `ltl2tgba` promises for each option |
| `Impl/` | the translator |
| `Proof/` | one file per construction (`TableauSound`/`TableauComplete` for the tableau, `Sere` for derivatives), and `Pipeline.lean` for the headline theorem |
| `Proof/Total.lean` | `translate_total`: no error within `totalFits` (with `Count`, `SereFinite`, `TableauFinite`, `TableauSorted`, `ExploreTotal`; examples in `TotalSanity`) |
| `Front/` | scanner, parser, printers, command line (trusted, tested) |
| `Main.lean` | the executable |
| `tools/` | differential testing against Spot (`fmtcheck.py`: `--name`, `-o`) |
| `tools/cert/` | certificates and per-formula Lean equivalence proofs against Spot's automata (`doc/proof-patterns.md`) |
| `doc/` | notes |

## Testing against Spot

Spot's command-line tools are needed (`ltl2tgba`, `ltlcross`, `randltl`,
`ltlfilt`, `autfilt`, `genltl`).  Build them from the release tarball:

```bash
curl -O https://www.lre.epita.fr/dload/spot/spot-2.16.3.tar.gz
tar xzf spot-2.16.3.tar.gz && cd spot-2.16.3
./configure --disable-python --prefix="$PWD/../spot-install" && make -j8 && make install
export SPOT_BIN="$PWD/../spot-install/bin" LD_LIBRARY_PATH="$PWD/../spot-install/lib"
```

The scripts find Spot through `SPOT_BIN`, or else as the directory of `ltlcross` on `PATH`.  Then:

```bash
tools/crosscheck.sh OUT SHARDS PER_SHARD SEED "OPTIONS"   # ltlcross on randltl formulas
tools/parsefuzz.py -n 5000 --out OUT                      # parser against ltlfilt
tools/equiv.sh [OPTIONS --] FORMULA...                    # one formula at a time
tools/sizecmp.py FILE --opts "-B -C" --csv OUT.csv        # sizes and times against Spot
tools/corpus.sh OUT                                       # the corpora of doc/optimisation.md
tools/bench.py CORPUS --out OUT NAME=BIN... --opts "-B -C" # binaries against Spot
tools/spottable.py OUT NAME...                            # the Spot table of the PR description
tools/attrib.py CORPUS BIN "OPTIONS"                      # which Spot option explains a gap
tools/spot-suite.sh SPOT_BUILD_DIR OUT                    # Spot's own test scripts
```

Extra arguments to `crosscheck.sh` replace `randltl`'s default options,
so for PSL pass the propositions too: `... "" a b c d --psl --tree-size=5..25`.

`tools/cert/` generates Lean proofs that our automaton and Spot's are
equivalent, for formulas where they differ in size; see the end of
`doc/proof-patterns.md`.
