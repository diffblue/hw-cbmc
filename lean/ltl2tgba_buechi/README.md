# From the verified `ltl2tgba` to the Büchi product encoding

EBMC's `--buechi` runs `ltl2tgba --sba --complete --hoaf=1.1 FORMULA`
(`src/temporal-logic/ltl_to_buechi.cpp`) on the negated property and
instruments the model with the HOA automaton it reads back.
[`lean/buechi`](../buechi) proves the instrumentation correct under
assumptions about that automaton; [`lean/ltl2tgba`](../ltl2tgba) proves
that the verified translator's output fulfils Spot's contract
(`Fulfils`).  This proof connects the two: from `Fulfils` and the two
assumptions below, the assumptions of lean/buechi follow, and with them
its end-to-end theorem.

```bash
cd lean/ltl2tgba_buechi && lake build     # builds what it needs of ../ltl2tgba and ../buechi
lake env lean Axioms.lean
```

The package has the two sibling proofs as lake path dependencies
(`lakefile.toml`); it needs no network access.

## Assumptions

Let `A` be the automaton that `ltl2tgba` computes for the formula `φ`
that it parses from the command-line argument, `hoat` the
`Buechi.Hoa.Automaton` that ebmc parses from the output, `val : S →
Valuation` the map from model states to valuations of the proposition
names, and `property` the path property being checked.

1. **The HOA text round-trips** (`hparse : hoat = toHoa A`).  Printing
   `A` (`Aut.hoaLines` in lean/ltl2tgba's `Front/Print.lean`) and
   parsing the text with `hoat::from_string` gives `toHoa A`
   (`Impl/ToHoa.lean`): states numbered by position, a state accepting
   iff its marks are non-empty, labels translated constructor by
   constructor, one destination per edge, the `AP:` list `A.aps`.  The
   printer and the C++ parser are not verified here.
2. **The formula means the negated property** (`hmeaning`): on every
   path of the model, `Models φ (fun n => val (path n)) ↔ ¬ property path`.
   This is what `ltl_sva_to_string` and the atom map of `ltl_to_buechi`
   must provide (atom `n` of the HOA automaton is "the name `A.aps[n]`
   holds", `atomOf` in `Spec/Atoms.lean`); that code is ebmc-side and
   not verified.  The hypothesis is only needed on model paths.

With the verified translator, `Fulfils` is proved
(`translateWith_correct`), so `ebmc_buechi_correct_of_translate` has
only these two assumptions, plus the translator returning an automaton
rather than an error.

That `ltl2tgba` sees the options `ebmcOptions` (Büchi acceptance on
states, a complete automaton, no negation) for ebmc's argument list
`ebmcArgs` is partly proved and partly tested: the effect of the
actions of `--sba`, `--complete` and `--hoaf=1.1` on the options is
proved (`apply_sba_complete_opts`, `apply_hoa_opts`), while the lookup of
the option strings by `Cli.parse` is checked by `#guard` evaluation at
build time on formulas of the form `ltl_sva_to_string` prints
(`Proof/Command.lean`).  The kernel cannot evaluate Lean core's string
functions (`String.splitOn`, `String.all`), so `decide` cannot prove it.

Of the assumptions in lean/buechi's README, 1 (Spot recognises the
negation), 3 (completeness and a `Start:` state) and 5 (distinct state
numbers) are discharged here, given the two above; the others remain.

## What is proved

| Theorem | Statement |
|---|---|
| `buechi_assumptions` | from `Fulfils ebmcOptions φ A`, (1) and (2): `Spot.RecognizesNegation system (Hoa.toAutomaton hoat (atomOf A.aps val)) property`, `Hoa.Complete hoat (atomOf A.aps val)`, `hoat.start ≠ []` and `Hoa.WellFormed hoat` |
| `ebmc_buechi_correct` | under the same hypotheses, lean/buechi's `Hoa.instrumentation_correct_hoa` (the property is valid iff the condition `instrument_buechi` emits holds on every product path) and `Hoa.valid_lift_hoa_product_iff` (every property is valid in the product iff it is valid in the model) |
| `ebmc_buechi_correct_of_translate` | the same with `translateWith t ebmcOptions φ = .ok A` in place of `Fulfils` |
| `accepts_toHoa_iff` | for a well-formed automaton with one acceptance set, state-based marks and acceptance `Inf(0)`, `Hoa.toAutomaton (toHoa A)` accepts a model path iff `A` accepts its word of valuations |
| `complete_toHoa`, `wellFormed_toHoa`, `start_toHoa_ne_nil` | `Aut.Complete` gives `Hoa.Complete`; state numbers are distinct; there is a `Start:` state |
| `fulfils_ebmcOptions` | what `Fulfils` says for ebmc's options |
| `Sanity.property_false_refuted`, `Sanity.property_true_proved` | anti-vacuity: the hypotheses hold together for the one-state automata of `true` and `false`, and the conclusion then refutes the property `false` and proves `true` |

The main statement, in `Proof/Bridge.lean`:

```lean
theorem ebmc_buechi_correct (system : TransitionSystem S)
    (property : Path S → Prop) (val : S → Valuation) (φ : LTL) (A : Aut)
    (hoat : Buechi.Hoa.Automaton)
    (hA : Fulfils ebmcOptions φ A)
    (hparse : hoat = toHoa A)
    (hmeaning : ∀ path, IsPath system path →
      (Models φ (fun n => val (path n)) ↔ ¬ property path)) :
    (Valid system property ↔
      ∀ path, IsPath (product system
          (Buechi.Hoa.toAutomaton (Buechi.Hoa.cleanup hoat) (atomOf A.aps val))) path →
        Buechi.Hoa.EncodedPath (Buechi.Hoa.cleanup hoat) (atomOf A.aps val) path) ∧
    ∀ next : Path S → Prop,
      Valid (product system
          (Buechi.Hoa.toAutomaton (Buechi.Hoa.cleanup hoat) (atomOf A.aps val)))
          (fun path => next (systemPath path)) ↔
        Valid system next
```

The two semantics agree without further assumptions: labels are
evaluated alike (an out-of-range proposition is false on both sides),
lean/buechi's acceptance (a state is accepting iff its `acc_sig` is
non-empty, Büchi on states) is ltl2tgba's because `--sba` gives one
acceptance set, marks on states only and acceptance `Inf(0)`, and the
automaton reads letter `n` from model state `n` in both.

## Layout

| Module | Role |
|---|---|
| `Spec/Atoms.lean` | `atomOf`: HOA proposition `n` on a model state |
| `Impl/Command.lean` | `ebmcArgs`, `ebmcOptions`: how `ltl_to_buechi` runs `ltl2tgba` |
| `Impl/ToHoa.lean` | `toHoa`: the HOA automaton ebmc reads for `A` |
| `Proof/ToHoa.lean` | `toHoa` preserves the language and gives completeness and distinct state numbers |
| `Proof/Command.lean` | the options of ebmc's command line, and `Fulfils` for them |
| `Proof/Bridge.lean` | the headline theorems |
| `Proof/Sanity.lean` | anti-vacuity checks; no correctness theorem depends on it |

## What is not proved

* The HOA printer of lean/ltl2tgba and ebmc's HOA parser (assumption 1).
* `ltl_sva_to_string`, SVA sequence semantics and the atom map
  (assumption 2), and the parse of the formula text into `φ` (tested
  against Spot in lean/ltl2tgba).
* The lookup of the option strings in `Cli.parse` (tested, see above).
* Everything lean/buechi leaves open: the C++ of `ltl_to_buechi` and
  `instrument_buechi` against its models, `grapht::shortest_loop`, and
  the downstream decision procedures.
