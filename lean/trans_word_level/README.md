# Lean proof: SVA windows that overrun the BMC bound

A machine-checked account of what the word-level BMC encoding in
`src/trans-word-level/property.cpp` can answer about a ranged SVA operator
whose window reaches past the end of the unwinding — and a proof that the two
shortcuts it takes there are sound for `REFUTED` and unsound for `PROVED`.

This one starts from a reproducible wrong answer. On the current revision:

```
$ ebmc regression/verilog-fv/SVA/s_always1.sv --bound 5
[main.p0] s_always [0:9] main.x < 10: PROVED up to bound 5
[main.p1] not (s_always [0:9] main.x < 10): PROVED up to bound 5
```

A property and its negation are both reported proved.
`both_verdicts_unsound` is that run, abstracted and proved wrong.

Audited C++ revision: `485fa41bd645bb088c0078ecf451f48f462a2667`.  Since the first audit at `c4ace91d`,
`property.cpp` has changed only in the until and release branches (`8f16f5a9`),
which are out of scope.

```bash
cd lean/trans_word_level && lake build
LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
```

## The argument

`property_obligations_rec` encodes a ranged operator by walking the
timeframes of its window. Two branches take a shortcut when the window
overruns the unwinding:

* `always [from:to]` and `s_always [from:to]`, which share a branch, clamp the
  window with `to = std::min(current + *to_opt, no_timeframes - 1)`. A window
  starting past the end adds no obligation at all.
* `s_eventually [from:to]` returns `true_exprt()`, with the comment: *"Such an
  attempt is inconclusive and must not produce a counterexample."*

That comment is right about refutation and silent about proving, and a
two-valued obligation serves both. The four steps:

1. **A window inside the unwinding is encoded exactly** — `encAlways_exact`,
   `encEventually_exact`. Nothing here concerns those properties.
2. **Both shortcuts are sound for `REFUTED`** —
   `encAlways_refutation_sound`, `encEventually_refutation_sound`. The comment
   in the C++ is correct.
3. **An overrunning window is not determined by the unwinding** —
   `rangedAlways_not_determined`: two infinite paths that agree on all six
   timeframes of the unwinding disagree about `always [0:9] p`. Hence
   `no_obligation_works`: *no* obligation — the clamped window, the constant
   `true`, the constant `false`, anything — can support both verdicts, because
   an obligation that did would decide a property the unwinding leaves open
   (`determines_of_sound`).
4. **So each shortcut is unsound for `PROVED`** —
   `encAlways_not_proof_sound`, `encEventually_not_proof_sound`, and together
   `both_verdicts_unsound`.

### The shape of a fix

Step 3 says the fix cannot be a different constant. Two obligations are
needed, one per verdict:

| | refutes | proves |
|---|---|---|
| `encAlways` (today's) | sound | **unsound** |
| `encAlwaysFits` (adds "the window fitted") | **unsound** | sound |

`encAlwaysFits_proof_sound` and `encAlwaysFits_not_refutation_sound` are the
two off-diagonal facts, and `encAlwaysFits_eq_encAlways` shows the two
coincide whenever the window fits — so nothing changes for the properties
that are handled correctly today.

Equivalently, and probably more cheaply in the implementation: keep one
obligation for refutation and have the verdict layer withhold `PROVED` for any
property whose window overran the bound, reporting it inconclusive at that
bound instead. Which of the two is the better change is an engineering
question this proof does not settle; what it settles is that a change in the
encoding alone cannot work.

## Assumptions

1. **Properties are properties of infinite paths.** The verdict `PROVED up to
   bound k` is a claim about the design's paths, and the obligation is a
   condition on an unwinding, which is a prefix. That gap is the subject of
   the proof rather than an assumption, but the reading of `PROVED` as
   quantifying over infinite paths is an assumption.
2. **On infinite paths the weak and the strong form of a ranged operator
   coincide**, so each operator here is one predicate. The distinction
   reappears, correctly, as a question about what a prefix determines. See
   `lean/temporal_logic/README.md`, which assumes infinite paths for the same
   reason.
3. **The operand of the ranged operator is a state predicate.** In the C++ the
   recursive call can nest further operators; the fragment modelled here is
   the one the reproducer uses, and nesting cannot repair step 3 — it only
   adds more ways for a window to overrun.
4. **`not s_always [0:9] φ` reaches the `s_eventually` branch**, because
   `negate_property_node` rewrites it to `s_eventually [0:9] ¬φ`. That rewrite
   is proved sound in `lean/temporal_logic`.

## What is *not* covered

* The rest of `property_obligations_rec`: sequences, `until`/`release`, the
  lasso machinery of `path_order_timeframes`, and `allow_pending_matches`.
  Only the two ranged branches are modelled.
* The unwinding itself — that `init ∧ ⋀ T` characterises the design's prefixes
  — is assumed, not proved. It is `unwind.cpp` and `instantiate_word_level.cpp`.
* Whether the fix should be two obligations or a verdict-level restriction,
  and what either costs.
* `s_nexttime`, which `normalize_property` turns into `s_always [1:1]`, is
  affected by exactly the same clamp — `s_nexttime p` at `--bound 0` is
  reported proved — but is not separately modelled here.

## Modules

| File | Contents |
|---|---|
| `TransWordLevel/Prefix.lean` | unwindings as prefixes, `Determines`, `RefutationSound`, `ProofSound`, and `no_sound_two_valued_encoding` |
| `TransWordLevel/Encoding.lean` | the two properties and the two obligations `property_obligations_rec` builds |
| `TransWordLevel/Horizon.lean` | the four steps above, and the fix |
