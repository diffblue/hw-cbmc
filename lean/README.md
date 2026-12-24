# Lean proofs

Machine-checked proofs about the algorithms implemented in `src/`. One
directory per proof:

| Directory | Subject |
|---|---|
| [`joint_induction`](joint_induction) | `--joint-induction`: `src/ebmc/joint_induction.cpp` |
| [`ranking_function`](ranking_function) | `--ranking-function`, with invariant and fairness assumptions: `src/ebmc/ranking_function.cpp` |
| [`bdd_engine`](bdd_engine) | the BDD engine: `src/ebmc/bdd_engine.cpp`, `src/ebmc/bdd_model_checker.cpp` |
| [`aiger_backend`](aiger_backend) | the AIGER exporter and front-end property interpretation |
| [`buechi`](buechi) | the Büchi product encoding: `src/ebmc/instrument_buechi.cpp`, `src/temporal-logic/ltl_to_buechi.cpp` |
| [`ic3`](ic3) | the IC3 engine (`--ic3`): `src/ic3/ic3_solver.cpp` |
| [`smv_frontend`](smv_frontend) | the SMV front end: `src/smvlang`; an executable model with a formal semantics, tested against ebmc, and proofs about the range arithmetic |
| [`ltl2tgba`](ltl2tgba) | a verified LTL-to-automata translator, a drop-in replacement for the subset of Spot's `ltl2tgba` that `src/temporal-logic/ltl_to_buechi.cpp` uses |
| [`ltl2tgba_buechi`](ltl2tgba_buechi) | the bridge between the two above: the verified `ltl2tgba`'s output, as `ltl_to_buechi` reads it, meets the assumptions of `buechi` |

These proofs are about the *algorithms*, not about the C++: there is no formal
semantics of C++ here, and the step from the code to the Lean definitions is
an audit by inspection. Each proof states its own assumptions; read them
before reading its theorems. The methodology, and a table mapping CBMC idioms
onto Lean, is in [`doc/LEAN-FOR-EBMC.md`](../doc/LEAN-FOR-EBMC.md).

## Adding a proof

Create `lean/<name>/` containing

* `lakefile.toml` and `lean-toolchain` — the Lean version is pinned per proof,
  so proofs can move to a new Lean independently;
* the Lean sources, as a library named after the subject;
* `Axioms.lean` — not part of the library; it prints the axiom dependencies of
  the headline theorems with `#print axioms`, so that a proof cannot silently
  come to rest on `sorryAx`;
* `README.md` — what is proved, and, prominently, the assumptions and the
  parts of the code that are *not* modelled.

and add the directory to the `PROOFS` list of
`.github/workflows/lean-proof.yaml`. That one CI job checks each proof in
turn: it builds it and fails on any warning, rejects `sorry`, `axiom`, `opaque`,
`partial def` and `native_decide`, and checks that `Axioms.lean` reports no
axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

The job caches the `.lake` directories of all proofs across runs. The cache
key hashes the `lean-toolchain` and `lakefile.toml` files and the `.lean`
sources of all proofs. When a proof changes, the job restores the newest
cache with the same toolchains (and, if possible, the same lakefiles), and
`lake build` rebuilds only the modules whose sources changed; lake compares
content hashes, not timestamps. A new proof needs no change to the cache
steps. A cache saved by a pull request is visible only to that pull
request; other pull requests start from the cache saved on `main`.

Prefer Lean core over Mathlib: a model of one engine rarely needs it, and
without it the proof builds offline in seconds. If a proof does need a
dependency, commit its `lake-manifest.json` so that its build stays
reproducible; the manifest of a dependency-free proof is generated noise and
is ignored (see `.gitignore`).  A proof may build on other proofs in this
directory as lake path dependencies (`[[require]]` with
`path = "../<name>"`, as `ltl2tgba_buechi` does); their manifest only
records the relative paths and is ignored too.  A proof that others
depend on commits its `lake-manifest.json` (as `ltl2tgba` and `buechi`
do): otherwise lake warns that the dependency has no manifest, which fails
the job's no-warnings check, whatever the order in `PROOFS`.  The CI job
runs `lake env lean Axioms.lean`, so that the dependencies' modules are
found.

Keep the specification (what is claimed), the models of the code and the
proofs in separate modules, so that the specification and the faithfulness
of the models can each be checked without reading the proofs; each proof
directory listed above uses `Spec/`, `Impl/` and `Proof/` directories
for this.

Keep the C++ quoted in the Lean module headers, and pin the audited commit in
the proof's README: that is what makes the audit re-checkable, and what tells
the next reader whether it has gone stale.  In the other direction, give each
modelled C++ function a comment that names its Lean model and the theorems
about it, in this form:

```cpp
// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Engine.lean: agpLoop, checkAGp, agpVerdict
// Lean theorems:
//   Proof/Engine.lean: checkAGp_proved_iff, checkAGp_cover_proved_iff,
//     agpLoop_refuted_sound
```
