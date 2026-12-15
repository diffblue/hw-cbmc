# Lean proofs

Machine-checked proofs about the algorithms implemented in `src/`. One
directory per proof:

| Directory | Subject |
|---|---|
| [`joint_induction`](joint_induction) | `--joint-induction`: `src/ebmc/joint_induction.cpp` |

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
turn: it builds it and fails on any warning, rejects `sorry`, `axiom`,
`partial def` and `native_decide`, and checks that `Axioms.lean` reports no
axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

Prefer Lean core over Mathlib: a model of one engine rarely needs it, and
without it the proof builds offline in seconds. If a proof does need a
dependency, commit its `lake-manifest.json` so that its build stays
reproducible; the manifest of a dependency-free proof is generated noise and
is ignored (see `.gitignore`).

Keep the specification (what is claimed), the models of the code and the
proofs in separate modules, so that the specification and the faithfulness
of the models can each be checked without reading the proofs;
[`joint_induction`](joint_induction) uses `Spec/`, `Impl/` and `Proof/`
directories for this.

Keep the C++ quoted in the Lean module headers, and pin the audited commit in
the proof's README: that is what makes the audit re-checkable, and what tells
the next reader whether it has gone stale.  In the other direction, give each
modelled C++ function a comment that names its Lean model and the theorems
about it, in this form:

```cpp
// Lean model, in lean/joint_induction/JointInduction:
//   Impl/Step.lean: inductionStep, droppedAt, remainingAt
// Lean theorems:
//   Proof/Step.lean: inductionStep_unsat, inductionStep_partition,
//     dropped_ne_nil
//   Proof/Soundness.lean: joint_induction_sound, induction_step_sound
```
