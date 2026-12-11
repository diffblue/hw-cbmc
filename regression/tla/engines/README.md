# Engine issues found by the TLA+ cross-checks

KNOWNBUG tests for issues in the EBMC engines (not the TLA+ front-end)
that `scripts/tla-crosscheck.py` and `scripts/tla-nusmv-check.py` found.

- `ic3_relational_trans1/2`: `--ic3` and `--old-ic3` refute properties
  of a model whose TRANS is a disjunction, i.e., whose netlist has
  transition constraints.  The front-end emits a functional transition
  relation with a branch-selector input, which all engines handle.
- `netlist_mod_property_{ic3,old-ic3,bdd}`: `mod` in a property gives a
  wrong REFUTED in both IC3 engines and an invariant failure in `--bdd`;
  word-level BMC and `--aig` BMC are correct.  For a constant divisor
  and a small dividend range, the front-end uses a case split instead
  of `mod`.
- `buechi_label_stack1`: `ebmc --buechi` overflows the stack in
  `hoa_label_to_expr` on deep automaton labels (corpus example acp).
- `bdd_buechi_fairness1`: `--buechi --bdd` refutes `G F sel -> G F x`,
  which holds.
- `ic3_property_abort1`: `--old-ic3` aborts in `find_prop_lit` when there is
  an LTL property, and reports nothing for the other properties.

`ACP_NB_WRONG_TLC.tla`, `ACP_SB.tla` and `ACP_NB_WRONG_TLC.cfg` are copied
unchanged from https://github.com/tlaplus/Examples
(specifications/acp), which is under the MIT license:

> Copyright (c) 2016: The TLA+ project and other contributors
