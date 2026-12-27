# Engine issues found by the TLA+ cross-checks

KNOWNBUG tests for issues in the EBMC engines (not the TLA+ front-end)
that `scripts/tla-crosscheck.py` and `scripts/tla-nusmv-check.py` found.

- `buechi_label_stack1`: `ebmc --buechi` overflows the stack in
  `hoa_label_to_expr` on deep automaton labels (corpus example acp).

`ACP_NB_WRONG_TLC.tla`, `ACP_SB.tla` and `ACP_NB_WRONG_TLC.cfg` are copied
unchanged from https://github.com/tlaplus/Examples
(specifications/acp), which is under the MIT license:

> Copyright (c) 2016: The TLA+ project and other contributors
