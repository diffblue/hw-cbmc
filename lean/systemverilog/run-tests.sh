#!/bin/sh
# Runs all test suites of the SystemVerilog front end; run after `lake build`
# (from any directory).  Exit status 0 if all of them pass.  This is the
# test hook of lean/README.md, run by .github/workflows/lean-proof.yaml.
cd "$(dirname "$0")" || exit 2
status=0
for suite in tests/run.sh simulation/tests/run.sh \
             preprocessor/tests/run.sh synthesis/tests/run.sh; do
  echo "== $suite"
  sh "$suite" || { echo "$suite: FAILED"; status=1; }
done
exit $status
