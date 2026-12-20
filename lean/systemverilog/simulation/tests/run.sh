#!/bin/sh
# Regression tests for svsim.  Run from lean/systemverilog after `lake build`.
# Each tests/NAME.sv is simulated; its standard output must equal
# NAME.expected, and its exit code must be 0, or the number in NAME.exit.
# NAME.args, if present, has more command-line arguments (split at blanks).
B=.lake/build/bin/svsim
D=simulation/tests
fail=0
for f in $D/*.sv; do
  n=${f%.sv}
  args=
  [ -f "$n.args" ] && args=$(cat "$n.args")
  # shellcheck disable=SC2086
  $B "$f" $args >/tmp/svsim_out.$$ 2>/tmp/svsim_err.$$
  code=$?
  want=0
  [ -f "$n.exit" ] && want=$(cat "$n.exit")
  if [ $code -ne $want ]; then
    echo "FAIL (exit $code, expected $want): $f"; cat /tmp/svsim_err.$$; fail=1
  elif ! cmp -s /tmp/svsim_out.$$ "$n.expected"; then
    echo "FAIL (output): $f"; diff "$n.expected" /tmp/svsim_out.$$; fail=1
  fi
done
rm -f /tmp/svsim_out.$$ /tmp/svsim_err.$$
[ $fail -eq 0 ] && echo "all tests passed"
exit $fail
