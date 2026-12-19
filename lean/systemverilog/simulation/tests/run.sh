#!/bin/sh
# Regression tests for svsim.  Run from lean/systemverilog after `lake build`.
# Each tests/NAME.sv is simulated; its standard output must equal
# NAME.expected, and its exit code must be 0, or the number in NAME.exit.
B=.lake/build/bin/svsim
D=simulation/tests
fail=0
for f in $D/*.sv; do
  n=${f%.sv}
  $B "$f" >/tmp/svsim_out.$$ 2>/tmp/svsim_err.$$
  code=$?
  want=0
  [ -f "$n.exit" ] && want=$(cat "$n.exit")
  if [ $code -ne $want ]; then
    echo "FAIL (exit $code, expected $want): $f"; cat /tmp/svsim_err.$$; fail=1
  elif ! cmp -s /tmp/svsim_out.$$ "$n.expected"; then
    echo "FAIL (output): $f"; diff "$n.expected" /tmp/svsim_out.$$; fail=1
  fi
done
# an explicit --top must name an existing module, even without any module
$B --top m $D/no_top.sv >/dev/null 2>/tmp/svsim_err.$$
if [ $? -ne 1 ] || ! grep -q "top unit 'm' not found" /tmp/svsim_err.$$; then
  echo "FAIL: --top naming a missing module"; fail=1
fi
rm -f /tmp/svsim_out.$$ /tmp/svsim_err.$$
[ $fail -eq 0 ] && echo "all tests passed"
exit $fail
