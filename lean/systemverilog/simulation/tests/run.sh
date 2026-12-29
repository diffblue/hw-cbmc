#!/bin/sh
# Regression tests for svsim.  Run from lean/systemverilog after `lake build`.
# Each tests/NAME.sv is simulated, with the options in NAME.args (if any);
# its standard output must equal NAME.expected, its exit code must be
# 0, or the number in NAME.exit, and its standard error output (warnings,
# the message of a run-time error) must equal NAME.stderr, if that exists.
B=.lake/build/bin/svsim
D=simulation/tests
fail=0
for f in $D/*.sv; do
  n=${f%.sv}
  args=""
  [ -f "$n.args" ] && args=$(cat "$n.args")
  $B $args "$f" >/tmp/svsim_out.$$ 2>/tmp/svsim_err.$$
  code=$?
  want=0
  [ -f "$n.exit" ] && want=$(cat "$n.exit")
  if [ $code -ne $want ]; then
    echo "FAIL (exit $code, expected $want): $f"; cat /tmp/svsim_err.$$; fail=1
  elif ! cmp -s /tmp/svsim_out.$$ "$n.expected"; then
    echo "FAIL (output): $f"; diff "$n.expected" /tmp/svsim_out.$$; fail=1
  elif [ -f "$n.stderr" ] && ! cmp -s /tmp/svsim_err.$$ "$n.stderr"; then
    echo "FAIL (stderr): $f"; diff "$n.stderr" /tmp/svsim_err.$$; fail=1
  fi
done
# an explicit --top must name an existing module, even without any module
$B --top m $D/no_top.sv >/dev/null 2>/tmp/svsim_err.$$
if [ $? -ne 1 ] || ! grep -q "top unit 'm' not found" /tmp/svsim_err.$$; then
  echo "FAIL: --top naming a missing module"; fail=1
fi
# without a module, there is a warning
$B $D/no_top.sv >/dev/null 2>/tmp/svsim_err.$$
if [ $? -ne 0 ] || ! grep -q "^warning: no top-level module" /tmp/svsim_err.$$; then
  echo "FAIL: warning without a module"; fail=1
fi
# modules, but none of them is a top-level module
$B $D/errors/no_top_recursive.sv >/dev/null 2>/tmp/svsim_err.$$
if [ $? -ne 1 ] || ! grep -q "^no top-level module" /tmp/svsim_err.$$; then
  echo "FAIL: modules that instantiate each other"; fail=1
fi
rm -f /tmp/svsim_out.$$ /tmp/svsim_err.$$
[ $fail -eq 0 ] && echo "all tests passed"
exit $fail
