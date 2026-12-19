#!/bin/sh
# Regression tests for svsim.  Run after `lake build` (from any directory).
# Each tests/NAME.sv is simulated; its standard output must equal
# NAME.expected, and its exit code must be 0, or the number in NAME.exit.
cd "$(dirname "$0")/../.." || exit 2
B=.lake/build/bin/svsim
D=simulation/tests
[ -x $B ] || { echo "$B not found: run lake build first"; exit 2; }
tmp=$(mktemp -d) || exit 2
trap 'rm -rf "$tmp"' EXIT
fail=0
for f in $D/*.sv; do
  n=${f%.sv}
  $B "$f" >$tmp/out 2>$tmp/err
  code=$?
  want=0
  [ -f "$n.exit" ] && want=$(cat "$n.exit")
  if [ $code -ne $want ]; then
    echo "FAIL (exit $code, expected $want): $f"; cat $tmp/err; fail=1
  elif ! cmp -s $tmp/out "$n.expected"; then
    echo "FAIL (output): $f"; diff "$n.expected" $tmp/out; fail=1
  fi
done
if [ $fail -eq 0 ]; then echo "all tests passed"; else echo "some tests FAILED"; fi
exit $fail
