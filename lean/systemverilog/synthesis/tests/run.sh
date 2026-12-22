#!/bin/sh
# Regression tests for svsynth.  Run after `lake build` (from any directory).
# Each synthesis/tests/NAME.sv is synthesized with the options in NAME.args
# (if any): the standard output must equal NAME.expected, the diagnostics
# (standard error) NAME.diag (empty if there is none), and the exit code
# must be 0, or the number in NAME.exit.  With a stimulus NAME.stim, the
# output of `svsynth --sim NAME.stim` must also equal NAME.simout.
cd "$(dirname "$0")/../.." || exit 2
B=.lake/build/bin/svsynth
D=synthesis/tests
[ -x $B ] || { echo "$B not found: run lake build first"; exit 2; }
tmp=$(mktemp -d) || exit 2
trap 'rm -rf "$tmp"' EXIT
out=$tmp/out
err=$tmp/err
fail=0
for f in $D/*.sv; do
  n=${f%.sv}
  args=""
  [ -f "$n.args" ] && args=$(cat "$n.args")
  $B $args "$f" >$out 2>$err
  code=$?
  want=0
  [ -f "$n.exit" ] && want=$(cat "$n.exit")
  if [ $code -ne $want ]; then
    echo "FAIL (exit $code, expected $want): $f"; cat $err; fail=1
  elif ! cmp -s $out "$n.expected"; then
    echo "FAIL (output): $f"; diff "$n.expected" $out; fail=1
  elif [ -f "$n.diag" ] && ! cmp -s $err "$n.diag"; then
    echo "FAIL (diagnostics): $f"; diff "$n.diag" $err; fail=1
  elif [ ! -f "$n.diag" ] && [ -s $err ]; then
    echo "FAIL (unexpected diagnostics): $f"; cat $err; fail=1
  fi
  if [ -f "$n.stim" ]; then
    $B --sim "$n.stim" "$f" >$out 2>/dev/null
    if ! cmp -s $out "$n.simout"; then
      echo "FAIL (simulation): $f"; diff "$n.simout" $out; fail=1
    fi
  fi
done
if [ $fail -eq 0 ]; then echo "all tests passed"; else echo "some tests FAILED"; fi
exit $fail
