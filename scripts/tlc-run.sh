#!/bin/bash
# Runs TLC on a TLA+ spec and prints a one-line verdict:
#
#   PROVED                    no error found (exhaustive search)
#   REFUTED <what>            invariant, property or deadlock violation;
#                             <what> is invariant:<name>, property,
#                             action-property, or deadlock
#   ERROR <reason>            anything else (parse/semantic/eval error,
#                             timeout)
#
# Usage: scripts/tlc-run.sh [--timeout SECS] [--deadlock] spec.tla [spec.cfg]
#
# --deadlock  disables deadlock checking (TLC's -deadlock flag).
# If no cfg is given, the sibling spec.cfg is used.
#
# Environment:
#   TLA2TOOLS  path to tla2tools.jar (default:
#              regression/tla/corpus/standard/tla2tools.jar)
#   TLC_LIBS   extra directories for TLA-Library (colon-separated)
#   TLC_LOG    if set, the full TLC output is written to this file
#
# Exit code: 0 for PROVED, 10 for REFUTED, 1 for ERROR (the same
# convention as ebmc).

set -u

here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
corpus="$root/regression/tla/corpus"
jar=${TLA2TOOLS:-$corpus/standard/tla2tools.jar}

timeout_secs=600
extra=()

while [ $# -gt 0 ]; do
  case "$1" in
    --timeout) timeout_secs=$2; shift 2 ;;
    --deadlock) extra+=(-deadlock); shift ;;
    *) break ;;
  esac
done

if [ $# -lt 1 ]; then
  echo "usage: $0 [--timeout SECS] [--deadlock] spec.tla [spec.cfg]" >&2
  exit 1
fi

spec=$1
cfg=${2:-${spec%.tla}.cfg}

if [ ! -f "$jar" ]; then
  echo "ERROR tla2tools.jar not found at $jar (run regression/tla/corpus/fetch.sh)"
  exit 1
fi

if [ ! -f "$spec" ] || [ ! -f "$cfg" ]; then
  echo "ERROR missing spec or cfg"
  exit 1
fi

specdir=$(cd "$(dirname "$spec")" && pwd)
libs="$corpus/standard:$corpus/community/modules"
[ -n "${TLC_LIBS:-}" ] && libs="$libs:$TLC_LIBS"

metadir=$(mktemp -d)
log=$(mktemp)
trap 'rm -rf "$metadir" "$log"' EXIT

cfg_abs=$(cd "$(dirname "$cfg")" && pwd)/$(basename "$cfg")

(cd "$specdir" && timeout "$timeout_secs" java -XX:+UseParallelGC \
  -DTLA-Library="$libs" -cp "$jar" tlc2.TLC \
  -workers 1 -metadir "$metadir" -config "$cfg_abs" "${extra[@]}" \
  "$(basename "$spec")") > "$log" 2>&1
code=$?

[ -n "${TLC_LOG:-}" ] && cp "$log" "$TLC_LOG"

if [ $code -eq 124 ]; then
  echo "ERROR timeout"
  exit 1
fi

if grep -q "Model checking completed. No error has been found" "$log"; then
  echo "PROVED"
  exit 0
fi

inv=$(sed -n 's/^Error: Invariant \(.*\) is violated.*/\1/p' "$log" | head -1)
if [ -n "$inv" ]; then
  echo "REFUTED invariant:$inv"
  exit 10
fi

inv=$(sed -n 's/^Error: The invariant of \(.*\) is equal to FALSE.*/\1/p' "$log" | head -1)
if [ -n "$inv" ]; then
  echo "REFUTED invariant:$inv"
  exit 10
fi

if grep -q "^Error: Deadlock reached" "$log"; then
  echo "REFUTED deadlock"
  exit 10
fi

if grep -q -E "^Error: Temporal propert(y|ies).* (was|were) violated" "$log"; then
  echo "REFUTED property"
  exit 10
fi

if grep -q "^Error: Action property .* is violated" "$log"; then
  echo "REFUTED action-property"
  exit 10
fi

if grep -q "^Error: The behavior up to this point is" "$log" &&
   grep -q "violated" "$log"; then
  echo "REFUTED property"
  exit 10
fi

reason=$(grep -m1 -E "^Error|Exception|^\*\*\* Errors|Semantic errors|Could not parse" "$log" | tr -s ' ' | cut -c1-120)
echo "ERROR ${reason:-tlc exit code $code}"
exit 1
