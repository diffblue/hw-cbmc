#!/bin/bash
# Usage: equiv.sh [ltl2tgba options --] FORMULA...
# Checks, for each formula, that our automaton is equivalent to Spot's.
# Environment: SPOT_BIN (directory with Spot's tools), OURS (our binary).
here=$(cd "$(dirname "$0")/.." && pwd)
# Spot's tools: $SPOT_BIN, else the directory of ltlcross (only Spot has it).
SPOT_BIN=${SPOT_BIN:-$(command -v ltlcross > /dev/null && dirname "$(command -v ltlcross)")}
[ -n "$SPOT_BIN" ] || { echo "$0: Spot not found: set SPOT_BIN or put ltlcross on PATH" >&2; exit 2; }
OURS=${OURS:-$here/.lake/build/bin/lean-ltl2tgba}
export LD_LIBRARY_PATH=${LD_LIBRARY_PATH:-$SPOT_BIN/../lib}
opts=()
if [[ " $* " == *" -- "* ]]; then
  while [[ $1 != -- ]]; do opts+=("$1"); shift; done; shift
fi
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
status=0
for f in "$@"; do
  "$SPOT_BIN/ltl2tgba" "${opts[@]}" -f "$f" > "$tmp/spot.hoa"
  if ! "$OURS" "${opts[@]}" -f "$f" > "$tmp/ours.hoa"; then
    echo "FAIL $f"; status=1; continue
  fi
  if "$SPOT_BIN/autfilt" -q "$tmp/ours.hoa" --equivalent-to="$tmp/spot.hoa"; then
    echo "OK   $f"
  else
    echo "BAD  $f"; status=1
  fi
done
exit $status
