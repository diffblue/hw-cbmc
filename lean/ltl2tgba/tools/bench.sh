#!/bin/bash
# Performance comparison with Spot.
# Usage: bench.sh OUTDIR [MAXPARAM] [OPTIONS]
# Runs Spot's ltl2tgba and ours on every genltl family for parameters
# 1..MAXPARAM (default 8), plus the ltl2tgba options OPTIONS, through
# ltlcross --no-checks (timeout 60 s each), and writes OUTDIR/genltl.csv.
here=$(cd "$(dirname "$0")/.." && pwd)
# Spot's tools: $SPOT_BIN, else the directory of ltlcross (only Spot has it).
SPOT_BIN=${SPOT_BIN:-$(command -v ltlcross > /dev/null && dirname "$(command -v ltlcross)")}
[ -n "$SPOT_BIN" ] || { echo "$0: Spot not found: set SPOT_BIN or put ltlcross on PATH" >&2; exit 2; }
OURS=${OURS:-$here/.lake/build/bin/lean-ltl2tgba}
export LD_LIBRARY_PATH=${LD_LIBRARY_PATH:-$SPOT_BIN/../lib}
out=$1 max=${2:-8} opts=${3:-}
mkdir -p "$out"
fams=$("$SPOT_BIN/genltl" --help | grep -oE '^\s+--[a-z0-9-]+=RANGE' | sed 's/=RANGE//;s/ //g')
args=()
for f in $fams; do args+=("$f=1..$max"); done
"$SPOT_BIN/genltl" "${args[@]}" --format='%F,%L,%f' > "$out/genltl.txt"
# not `cut` on genltl.txt: %L has a comma for families with two parameters
"$SPOT_BIN/genltl" "${args[@]}" --format='%f' > "$out/genltl.ltl"
cd "$out" && ulimit -v 8000000 && "$SPOT_BIN/ltlcross" -F genltl.ltl --no-checks --timeout=60 \
  --csv=genltl.csv "$SPOT_BIN/ltl2tgba $opts -H %f >%O" "$OURS $opts -H %f >%O" > genltl.log 2>&1
echo "done: $(wc -l < genltl.ltl) formulas"
