#!/bin/bash
# Differential test against Spot with ltlcross.
# Usage: crosscheck.sh OUTDIR SHARDS PER_SHARD SEED0 "LTL2TGBA OPTIONS" [RANDLTL OPTIONS...]
# Each shard draws PER_SHARD random formulas (seed SEED0+shard) and runs
# ltlcross on Spot's and our translator with the given options.  Shards run
# in parallel (JOBS, default 16).  Failing formulas are collected in
# OUTDIR/bad.ltl; per-formula statistics in OUTDIR/shard-*.csv.
# Expected non-bugs: "Comp(N0)*Comp(P0) is nonempty" with -B (Spot's own
# automata disagree, Spot issue #673; check ours with autfilt
# --equivalent-to against Spot's TGBA) and timeouts.  Every PSL formula
# randltl draws, fusion-stars included, is supported.
here=$(cd "$(dirname "$0")/.." && pwd)
# Spot's tools: $SPOT_BIN, else the directory of ltlcross (only Spot has it).
SPOT_BIN=${SPOT_BIN:-$(command -v ltlcross > /dev/null && dirname "$(command -v ltlcross)")}
[ -n "$SPOT_BIN" ] || { echo "$0: Spot not found: set SPOT_BIN or put ltlcross on PATH" >&2; exit 2; }
OURS=${OURS:-$here/.lake/build/bin/lean-ltl2tgba}
export LD_LIBRARY_PATH=${LD_LIBRARY_PATH:-$SPOT_BIN/../lib}
out=$1 shards=$2 per=$3 seed0=$4 opts=$5; shift 5
randopts=("$@")
[ ${#randopts[@]} -eq 0 ] && randopts=(a b c d --tree-size=5..25)
mkdir -p "$out"
run_shard() {
  s=$1
  seed=$((seed0 + s))
  "$SPOT_BIN/randltl" -n "$per" --seed "$seed" "${randopts[@]}" > "$out/shard-$s.ltl"
  ( cd "$out" && ulimit -v 4000000 && timeout 3600 "$SPOT_BIN/ltlcross" -F "shard-$s.ltl" \
      --timeout=60 --csv="shard-$s.csv" --save-bogus="bad-$s.ltl" \
      "$SPOT_BIN/ltl2tgba $opts -H %f >%O" "$OURS $opts -H %f >%O" \
      > "shard-$s.log" 2>&1 )
  echo "shard $s: exit $?"
}
export -f run_shard; export out per seed0 opts SPOT_BIN OURS
export randopts_s="${randopts[*]}"
seq 0 $((shards - 1)) | xargs -P "${JOBS:-16}" -I{} bash -c 'randopts=($randopts_s); run_shard {}'
cat "$out"/bad-*.ltl 2>/dev/null | sort -u > "$out/bad.ltl"
echo "formulas: $((shards * per)); bogus: $(wc -l < "$out/bad.ltl")"
grep -h "error:" "$out"/shard-*.log | sort | uniq -c | sort -rn | head -20
