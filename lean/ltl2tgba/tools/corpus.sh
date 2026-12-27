#!/bin/bash
# The formula corpora of doc/optimisation.md and the PR description.
# Usage: corpus.sh OUTDIR
# Writes, with Spot 2.16.3's randltl and genltl (other versions may give
# other formulas):
#   rand-ltl.ltl        1000 random LTL formulas
#   rand-psl.ltl        932 random PSL formulas: 1000, without the 68 that
#                       contain an unbounded fusion-star [:*
#   rand-psl-fstar.ltl  those 68
#   genltl2.ltl         every genltl family at parameters 1 to 8 (624)
#   genltl2-named.txt   the same, as NAME<TAB>FORMULA
#   named.ltl           kr-n=4, sejk-f=4,4, tv-nim-mealy=3,3,
#                       chomp-mealy=3,3, pps-arbiter-strict=4, kr-n=5,
#                       sejk-f=5,5
set -e
# Spot's tools: $SPOT_BIN, else the directory of ltlcross (only Spot has it).
SPOT_BIN=${SPOT_BIN:-$(command -v ltlcross > /dev/null && dirname "$(command -v ltlcross)")}
[ -n "$SPOT_BIN" ] || { echo "$0: Spot not found: set SPOT_BIN or put ltlcross on PATH" >&2; exit 2; }
export LD_LIBRARY_PATH=${LD_LIBRARY_PATH:-$SPOT_BIN/../lib}
out=${1:?usage: corpus.sh OUTDIR}
mkdir -p "$out"
rand=(-n 1000 --seed 20261212 a b c d --tree-size=5..25)
"$SPOT_BIN/randltl" "${rand[@]}" > "$out/rand-ltl.ltl"
"$SPOT_BIN/randltl" --psl "${rand[@]}" > "$out/psl.tmp"
grep -v -F -e '[:*' "$out/psl.tmp" > "$out/rand-psl.ltl" || true
grep -F -e '[:*' "$out/psl.tmp" > "$out/rand-psl-fstar.ltl" || true
rm "$out/psl.tmp"
fams=$("$SPOT_BIN/genltl" --help | grep -oE '^\s+--[a-z0-9-]+=RANGE' | sed 's/=RANGE//;s/ //g')
args=()
for f in $fams; do args+=("$f=1..8"); done
"$SPOT_BIN/genltl" "${args[@]}" --format='%f' > "$out/genltl2.ltl"
"$SPOT_BIN/genltl" "${args[@]}" --format=$'%F=%L\t%f' > "$out/genltl2-named.txt"
"$SPOT_BIN/genltl" --kr-n=4 --sejk-f=4,4 --tv-nim-mealy=3,3 --chomp-mealy=3,3 \
  --pps-arbiter-strict=4 --kr-n=5 --sejk-f=5,5 > "$out/named.ltl"
wc -l "$out"/*.ltl
