#!/bin/bash
# Run the scripts of Spot's test suite that call ltl2tgba, once with Spot's
# ltl2tgba and once with ours substituted, and list the outcomes.
# Usage: spot-suite.sh SPOT_BUILD_DIR OUTDIR
# SPOT_BUILD_DIR is a configured and built Spot source tree.
# With REUSE_SPOT=1 an existing OUTDIR/spot.txt is kept and only ours is run.
here=$(cd "$(dirname "$0")/.." && pwd)
OURS=${OURS:-$here/.lake/build/bin/lean-ltl2tgba}
build=$1 out=$2
mkdir -p "$out/bin"
cp "$OURS" "$out/bin/ltl2tgba"
cd "$build/tests" || exit 1
sed "s|^PATH=\"\\(.*\\)/bin:\$PATH\"|PATH=\"$out/bin:\\1/bin:\$PATH\"|" run > run-ours
chmod +x run-ours
grep -q "$out/bin" run-ours || { echo "could not patch tests/run"; exit 1; }
tests=$(grep -l ltl2tgba core/*.test)
one() {
  t=$1 runner=$2 tag=$3
  name=$(basename "$t" .test)
  ulimit -v $((16 * 1024 * 1024))
  timeout 1800 ./$runner "$t" > "$out/$tag-$name.log" 2>&1
  echo "$name $?"
}
export -f one; export out
if [ "${REUSE_SPOT:-0}" != 1 ] || [ ! -s "$out/spot.txt" ]; then
  printf '%s\n' $tests | xargs -P "${JOBS:-8}" -I{} bash -c 'one {} run spot' | sort > "$out/spot.txt"
fi
printf '%s\n' $tests | xargs -P "${JOBS:-8}" -I{} bash -c 'one {} run-ours ours' | sort > "$out/ours.txt"
join "$out/spot.txt" "$out/ours.txt" > "$out/both.txt"
echo "tests: $(wc -l < "$out/both.txt")"
echo "pass with Spot: $(awk '$2==0' "$out/both.txt" | wc -l)"
echo "pass with ours: $(awk '$3==0' "$out/both.txt" | wc -l)"
echo "pass with Spot, fail with ours:"
awk '$2==0 && $3!=0 {print "  " $1}' "$out/both.txt"
