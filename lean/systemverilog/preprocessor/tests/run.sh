#!/bin/sh
# Preprocessor tests (see README.md): for every X.sv in this directory,
# compare the output of SV.preprocessFile (or the error message) with
# X.sv.expected.  Run from anywhere after `lake build`; exit status 0 if
# all tests pass.  `./run.sh -u` rewrites the .expected files (review the
# diff against the standard before committing).
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
update=0
[ "$1" = "-u" ] && update=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/check.lean" <<'EOF'
import preprocessor.Preprocessor
open SV
-- args: output directory, then the input files
def main (args : List String) : IO UInt32 := do
  let outDir :: files := args | return 2
  for f in files do
    let cfg : PPConfig := { includeDirs := ["inc"], defines := [("FROM_CMDLINE", "42")] }
    let txt := match ← preprocessFile cfg f with
      | .ok s => s | .error e => e ++ "\n"
    IO.FS.writeFile (outDir ++ "/" ++ f ++ ".actual") txt
  return 0
EOF
lean_path=$(cd "$root" && lake env printenv LEAN_PATH) || exit 2
cd "$here" || exit 2
files=$(ls *.sv)
LEAN_PATH=$lean_path "$(cd "$root" && lake env which lean)" --run \
  "$tmp/check.lean" "$tmp" $files || { echo "check.lean failed"; exit 2; }
fail=0
for f in $files; do
  if [ $update = 1 ]; then
    cp "$tmp/$f.actual" "$f.expected"
  elif cmp -s "$f.expected" "$tmp/$f.actual"; then
    echo "PASS: $f"
  else
    echo "FAIL: $f"; diff -u "$f.expected" "$tmp/$f.actual"; fail=1
  fi
done
if [ $update = 0 ]; then
  if [ $fail -eq 0 ]; then echo "all tests passed"; else echo "some tests FAILED"; fi
fi
exit $fail
