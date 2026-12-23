#!/bin/bash
# Differential test of the Lean SMV front end against ebmc.
#
#   ./differential.sh [ebmc] [files...]
#
# For every .smv file (by default: all of regression/smv and examples),
# compare
#   1. the front-end verdict: accepted, parse error (1), type error (2),
#      with `ebmc --show-properties`;
#   2. for files both accept, the verdict of each property that both
#      decide, with `ebmc --bdd`;
#   3. for the invariants both refute with a counterexample, the number
#      of states of the counterexample, with `ebmc --bdd --numbered-trace`.
#      Both compute a shortest one.
# Prints one line per disagreement and a summary.

set -u
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
ebmc=${1:-$root/src/ebmc/ebmc}
shift || true
lean=$here/.lake/build/bin/smv-lean

if [ $# -eq 0 ]; then
  set -- $(cd "$root" && find regression/smv examples -name '*.smv' | sort)
fi

# " (KNOWNBUG)" if a KNOWNBUG test uses the file
known() {
  local dir base d
  dir=$(dirname "$1"); base=$(basename "$1")
  for d in "$dir"/*.desc; do
    [ -f "$d" ] || continue
    if [ "$(sed -n 2p "$d")" = "$base" ] && head -1 "$d" | grep -q '^KNOWNBUG'; then
      echo " (KNOWNBUG)"; return
    fi
  done
}

# "name N" for every refuted property followed by a counterexample with
# N states ("1 state")
traces() {
  awk '/^\[/ { name = ""
               if ($0 ~ /: REFUTED$/) {
                 name = $0; sub(/^\[/, "", name); sub(/\].*$/, "", name) }
               next }
       /^Counterexample with [0-9]+ states?:$/ {
         if (name != "") print name, $3
         name = "" }' "$1"
}

front_agree=0; front_differ=0; prop_agree=0; prop_differ=0; prop_skipped=0
trace_agree=0; trace_differ=0; trace_skipped=0
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

for f in "$@"; do
  file=$root/$f
  [ -f "$file" ] || file=$f
  timeout 60 "$ebmc" --show-properties "$file" > "$tmp/e" 2>&1
  e=$?
  [ $e -ne 1 ] && [ $e -ne 2 ] && [ $e -ne 0 ] && e="crash($e)"
  timeout 60 "$lean" --typecheck "$file" > "$tmp/l" 2>&1
  l=$?
  if [ "$e" = "$l" ]; then
    front_agree=$((front_agree + 1))
  else
    front_differ=$((front_differ + 1))
    echo "FRONT-END $f: ebmc=$e lean=$l$(known "$file")"
    echo "  ebmc: $(grep -m1 'line' "$tmp/e")"
    echo "  lean: $(head -1 "$tmp/l")"
    continue
  fi
  [ "$e" = 0 ] || continue

  rm -f "$tmp/e.json"
  timeout 60 "$ebmc" --bdd "$file" --json-result "$tmp/e.json" > "$tmp/e" 2>&1
  timeout 60 "$lean" --numbered-trace "$file" > "$tmp/l" 2>&1
  # ebmc's text output cannot print every expression, hence the JSON
  if [ -f "$tmp/e.json" ]; then
    python3 -I -c '
import json, sys
for p in json.load(open(sys.argv[1]))["properties"]:
    if p["status"] in ("PROVED", "REFUTED"):
        print(p["identifier"].split("::")[-1], p["status"])
' "$tmp/e.json" | sort > "$tmp/ev"
  else
    : > "$tmp/ev"
  fi
  # [name] ...: VERDICT; -E, as BSD sed has no \| in basic regexps
  sed -n -E 's/^\[([^]]*)\] .*: (PROVED|REFUTED)$/\1 \2/p' "$tmp/l" | sort > "$tmp/lv"
  while read -r name verdict; do
    other=$(awk -v n="$name" '$1 == n { print $2 }' "$tmp/ev")
    if [ -z "$other" ]; then
      prop_skipped=$((prop_skipped + 1))
    elif [ "$other" = "$verdict" ]; then
      prop_agree=$((prop_agree + 1))
    else
      prop_differ=$((prop_differ + 1))
      echo "PROPERTY $f [$name]: ebmc=$other lean=$verdict$(known "$file")"
    fi
  done < "$tmp/lv"
  # properties only ebmc decides
  n_e=$(wc -l < "$tmp/ev"); n_l=$(wc -l < "$tmp/lv")
  [ "$n_e" -gt "$n_l" ] && prop_skipped=$((prop_skipped + n_e - n_l))

  # the lengths of the counterexamples, if Lean printed any
  traces "$tmp/l" > "$tmp/lt"
  [ -s "$tmp/lt" ] || continue
  timeout 60 "$ebmc" --bdd --numbered-trace "$file" > "$tmp/et" 2>&1
  traces "$tmp/et" > "$tmp/ett"
  while read -r name n; do
    other=$(awk -v n="$name" '$1 == n { print $2 }' "$tmp/ett")
    if [ -z "$other" ]; then
      trace_skipped=$((trace_skipped + 1))
    elif [ "$other" = "$n" ]; then
      trace_agree=$((trace_agree + 1))
    else
      trace_differ=$((trace_differ + 1))
      echo "TRACE $f [$name]: ebmc=$other lean=$n states$(known "$file")"
    fi
  done < "$tmp/lt"
done

echo "front end: $front_agree agree, $front_differ differ"
echo "properties: $prop_agree agree, $prop_differ differ, $prop_skipped decided by one side only"
echo "traces: $trace_agree agree, $trace_differ differ, $trace_skipped printed by Lean only"
