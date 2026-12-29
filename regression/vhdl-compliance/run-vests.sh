#!/usr/bin/env bash
#
# Runs the VHDL front-end over the VHDL-93 compliance tests of VESTs
# (Vhdl tESTs, Clifton Labs / University of Cincinnati), as distributed
# with GHDL in testsuite/vests/vhdl-93. The suite is GPL licensed and is
# thus not part of this repository; it is fetched here.
#
# Two stages are measured per test: whether the parser accepts the test
# (ebmc --show-parse), and whether every entity in it type checks
# (ebmc --top <entity> --show-symbol-table). The tests are VHDL-93, so
# ebmc runs with --1076-1993 (VHDL_STD=1076-2008 etc. overrides this).
# Synthesis is not exercised: the tests are simulation testbenches, not
# RTL designs.
# The "compliant" tests should pass both stages; the number accepted by
# each stage must not fall below the baselines in baseline.txt, which
# are raised as the front-end grows. For the "non_compliant" tests, the numbers are only
# reported; these are mostly semantic errors, some of which the type
# checker detects.
#
# Crashes (signals, invariant violations), errors without a source
# location, and timeouts are counted separately, and fail the run.
#
# Usage: run-vests.sh [path/to/ebmc] [report.html]
#   When a report path is given, an HTML report is written to it.

set -eu

EBMC=${1:-$(dirname "$0")/../../src/ebmc/ebmc}
EBMC=$(realpath "$EBMC")
REPORT=${2:-}
BASELINE=$(dirname "$0")/baseline.txt
VESTS_DIR=${VESTS_DIR:-/tmp/ghdl-vests}
VHDL_STD=${VHDL_STD:-1076-1993}
VESTS_URL=https://github.com/ghdl/ghdl
# the GHDL commit the suite is taken from, for reproducible results
VESTS_COMMIT=${VESTS_COMMIT:-39bd39022684411317f5903dd8c0723b22e3618f}

if [ ! -d "$VESTS_DIR/testsuite/vests/vhdl-93" ]; then
  git clone --filter=blob:none --sparse --no-checkout "$VESTS_URL" "$VESTS_DIR"
  git -C "$VESTS_DIR" sparse-checkout set testsuite/vests/vhdl-93
  git -C "$VESTS_DIR" checkout -q "$VESTS_COMMIT"
fi

html_escape()
{
  sed -e 's/&/\&amp;/g' -e 's/</\&lt;/g' -e 's/>/\&gt;/g'
}

# per-suite results, for the report
declare -a SUMMARY_ROWS
RESULT_ROWS=""
CRASHES=0

# the message of an error with a source location, or nothing
LOCATION_RE='^file .* line [0-9]+( column [0-9]+)?: '
located_error()
{
  grep -m1 -E "$LOCATION_RE" | sed -E 's/^file [^:]*: //'
}

# a failure description for an exit status that is neither success nor
# a located error: a timeout (124), a signal (>= 128), or an internal
# error
failure()
{
  local status=$1 output=$2
  if [ "$status" -eq 124 ]; then echo "timeout";
  elif [ "$status" -ge 128 ]; then echo "signal $((status-128))";
  else echo "exit $status: $(echo "$output" | grep -m1 -iE "invariant|error")"; fi
}

# Runs the parser on one file; sets STAGE_RESULT to ok, rejected or
# fail, and MESSAGE.
run_parser()
{
  local f=$1
  local output status
  output=$(timeout 10 "$EBMC" "$f" "--$VHDL_STD" --show-parse 2>&1) && status=0 || status=$?

  if [ "$status" -eq 0 ]; then
    STAGE_RESULT=ok; MESSAGE="accepted"
  elif [ "$status" -eq 1 ] && echo "$output" | grep -qE "$LOCATION_RE"; then
    STAGE_RESULT=rejected; MESSAGE=$(echo "$output" | located_error)
  else
    STAGE_RESULT=fail; MESSAGE=$(failure "$status" "$output")
  fi
}

# Type checks every entity in one file that the parser accepts; sets
# STAGE_RESULT to ok (all entities type check), rejected (the type
# checker reports an error with a location), none (the file declares
# no entity, e.g., a package) or fail, and MESSAGE.
run_typecheck()
{
  local f=$1
  local output status
  output=$(timeout 10 "$EBMC" "$f" "--$VHDL_STD" --show-modules 2>&1) && status=0 || status=$?
  if [ "$status" -ne 0 ]; then
    STAGE_RESULT=fail; MESSAGE="show-modules: $(failure "$status" "$output")"
    return
  fi

  local entities
  entities=$(echo "$output" | sed -n 's/^  Name: *//p')
  if [ -z "$entities" ]; then
    STAGE_RESULT=none; MESSAGE="no entity"
    return
  fi

  local entity
  for entity in $entities; do
    output=$(timeout 10 "$EBMC" "$f" "--$VHDL_STD" --top "$entity" --show-symbol-table 2>&1) && status=0 || status=$?
    if [ "$status" -eq 0 ]; then
      continue
    elif [ "$status" -eq 2 ] && echo "$output" | grep -qE "$LOCATION_RE"; then
      STAGE_RESULT=rejected; MESSAGE="$entity: $(echo "$output" | located_error)"
      return
    else
      STAGE_RESULT=fail; MESSAGE="$entity: $(failure "$status" "$output")"
      return
    fi
  done

  STAGE_RESULT=ok; MESSAGE="type checked"
}

# Runs one suite; sets PARSED, TYPECHECKED, NO_ENTITY, REJECTED, FAILED
# and TOTAL, and appends to RESULT_ROWS.
run_suite()
{
  local suite=$1
  local dir=$VESTS_DIR/testsuite/vests/vhdl-93/$suite
  PARSED=0
  TYPECHECKED=0
  NO_ENTITY=0
  REJECTED=0
  FAILED=0
  TOTAL=0

  # the suites may have subdirectories
  for f in $(find "$dir" -name '*.vhd*' | sort); do
    TOTAL=$((TOTAL+1))
    local name
    name=${f#"$dir/"}

    local stage class
    run_parser "$f"
    stage=parser
    if [ "$STAGE_RESULT" = ok ]; then
      PARSED=$((PARSED+1))
      run_typecheck "$f"
      stage="type checker"
    fi

    case "$STAGE_RESULT" in
      ok) TYPECHECKED=$((TYPECHECKED+1)); class=ok;;
      none) NO_ENTITY=$((NO_ENTITY+1)); class=ok;;
      rejected) REJECTED=$((REJECTED+1)); class=rejected;;
      *) FAILED=$((FAILED+1)); class=fail; echo "FAILED: $suite/$name: $stage: $MESSAGE";;
    esac

    if [ -n "$REPORT" ]; then
      RESULT_ROWS+="<tr class=\"$class\"><td>$suite</td><td>$name</td><td>$stage</td><td>$(echo "$MESSAGE" | html_escape)</td></tr>"$'\n'
    fi
  done

  CRASHES=$((CRASHES+FAILED))
}

status=0

# compares a count with its baseline; "-" means no baseline
check_baseline()
{
  local what=$1 count=$2 baseline=$3
  [ "$baseline" = "-" ] && return
  if [ "$count" -lt "$baseline" ]; then
    echo "FAILED: fewer tests $what than the baseline"
    status=1
  elif [ "$count" -gt "$baseline" ]; then
    echo "NOTE: more tests $what than the baseline; raise it in baseline.txt"
  fi
}

while read -r suite parse_baseline typecheck_baseline; do
  [ -z "$suite" ] && continue
  case "$suite" in \#*) continue;; esac

  run_suite "$suite"
  echo "$suite: $PARSED of $TOTAL accepted by the parser (baseline $parse_baseline), $TYPECHECKED type checked (baseline $typecheck_baseline), $NO_ENTITY without an entity, $REJECTED rejected, $FAILED crashed or timed out"
  SUMMARY_ROWS+=("<tr><td>$suite</td><td>$TOTAL</td><td>$PARSED</td><td>$parse_baseline</td><td>$TYPECHECKED</td><td>$typecheck_baseline</td><td>$NO_ENTITY</td><td>$REJECTED</td><td>$FAILED</td></tr>")

  check_baseline "accepted by the parser" "$PARSED" "$parse_baseline"
  check_baseline "type checked" "$TYPECHECKED" "$typecheck_baseline"
done < "$BASELINE"

if [ "$CRASHES" -gt 0 ]; then
  echo "FAILED: $CRASHES crashes or timeouts"
  status=1
fi

if [ -n "$REPORT" ]; then
  VERSION=$("$EBMC" --version 2>/dev/null | head -1 | html_escape)
  VESTS_COMMIT=$(git -C "$VESTS_DIR" rev-parse --short HEAD 2>/dev/null || echo unknown)
  DATE=$(date -u +"%Y-%m-%d %H:%M UTC")

  cat > "$REPORT" <<EOF
<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>EBMC VHDL front-end: VESTs VHDL-93</title>
<style>
  :root { color-scheme: light dark; }
  body { font-family: -apple-system, system-ui, sans-serif; margin: 2rem auto;
         max-width: 60rem; padding: 0 1rem; line-height: 1.5; }
  h1 { margin-bottom: 0.25rem; }
  .meta { color: #666; font-size: 0.9rem; margin-bottom: 1.5rem; }
  table { border-collapse: collapse; width: 100%; margin-bottom: 2rem; }
  th, td { text-align: left; padding: 0.35rem 0.75rem; border-bottom: 1px solid #ddd; }
  th { position: sticky; top: 0; background: Canvas; }
  tr.ok td:last-child { color: #1a7f37; }
  tr.rejected td:last-child { color: #9a6700; }
  tr.fail td:last-child { color: #cf222e; }
</style>
</head>
<body>
<h1>VESTs VHDL-93: parser and type checker</h1>
<p class="meta">
  $VERSION &middot; VESTs at ghdl/ghdl@$VESTS_COMMIT &middot; $DATE
</p>
<p>
  The VHDL front-end is run over the tests of
  <a href="$VESTS_URL/tree/$VESTS_COMMIT/testsuite/vests/vhdl-93">VESTs</a>
  (Vhdl tESTs, University of Cincinnati / Clifton Labs) for
  IEEE 1076-1993, with <code>--$VHDL_STD</code>, in two stages:
  a test is accepted by the parser when
  <code>ebmc --show-parse</code> succeeds, and type checked when
  <code>ebmc --top &lt;entity&gt; --show-symbol-table</code> succeeds for
  every entity in it. Synthesis is not exercised: the tests are
  simulation testbenches rather than RTL designs. The non-compliant tests
  are mostly semantic errors, some of which the type checker detects.
  Crashes, errors without a source location and timeouts are reported
  separately.
</p>
<h2>Summary</h2>
<table>
<tr><th>Suite</th><th>Tests</th><th>Parsed</th><th>Baseline</th><th>Type checked</th><th>Baseline</th><th>No entity</th><th>Rejected</th><th>Crashed or timed out</th></tr>
$(printf '%s\n' "${SUMMARY_ROWS[@]}")
</table>
<h2>Results</h2>
<table>
<tr><th>Suite</th><th>Test</th><th>Stage</th><th>Result</th></tr>
$RESULT_ROWS
</table>
</body>
</html>
EOF
  echo "report written to $REPORT"
fi

exit $status
