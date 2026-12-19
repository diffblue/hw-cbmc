#!/bin/sh
# Regression tests for svtype.  Run after `lake build` (from any directory).
#   tests/*.sv, tests/*.v         must be accepted (exit 0, SelfRule validated)
#   tests/errors/*.sv, *.v        must be rejected with the message in *.expected
#   tests/options/                command-line options
#   tests/parse/*.sv              must be accepted; with a NAME.expected, the
#                                 output of --show-parse must equal it
cd "$(dirname "$0")/.." || exit 2
B=.lake/build/bin/svtype
[ -x $B ] || { echo "$B not found: run lake build first"; exit 2; }
fail=0
tmp=$(mktemp -d) || exit 2
trap 'rm -rf "$tmp"' EXIT
err=$tmp/err
out=$tmp/out
for f in tests/*.sv tests/*.v; do
  if ! $B --stats "$f" >/dev/null 2>$err; then
    echo "FAIL (rejected): $f"; cat $err; fail=1
  fi
done
for f in tests/errors/*.sv tests/errors/*.v; do
  $B "$f" >/dev/null 2>$err
  code=$?
  if [ $code -ne 1 ] || ! cmp -s $err "${f%.*}.expected"; then
    echo "FAIL (exit $code): $f"; diff "${f%.*}.expected" $err; fail=1
  fi
done
# expect OPTIONS... -- LINES...: svtype with OPTIONS on tests/options/top.sv
# prints each of LINES
expect() {
  opts=""
  while [ "$1" != "--" ]; do opts="$opts $1"; shift; done
  shift
  $B $opts tests/options/top.sv >$out 2>&1
  for l in "$@"; do
    if ! grep -qxF -- "$l" $out; then
      echo "FAIL: svtype$opts: missing '$l'"; cat $out; fail=1
    fi
  done
}
expect -I tests/options/inc -- "  var v : logic [3:0]" "  var t : logic" "  var w : logic [1:0]"
expect +incdir+tests/options/inc -P N=12 -P top.T=byte -DW=5 -- \
  "  var v : logic [11:0]" "  var t : byte" "  var w : logic [4:0]"
expect --incdir tests/options/inc --define W=7 --parameter N=2+3 -- \
  "  var v : logic [4:0]" "  var w : logic [6:0]"
expect -Itests/options/inc -P M=1 -- \
  "-P M:1:1: error: no top-level module has a parameter 'M'"
expect -I tests/options/inc -P other.N=1 -- \
  "-P other.N:1:1: error: 'other' is not a top-level module (parameter override other.N)"
expect -- "tests/options/top.sv:1:1: preprocessor error: cannot open include file 'w.svh'"
expect --1800-2017 --1800-2023 -- "error: more than one Verilog standard given on the command line"
expect -I tests/options/inc --1364-2005 -- \
  "tests/options/top.sv:2:46: syntax error: expected ')' (found identifier 'T')"
# a module with a parameter without a default is only a top-level module
# with -P (6.20.2, 23.3.1)
$B -P N=6 tests/options/nodefault.sv >$out 2>&1
grep -qxF -- "  port output v : logic [5:0]" $out || { echo "FAIL: svtype -P N=6 tests/options/nodefault.sv"; cat $out; fail=1; }
$B tests/options/nodefault.sv >$out 2>&1
grep -qxF -- "tests/options/nodefault.sv:3:34: type error in module 'nodefault': no top-level module: 'nodefault' is not instantiated, and it is not implicitly instantiated because its parameter 'N' has no default value; give the value with -P (6.20.2, 23.3.1)" $out ||
  { echo "FAIL: svtype tests/options/nodefault.sv"; cat $out; fail=1; }
# --show-parse: the parse tree before elaboration (parser/Show.lean)
expect -I tests/options/inc --show-parse -- \
  "  (params (param _ (implicit _) (dcl N (udims) (num 4))) (type_param _ T (vec logic _)))" \
  "  (var _ _ (packed (vec logic _) (r (- (id N) (num 1)) (num 0))) (dcl v (udims) _))" \
  "  (var _ _ (named T (params)) (dcl t (udims) _))"
# --show-types: types and parameter values with source positions
$B --show-types tests/param_implicit.sv >$out 2>&1
for l in "P	tests/param_implicit.sv:11:13	P1	E	3 u 4 logic [2:0]	3'b000" \
         "P	tests/param_implicit.sv:15:13	P5	E	32 u 4 logic [31:0]	32'b00000000000000000000000000000000"; do
  grep -qxF -- "$l" $out || { echo "FAIL: svtype --show-types tests/param_implicit.sv: missing '$l'"; fail=1; }
done
$B --show-types tests/cond_states.sv >$out 2>&1
for l in "T	tests/cond_states.sv:17:15	cond	0	E	2 u 2 enum e_t	2 u 2 enum e_t" \
         "T	tests/cond_states.sv:17:11	name	0	E	2 u 2 enum e_t	2 u 2 enum e_t"; do
  grep -qxF -- "$l" $out || { echo "FAIL: svtype --show-types tests/cond_states.sv: missing '$l'"; fail=1; }
done
# tree: FILE -- LINES...: svtype --show-parse FILE prints each of LINES
tree() {
  f=$1; shift; shift
  $B --show-parse "$f" >$out 2>&1
  for l in "$@"; do
    if ! grep -qxF -- "$l" $out; then
      echo "FAIL: svtype --show-parse $f: missing '$l'"; cat $out; fail=1
    fi
  done
}
tree tests/parse/trees.sv -- \
  "    (= (id z) (& (id a) (id b)) (@ (ev _ (id q)))))" \
  "    (= (id z) (+ (id a) (id b)) (# (id d))))" \
  "      (param local (implicit _) (dcl p (udims) (num 1))))" \
  "    _)" \
  "  (var _ _ (atom byte _) (dcl e (udims) _))" \
  "  (assign _ (= (id y) (+ (u- (u- (id a))) (u~& (id b))))))"
tree tests/parse/sva_let.sv -- \
  "  (let eq (ports (let_port _ x _) (let_port (atom int _) y (num 1))) (== (id x) (id y)))" \
  "  (sequence s (ports) _ (sva_locals (var _ _ (atom int _) (dcl v (udims) (num 0))) (## (match_items (id a) (assign_expr += (id v) (id d)) (sys \$display (id v))) (sr (num 1)) (first_match (match_items (id b) (post++ (id v)))))))" \
  "      (concurrent expect _ (@ (ev posedge (id clk))) _ (id s)"
for f in tests/parse/*.sv; do
  $B --stats "$f" >/dev/null 2>$err || { echo "FAIL (rejected): $f"; cat $err; fail=1; }
  if [ -f "${f%.sv}.expected" ]; then
    $B --show-parse "$f" >$out 2>&1
    cmp -s $out "${f%.sv}.expected" ||
      { echo "FAIL: svtype --show-parse $f"; diff "${f%.sv}.expected" $out; fail=1; }
  fi
done
# elaboration: FILE -- LINES...: svtype FILE prints each of LINES
elab() {
  f=$1; shift; shift
  $B "$f" >$out 2>&1
  for l in "$@"; do
    if ! grep -qxF -- "$l" $out; then
      echo "FAIL: svtype $f: missing '$l'"; cat $out; fail=1
    fi
  done
}
# instances of UDPs declared after the module (Rewrite.udpInstItem)
elab tests/udp_later.sv -- \
  "  mux2" "    instance u1" "  dff" "    delay" "      literal 2 : logic signed [31:0]" \
  "    instance u3" "      range" "        instance u4"
# values of constant system functions and functions
$B --show-types tests/consteval_sysfuns.sv >$out 2>&1
for l in "C1	E	32 s 2 int	32'b00000000000000000000000000000011" \
         "C2	E	32 s 2 int	32'b00000000000000000000000000000010" \
         "U0	E	32 s 2 int	32'b00000000000000000000000000000000" \
         "U2	E	32 s 2 int	32'b00000000000000000000000000000010" \
         "G	E	32 s 2 int	32'b00000000000000000000000000001100"; do
  grep -qF -- "$l" $out || { echo "FAIL: svtype --show-types tests/consteval_sysfuns.sv: missing '$l'"; fail=1; }
done
# --quiet: no tree, only the errors
$B --quiet tests/options/nodefault.sv -P N=6 >$out 2>&1 && [ ! -s $out ] ||
  { echo "FAIL: svtype --quiet prints output"; cat $out; fail=1; }
$B --quiet --show-types tests/param_implicit.sv >$out 2>&1 && [ ! -s $out ] ||
  { echo "FAIL: svtype --quiet --show-types prints output"; cat $out; fail=1; }
$B --quiet tests/errors/$(ls tests/errors | grep '\.sv$' | head -1) >/dev/null 2>$out
[ $? -eq 1 ] && [ -s $out ] || { echo "FAIL: svtype --quiet does not report an error"; fail=1; }
# scaling: 20,000 declarations, enum names, case items and instances,
# and a 2,000-arm else-if chain, are elaborated and printed in a few
# seconds; quadratic elaboration or printing would take minutes
big=$tmp/big.sv
awk 'BEGIN {
  n = 20000
  print "module leaf(input logic a, output logic b); assign b = a; endmodule"
  print "module big;"
  for (i = 0; i < n; i++) printf "  logic [3:0] v%d;\n", i
  printf "  typedef enum {"; for (i = 0; i < n; i++) printf "%sE%d", (i ? ", " : ""), i; print "} e_t;"
  for (i = 0; i < n; i++) printf "  wire w%d; leaf u%d(v0[0], w%d);\n", i, i, i
  print "  int x, y;"
  print "  initial begin"
  print "    case (x)"; for (i = 0; i < n; i++) printf "      %d: y = %d;\n", i, i; print "    endcase"
  print "    if (x == 0) y = 0;"; for (i = 1; i < 2000; i++) printf "    else if (x == %d) y = %d;\n", i, i
  print "  end"
  print "endmodule"
}' >$big
timeout 60 $B $big >/dev/null 2>$err || { echo "FAIL: svtype on a large design (timeout or error)"; cat $err; fail=1; }
if [ $fail -eq 0 ]; then echo "all tests passed"; else echo "some tests FAILED"; fi
exit $fail
