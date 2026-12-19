#!/bin/sh
# Regression tests for svtype.  Run from lean/systemverilog after `lake build`.
#   tests/*.sv, tests/*.v         must be accepted (exit 0, SelfRule validated)
#   tests/errors/*.sv, *.v        must be rejected with the message in *.expected
#   tests/options/                command-line options
B=.lake/build/bin/svtype
fail=0
err=/tmp/svtype_err.$$
out=/tmp/svtype_out.$$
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
expect -- "tests/options/top.sv:1:1: preprocessor error: include file \`w.svh' not found"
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
# constant evaluation: array queries (20.7), pattern keys (10.9), inside (11.4.13)
$B --show-types tests/const_queries.sv >$out 2>&1
for l in "P	tests/const_queries.sv:11:18	D	E	32 s 2 int	32'b00000000000000000000000000000011" \
         "P	tests/const_queries.sv:11:38	U	E	32 s 2 int	32'b00000000000000000000000000000010" \
         "P	tests/const_queries.sv:12:18	L2	E	32 s 2 int	32'b00000000000000000000000000000000" \
         "P	tests/const_queries.sv:12:36	H3	E	32 s 2 int	32'b00000000000000000000000000000101" \
         "P	tests/const_queries.sv:12:54	S1	E	32 s 2 int	32'b00000000000000000000000000001000" \
         "P	tests/const_queries.sv:13:18	DT	E	32 s 2 int	32'b00000000000000000000000000000011" \
         "P	tests/const_queries.sv:13:43	S4	E	32 s 2 int	32'b00000000000000000000000000000010" \
         "P	tests/const_queries.sv:13:62	I2	E	32 s 2 int	32'b11111111111111111111111111111111" \
         "P	tests/const_queries.sv:15:18	DS	E	32 s 2 int	32'b00000000000000000000000000000000" \
         "P	tests/const_queries.sv:15:41	DR	E	32 s 2 int	32'b00000000000000000000000000000000" \
         "P	tests/const_queries.sv:17:18	A2E	E	32 s 2 int	32'b00000000000000000000000000000011" \
         "P	tests/const_queries.sv:21:18	OA	E	32 s 2 int	32'b00000000000000000000000000000110" \
         "P	tests/const_queries.sv:21:31	OB	E	32 s 2 int	32'b00000000000000000000000000000110" \
         "P	tests/const_queries.sv:23:18	SAA	E	32 s 2 int	32'b00000000000000000000000000000111" \
         "P	tests/const_queries.sv:23:33	SAB	E	32 s 2 int	32'b00000000000000000000000000000001" \
         "P	tests/const_queries.sv:25:18	O2A	E	32 s 2 int	32'b00000000000000000000000000001000" \
         "P	tests/const_queries.sv:25:33	O2B	E	32 s 2 int	32'b00000000000000000000000000000001" \
         "P	tests/const_queries.sv:25:48	O2N	E	32 s 2 int	32'b00000000000000000000000000001000" \
         "P	tests/const_queries.sv:14:22	X5	E	32 s 4 integer	32'bxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx" \
         "P	tests/const_queries.sv:14:42	X0	E	32 s 4 integer	32'bxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx" \
         "P	tests/const_queries.sv:29:22	XR	E	32 s 4 integer	32'bxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx" \
         "P	tests/const_queries.sv:28:18	I3	E	1 u 2 bit	1'b1" \
         "P	tests/const_queries.sv:28:38	I4	E	1 u 2 bit	1'b0" \
         "T	tests/const_queries.sv:28:23	lit	0	E	32 s 4 logic signed [31:0]	32 s 4 logic signed [31:0]" \
         "T	tests/const_queries.sv:28:33	name	0	E	- - - int unpacked[0:2]	- - - int unpacked[0:2]"; do
  grep -qxF -- "$l" $out || { echo "FAIL: svtype --show-types tests/const_queries.sv: missing '$l'"; fail=1; }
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
  "  (assign _ _ (= (id y) (+ (u- (u- (id a))) (u~& (id b))))))"
$B --stats tests/parse/trees.sv >/dev/null 2>$err || { echo "FAIL (rejected): tests/parse/trees.sv"; cat $err; fail=1; }
tree tests/parse/sva_let.sv -- \
  "  (let eq (ports (let_port _ x _) (let_port (atom int _) y (num 1))) (== (id x) (id y)))" \
  "  (sequence s (ports) _ (sva_locals (var _ _ (atom int _) (dcl v (udims) (num 0))) (## (match_items (id a) (assign_expr += (id v) (id d)) (sys \$display (id v))) (sr (num 1)) (first_match (match_items (id b) (post++ (id v)))))))" \
  "      (concurrent expect _ (@ (ev posedge (id clk))) _ (id s)"
$B --stats tests/parse/sva_let.sv >/dev/null 2>$err || { echo "FAIL (rejected): tests/parse/sva_let.sv"; cat $err; fail=1; }
tree tests/parse/show.sv -- \
  "  (param local (atom int _) (dcl B (udims) (sys \$bits (sys \$type (range (type (vec logic _)) (num 11) (num 3))))))" \
  "  (param local (atom int _) (dcl H (udims) (sys \$high (sys \$type (range (type (vec bit _)) (num 7) (num 2))))))" \
  "  (function automatic (atom int _) f (ports (tfport const_ref (atom int _) (dcl x (udims) _)) (tfport ref (atom int _) (dcl y (udims) _)))" \
  "      (production void add (ports (tfport input (atom int _) (dcl y (udims) _)))" \
  "  (net wire (strength weak0 pull1) (implicit _) _ (dcl w (udims) (num 1'b1)))" \
  "  (net trireg (charge small) (implicit _) _ (dcl t (udims) _))" \
  "  (assign (strength strong0 pull1) _ (= (id w) (num 1'b0)))" \
  "  (net wire _ (implicit _) _ (dcl v (udims) _))" \
  "  (assign _ _ (= (id v) (num 1'b0)))" \
  "  (gate and (strength weak0 highz1) _ (g g _ (id w) (id v) (id v)))" \
  "  (dpi_import DPI-C _ _ function void dpi_f (ports (tfport input (atom int _) (dcl a (udims (r (num 3) (num 0))) _)) (tfport output (packed (vec bit _) (r (num 7) (num 0))) (dcl b (udims (size (num 2))) _)))))"
$B --stats tests/parse/show.sv >/dev/null 2>$err || { echo "FAIL (rejected): tests/parse/show.sv"; cat $err; fail=1; }
tree tests/parse/bind.sv -- \
  "  (bind (id leaf) _ (inst tap (params) (i t_bus (udims) (n. a)))))" \
  "  (bind (id leaf) _ (inst chk (params) (i c0 (udims) (o (id a)) (o (id b)))))" \
  "  (bind (id leaf) (instances (id u1) (. (id top) u2) (index (id arr) (num 0))) (inst chk (params (o (num 1)) (o (type (atom int _)))) (i c1 (udims) (n a (id a)) (n b (id b)))))" \
  "  (bind (index (id arr) (num 1)) _ (inst chk (params (n P (num 2)) (n T (type (atom byte _)))) (i c2 (udims) (n. a) (n. b))))" \
  "  (bind (. (. (id \$root) top) u1) _ (inst chk (params) (i c3 (udims) (.*)) (i c4 (udims) (n a (id a)) (.*))))" \
  "      (bind (. (id top) i) _ (inst tap (params) (i t_gen (udims) (n a (id a))))))" \
  "  (bind (id bus) _ (inst tap (params) (i t_unit (udims (r (num 1) (num 0))) (n a (id a))))))"
$B --stats tests/parse/bind.sv >/dev/null 2>$err || { echo "FAIL (rejected): tests/parse/bind.sv"; cat $err; fail=1; }
# bind directives (23.11) in the typed tree: the directive where it is
# written, and the bound instance in its target unit, with the types of
# the target scope
$B tests/bind.sv >$out 2>&1
for l in "  bind (id counter)" "    instance state_chk s_chk" "  instance limit_chk l_chk" \
         "      ident MAX : int" "      ident tag : logic [3:0]" "  instance state_chk s_chk" \
         "      ident st : logic [1:0]"; do
  grep -qxF -- "$l" $out || { echo "FAIL: svtype tests/bind.sv: missing '$l'"; fail=1; }
done
$B tests/bind_instances.sv >$out 2>&1
for l in "  bind (id leaf) : (. (. (id top) m2) l1), (. (index (. (. (id top) m3) g) (num 0)) l)" \
         "    instance probe p_list" "  instance probe p_list" "  instance probe p_other"; do
  grep -qxF -- "$l" $out || { echo "FAIL: svtype tests/bind_instances.sv: missing '$l'"; fail=1; }
done
# block event expressions of covergroups (19.3): what the names denote
$B tests/covergroup_block_events.sv >$out 2>&1
for l in "      begin (id blk) : named block" "      begin (. (id blk) nested) : named block" \
         "      end (id t) : task" "      begin (. (id t) inner) : named block" "      end (id f) : function" \
         "      begin (. (id h) m) : method m through a handle of class C" "        ident h : class C" \
         "      end (id C::m) : method C::m" "      begin (. (id hd) sf) : method D::sf" \
         "      end (. (id u1) cblk) : named block" "      begin (. (id u1) t2) : task" \
         "      end (. (index (id g) (num 1)) gb) : named block" "      end (. (id bus) ping) : task" \
         "      begin (id loop_body) : named block" \
         "        begin (id m) : method m through a handle of class C" "          ident this : class C"; do
  grep -qxF -- "$l" $out || { echo "FAIL: svtype tests/covergroup_block_events.sv: missing '$l'"; fail=1; }
done
# the bind tests of the Verilog front end of EBMC
# (regression/verilog-elaboration/bind): the same designs are accepted
# and rejected, except bind_too_late1.sv, which is accepted here (the
# order of the elaboration does not matter)
R=../../regression/verilog-elaboration/bind
if [ -d $R ]; then
  for t in bind1 bind2 bind_generate1 bind_generate2 bind_instance_target1 bind_too_late1; do
    $B --stats $R/$t.sv >/dev/null 2>$err || { echo "FAIL (rejected): $R/$t.sv"; cat $err; fail=1; }
  done
  # only the directive of the selected generate block takes effect: the
  # instances of `counter` (at indentation 1)
  $B $R/bind_generate1.sv >$out 2>&1
  grep -qxF -- "  instance observer obs" $out && ! grep -qxF -- "  instance observer obs2" $out ||
    { echo "FAIL: svtype $R/bind_generate1.sv"; fail=1; }
  rejected() {
    $B $R/$1.sv >/dev/null 2>$err
    [ $? -eq 1 ] && grep -qF -- "$2" $err || { echo "FAIL: svtype $R/$1.sv"; cat $err; fail=1; }
  }
  rejected bind_instance_target_not_found1 \
    "bind 'main.no_such_instance': there is no instance 'main.no_such_instance' (23.11)"
  rejected bind_self1 "bind 'main': 'main' cannot be bound into itself"
  rejected bind_target_not_found1 "bind 'no_such_module': the target is not found (23.11)"
fi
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
big=/tmp/svtype_big.$$.sv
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
rm -f $big
rm -f $err $out
[ $fail -eq 0 ] && echo "all tests passed"
exit $fail
