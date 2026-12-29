// Covergroups (Clause 19, A.2.11): declarations in every scope, coverage
// events, options, coverpoints with all kinds of bins, crosses with bins
// selections, covergroup handles and the built-in methods.

// in the compilation unit
covergroup unit_cg (ref logic [3:0] v, input int lim = 3) @(v);
  coverpoint v { bins lo = {[0:lim]}; bins hi = {[lim+1:$]}; }
endgroup : unit_cg

package pkg;
  typedef enum {IDLE, RUN, DONE} state_t;
  // sampled by sample() with arguments
  covergroup pkg_cg (int max) with function sample (state_t s, bit [7:0] d, bit ok);
    option.per_instance = 1;
    option.comment = "a covergroup of a package";
    type_option.merge_instances = 1;
    cs : coverpoint s iff (ok);
    cd : coverpoint d { bins small_d = {[0:max]}; bins others = default; }
    sd : cross cs, cd;
  endgroup
endpackage

interface bus_if (input logic clk);
  logic [1:0] cmd;
  logic valid;
  covergroup cmd_cg @(posedge clk iff valid);
    coverpoint cmd;
  endgroup
  cmd_cg cov = new;
endinterface

program prog (input logic clk);
  int n;
  covergroup prog_cg @(posedge clk);
    coverpoint n { bins some[4] = {[0:99]}; }
  endgroup
  prog_cg c = new;
endprogram

class Txn;
  rand bit [3:0] addr;
  bit [7:0] data;
  bit write;
  local bit [1:0] hidden;
  const int limit;
  static const int MAX = 9;
  // embedded covergroups (19.4): properties of anonymous covergroup types
  covergroup cov;
    coverpoint addr;
    coverpoint write;
    // a local property, and constants of the class in bins (19.5)
    coverpoint hidden { bins h = {[0:limit]}; bins m = {MAX} iff (write); }
    aw : cross addr, write;
  endgroup
  covergroup with_args (int n, ref bit trigger) @(posedge trigger);
    coverpoint data { bins b[] = {[0:n]}; }
  endgroup
  function new(ref bit t);
    limit = 2;
    cov = new;
    with_args = new(7, t);
  endfunction
  function void record();
    cov.sample();
    if (cov.get_inst_coverage() > 50.0) cov.stop();
  endfunction
endclass

module top;
  import pkg::*;
  logic clk, rst;
  logic [3:0] a, b;
  logic signed [7:0] s;
  bit [2:0] x, y, z;
  state_t st;
  int q[$] = '{1, 2, 3};
  localparam int arr[3] = '{4, 5, 6};
  localparam real reals[2] = '{1.0, 2.0};
  // a function for the expressions of bins (19.5): input and const ref
  // arguments only
  function automatic int twice(input int i, const ref int j);
    return 2 * i + j;
  endfunction

  // options at every level (19.7)
  covergroup opts @(posedge clk);
    option.name = "opts";
    option.weight = 2;
    option.goal = 90;
    option.comment = "comment";
    option.at_least = 2;
    option.auto_bin_max = 16;
    option.cross_num_print_missing = 1;
    option.detect_overlap = 1;
    option.per_instance = 1;
    option.get_inst_coverage = 1;
    type_option.weight = 3;
    type_option.goal = 80;
    type_option.comment = "type";
    type_option.strobe = 1;
    type_option.merge_instances = 1;
    type_option.distribute_first = 1;
    ca : coverpoint a {
      option.weight = 1;
      option.goal = 70;
      option.comment = "point";
      option.at_least = 1;
      option.auto_bin_max = 4;
      option.detect_overlap = 0;
      type_option.weight = 2;
      type_option.goal = 60;
      type_option.comment = "point type";
    }
    cb : coverpoint b;
    ab : cross ca, cb {
      option.weight = 1;
      option.goal = 50;
      option.comment = "cross";
      option.at_least = 3;
      option.cross_num_print_missing = 2;
      type_option.weight = 2;
      type_option.goal = 40;
      type_option.comment = "cross type";
    }
  endgroup

  // coverpoints (19.5): labels, types, guards, every kind of bins
  // the expressions of bins use constants and the arguments that are not
  // ref arguments (19.5)
  covergroup points (int lo, int hi, ref logic [3:0] r, input int q[$] = '{1, 2})
      @(posedge clk or negedge rst);
    coverpoint a;                             // the name is 'a'
    coverpoint a + b;                         // no name
    sum : coverpoint a + b iff (!rst);
    bit [1:0] low2 : coverpoint a[1:0];       // with a type
    signed [3:0] sg : coverpoint a;           // with an implicit type
    [2:0] imp : coverpoint b;
    state_t e : coverpoint st { bins idle = {IDLE}; bins busy = {RUN, DONE}; }
    cr : coverpoint r iff (rst !== 1'b1) {
      bins one = {1};
      bins several = {2, 3, [5:7]};
      bins from_lo = {[lo:hi]};
      bins open_hi = {[12:$]};
      bins open_lo = {[$:1]};
      bins each[] = {[8:11]};
      bins fixed[3] = {[0:15]};
      bins sized[lo + 1] = {[0:15]};
      bins filtered[] = {[0:15]} with (item % 3 == 0);
      bins filt2[2] = {[0:15]} with (item > lo && item < hi) iff (!rst);
      bins self = cr with (item[0]);
      bins from_q[] = q;
      bins from_arr = arr;
      bins from_paren = (arr);
      bins from_reals[] = reals;
      bins real_vals = {1.0, [2.5:4.5]};
      bins fn = {$clog2(hi) + $bits(lo)};
      bins fn2[] = {[0:twice(1, lo)]} with (item < twice(lo, hi));
      wildcard bins wc = {4'b1?0?};
      wildcard bins wx[] = {4'bx1z0};
      bins guarded = {4} iff (a > b);
      ignore_bins ig = {13};
      ignore_bins igs[] = {[14:15]};
      illegal_bins bad = {9} iff (rst);
      bins others = default;
      bins each_other[] = default;
      bins some_others[lo + 2] = default;
    }
    ct : coverpoint b {
      bins t1 = (0 => 1);
      bins t2 = (0 => 1 => 2), (3 => 4);
      bins t3 = (1, 2 => 3, [4:6] => 7);
      bins t4[] = (1, 2 => 3, 4);
      bins t5 = (5 [* 3]);
      bins t6 = (5 [* 2:4] => 6);
      bins t7 = (1 => 2 [-> 2] => 3);
      bins t8 = (1 => 2 [= 1:2] => 3);
      bins t9[] = (6 [* 2] => 7);
      wildcard bins tw = (4'b00?? => 4'b11??);
      ignore_bins ti = (8 => 9);
      illegal_bins tb = (9 => 8) iff (rst);
      illegal_bins rest = default;
      bins rest_seq = default sequence;
      illegal_bins bad_seq = default sequence iff (rst);
    }
    cs : coverpoint s {
      bins neg = {[$:-1]};
      bins zero = {0};
      bins pos = {[1:$]};
    }
  endgroup

  // crosses (19.6)
  covergroup crosses with function sample (bit [2:0] u, input bit [2:0] w = 0);
    cx : coverpoint x { bins lo = {[0:3]}; bins hi[] = {[4:7]}; }
    cy : coverpoint y;
    cu : coverpoint u + w;
    cross cx, cy;                             // no name
    xy : cross cx, cy iff (!rst) {
      bins a1 = binsof(cx);
      bins a2 = binsof(cx.lo);
      bins a3 = binsof(cx) intersect {[0:1], 5};
      bins a4 = !binsof(cy) intersect {0};
      bins a5 = binsof(cx.hi) && binsof(cy) intersect {[2:3]};
      bins a6 = binsof(cx.lo) || binsof(cy) intersect {7} iff (rst);
      bins a7 = (binsof(cx.lo) || binsof(cx.hi)) && !binsof(cy) intersect {1};
      bins a8 = binsof(cx) with (cx + cy > 3);
      bins a9 = xy with (cx < cy);
      bins a10 = xy;
      // matches binds tighter than && and || (A.10, footnote 24)
      bins a11 = xy with (cx + cy < 9) matches 3;
      bins a12 = xy with (cx != cy) matches $ && binsof(cx.lo);
      bins a13 = binsof(cy) intersect {1} || binsof(cx) with (cx > cy) matches 2 + 1 && binsof(cy);
      // A.2.11: cross_body_item ::= bins_selection_or_option ; in { cross_body_item ; }
      bins a14 = binsof(cx.lo);;
      // cross set expressions (19.6.1.4): queues of CrossValType elements,
      // with the implicit typedefs of the cross (19.6.1.3)
      bins s1 = '{ '{1, 2}, '{3, 4} };
      bins s2 = '{ '{0, 0}, '{1, 0} } matches 2;
      bins s3 = CrossQueueType'{ CrossValType'{cx: 5, cy: 6} } matches $ || binsof(cx.lo);
      ignore_bins i1 = binsof(cy) intersect {6};
      illegal_bins i2 = binsof(cx.hi) && binsof(cy) intersect {5} iff (rst);
    }
    xz : cross x, z, cu;                      // implicit coverpoints x and z
    three : cross cx, cy, z;
  endgroup

  // generate (27): a covergroup in each block
  for (genvar i = 0; i < 2; i++) begin : g
    covergroup gen_cg @(posedge clk);
      coverpoint a { bins nth = {i}; }
    endgroup
    gen_cg c = new;
  end

  // handles (19.3): declarations, construction, null, arrays, arguments
  opts o = new;
  points p1 = new(1, 4, a), p2;
  crosses x1;
  pkg_cg pc;
  pkg::pkg_cg pc2 = new(10);
  unit_cg u = new(b), u2 = new(a, 5);
  opts list[2];
  points queue[$];
  Txn t;
  bit trig;
  real r;
  int covered, total;
  string name;

  function automatic real coverage_of(opts h);
    if (h == null) return 0.0;
    return h.get_inst_coverage();
  endfunction

  task automatic sample_all(crosses c, bit [2:0] u);
    c.sample(u);
    c.sample(u, 3'd1);
    c.sample(.u(u), .w(3'd2));
  endtask

  initial begin
    p2 = new(.lo(0), .hi(9), .r(b));
    x1 = new();
    pc = new(100);
    if (p2 != null && x1 != null) p2 = p1;
    list[0] = o;
    list[1] = new;
    queue.push_back(p1);
    t = new(trig);
    t.record();
    // the built-in methods (19.8)
    pc.sample(RUN, 8'd3, 1'b1);
    sample_all(x1, 3'd2);
    o.sample();
    r = o.get_coverage();
    r = o.get_coverage(covered, total);
    r = o.get_inst_coverage();
    r = o.get_inst_coverage(covered, total);
    r = opts::get_coverage();
    r = opts::get_coverage(covered, total);
    r = pkg_cg::get_coverage();
    r = o.ca.get_coverage() + o.ab.get_inst_coverage(covered, total);
    r = t.cov.addr.get_coverage() + t.cov.aw.get_inst_coverage();
    r = coverage_of(list[1]);
    o.set_inst_name("first");
    o.set_inst_name({"inst_", name});
    o.stop(); o.start();
    o.ca.stop(); o.ca.start();
    o.ab.stop(); o.ab.start();
    // options of instances and of types (19.7, 19.7.1)
    o.option.at_least = 3;
    o.option.comment = "set after the construction";
    o.option.weight = o.option.weight + 1;
    o.ca.option.weight = 5;
    o.ab.option.at_least = o.option.at_least;
    name = o.option.name;
    covered = o.option.goal + o.ca.option.auto_bin_max + o.ab.option.cross_num_print_missing;
    opts::type_option.weight = 2;
    opts::type_option.comment = "all instances";
    opts::ca::type_option.weight = 4;
    opts::ab::type_option.goal = 30;
    total = opts::type_option.goal + o.type_option.weight + opts::ca::type_option.goal;
    // the system functions and tasks of 19.9
    r = $get_coverage();
    $set_coverage_db_name("coverage.db");
    $load_coverage_db("coverage.db");
    if ($get_coverage() >= 100.0) $display("covered");
  end
endmodule
