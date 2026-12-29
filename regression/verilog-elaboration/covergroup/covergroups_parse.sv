// The syntax of covergroups (A.2.11), with block event expressions, also
// what is parsed but not supported by the elaboration: function
// declarations in a cross.  'matches' binds tighter than '&&' and '||'
// (A.10, footnote 24), and its operand may be '$' (19.6.1.2).  The parse
// trees are checked in run.sh (svtype --show-parse).
module top;
  logic clk;
  logic [3:0] a, b;
  task t; endtask
  function void f; endfunction

  covergroup blk @@(begin t or end f or begin top.t);
    coverpoint a;
  endgroup

  covergroup cg (ref logic [3:0] v, input int n = 2) @(posedge clk iff a[0]);
    option.at_least = n;
    type_option.weight = 2;
    [1:0] ca : coverpoint a[1:0] iff (b != 0) {
      wildcard bins w[] = {4'b1??0, [2:$]} with (item > n) iff (clk);
      illegal_bins i[3] = ca with (item < 2);
      ignore_bins s = v;
      bins t[] = (1, [2:3] => 4 [* 2] => 5 [-> 1:2] => 6 [= 3]), (7 => 8);
      bins d[] = default;
      bins q = default sequence iff (clk);
      option.weight = 3;
    }
    cb : coverpoint b;
    x : cross ca, cb iff (clk) {
      function CrossQueueType pick(int lim);
        pick.push_back('{1, 2});
      endfunction
      bins s1 = binsof(ca.w) intersect {1, [2:3]} && !binsof(cb) || (binsof(cb.auto));
      bins s2 = x with (ca + cb < 3) matches 2;
      bins s3 = binsof(ca) with (ca > 1) iff (clk);
      ignore_bins s4 = pick(3) matches 1;
      illegal_bins s5 = '{ '{0, 0} };
      bins s6 = x with (ca > cb) matches $ && binsof(cb);
      bins s7 = pick(1) matches 2 || binsof(ca) with (ca == 0) matches 1 + 1 && binsof(cb);
      type_option.goal = 10;
    }
  endgroup : cg
endmodule
