// Covergroups: the coverage report of svsim --coverage (cover_report.args)
// with the hit counts of the bins.
module top;
  logic [1:0] a;
  bit b;

  covergroup cg with function sample();
    ca : coverpoint a {
      bins lo = {0};
      bins mid = {1};
      ignore_bins ig = {3};
      bins others = default;      // the value 2
    }
    cb : coverpoint b;
    // the cross products of {lo, mid} and {auto[0], auto[1]}: lo0 has
    // <lo,auto[0]>, the other 3 are automatic cross bins
    ab : cross ca, cb {
      bins lo0 = binsof(ca.lo) && binsof(cb) intersect {0};
    }
  endgroup

  cg g1 = new, g2 = new;

  task automatic put(cg g, logic [1:0] x, bit y);
    a = x; b = y; g.sample();
  endtask

  initial begin
    g1.set_inst_name("first");
    g2.set_inst_name("second");
    // first: ca lo 2, mid 1, ig 1, others 1: 2/2; cb auto[0] 3, auto[1] 2:
    // 2/2; ab lo0 2, <mid,auto[1]> 1 (the samples with a = 2 and a = 3 hit
    // no bin of ca that is crossed): 2/4.  (100 + 100 + 50)/3 = 83.33 (6/8)
    put(g1, 0, 0); put(g1, 0, 0); put(g1, 1, 1); put(g1, 2, 0); put(g1, 3, 1);
    // second: ca mid 1/2; cb auto[0] 1/2; ab <mid,auto[0]> 1/4:
    // (50 + 50 + 25)/3 = 41.67 (3/8)
    put(g2, 1, 0);
    // the type: (83.33 + 41.67)/2 = 62.50 (9/16)
  end
endmodule
