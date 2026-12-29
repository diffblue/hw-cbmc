// Covergroups (19.5): explicit bins, arrays of bins, the distribution of
// values among a fixed number of bins, open ranges, with filters.
module top;
  logic clk = 0;
  logic [3:0] a;
  bit [2:0] b;

  covergroup cg @(posedge clk);
    // 19.5.1: zero = {0}; low[0] = {1,2}, low[1] = {3,4,5} (5 values in 2
    // bins: 2 each, the remaining value in the last bin); mid[] has a bin
    // for each of 6, 7, 8; high = {9..15} ($ is the largest value).
    ca : coverpoint a {
      bins zero = {0};
      bins low[2] = {[1:5]};
      bins mid[] = {[6:8]};
      bins high = {[9:$]};
    }
    // fixed[4] = {[1:10], 1, 4, 7}: 13 values, 3 per bin, the last bin has
    // the 4 remaining ones: <1,2,3> <4,5,6> <7,8,9> <10,1,4,7>.
    cf : coverpoint a {
      bins fixed[4] = {[1:10], 1, 4, 7};
    }
    // with (19.5.1.1): even[] has a bin for each of 0, 2, 4, 6; odd3[3] gets
    // 1, 3, 5, 7 distributed: <1> <3> <5,7>; pick = {5, 6, 7}.
    cb : coverpoint b {
      bins even[] = {[0:7]} with (item % 2 == 0);
      bins odd3[3] = {[0:7]} with (item % 2 == 1);
      bins pick = cb with (item > 4);
    }
  endgroup

  cg g = new;
  int cov, tot;
  real r;

  task show(string what);
    r = g.get_inst_coverage(cov, tot);
    $display("%s: %0.2f%% (%0d/%0d)", what, r, cov, tot);
    r = g.ca.get_inst_coverage(cov, tot);
    $display("  ca: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = g.cf.get_inst_coverage(cov, tot);
    $display("  cf: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = g.cb.get_inst_coverage(cov, tot);
    $display("  cb: %0.2f%% (%0d/%0d)", r, cov, tot);
  endtask

  always #5 clk = ~clk;

  initial begin
    // nothing sampled: ca 0/7, cf 0/4, cb 0/8 -> 0%
    show("start");
    // a = 0, b = 0: ca.zero; cf: none; cb.even[0]
    a = 0; b = 0; @(negedge clk);
    // ca 1/7 = 14.29, cf 0/4 = 0, cb 1/8 = 12.5: (14.29 + 0 + 12.5)/3 = 8.93
    show("a=0 b=0");
    // a = 5: ca.low[1], cf.fixed[1]; b = 7: cb.odd3[2], cb.pick
    a = 5; b = 7; @(negedge clk);
    // ca 2/7 = 28.57, cf 1/4 = 25, cb 3/8 = 37.5: mean 30.36
    show("a=5 b=7");
    // a = 1: ca.low[0], cf.fixed[0] and cf.fixed[3]; b = 6: even[6], pick
    a = 1; b = 6; @(negedge clk);
    // ca 3/7 = 42.86, cf 3/4 = 75, cb 4/8 = 50: mean 55.95
    show("a=1 b=6");
    // a = 7: ca.mid[7], cf.fixed[2] and fixed[3]; a = 12: ca.high, cf: none
    a = 7; b = 6; @(negedge clk);
    a = 12; b = 6; @(negedge clk);
    // ca 5/7 = 71.43, cf 4/4 = 100, cb 4/8 = 50: mean 73.81
    show("end");
    $finish;
  end
endmodule
