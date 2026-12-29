// Covergroups (19.6.3): an illegal bin of a cross that is hit is a
// run-time error (exit code 3; the message is in
// cover_cross_illegal.stderr).
module top;
  bit [1:0] a, b;
  covergroup cg with function sample();
    ca : coverpoint a;
    cb : coverpoint b;
    ab : cross ca, cb {
      illegal_bins both3 = binsof(ca) intersect {3} && binsof(cb) intersect {3};
    }
  endgroup
  cg g = new;
  int cov, tot;
  real r;
  initial begin
    a = 3; b = 0; g.sample();
    r = g.ab.get_inst_coverage(cov, tot);
    $display("%0.2f %0d %0d", r, cov, tot);     // 1 of 15 cross bins: 6.67
    a = 3; b = 3; g.sample();
    $display("not reached");
  end
endmodule
