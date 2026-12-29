// Covergroups (19.5.3): N = min(2^M, auto_bin_max) automatic bins;
// auto_bin_max = 0 makes no bins (the coverpoint then has a zero
// denominator, 19.11.1); a negative value is an error (exit code 3, the
// message is in cover_err_auto_bin_max.stderr).
module top;
  bit [1:0] a;
  covergroup cg (int n) with function sample();
    coverpoint a { option.auto_bin_max = n; }
  endgroup
  cg g0 = new(0);
  cg g1;
  int covered, total;
  real r;
  initial begin
    r = g0.get_inst_coverage(covered, total);
    $display("%0.1f %0d/%0d", r, covered, total);     // 0.0 0/0
    g1 = new(-1);
    $display("not reached");
  end
endmodule
