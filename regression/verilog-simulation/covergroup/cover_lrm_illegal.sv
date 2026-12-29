// Covergroups (19.5.6): an illegal value or transition is a run-time
// error (exit code 3, the message is in cover_lrm_illegal.stderr).
// Illegal bins take precedence over any other bins: the error is issued
// although the value is also in an ignored bin and in another bin.
module top;
  bit [3:0] b;
  covergroup cg3 with function sample();
    coverpoint b
    {
      illegal_bins bad_vals = {1,2,3};
      illegal_bins bad_trans = (4=>5=>6);
      ignore_bins ig = {3, 9};
      bins all = {[0:15]};        // without 1, 2, 3 and 9
    }
  endgroup
  cg3 g = new;
  int cov, tot;
  real r;
  initial begin
    // an illegal value has no effect on a transition that includes it,
    // and 4=>5 is not the illegal transition
    b = 4; g.sample(); b = 5; g.sample(); b = 9; g.sample();
    r = g.get_inst_coverage(cov, tot);
    $display("%0.0f %0d/%0d", r, cov, tot);   // 100 1/1
    b = 3; g.sample();            // illegal, although it is ignored too
    $display("not reached");
  end
endmodule
