// Covergroups: the example of 19.6.3 (illegal cross products).  The
// run-time error is in cover_lrm_cross_illegal.stderr (exit code 3).
module top;
  bit [1:0] x, y;

  // 19.6.3: the cross products with y = bad are illegal: a run-time
  // error, although they are also ignored and in another bin.
  covergroup zz(int bad) with function sample();
    cross x, y
    {
      illegal_bins illegal = binsof(y) intersect {bad};
      ignore_bins ig = binsof(y) intersect {[2:3]};
      bins all = binsof(x);
    }
  endgroup

  zz h = new(3);

  initial begin
    x = 0; y = 2; h.sample();         // ignored
    x = 0; y = 1; h.sample();         // all
    $display("reached");
    x = 1; y = 3; h.sample();         // illegal
    $display("not reached");
  end
endmodule
