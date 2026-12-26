module main(input clk);

  reg [3:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // The consequent fails at t=1, but the attempt is disabled at t=1.
  // Expected to pass.
  p0: assert property (disable iff (c == 1) (c == 0 |=> c == 7));

  // The attempt has failed at t=1, before the disable at t=2.  Expected to
  // fail.
  p1: assert property (disable iff (c == 2) (c == 0 |=> c == 7));

  // c==20 never holds, but the attempt is disabled at t=5.  Expected to
  // pass.
  p2: assert property (disable iff (c == 5) (c == 0 |-> s_eventually c == 20));

  // Neither disabled nor satisfied; refuted by a lasso once c wraps.
  p3: assert property (disable iff (c == 20) (c == 0 |-> s_eventually c == 20));

endmodule
