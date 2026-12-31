module main(input clk);

  reg x;

  initial x = 0;

  always @(posedge clk)
    x <= 1;

  // Expected to pass. In the first state with x == 1, $past(x) is
  // still 0. The next state has the same x, but is a different state,
  // as $past(x) is 1.
  p0: assert property (s_eventually always $past(x));

  // expected to fail
  p1: assert property (s_eventually always !$past(x));

endmodule
