module main(input clk, input [3:0] i);

  bit [3:0] b;

  always @(posedge clk)
    b <= i;

  // 1800-2017 16.9.3: when there is no prior clock tick, $past
  // returns the default sampled value of its argument, which is
  // the expression evaluated over the default sampled values of
  // the variables in it (16.5.1).  The default sampled value of b
  // is 0, since b is a 2-state variable without initializer.
  initial p0: assert property ($past(b) == 0);
  initial p1: assert property ($past(b == 0));
  initial p2: assert property (!$past(b != 0));
  initial p3: assert property ($past(b + 1) == 1);

endmodule
