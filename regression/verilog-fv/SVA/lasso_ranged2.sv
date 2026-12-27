module main(input clk);

  reg x = 0;

  always @(posedge clk)
    x <= 0;

  // All three fail on the only path, on which x is 0 forever.
  // This path is a lasso with one state.
  initial p0: assert property (s_eventually x);
  initial p1: assert property (s_eventually [0:9] x);
  initial p2: assert property (s_nexttime [9] x);

endmodule
