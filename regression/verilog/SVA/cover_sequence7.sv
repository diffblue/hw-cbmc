module main(input clk);

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  default disable iff (1);

  // 1800-2017 16.15: a disable iff in the assertion overrides the default.

  // passes when reaching x=4
  p0: cover sequence (disable iff (0) x == 3 ##1 x == 4);

  // passes when reaching x=10
  p1: cover sequence (disable iff (x < 10) 1);

endmodule
