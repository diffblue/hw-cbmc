module main(input clk);

  localparam N = 2;

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // 1800-2017 16.9.2: the bounds of the range are constant expressions.

  // passes, with a match of three repetitions that ends when x is 2
  p0: assert property (x == 0 |-> 1[*N+1:4] ##0 x == 2);

  // fails, since the first match ends when x is 2
  p1: assert property (x == 0 |-> 1[*N+1:4] ##0 x == 1);

endmodule
