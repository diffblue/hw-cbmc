module main(input clk);

  localparam N = 2;

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // 1800-2017 16.9.2: the bounds of the range are constant expressions.

  // passes, with a match that ends when x is 3
  p0: assert property (x == 0 |-> (x != 0)[->1:N+1] ##0 x == 3);
  p1: assert property (x == 0 |-> (x != 0)[=1:N+1] ##0 x == 3);

  // fails, since the last match ends when x is 3
  p2: assert property (x == 0 |-> (x != 0)[->1:N+1] ##0 x == 4);
  p3: assert property (x == 0 |-> (x != 0)[=1:N+1] ##0 x == 4);

endmodule
