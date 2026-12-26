module main(input clk);

  localparam N = 2;

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // 1800-2017 16.9.2: the number of repetitions and the bounds of the
  // range are constant expressions.

  // passes, with a match of three repetitions that ends when x is 2
  p0: assert property (x == 0 |-> 1[*N+1] ##0 x == 2);
  p1: assert property (x == 0 |-> 1[*1:N+1] ##0 x == 2);

  // fails, since the last match ends when x is 2
  p2: assert property (x == 0 |-> 1[*N+1] ##0 x == 3);
  p3: assert property (x == 0 |-> 1[*1:N+1] ##0 x == 3);

endmodule
