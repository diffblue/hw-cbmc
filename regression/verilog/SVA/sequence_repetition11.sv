module main(input clk);

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // 1800-2017 16.9.2: [*m:$] is m or more repetitions.

  // passes, with a match that ends when x is 5
  p0: assert property (x == 0 |-> 1[*2:$] ##0 x == 5);
  p1: assert property (x == 0 |-> 1[*6:$] ##0 x == 5);

  // fails when x is 2, since there are only two repetitions
  p2: assert property (x == 0 |-> (x < 2)[*3:$]);

  // fails, since the third repetition is when x is 2
  p3: assert property (x == 0 |-> (x < 3)[*3:$] ##0 x == 1);

endmodule
