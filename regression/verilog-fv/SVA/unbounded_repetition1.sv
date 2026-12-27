module main(input clk);

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // 1800-2017 16.9.2: [*m:$] is m or more repetitions.  The bound is
  // reached before there are m of them.

  // The operand holds up to the bound.  This is inconclusive.
  initial p0: assert property (1[*20:$]);
  initial p1: assert property ((x < 6)[*20:$] ##1 x == 0);
  p2: assert property (x == 4 |-> 1[*3:$]);

  // fails, since the operand does not hold when x is 5
  initial p3: assert property ((x < 5)[*20:$]);
  p4: assert property (x == 4 |-> (x < 5)[*3:$]);
  initial p5: assert property ((x < 5 ##1 x < 5)[*4:$]);

  // There is no match within the bound that could violate these.
  initial p6: assert property (not (x < 6)[*20:$]);
  initial p7: assert property ((x < 6)[*20:$] |-> 0);

  // fails, there is a match with three repetitions
  initial p8: assert property (not (x < 6)[*3:$]);
  initial p9: assert property ((x < 6)[*3:$] |-> x == 2);

  // There is a witness with six, but not with seven repetitions.
  initial c0: cover property ((x < 9)[*6:$]);
  initial c1: cover property ((x < 9)[*7:$]);

endmodule
