module main(input clk);

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // 1800-2017 16.9.2: the operand of the repetition admits the empty
  // match, and hence, any number of the repetitions may be empty.

  // passes, with a match that ends when x is 0
  initial p0: assert property (((x == 0)[*0:1])[*2:$]);
  initial p1: assert property (((x == 0)[*0:1])[*3:$] ##1 x == 1);
  initial p2: assert property (((x == 0)[*0:1])[+] ##1 x == 1);

  // passes, all repetitions are empty
  initial p3: assert property (((x == 7)[*0:1])[*2:$] ##1 x == 0);
  initial p4: assert property (((x == 7)[*0:1])[+] ##1 x == 0);

  // fails, the match must end when x is 0 or 1
  initial p5: assert property (((x < 2)[*0:1])[*2:$] ##1 x == 3);
  initial p6: assert property (((x < 2)[*0:1])[+] ##1 x == 3);

  // fails, there is a match with one letter
  initial p7: assert property (not ((x == 0)[*0:1])[*2:$]);

endmodule
