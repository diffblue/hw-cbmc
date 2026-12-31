// Sequences that may still complete beyond the bound do not yield a
// counterexample, for any bound.
module main(input clk);

  reg [7:0] x = 0;

  // 0, 1, 2, 3, ...
  always @(posedge clk)
    x <= x + 1;

  // these hold
  initial p0: assert property (##[2:$] x == 3);
  initial p1: assert property (1[+] ##0 x == 5);
  initial p2: assert property (1[*2:$] ##0 x == 5);
  initial p3: assert property (x[0] [->1:3] ##0 x == 5);
  initial p4: assert property (x[0] [=1:2] ##0 x == 4);
  initial p5: assert property (x[0] [->1:$] ##0 x == 5);
  initial p6: assert property (x[0] [=1:$] ##0 x == 6);

  // these fail when x is 1, 2, 5 and 3, respectively
  initial p7: assert property ((x == 0) [+] ##0 x == 5);
  initial p8: assert property ((x <= 1) [*2:$] ##0 x == 5);
  initial p9: assert property (x[0] [->1:3] ##0 x == 6);
  initial p10: assert property (x[0] [=0:1] ##0 x == 5);

endmodule
