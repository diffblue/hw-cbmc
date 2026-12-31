// Operands of 'and' and 'within' that admit the empty match.
module main(input clk);

  reg [7:0] x = 0;

  // 0, 1, 2, 3, ...
  always @(posedge clk)
    x <= x + 1;

  // x == 9 does not hold in the first cycle, but its repetition
  // has the empty match.
  initial p0: assert property ((x == 9)[*] within x == 0);
  initial p1: assert property ((x == 9)[*0:2] within (1 ##1 x == 1));
  initial p2: assert property ((x == 9)[*] and x == 0);
  initial p3: assert property ((1 ##1 x == 1) and (x == 9)[*0:2]);
  initial p4: assert property (((x == 9)[*] and 1[*2]) ##1 x == 2);

  // these fail
  initial p5: assert property ((x == 9)[*] within x == 1);
  initial p6: assert property ((x == 9)[+] within x == 0);
  initial p7: assert property ((x == 9)[*] and x == 1);
  initial p8: assert property ((x == 9)[+] and x == 0);
  initial p9: assert property (not ((x == 9)[*] within x == 0));

endmodule
