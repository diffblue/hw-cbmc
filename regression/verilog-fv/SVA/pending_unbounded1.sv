module main(input clk);

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // These hold. The sequences may still match beyond small bounds,
  // and hence, no bound refutes them.
  p0: assert property (x == 0 |-> ##[2:$] x == 3);
  p1: assert property (x == 0 |-> 1[+] ##0 x == 5);
  p2: assert property (x == 0 |-> 1[*2:$] ##0 x == 5);
  p3: assert property (x == 0 |-> x[0][->2:3] ##0 x == 5);
  p4: assert property (x == 0 |-> x[0][=3:4] ##0 x == 6);

  // These fail when x is 3, also when an operand may still match
  // beyond the bound.
  p5: assert property (x == 0 |-> ((x < 3)[*3:$] intersect 1[*4]));
  p6: assert property (x == 0 |-> ((x < 3)[*4:$] and 1));
  p7: assert property (x == 0 |-> ((x < 3) throughout ##[1:$] x == 5));
  p8: assert property (x == 0 |-> ((x == 7) within (x < 3)[*1:$]));

endmodule
