// Followed-by with an antecedent that cannot complete within the bound.
module main(input clk);

  reg [1:0] x = 0;

  // 0, 1, 2, 3, 3, 3, ...
  always @(posedge clk)
    if(x != 3)
      x <= x + 1;

  // Both properties hold: from any cycle, there is a later cycle with
  // x == 3, and x == 3 from then on.
  p0: assert property ((##[1:$] x == 3) #-# x == 3);
  p1: assert property ((##[1:$] x == 3) #-# always x == 3);

endmodule
