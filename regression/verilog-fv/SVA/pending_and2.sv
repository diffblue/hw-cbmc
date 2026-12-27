// Sequence conjunctions in which one operand fails while the other is
// pending.
module main(input clk);

  reg [1:0] x = 0;

  // 0, 1, 2, 3, 3, 3, ...
  always @(posedge clk)
    if(x != 3)
      x <= x + 1;

  // All properties fail at the first cycle: x == 2 does not match at
  // cycle 0 and never will, since it is a one-cycle sequence that starts
  // at cycle 0.  Hence the conjunction has no match, irrespective of the
  // other operand.
  p0: assert property ((x == 1[->1]) and x == 2);
  p1: assert property (x == 2 and (x == 1[->1]));
  p2: assert property ((x == 1[->1]) intersect x == 2);
  p3: assert property ((x == 1[->1]) within x == 2);
  p4: assert property ((x == 1 ##[1:$] x == 2) and x == 2);

endmodule
