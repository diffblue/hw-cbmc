module main(input clk);

  reg [7:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // c==2 holds within the window [1:3], so the negation fails.
  initial p0: assert property (not s_eventually [1:3] c == 2);

  // c==7 does not hold within the window [1:3]; expected to pass.
  initial p1: assert property (not s_eventually [1:3] c == 7);

  // the same, nested under an implication
  p2: assert property (c == 0 |-> not s_eventually [1:3] c == 7);

  // cover is 'always not', hence also needs the negation.
  // Expected to be covered at t=0.
  initial c0: cover property (s_eventually [1:3] c == 2);

endmodule
