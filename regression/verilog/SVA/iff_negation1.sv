module main(input clk);

  reg [7:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // Both sides hold, so the iff holds and the negation fails.
  initial p0: assert property (not ((nexttime c == 1) iff (nexttime[2] c == 2)));

  // The sides differ; expected to pass.
  initial p1: assert property (not ((nexttime c == 1) iff (nexttime c == 2)));

  // Both sides fail, so the iff holds and the negation fails.
  initial p2: assert property (not ((nexttime c == 5) iff (nexttime c == 6)));

  // An iff on the left-hand side of 'implies' is negated as well.
  // The antecedent holds and the consequent fails; expected to fail.
  initial p3: assert property (((nexttime c == 1) iff (nexttime[2] c == 2)) implies nexttime c == 5);

endmodule
