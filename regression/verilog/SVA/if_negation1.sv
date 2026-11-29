module main(input clk);

  reg [7:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // The condition holds and the true branch holds, so the negation
  // fails.
  initial p0: assert property (not (if (c == 0) nexttime c == 1 else nexttime c == 3));

  // The condition holds and the true branch fails; expected to pass.
  initial p1: assert property (not (if (c == 0) nexttime c == 5 else nexttime c == 1));

  // The condition fails and the else branch holds, so the negation
  // fails.
  initial p2: assert property (not (if (c == 1) nexttime c == 5 else nexttime c == 1));

  // Without else, the else branch is 'true'.  The condition fails, so
  // the negation fails.
  initial p3: assert property (not (if (c == 1) nexttime c == 5));

endmodule
