module main(input clk);

  reg [7:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // The consequent c==5 fails at t=1, but the abort condition c==1 holds
  // at t=1, so the attempt is accepted (1800-2017 16.12.14).  The negation
  // is therefore false; expected to fail.
  initial p0: assert property (not accept_on(c == 1) (c == 0 |=> c == 5));

  // The abort condition never holds during the attempt, and the
  // consequent fails, so the negation holds; expected to pass.
  initial p1: assert property (not accept_on(c == 7) (c == 0 |=> c == 5));

  // The consequent holds, but the abort condition c==1 holds at t=1, so
  // the attempt is rejected.  The negation holds; expected to pass.
  initial p2: assert property (not reject_on(c == 1) (c == 0 |=> c == 1));

  // The consequent holds and the abort condition never holds; expected
  // to fail.
  initial p3: assert property (not reject_on(c == 7) (c == 0 |=> c == 1));

  // cover is 'always not', hence also needs the negation.
  // Expected to be covered at t=0.
  initial c0: cover property (accept_on(c == 1) (c == 0 |=> c == 5));

endmodule
