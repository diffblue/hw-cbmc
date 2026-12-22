module main(input clk, input a, input kill);

  reg dead;

  initial dead = 0;

  always @(posedge clk)
    if(kill) dead <= 1;

  // a is never true once dead
  assume property (always (dead -> !a));

  // fairness
  assume property (always s_eventually a);

  // Expected to pass: every path on which 'dead' becomes true
  // violates the fairness assumption.
  p0: assert property (always !dead);

  // expected to pass
  p1: assert property (s_eventually always !dead);

endmodule
