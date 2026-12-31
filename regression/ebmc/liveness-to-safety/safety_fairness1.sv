module main(input clk, input a, input kill);

  reg dead;

  initial dead = 0;

  always @(posedge clk)
    if(kill) dead <= 1;

  // a is never true once dead
  assume property (always (dead -> !a));

  // fairness
  assume property (always s_eventually a);

  // Expected to fail: 'dead' is reachable. Safety is decided by finite
  // reachability, whether or not a fair path continues from the violation.
  p0: assert property (always !dead);

  // Expected to pass: every path on which 'dead' becomes true
  // violates the fairness assumption.
  p1: assert property (s_eventually always !dead);

endmodule
