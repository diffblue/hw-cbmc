// The design of regression/ebmc/CLI/initial1, for the Lean front end.
module top(input clk);

  reg [1:0] x;

  always @(posedge clk) x <= x + 2;

  // With --initial 'top.x == 1', x is 1 and 3 alternately. The constraint
  // applies to the initial state only: x is 3 in the second state.
  p0: assert property (x[0]);
  p1: assert property (x != 3);

endmodule
