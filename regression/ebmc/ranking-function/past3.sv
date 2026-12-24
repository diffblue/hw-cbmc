// x is 1 forever. $past(x) is 1 from the second state on, so the
// property does not hold.

module top(input clk);

  reg x = 1;
  reg [1:0] d = 0;

  always @(posedge clk)
    x <= 1;

  live: assert property (s_eventually $past(x) == 0);

endmodule
