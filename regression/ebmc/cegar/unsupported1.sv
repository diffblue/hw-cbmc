module top(input clk);
  reg [3:0] x;
  initial x = 0;
  always @(posedge clk) x <= x + 1;
  p0: assert property (s_eventually x == 3);
  p1: assert property (x != 15);
endmodule
