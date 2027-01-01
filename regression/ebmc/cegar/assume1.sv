module top(input clk, input [7:0] in);
  reg [7:0] x;
  initial x = 0;
  always @(posedge clk) x <= in;
  a0: assume property (in != 5);
  p0: assert property (x != 5);
endmodule
