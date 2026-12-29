module top(input clk);
  reg [15:0] x;
  initial x = 0;
  always @(posedge clk) x <= x + 1;
  assert property (x != 1000);
endmodule
