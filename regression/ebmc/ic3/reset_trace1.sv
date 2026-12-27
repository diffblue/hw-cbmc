module main(input clk, input rst);
  reg [1:0] x = 0;
  always @(posedge clk) x <= x + 1;
  p0: assert property (rst);
endmodule
