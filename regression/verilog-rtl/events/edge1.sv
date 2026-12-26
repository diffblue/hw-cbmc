module main(input clk);
  reg [3:0] a = 0;
  // 1800-2017 9.4.2: edge is posedge or negedge
  always @(edge clk) a = a + 1;
  p1: assert property (a <= 3);
  p2: assert property (a <= 2);
endmodule
