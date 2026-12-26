module main(input clk, input en);
  reg [3:0] a = 0;
  // 1800-2017 9.4.2.3: conditional event control
  always @(posedge clk iff en == 1) a = a + 1;
endmodule
