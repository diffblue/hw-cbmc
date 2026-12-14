module main(input clk);
  reg [2:0] x = 0;
  always @(posedge clk) if (x == 3) x <= 0; else x <= x + 1;
  p0: assert property (@(posedge clk) x != 6);
endmodule
