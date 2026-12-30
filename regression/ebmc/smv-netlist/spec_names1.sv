module main(input clk, input a);
  reg q = 0;
  always @(posedge clk) q <= a;
  p0: assert property (@(posedge clk) a |=> q);
  c0: cover property (@(posedge clk) a ##1 q);
  a0: assume property (@(posedge clk) !a |=> !a);
endmodule
