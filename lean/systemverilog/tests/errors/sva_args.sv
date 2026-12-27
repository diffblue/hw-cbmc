module m(input logic clk, a, b);
  sequence s(x, y); x ##1 y; endsequence
  assert property (@(posedge clk) s(a));
endmodule
