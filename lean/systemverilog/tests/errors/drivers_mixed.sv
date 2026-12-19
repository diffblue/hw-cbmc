// 6.5: a continuous and a procedural assignment to a variable
module top();
  wire clk = 0;
  int v;
  assign v = 12;
  always @(posedge clk) v <= ~v;
endmodule
