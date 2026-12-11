module top();
  wire clk = 0;
  int v;

  assign v = 12;
  always @(posedge clk) v <= ~v;
endmodule
