module m (input logic clk, input logic a);
  logic r;
  always_comb r = $rose(@(posedge clk), a);
endmodule
