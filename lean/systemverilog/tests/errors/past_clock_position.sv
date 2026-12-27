module m (input logic clk, input logic a);
  logic r;
  always_comb r = $past(a, @(posedge clk));
endmodule
