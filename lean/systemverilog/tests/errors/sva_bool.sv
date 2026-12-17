module m(input logic clk);
  real r;
  assert property (@(posedge clk) r |-> 1);
endmodule
