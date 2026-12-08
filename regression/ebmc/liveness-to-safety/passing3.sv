module m(input clk);
  reg r;
  always @(posedge clk) r <= 1;
  assert property (s_eventually r);
endmodule
