module main(input clk, input a);

  reg r = 0;

  always @(posedge clk) r <= a;

  assume property (always a);

  // Refuted: a = 1 in the first state makes r = 1 in the second.
  p0: assert property (always !r);

endmodule
