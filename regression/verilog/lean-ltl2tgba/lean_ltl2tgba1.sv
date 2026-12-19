module main(input clk);

  reg [1:0] x;

  initial x = 0;

  always @(posedge clk) x <= x + 1;

  // two properties, two calls of the translator
  p0: assert property (always s_eventually x == 3);
  p1: assert property (always x != 3);

endmodule
