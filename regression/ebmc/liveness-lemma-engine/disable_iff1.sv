module main(input clk, input rst);

  reg [1:0] x;
  initial x = 0;
  always @(posedge clk) x <= x + 1;

  // Normalized to always (rst or x <= 3), which has the 'or'
  // of a liveness lemma, but is not one.
  p0: assert property (@(posedge clk) disable iff (rst) x <= 3);

  // Not proved by the engines that precede the liveness lemma engine.
  p1: assert property (@(posedge clk) s_eventually x == 3);

endmodule
