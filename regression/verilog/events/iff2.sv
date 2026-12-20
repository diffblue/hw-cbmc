module main(input clk, input en);
  reg x = 0;
  always @(posedge clk) x <= !x;

  // 1800-2017 9.4.2.3: the next tick of @(posedge clk iff en) may be
  // two cycles later, where x has toggled back, and the property fails.
  // The condition must not be dropped.
  p1: assert property (@(posedge clk iff en) x |=> !x);
endmodule
