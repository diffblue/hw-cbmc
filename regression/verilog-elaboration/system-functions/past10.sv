module main(input clk, input a);

  // 1800-2017 16.9.3 requires at least one tick
  p1: assert property (@(posedge clk) $past(a, -1) == a);

endmodule
