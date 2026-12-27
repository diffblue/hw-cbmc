module main(input clk);

  reg r = 0;
  always_ff @(posedge clk) r <= !r;

  // r is 0 in the first cycle and 1 in the second. The reset aborts the
  // evaluation in the second cycle: 1800-2017 16.12.
  a0: assert property (@(posedge clk) disable iff (r) s_nexttime [2] 0);
  a1: assert property (@(posedge clk) disable iff (r) nexttime [2] 0);

endmodule
