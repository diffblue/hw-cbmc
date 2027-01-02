module main(input clk, input a);

  localparam P = 1'b1;

  // 1800-2023 16.15: the assertions are disabled when P is true.
  // P is a constant, and is 1.
  default disable iff (P);

  // passes, since it is always disabled
  p0: assert property (@(posedge clk) a);

endmodule
