module main(input clk, input [7:0] b);

  // The property that is assumed may be a packed struct, and is true
  // when not zero (1800-2017 12.4, 16.6).
  struct packed { logic [3:0] x, y; } s;
  assign s = b;

  a0: assume property (@(posedge clk) s);

  p0: assert property (@(posedge clk) b != 0);
  r0: assert property (@(posedge clk) b[0]);

endmodule
