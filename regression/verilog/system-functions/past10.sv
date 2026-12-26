module main(input clk);

  // 1800-2017 16.9.3: before the first clock tick, $past yields the
  // default value of the type (Table 7-1). For an unpacked union, this
  // is the value of the first member, and the other bits are zero.
  typedef union { bit [7:0] b; bit [31:0] w; } u_t;
  u_t u, pu;

  always_ff @(posedge clk) u.w = 32'hffff_ffff;

  assign pu = $past(u);

  initial p0: assert property (pu.b == 0);
  initial p1: assert property (pu.w == 0);

endmodule
