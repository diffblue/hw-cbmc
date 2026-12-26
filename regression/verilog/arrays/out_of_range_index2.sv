module main(input clk, input [2:0] idx);

  // 1800-2017 7.4.6: reading from an out-of-range index yields the
  // default value of the element type (Table 7-1). For an unpacked
  // union, this is the value of the first member, and the other bits
  // are zero.
  typedef union { bit [7:0] b; bit [31:0] w; } u_t;
  u_t mem [0:1];

  assign mem[0].w = 32'hffff_ffff, mem[1].w = 32'hffff_ffff;

  p0: assert final (idx >= 2 -> mem[idx].b == 0);
  p1: assert final (idx >= 2 -> mem[idx].w == 0);
  p2: assert final (mem[3].w == 0);

endmodule
