module main(input [7:0] a);

  // 1800-2017 7.6, 11.4.5: equality of unpacked arrays whose elements
  // are lowered already, e.g., shifts
  typedef bit [7:0] t [0:1];

  p0: assert final (t'{a << 1, a >> 1} == t'{a << 1, a >> 1});
  p1: assert final (t'{a << 1, a >> 1} != t'{a >> 1, a << 1} || a == 0);

endmodule
