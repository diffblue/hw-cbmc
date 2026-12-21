module main;

  // An unpacked union (no "packed"): members may have different widths,
  // and the union is sized to fit its widest member, like a C union
  // (1800-2017 7.3). The narrower member is declared first, so that
  // the union's own width differs from that of its first member.
  union {
    bit field1;
    bit [6:0] field2;
  } u;

  initial u = 7'b1010101;

  // Expected to pass.
  p0: assert property ($bits(u) == 7);
  p1: assert property (u.field2 == 7'b1010101);
  p2: assert property (u.field1 == 1'b1);

  // Expected to fail.
  n0: assert property (u.field2 == 0);

endmodule
