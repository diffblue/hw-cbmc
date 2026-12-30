module main(input clk, input c);

  // real variables: initial values, continuous and nonblocking
  // assignments, arrays, conditional operator, equality
  real r1 = 1.5, r2 = -1.5, r3, r4 = 2, ra [0:1];
  shortreal s1 = 1.5, s2;

  assign r3 = c ? r1 : 2.5;
  assign ra[0] = r1, ra[1] = c ? s1 : r2;
  always_ff @(posedge clk) s2 <= s1;

  p0: assert final (r1 == 1.5 && r2 == -1.5 && r1 != r2);
  p1: assert final (r3 == (c ? 1.5 : 2.5));
  p2: assert final (r4 == 2.0 && r4 == 2);
  p3: assert final (s1 == r1);
  p4: assert final (0.0 == -0.0);
  p5: assert final (ra[0] == r1 && ra[1] == (c ? 1.5 : -1.5));
  p6: assert final ((1'bx ? r1 : r2) == 0.0);
  p7: assert final ((1'bx ? r1 : r1) == r1);
  p8: assert property (@(posedge clk) ##1 s2 == 1.5);

  // fails if c is 0
  n0: assert final (r3 == 1.5);

endmodule
