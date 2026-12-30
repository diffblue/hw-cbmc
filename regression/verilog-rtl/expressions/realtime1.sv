module main(input clk);

  // realtime is a synonym of real (1800-2017 6.12.1): initial values,
  // continuous and procedural assignments
  realtime a = 1.5, b, c, d;
  real r = 2.5;

  assign b = r;
  always_comb c = a;
  initial d = 3.5;

  p0: assert final (a == 1.5);
  p1: assert final (b == 2.5);
  p2: assert final (c == 1.5);
  initial p3: assert property (d == 3.5);

  // fails
  n0: assert final (a == r);

endmodule
