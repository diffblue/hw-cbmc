module main;

  // The operands of == are converted to real if one of them is real.  The
  // conversion of a shortreal is exact, also for subnormal numbers.
  shortreal a = 1.401298464324817e-45; // the smallest subnormal number
  shortreal b = 1.1754942106924411e-38; // the largest one
  shortreal c = 1.1754943508222875e-38; // the smallest normal number
  shortreal d = 3.4028234663852886e38; // the largest one
  shortreal e = -1.401298464324817e-44;
  shortreal z = 0.0;
  shortreal f = 0.1;

  p0: assert final (a == 1.401298464324817e-45);
  p1: assert final (b == 1.1754942106924411e-38);
  p2: assert final (c == 1.1754943508222875e-38);
  p3: assert final (d == 3.4028234663852886e38);
  p4: assert final (e == -1.401298464324817e-44);
  p5: assert final (z == 0.0);

  // fails: 0.1 is rounded to shortreal
  n0: assert final (f == 0.1);

endmodule
