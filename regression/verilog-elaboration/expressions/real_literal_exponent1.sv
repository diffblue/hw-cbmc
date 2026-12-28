module main;

  // The exponent of a real literal is e or E (1800-2017 5.7.2).
  p0: assert final (1E3 == 1000.0);
  p1: assert final (1e3 == 1000.0);
  p2: assert final (12E-1 == 1.2);
  p3: assert final (1.5E+1 == 15.0);

endmodule
