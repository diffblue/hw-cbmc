module sub #(parameter P = 1, localparam L1 = P + 1, L2 = P + 2, parameter Q = 3) ();

  // 1800-2017 6.20.1: L2 is a local parameter, and the second
  // parameter value of the instance is that of Q.
  p1: assert final (P == 10 && L1 == 11 && L2 == 12 && Q == 20);

endmodule

module main;

  sub #(10, 20) submodule();

endmodule
