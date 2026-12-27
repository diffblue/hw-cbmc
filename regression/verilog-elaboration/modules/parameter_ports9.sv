module sub #(parameter bit [7:0] P = 1, Q = 2, R = 3) ();

  // 1800-2017 6.20.1: Q and R have the type of P
  p1: assert final ($bits(Q) == 8 && $bits(R) == 8);
  p2: assert final (P == 10 && Q == 20 && R == 3);

endmodule

module main;

  sub #(10, 20) submodule();

endmodule
