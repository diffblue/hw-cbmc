module main;

  // 1800-2017 A.8.4: a string literal is a primary, and hence
  // may be the operand of a unary operator
  parameter a = !"q";
  parameter b = ~"A";
  parameter c = -"A";
  parameter d = |"A";
  parameter e = &"A";

  initial p0: assert (a == 0);
  initial p1: assert (b == 8'hbe);
  initial p2: assert (c == 8'hbf);
  initial p3: assert (d == 1);
  initial p4: assert (e == 0);
  initial p5: assert ($bits(b) == 8);

endmodule
