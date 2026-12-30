module main(input c);

  // 1800-2017 11.4.11, 11.3.1: if an operand of the conditional operator is
  // real, the result is real, and otherwise, it is shortreal if an operand
  // is shortreal.  realtime is a synonym of real (6.12.1).
  shortreal sr = 0.1;
  real r = 0.1;
  realtime rt = 1.5;
  int i = -3;
  bit [3:0] v = 9;
  enum { A = 5, B } e;
  struct packed { bit [3:0] x; } s;
  assign e = A, s = 9;

  // the operands are converted to the type of the result
  real y1, y2, y3, y4, y5, y6, y7;
  assign y1 = c ? sr : r;
  assign y2 = c ? rt : r;
  assign y3 = c ? i : r;
  assign y4 = c ? e : r;
  assign y5 = c ? s : r;
  assign y6 = c ? i == -3 : r; // 1 bit
  assign y7 = c ? (c ? sr : i) : r;
  p0: assert final (c ? y1 == sr : y1 == 0.1);
  p1: assert final (y2 == (c ? 1.5 : 0.1));
  p2: assert final (y3 == (c ? -3.0 : 0.1));
  p3: assert final (y4 == (c ? 5.0 : 0.1));
  p4: assert final (y5 == (c ? 9.0 : 0.1));
  p5: assert final (y6 == (c ? 1.0 : 0.1));
  p6: assert final (c ? y7 == sr : y7 == r);

  // An integral operand is evaluated at its own size and signedness
  // before the conversion (11.8.2): the sum has 4 bits.
  real y8;
  assign y8 = c ? v + 4'd7 : r;
  p7: assert final (y8 == (c ? 0.0 : 0.1));

  // fails: 0.1 as a shortreal is not 0.1 as a real
  n0: assert final (y1 == 0.1);

endmodule
