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

  t0: assert final ($typename(c ? sr : r) == "real");
  t1: assert final ($typename(c ? r : sr) == "real");
  t2: assert final ($typename(c ? rt : r) == "real");
  t3: assert final ($typename(c ? r : rt) == "real");
  t4: assert final ($typename(c ? rt : sr) == "real");
  t5: assert final ($typename(c ? sr : i) == "shortreal");
  t6: assert final ($typename(c ? i : r) == "real");
  t7: assert final ($typename(c ? e : r) == "real");
  t8: assert final ($typename(c ? r : s) == "real");

endmodule
