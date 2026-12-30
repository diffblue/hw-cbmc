module main(input [3:0] a);

  // 1800-2017 11.4.5: == and != are x only if the x bits make the result
  // ambiguous: if two known bits differ, the operands are not equal.
  // 11.4.11: y[0] is 1 when the condition is true, 2 when it is false, and
  // 0, the value given by Table 7-1, when it is ambiguous.
  typedef bit [7:0] t [0:0];
  t t1 = '{1}, t2 = '{2}, y_eq, y_neq;

  assign y_eq = (a == 4'b10x0) ? t1 : t2;
  assign y_neq = (a != 4'b10x0) ? t1 : t2;

  p0: assert final (y_eq[0] == (a == 8 || a == 10 ? 0 : 2));
  p1: assert final (y_neq[0] == (a == 8 || a == 10 ? 0 : 1));

endmodule
