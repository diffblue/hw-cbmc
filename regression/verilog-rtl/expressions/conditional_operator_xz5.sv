module main(input c, input d, input [3:0] a);

  // 1800-2017 11.4.11: the condition of the conditional operator is an
  // expression with x bits.  With the operands t1 and t2, y[0] is 1 when
  // the condition is true, 2 when it is false, and 0, the value given by
  // Table 7-1, when it is ambiguous.
  typedef bit [7:0] t [0:0];
  t t1 = '{1}, t2 = '{2};

  // logical operators: x && 0 is 0, x || 1 is 1, !x is x
  t y_and, y_or, y_not;
  assign y_and = (1'bx && c) ? t1 : t2;
  assign y_or = (c || 1'bx) ? t1 : t2;
  assign y_not = !(c ? 1'bx : 1'b0) ? t1 : t2;
  p_and: assert final (y_and[0] == (c ? 0 : 2));
  p_or: assert final (y_or[0] == (c ? 1 : 0));
  p_not: assert final (y_not[0] == (c ? 0 : 1));

  // bitwise operators
  t y_band, y_bor, y_bxor, y_bnot;
  assign y_band = (4'b00x1 & a) ? t1 : t2;
  assign y_bor = (4'b000x | a) ? t1 : t2;
  assign y_bxor = (4'b000x ^ a) ? t1 : t2;
  assign y_bnot = (~(4'b111x | a)) ? t1 : t2;
  p_band: assert final (y_band[0] == (a[0] ? 1 : a[1] ? 0 : 2));
  p_bor: assert final (y_bor[0] == (a != 0 ? 1 : 0));
  p_bxor: assert final (y_bxor[0] == (a[3:1] != 0 ? 1 : 0));
  p_bnot: assert final (y_bnot[0] == (a[0] ? 2 : 0));

  // a nested conditional operator with an ambiguous condition: a bit that
  // is the same in both operands is kept
  t y_cond;
  assign y_cond = (1'bx ? {c, d} : 2'b10) ? t1 : t2;
  p_cond: assert final (y_cond[0] == (c ? 1 : 0));

  // integral operands: the bits that are the same are kept
  wire [3:0] w = (c ? 1'bx : 1'b1) ? 4'b0011 : 4'b0101;
  p_int1: assert final (w[0] && !w[3]);
  p_int2: assert final (c || w == 4'b0011);

  // fails when the condition is ambiguous
  n0: assert final (y_or[0] == 1);

endmodule
