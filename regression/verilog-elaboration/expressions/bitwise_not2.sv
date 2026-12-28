module main(input a, input [3:0] v);

  // The one-bit operand of ~ is extended to the width of the context before
  // it is complemented (1800-2017 11.6.1, 11.8.2).
  wire [1:0] w1 = ~a;
  p0: assert final (w1 == {1'b1, !a});

  wire [3:0] w2 = ~a + 4'd0;
  p1: assert final (w2 == {3'b111, !a});

  p2: assert final ((~a & 2'b10) == 2'b10);
  p3: assert final (~a != 2'b01);

  wire [3:0] w3 = ~v[2];
  p4: assert final (w3 == {3'b111, !v[2]});

  wire [3:0] w4 = v[0] ? ~a : 4'd0;
  p5: assert final (!v[0] || w4 == {3'b111, !a});

  // a one-bit parameter
  parameter logic P = 0;
  wire [1:0] w5 = ~P;
  p6: assert final (w5 == 2'b11);

  // self-determined operands
  wire w6 = ~a;
  p7: assert final (w6 == !a);
  p8: assert final ({~a} == {1'b0, !a});

  p9: assert final (w1 == {1'b0, !a});

endmodule
