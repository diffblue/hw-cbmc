module main(input [1:0] a, b);

  typedef struct packed {logic [1:0] h, l;} S;

  // The size of the left-hand side determines the size of the operands on the
  // right-hand side (1800-2017 10.7, 11.6.1).
  S s1;
  assign s1 = a + b;
  p0: assert final (s1 == {2'b00, a} + {2'b00, b});

  S s2;
  assign s2 = ~a;
  p1: assert final (s2 == {2'b11, ~a});

  S s3;
  assign s3 = -a;
  p2: assert final (s3 == 4'd0 - a);

  S s4;
  assign s4 = a << 2;
  p3: assert final (s4 == {a, 2'b00});

  // All bits of '1 are set (5.7.1).
  S s5;
  assign s5 = '1;
  p4: assert final (s5 == 4'b1111);

  // the same with a vector
  wire [3:0] v = a + b;
  p5: assert final (v == {2'b00, a} + {2'b00, b});

  p6: assert final (s1 != 6);

endmodule
