module main(input signed [1:0] a, input c);

  typedef struct packed {logic [1:0] h, l;} S;

  // The signedness of an expression depends on its operands only (1800-2017
  // 11.8.1), and a signed right-hand side is sign-extended (10.7).
  S s1;
  assign s1 = a;
  p0: assert final (s1 == {{2{a[1]}}, a});

  S s2;
  assign s2 = c ? a : 2'sd1;
  p1: assert final (s2 == (c ? {{2{a[1]}}, a} : 4'd1));

  S s3;
  assign s3 = -2'sd1;
  p2: assert final (s3 == 4'b1111);

  // unsigned right-hand side
  S s4;
  assign s4 = {a};
  p3: assert final (s4 == {2'b00, a});

  // the same with a vector
  wire [3:0] v = a;
  p4: assert final (v == {{2{a[1]}}, a});

  p5: assert final (s1 == {2'b00, a});

endmodule
